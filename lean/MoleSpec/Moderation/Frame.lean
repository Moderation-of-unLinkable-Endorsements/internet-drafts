module

public import MoleSpec.Moderation.Step

/-!
# The moderation protocol: what each request changes

For each request, this module says exactly which answers are possible and what the honest
parties and the authenticator's challenger remember afterwards (`step_challenge` to
`step_forge`). Every later statement about the protocol is derived from these seven lemmas:
the invariants that give the security theorems use them to follow one arbitrary request, and
the attacks use them to follow a particular sequence of requests.

They are also the interface for composing this layer with others. A request reads and writes
the memory of this layer and the authenticator's challenger and nothing else, each list of the
memory only grows, and each request touches the lists named in its lemma only (`Step.mono`,
`Step.presented_eq` and the lemmas after it). A composed protocol that checks a Credential
presentation before it lets the Moderator of this layer accept the nullifier can therefore
carry its own invariants across the requests of this layer, and the invariants of this layer
across its own.

## Main results

* `MoleSpec.Moderation.step_challenge`, `step_present`, `step_deliver`, `step_authorize`,
  `step_finalize`, `step_corrupt`, `step_forge`: the possible outcomes of each request.
* `MoleSpec.Moderation.Step.mono`: memory only grows, keys never change, and an accepted
  forgery stays.
* `MoleSpec.Moderation.Step.presented_eq`, `Step.sessions_eq`, `Step.grants_eq`,
  `Step.updates_eq`, `Step.challenges_eq`, `Step.corrupted_eq`: which requests leave a part of
  the memory unchanged.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq R]
  [DecidableEq Nf] [DecidableEq T] {D : Deployment I M R}
  {auth : AuthScheme I K P (Msg M R Nf T) T} {s s' : State M R Nf T}
  {a a' : AState I K M R Nf T}

/-! ### Calls to the authenticator -/

section Calls

variable {α : Type}

omit [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- Returning a value changes nothing. -/
theorem mem_support_runWith_pure {O : (q : Auth.Query I (Msg M R Nf T) T) →
      StateT (AState I K M R Nf T) PMF (AuthSpec I K M R Nf T q)} {x : α}
    {z : α × AState I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith O (pure x) a).support ↔ z = (x, a) := by
  rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]

/-- A handler that issues a value continues with a tag the authenticator can return, from the
state in which the value is recorded. -/
theorem mem_support_runWith_issue_bind {i : I} {v : Msg M R Nf T}
    {f : T → ProbOracleComp (AuthSpec I K M R Nf T) α} {z : α × AState I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith (Auth.step auth) (issue i v >>= f) a).support ↔
      ∃ t, Auth.Issues auth a ⟨i, v, t⟩ ∧
        z ∈ (ProbOracleComp.runWith (Auth.step auth) (f t) (a.issued ⟨i, v, t⟩)).support := by
  simp only [issue, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨t, b⟩, hb, hz⟩
    obtain ⟨ht, hb⟩ := Auth.mem_support_step_issue.mp hb
    dsimp only at ht hb hz
    subst hb
    exact ⟨t, ht, hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨(t, a.issued ⟨i, v, t⟩), Auth.mem_support_step_issue.mpr ⟨ht, rfl⟩, hz⟩

/-- A handler that verifies a value continues with a verdict the authenticator can return, from
the state in which the verdict is recorded. -/
theorem mem_support_runWith_verify_bind {i : I} {v : Msg M R Nf T} {t : T}
    {f : Bool → ProbOracleComp (AuthSpec I K M R Nf T) α} {z : α × AState I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith (Auth.step auth) (verify i v t >>= f) a).support ↔
      ∃ ok, Auth.Verdict auth a ⟨i, v, t⟩ ok ∧
        z ∈ (ProbOracleComp.runWith (Auth.step auth) (f ok)
          (a.verified ⟨i, v, t⟩ ok)).support := by
  simp only [verify, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨ok, b⟩, hb, hz⟩
    obtain ⟨hok, hb⟩ := Auth.mem_support_step_verify.mp hb
    dsimp only at hok hb hz
    subst hb
    exact ⟨ok, hok, hz⟩
  · rintro ⟨ok, hok, hz⟩
    exact ⟨(ok, a.verified ⟨i, v, t⟩ ok), Auth.mem_support_step_verify.mpr ⟨hok, rfl⟩, hz⟩

/-- A handler that reveals a key continues with the key, from the state in which the
corruption is recorded. -/
theorem mem_support_runWith_reveal_bind {i : I}
    {f : K → ProbOracleComp (AuthSpec I K M R Nf T) α} {z : α × AState I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith (Auth.step auth) (reveal i >>= f) a).support ↔
      z ∈ (ProbOracleComp.runWith (Auth.step auth) (f (a.keys i)) (a.corrupt i)).support := by
  simp only [reveal, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨kb, hkb, hz⟩
    rw [Auth.mem_support_step_corrupt.mp hkb] at hz
    exact hz
  · exact fun hz => ⟨(a.keys i, a.corrupt i), Auth.mem_support_step_corrupt.mpr rfl, hz⟩

end Calls

/-! ### The outcomes of each request -/

/-- **A challenge.** The Relying Party issues a spend context for the parameters of its next
challenge, and remembers the challenge. -/
theorem step_challenge {r : R} {spend maxTopUp : U16} {resp : SpendParams M R × T}
    (h : Step D auth (.challenge r spend maxTopUp) s a resp s' a') :
    ∃ t, Auth.Issues auth a ⟨D.keyOf r, .spend (D.nextParams s r spend maxTopUp), t⟩ ∧
      resp = (D.nextParams s r spend maxTopUp, t) ∧
      s' = s.addChallenge ⟨r, D.nextParams s r spend maxTopUp, t⟩ ∧
      a' = a.issued ⟨D.keyOf r, .spend (D.nextParams s r spend maxTopUp), t⟩ := by
  rw [step_iff] at h
  simp only [handler, mem_support_runWith_issue_bind, mem_support_runWith_pure,
    Prod.mk.injEq] at h
  obtain ⟨t, ht, ⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨t, ht, rfl, rfl, rfl⟩

/-- **A presentation.** Either the Moderator refuses, because one of its checks fails or the
spend context does not verify, and nothing changes; or its checks pass, the spend context
verifies, and it issues a receipt and remembers the presentation. -/
theorem step_present {o : R} {p : SpendParams M R} {ctx : T} {nf : Nf} {immediate : Bool}
    {resp : Option T} (h : Step D auth (.present o p ctx nf immediate) s a resp s' a') :
    (resp = none ∧ s' = s ∧ a' = a ∧
      (¬D.PresentOk s o p nf ∨ Auth.Verdict auth a ⟨D.keyOf o, .spend p, ctx⟩ false)) ∨
    (D.PresentOk s o p nf ∧ Auth.Verdict auth a ⟨D.keyOf o, .spend p, ctx⟩ true ∧
      ∃ rt, Auth.Issues auth (a.verified ⟨D.keyOf o, .spend p, ctx⟩ true)
          ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩ ∧
        resp = some rt ∧ s' = D.present s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ immediate ∧
        a' = (a.verified ⟨D.keyOf o, .spend p, ctx⟩ true).issued
          ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩) := by
  rw [step_iff] at h
  simp only [handler] at h
  split_ifs at h with hc
  · rw [mem_support_runWith_verify_bind] at h
    obtain ⟨ok, hok, h⟩ := h
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_runWith_pure, Prod.mk.injEq,
        Auth.State.verified_false] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, Or.inr hok⟩
    · simp only [↓reduceIte, mem_support_runWith_issue_bind, mem_support_runWith_pure,
        Prod.mk.injEq] at h
      obtain ⟨rt, hrt, ⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inr ⟨hc, hok, rt, hrt, rfl, rfl, rfl⟩
  · simp only [mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, Or.inl hc⟩

/-- **A delivery.** Either the Relying Party refuses, because one of its checks fails or the
receipt does not verify, and nothing changes; or its checks pass, the receipt verifies, and it
opens a session. -/
theorem step_deliver {r : R} {x : Receipt M R Nf T} {resp : Bool}
    (h : Step D auth (.deliver r x) s a resp s' a') :
    (resp = false ∧ s' = s ∧ a' = a ∧
      (¬D.DeliverOk s r x ∨ Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ false)) ∨
    (D.DeliverOk s r x ∧ Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true ∧
      resp = true ∧ s' = s.addSession ⟨r, x⟩ ∧
      a' = a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true) := by
  rw [step_iff] at h
  simp only [handler] at h
  split_ifs at h with hc
  · rw [mem_support_runWith_verify_bind] at h
    obtain ⟨ok, hok, h⟩ := h
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_runWith_pure, Prod.mk.injEq,
        Auth.State.verified_false] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, Or.inr hok⟩
    · simp only [↓reduceIte, mem_support_runWith_pure, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inr ⟨hc, hok, rfl, rfl, rfl⟩
  · simp only [mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, Or.inl hc⟩

/-- **A refund decision.** Either the Relying Party has no session on the receipt that still
awaits a decision, and nothing changes; or it issues a refund context and remembers the
grant. -/
theorem step_authorize {r : R} {x : Receipt M R Nf T} {amount : U16} {resp : Option T}
    (h : Step D auth (.authorize r x amount) s a resp s' a') :
    (resp = none ∧ s' = s ∧ a' = a ∧ ¬s.AuthorizeOk r x) ∨
    (s.AuthorizeOk r x ∧ ∃ t, Auth.Issues auth a ⟨D.keyOf r, .refund amount x, t⟩ ∧
      resp = some t ∧ s' = s.addGrant ⟨r, x, amount, t⟩ ∧
      a' = a.issued ⟨D.keyOf r, .refund amount x, t⟩) := by
  rw [step_iff] at h
  simp only [handler] at h
  split_ifs at h with hc
  · simp only [mem_support_runWith_issue_bind, mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨t, ht, ⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inr ⟨hc, t, ht, rfl, rfl, rfl⟩
  · simp only [mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, hc⟩

/-- **An update.** Either the Moderator refuses, because it has no presentation for the receipt,
or the refund exceeds its bounds, or the refund context does not verify, and nothing changes;
or the Client asked, and the Moderator does its bookkeeping for the default refund; or a
Relying Party's refund context asked, it verifies, and the Moderator does its bookkeeping for
the refund it names. -/
theorem step_finalize {x : Receipt M R Nf T} {refund : Option (U16 × T)} {resp : Option U16}
    (h : Step D auth (.finalize x refund) s a resp s' a') :
    (resp = none ∧ s' = s ∧ a' = a ∧
      (s.presentationOf x = none ∨ ∃ amount t, refund = some (amount, t) ∧
        (¬Deployment.CapOk amount x.spent.params ∨ ∃ pr, s.presentationOf x = some pr ∧
          Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ false))) ∨
    (∃ pr, s.presentationOf x = some pr ∧ refund = none ∧
      (resp, s') = D.applyUpdate s ⟨pr, D.defaultRefund x.spent.params, false⟩ ∧ a' = a) ∨
    (∃ pr amount t, s.presentationOf x = some pr ∧ refund = some (amount, t) ∧
      Deployment.CapOk amount x.spent.params ∧
      Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ true ∧
      (resp, s') = D.applyUpdate s ⟨pr, amount, true⟩ ∧
      a' = a.verified ⟨D.keyOf pr.origin, .refund amount x, t⟩ true) := by
  rw [step_iff] at h
  simp only [handler] at h
  cases hpr : s.presentationOf x with
  | none =>
    simp only [hpr, mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩
  | some pr =>
    rcases refund with _ | ⟨amount, t⟩
    · simp only [hpr, mem_support_runWith_pure, Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      exact Or.inr (Or.inl ⟨pr, rfl, rfl, h, rfl⟩)
    · simp only [hpr] at h
      split_ifs at h with hc
      · rw [mem_support_runWith_verify_bind] at h
        obtain ⟨ok, hok, h⟩ := h
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_runWith_pure, Prod.mk.injEq,
            Auth.State.verified_false] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          exact Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨amount, t, rfl, Or.inr ⟨pr, rfl, hok⟩⟩⟩
        · simp only [↓reduceIte, mem_support_runWith_pure, Prod.mk.injEq] at h
          obtain ⟨h, rfl⟩ := h
          exact Or.inr (Or.inr ⟨pr, amount, t, rfl, rfl, hc, hok, h, rfl⟩)
      · simp only [mem_support_runWith_pure, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨amount, t, rfl, Or.inl hc⟩⟩

/-- **A corruption.** The adversary learns the key of the Relying Party's index, and both the
honest parties and the challenger remember the corruption. -/
theorem step_corrupt {r : R} {resp : K} (h : Step D auth (.corrupt r) s a resp s' a') :
    resp = a.keys (D.keyOf r) ∧ s' = s.addCorrupted r ∧ a' = a.corrupt (D.keyOf r) := by
  rw [step_iff] at h
  simp only [handler, mem_support_runWith_reveal_bind, mem_support_runWith_pure,
    Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- **A value authenticated by a corrupted Relying Party.** Either the Relying Party is not
corrupted, and nothing changes; or the value is issued under its key index. -/
theorem step_forge {r : R} {v : Msg M R Nf T} {resp : Option T}
    (h : Step D auth (.forge r v) s a resp s' a') :
    (resp = none ∧ s' = s ∧ a' = a ∧ r ∉ s.corrupted) ∨
    (r ∈ s.corrupted ∧ ∃ t, Auth.Issues auth a ⟨D.keyOf r, v, t⟩ ∧ resp = some t ∧ s' = s ∧
      a' = a.issued ⟨D.keyOf r, v, t⟩) := by
  rw [step_iff] at h
  simp only [handler] at h
  split_ifs at h with hc
  · simp only [mem_support_runWith_issue_bind, mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨t, ht, ⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inr ⟨hc, t, ht, rfl, rfl, rfl⟩
  · simp only [mem_support_runWith_pure, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, hc⟩

/-! ### Monotonicity and frame lemmas -/

omit [DecidableEq I] in
private theorem applyUpdate_snd_eq {u : Update M R Nf T} :
    (D.applyUpdate s u).2 = s ∨ (D.applyUpdate s u).2 = s.addUpdate u := by
  unfold Deployment.applyUpdate
  split_ifs
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace Step

/-- **Monotonicity.** Every request only appends to the honest parties' event lists and the
authenticator's log, only prepends to the corruption lists, leaves keys unchanged, and keeps any
accepted forgery. -/
theorem mono {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a') :
    s.challenges <+: s'.challenges ∧ s.presented <+: s'.presented ∧
      s.sessions <+: s'.sessions ∧ s.grants <+: s'.grants ∧ s.updates <+: s'.updates ∧
      s.corrupted <:+ s'.corrupted ∧ a.log <+: a'.log ∧ a.corrupted <:+ a'.corrupted ∧
      a'.keys = a.keys ∧ (a.forged = true → a'.forged = true) := by
  cases q with
  | challenge r spend maxTopUp =>
    obtain ⟨t, -, -, rfl, rfl⟩ := step_challenge h
    exact ⟨List.prefix_append _ _, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
      List.prefix_rfl, List.suffix_rfl, List.prefix_append _ _, List.suffix_rfl, rfl, id⟩
  | present o p ctx nf immediate =>
    rcases step_present h with ⟨-, rfl, rfl, -⟩ | ⟨-, -, rt, -, -, rfl, rfl⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · refine ⟨List.prefix_rfl, List.prefix_append _ _, List.prefix_rfl, List.prefix_rfl, ?_,
        List.suffix_rfl, ?_, ?_, by simp, fun hf => Auth.State.forged_verified_of_forged hf _ _⟩
      · cases immediate
        · exact List.prefix_rfl
        · exact List.prefix_append _ _
      · simp [List.prefix_append]
      · simp [List.suffix_rfl]
  | deliver r x =>
    rcases step_deliver h with ⟨-, rfl, rfl, -⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_append _ _, List.prefix_rfl,
        List.prefix_rfl, List.suffix_rfl, by simp, by simp, by simp,
        fun hf => Auth.State.forged_verified_of_forged hf _ _⟩
  | authorize r x amount =>
    rcases step_authorize h with ⟨-, rfl, rfl, -⟩ | ⟨-, t, -, -, rfl, rfl⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_append _ _,
        List.prefix_rfl, List.suffix_rfl, List.prefix_append _ _, List.suffix_rfl, rfl, id⟩
  | finalize x refund =>
    rcases step_finalize h with ⟨-, rfl, rfl, -⟩ | ⟨pr, -, -, heq, rfl⟩ |
      ⟨pr, amount, t, -, -, -, -, heq, rfl⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · have hs' : s' = (D.applyUpdate s ⟨pr, D.defaultRefund x.spent.params, false⟩).2 :=
        congrArg Prod.snd heq
      rcases applyUpdate_snd_eq (D := D) (s := s)
          (u := ⟨pr, D.defaultRefund x.spent.params, false⟩) with hu | hu <;> rw [hs', hu]
      · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
          List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
      · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
          List.prefix_append _ _, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · have hs' : s' = (D.applyUpdate s ⟨pr, amount, true⟩).2 := congrArg Prod.snd heq
      rcases applyUpdate_snd_eq (D := D) (s := s) (u := ⟨pr, amount, true⟩) with hu | hu <;>
        rw [hs', hu]
      · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
          List.prefix_rfl, List.suffix_rfl, by simp, by simp, by simp,
          fun hf => Auth.State.forged_verified_of_forged hf _ _⟩
      · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
          List.prefix_append _ _, List.suffix_rfl, by simp, by simp, by simp,
          fun hf => Auth.State.forged_verified_of_forged hf _ _⟩
  | corrupt r =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt h
    exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
      List.suffix_cons _ _, List.prefix_rfl, List.suffix_cons _ _, rfl, id⟩
  | forge r v =>
    rcases step_forge h with ⟨-, rfl, rfl, -⟩ | ⟨-, t, -, -, rfl, rfl⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, rfl, id⟩
    · exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
        List.suffix_rfl, List.prefix_append _ _, List.suffix_rfl, rfl, id⟩

/-- Only `challenge` changes `challenges`. -/
theorem challenges_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hq : ∀ r spend maxTopUp, q ≠ .challenge r spend maxTopUp) : s'.challenges = s.challenges := by
  cases q with
  | challenge r spend maxTopUp => exact absurd rfl (hq r spend maxTopUp)
  | present => rcases step_present h with ⟨-, rfl, -⟩ | ⟨-, -, _, -, -, rfl, -⟩ <;> rfl
  | deliver => rcases step_deliver h with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> rfl
  | authorize => rcases step_authorize h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl
  | finalize =>
    rcases step_finalize h with ⟨-, rfl, -⟩ | ⟨_, -, -, heq, -⟩ |
      ⟨_, _, _, -, -, -, -, heq, -⟩
    · rfl
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
  | corrupt => obtain ⟨-, rfl, -⟩ := step_corrupt h; rfl
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

/-- Only `present` changes `presented`. -/
theorem presented_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hq : ∀ o p ctx nf imm, q ≠ .present o p ctx nf imm) : s'.presented = s.presented := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, -⟩ := step_challenge h; rfl
  | present o p ctx nf imm => exact absurd rfl (hq o p ctx nf imm)
  | deliver => rcases step_deliver h with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> rfl
  | authorize => rcases step_authorize h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl
  | finalize =>
    rcases step_finalize h with ⟨-, rfl, -⟩ | ⟨_, -, -, heq, -⟩ |
      ⟨_, _, _, -, -, -, -, heq, -⟩
    · rfl
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
  | corrupt => obtain ⟨-, rfl, -⟩ := step_corrupt h; rfl
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

/-- Only `deliver` changes `sessions`. -/
theorem sessions_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hq : ∀ r x, q ≠ .deliver r x) : s'.sessions = s.sessions := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, -⟩ := step_challenge h; rfl
  | present => rcases step_present h with ⟨-, rfl, -⟩ | ⟨-, -, _, -, -, rfl, -⟩ <;> rfl
  | deliver r x => exact absurd rfl (hq r x)
  | authorize => rcases step_authorize h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl
  | finalize =>
    rcases step_finalize h with ⟨-, rfl, -⟩ | ⟨_, -, -, heq, -⟩ |
      ⟨_, _, _, -, -, -, -, heq, -⟩
    · rfl
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
  | corrupt => obtain ⟨-, rfl, -⟩ := step_corrupt h; rfl
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

/-- Only `authorize` changes `grants`. -/
theorem grants_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hq : ∀ r x amount, q ≠ .authorize r x amount) : s'.grants = s.grants := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, -⟩ := step_challenge h; rfl
  | present => rcases step_present h with ⟨-, rfl, -⟩ | ⟨-, -, _, -, -, rfl, -⟩ <;> rfl
  | deliver => rcases step_deliver h with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> rfl
  | authorize r x amount => exact absurd rfl (hq r x amount)
  | finalize =>
    rcases step_finalize h with ⟨-, rfl, -⟩ | ⟨_, -, -, heq, -⟩ |
      ⟨_, _, _, -, -, -, -, heq, -⟩
    · rfl
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
  | corrupt => obtain ⟨-, rfl, -⟩ := step_corrupt h; rfl
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

/-- Only an immediate `present` or a `finalize` changes `updates`. -/
theorem updates_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hp : ∀ o p ctx nf, q ≠ .present o p ctx nf true)
    (hf : ∀ x refund, q ≠ .finalize x refund) : s'.updates = s.updates := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, -⟩ := step_challenge h; rfl
  | present o p ctx nf imm =>
    cases imm with
    | true => exact absurd rfl (hp o p ctx nf)
    | false => rcases step_present h with ⟨-, rfl, -⟩ | ⟨-, -, _, -, -, rfl, -⟩ <;> rfl
  | deliver => rcases step_deliver h with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> rfl
  | authorize => rcases step_authorize h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl
  | finalize x refund => exact absurd rfl (hf x refund)
  | corrupt => obtain ⟨-, rfl, -⟩ := step_corrupt h; rfl
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

/-- Only `corrupt` changes `corrupted`. -/
theorem corrupted_eq {q : Query M R Nf T} {resp : q.Resp K} (h : Step D auth q s a resp s' a')
    (hq : ∀ r, q ≠ .corrupt r) : s'.corrupted = s.corrupted := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, -⟩ := step_challenge h; rfl
  | present => rcases step_present h with ⟨-, rfl, -⟩ | ⟨-, -, _, -, -, rfl, -⟩ <;> rfl
  | deliver => rcases step_deliver h with ⟨-, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ <;> rfl
  | authorize => rcases step_authorize h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl
  | finalize =>
    rcases step_finalize h with ⟨-, rfl, -⟩ | ⟨_, -, -, heq, -⟩ |
      ⟨_, _, _, -, -, -, -, heq, -⟩
    · rfl
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
    · rw [show s' = _ from congrArg Prod.snd heq]
      exact (applyUpdate_snd_eq (D := D) (s := s)).elim (congrArg _) (congrArg _)
  | corrupt r => exact absurd rfl (hq r)
  | forge => rcases step_forge h with ⟨-, rfl, -⟩ | ⟨-, _, -, -, rfl, -⟩ <;> rfl

end Step

end MoleSpec.Moderation
