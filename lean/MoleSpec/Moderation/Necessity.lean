module

public import MoleSpec.Moderation.Security
public import MoleSpec.Deploy.Instances

/-!
# The moderation protocol: every rule is needed

Each security theorem of `MoleSpec.Moderation.Security` is sharp: dropping any of the protocol
rules in `Fixes`, or dropping role separation or strong unforgeability of the authenticator,
admits an explicit adversary that wins the corresponding experiment with probability one. Every
protocol-rule counterexample works against *every* complete authenticator (even the perfectly
unforgeable `Deploy.lookup`, which has `ufAdv = 0`) and leaves every other rule in `Fixes`
arbitrary, so in particular it succeeds with all remaining rules switched on.

* `replay_game_eq_one` (breaks `S8_game`): without `FIX_SPEND_NONCE`, one receipt opens two
  sessions at the same Relying Party.
* `crossRP_game_eq_one` (breaks `S9_game`): without `FIX_ORIGIN`, when two distinct Relying
  Parties share a key, one receipt opens a session at each. (When `FIX_SPEND_NONCE` is on, the
  adversary also requests a challenge from the second Relying Party; both receive the same
  per-Relying-Party counter value `0`.)
* `finalize_game_eq_one` (breaks `S10_game`): without `FIX_ZERO_DEFAULT`, a Client-initiated
  `finalize` collects the positive default refund `min spend maxTopUp` with no grant from any
  Relying Party.
* `double_refund_game_eq_one` (breaks `S10_game`), `double_refund_credited_cap_eq_one` (breaks
  `credited_cap_game`), `double_refund_conservation_eq_one` (breaks `refund_conservation_game`):
  without both `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, replaying one receipt yields two sessions,
  two distinct positive refund grants `a₁ ≠ a₂`, and two updates totaling `a₁ + a₂`, which exceeds
  each grant and (for instance with `a₁ = 1`, `a₂ = 2`, `spend = 2`) exceeds the spend itself.
* `crossRP_double_refund_game_eq_one` (breaks `S10_game`): without `FIX_ONE_UPDATE` and without
  `FIX_ORIGIN`, two Relying Parties sharing a key can each open a session on one receipt and grant
  distinct positive refunds, even when `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE` are both on. This
  shows the origin-binding hypothesis of `S10_game_nonce_le` is needed.
* `role_confusion_game_eq_one` (breaks `S10b_game`) and `role_confusion_S10_eq_one` (breaks
  `S10_game`): when the authenticator's encoding confuses a spend context with a refund context,
  presenting the spend context as a refund context obtains an ungranted refund even under
  `Fixes.all`.
* `malleable_sig_game_eq_one` (breaks `S7_game`): over `Deploy.Sig.pad`, which keeps existential
  unforgeability (`Deploy.Sig.pad_eufAdv`) while ignoring one bit of the signature, flipping that
  bit on a receipt produces an accepted receipt that the Moderator never issued, even under
  `Fixes.all` and an injective encoding.

The `Witness` namespace instantiates every counterexample on concrete finite types with zero
remaining hypotheses, and contrasts them with the zero-probability bounds under `Fixes.all` and
`Deploy.lookup`.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T α : Type} [DecidableEq I] [DecidableEq M] [DecidableEq R]
  [DecidableEq Nf] [DecidableEq T] {D : Deployment I M R}
  {auth : AuthScheme I K P (Msg M R Nf T) T} {s s' : State M R Nf T}
  {a a' : AState I K M R Nf T}

/-! ### Following an honest run -/

/-- A program that starts with a request continues from an outcome of that request. -/
theorem mem_support_runWith_query_bind {q : Query M R Nf T}
    {f : q.Resp K → ProbOracleComp (Spec K M R Nf T) α}
    {z : α × State M R Nf T × AState I K M R Nf T}
    (h : z ∈ (ProbOracleComp.runWith (step D auth)
      (ProbOracleComp.query (spec := Spec K M R Nf T) q >>= f) (s, a)).support) :
    ∃ resp s' a', Step D auth q s a resp s' a' ∧
      z ∈ (ProbOracleComp.runWith (step D auth) (f resp) (s', a')).support := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at h
  obtain ⟨⟨resp, s', a'⟩, h₁, h₂⟩ := h
  exact ⟨resp, s', a', h₁, h₂⟩

private theorem eq_of_mem_support_runWith_pure {x : α}
    {z : α × State M R Nf T × AState I K M R Nf T}
    (h : z ∈ (ProbOracleComp.runWith (step D auth) (pure x) (s, a)).support) :
    z.2.1 = s ∧ z.2.2 = a := by
  rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h
  rw [h]
  exact ⟨rfl, rfl⟩

omit [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- A complete authenticator accepts a record that it issued, with the keys of the run, once
the record is among the issued ones. -/
theorem verdict_eq_true (hauth : auth.Complete) {pk : P × (I → K)}
    (hpk : pk ∈ (ProbComp.eval auth.keyGen).support) {a₀ : AState I K M R Nf T}
    {x : Issued I (Msg M R Nf T) T} (h₀ : a₀.keys = pk.2) (hiss : Auth.Issues auth a₀ x)
    (ha : a.keys = pk.2) (hmem : x ∈ a.log) {ok : Bool} (hok : Auth.Verdict auth a x ok) :
    ok = true := by
  unfold Auth.Issues at hiss
  unfold Auth.Verdict at hok
  rw [h₀] at hiss
  rw [ha] at hok
  exact hauth.verify_of_issue pk hpk _ x.key x.value x.tag hiss a.log hmem ok hok

/-- A presentation succeeds when the Moderator's checks pass and the spend context is an issued
record that verifies. -/
theorem step_present_of_accepts {o : R} {p : SpendParams M R} {ctx : T} {nf : Nf}
    {immediate : Bool} {resp : Option T}
    (h : Step D auth (.present o p ctx nf immediate) s a resp s' a')
    (hc : D.PresentOk s o p nf)
    (hmem : (⟨D.keyOf o, .spend p, ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf o, .spend p, ctx⟩ ok → ok = true) :
    ∃ rt, Auth.Issues auth a ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩ ∧ resp = some rt ∧
      s' = D.present s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ immediate ∧
      a' = a.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩ := by
  have hnf : a.verified ⟨D.keyOf o, .spend p, ctx⟩ true = a :=
    Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true
  rcases step_present h with ⟨-, -, -, hno | hno⟩ | ⟨-, -, rt, hrt, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact absurd (hv false hno) (by simp)
  · rw [hnf] at hrt ⊢
    exact ⟨rt, hrt, rfl, rfl, rfl⟩

/-- A delivery succeeds when the Relying Party's checks pass and the receipt verifies, whether or
not the receipt was previously issued. -/
theorem step_deliver_of_verifies {r : R} {x : Receipt M R Nf T} {resp : Bool}
    (h : Step D auth (.deliver r x) s a resp s' a') (hc : D.DeliverOk s r x)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ ok → ok = true) :
    resp = true ∧ s' = s.addSession ⟨r, x⟩ ∧
      a' = a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true := by
  rcases step_deliver h with ⟨-, -, -, hno | hno⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact absurd (hv false hno) (by simp)
  · exact ⟨rfl, rfl, rfl⟩

/-- A delivery succeeds without changing the challenger's state when the Relying Party's checks
pass and the receipt is an issued record that verifies. -/
theorem step_deliver_of_accepts {r : R} {x : Receipt M R Nf T} {resp : Bool}
    (h : Step D auth (.deliver r x) s a resp s' a') (hc : D.DeliverOk s r x)
    (hmem : (⟨D.keyOf r, .receipt x.spent, x.tag⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ ok → ok = true) :
    resp = true ∧ s' = s.addSession ⟨r, x⟩ ∧ a' = a := by
  obtain ⟨hresp, hs', ha'⟩ := step_deliver_of_verifies h hc hv
  exact ⟨hresp, hs', ha'.trans (Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true)⟩

/-- A refund is granted when the Relying Party has a session awaiting a decision. -/
theorem step_authorize_of_ok {r : R} {x : Receipt M R Nf T} {amount : U16} {resp : Option T}
    (h : Step D auth (.authorize r x amount) s a resp s' a') (hc : s.AuthorizeOk r x) :
    ∃ t, Auth.Issues auth a ⟨D.keyOf r, .refund amount x, t⟩ ∧ resp = some t ∧
      s' = s.addGrant ⟨r, x, amount, t⟩ ∧ a' = a.issued ⟨D.keyOf r, .refund amount x, t⟩ := by
  rcases step_authorize h with ⟨-, -, -, hno⟩ | ⟨-, t, ht, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact ⟨t, ht, rfl, rfl, rfl⟩

/-- An update at the Client's request is made for a presentation on record. -/
theorem step_finalize_client {x : Receipt M R Nf T} {resp : Option U16}
    {pr : Presentation M R Nf T} (h : Step D auth (.finalize x none) s a resp s' a')
    (hpr : s.presentationOf x = some pr) :
    (resp, s') = D.applyUpdate s ⟨pr, D.defaultRefund x.spent.params, false⟩ ∧ a' = a := by
  rcases step_finalize h with ⟨-, -, -, hno | ⟨_, _, hno, -⟩⟩ | ⟨pr', hpr', -, heq, rfl⟩ |
    ⟨_, _, _, -, hno, -⟩
  · rw [hpr] at hno
    exact absurd hno (by simp)
  · exact absurd hno (by simp)
  · rw [hpr] at hpr'
    obtain rfl := Option.some.inj hpr'
    exact ⟨heq, rfl⟩
  · exact absurd hno (by simp)

/-- An update on a refund context is made when the refund is within bounds and the refund context
verifies, whether or not the refund context was previously issued. -/
theorem step_finalize_of_verifies {x : Receipt M R Nf T} {amount : U16} {t : T}
    {resp : Option U16} {pr : Presentation M R Nf T}
    (h : Step D auth (.finalize x (some (amount, t))) s a resp s' a')
    (hpr : s.presentationOf x = some pr) (hcap : Deployment.CapOk amount x.spent.params)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ ok → ok = true) :
    (resp, s') = D.applyUpdate s ⟨pr, amount, true⟩ ∧
      a' = a.verified ⟨D.keyOf pr.origin, .refund amount x, t⟩ true := by
  rcases step_finalize h with ⟨-, -, -, hno | ⟨amount', t', heq, hno | ⟨pr', hpr', hno⟩⟩⟩ |
    ⟨_, -, hno, -⟩ | ⟨pr', amount', t', hpr', heq, -, -, hupd, rfl⟩
  · rw [hpr] at hno
    exact absurd hno (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    exact absurd hcap hno
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [hpr] at hpr'
    obtain rfl := Option.some.inj hpr'
    exact absurd (hv false hno) (by simp)
  · exact absurd hno (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [hpr] at hpr'
    obtain rfl := Option.some.inj hpr'
    exact ⟨hupd, rfl⟩

/-- An update on a refund context is made without changing the challenger's state when the refund
is within bounds and the refund context is an issued record that verifies. -/
theorem step_finalize_of_accepts {x : Receipt M R Nf T} {amount : U16} {t : T}
    {resp : Option U16} {pr : Presentation M R Nf T}
    (h : Step D auth (.finalize x (some (amount, t))) s a resp s' a')
    (hpr : s.presentationOf x = some pr) (hcap : Deployment.CapOk amount x.spent.params)
    (hmem : (⟨D.keyOf pr.origin, .refund amount x, t⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ ok → ok = true) :
    (resp, s') = D.applyUpdate s ⟨pr, amount, true⟩ ∧ a' = a := by
  obtain ⟨hupd, ha'⟩ := step_finalize_of_verifies h hpr hcap hv
  exact ⟨hupd, ha'.trans (Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true)⟩

/-! ### Without `FIX_SPEND_NONCE`: one receipt, two sessions -/

/-- The adversary that answers one challenge of the Relying Party `r` and delivers the receipt
twice. -/
def replayAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r ⟨⟨c.1, c.2, nf⟩, rt⟩)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r ⟨⟨c.1, c.2, nf⟩, rt⟩)
    pure ()

/-- The experiment of S8 against `replayAdversary`. -/
def replay_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S8_game D auth (replayAdversary r spend maxTopUp nf)

/-- **`FIX_SPEND_NONCE` is necessary for S8.** Without it, for every complete authenticator and
any setting of the other rules, delivering one receipt twice opens two sessions at `r` with
probability one. -/
theorem replay_game_eq_one (hauth : auth.Complete) (hn : D.fixes.spendNonce = false) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Pr[replay_game D auth r spend maxTopUp nf] = 1 := by
  unfold replay_game S8_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold replayAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp))
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun ho => by simp [Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp))
  obtain ⟨hs, -⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hs ⊢
  rw [hs, decide_eq_true_eq]
  simp [ReceiptReuse, State.addSession, Deployment.present, State.addChallenge, State.init]

/-! ### Without `FIX_ORIGIN` and with a shared key: one receipt, two Relying Parties -/

/-- The adversary that asks `r₁` and `r₂` for matching spend challenges, answers `r₁`'s challenge
once, and delivers the resulting receipt to both `r₁` and `r₂`. Asking `r₂` for a challenge makes
the run succeed even when `FIX_SPEND_NONCE` is on, because each Relying Party's counter starts at
`0` (unique per Relying Party, not across Relying Parties). -/
def crossRPAdversary (r₁ r₂ : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₁ spend maxTopUp)
  let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c₁.1 c₁.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₁ ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩)
    pure ()

/-- The experiment of S9 against `crossRPAdversary`. -/
def crossRP_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r₁ r₂ : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S9_game D auth (crossRPAdversary r₁ r₂ spend maxTopUp nf)

omit [DecidableEq I] [DecidableEq M] [DecidableEq Nf] [DecidableEq T] in
private theorem nextParams_second_eq (ho : D.fixes.origin = false) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (p : SpendParams M R) (t : T) :
    D.nextParams ((State.init : State M R Nf T).addChallenge ⟨r₁, p, t⟩) r₂ spend maxTopUp =
      D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp := by
  simp [Deployment.nextParams, State.issuedBy, State.addChallenge, State.init, ho, hkey, hne]

/-- **`FIX_ORIGIN` or per-Relying-Party keys are necessary for S9.** When `FIX_ORIGIN` is off and
two distinct Relying Parties share a key, for every complete authenticator and any setting of the
other rules, one receipt opens a session at both Relying Parties with probability one. -/
theorem crossRP_game_eq_one (hauth : auth.Complete) (ho : D.fixes.origin = false) {r₁ r₂ : R}
    (hne : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (nf : Nf) :
    Pr[crossRP_game D auth r₁ r₂ spend maxTopUp nf] = 1 := by
  unfold crossRP_game S9_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold crossRPAdversary at hrun
  obtain ⟨c₁, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨c₂, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, -, rfl, rfl, rfl⟩ := step_challenge h₂
  have hp : D.nextParams ((State.init : State M R Nf T).addChallenge
        ⟨r₁, D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp, t₁⟩)
        r₂ spend maxTopUp =
      D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp :=
    nextParams_second_eq ho hne hkey spend maxTopUp _ t₁
  obtain ⟨rt, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₃
    ⟨rfl, fun h => by simp [ho] at h,
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht₁ (by simp) (by simp))
  dsimp only at hrun
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp))
  obtain ⟨_, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₅
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨⟨⟨r₂, _, t₂⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl, hp⟩,
       by simp [State.Answered, State.addSession, Deployment.present, State.addChallenge,
            State.init, hne]⟩⟩
    (by simp [← hkey])
    (fun _ hok => by
      rw [← hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp) hok)
  obtain ⟨hs, ha⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hs ha ⊢
  rw [hs, ha, decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
  exact ⟨⟨r₁, x⟩, by simp [State.addSession, Deployment.present, State.addChallenge, State.init],
    ⟨r₂, x⟩, by simp [State.addSession, Deployment.present, State.addChallenge, State.init],
    hne, rfl, by simp, by simp⟩

/-! ### Without `FIX_ZERO_DEFAULT`: refund without a grant -/

/-- The adversary that answers one challenge of `r` and immediately asks the Moderator for a
Client-initiated update, with no refund context from `r`. -/
def finalizeAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T)
      (.finalize ⟨⟨c.1, c.2, nf⟩, rt⟩ none)
    pure ()

/-- The experiment of S10 against `finalizeAdversary`. -/
def finalize_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S10_game D auth (finalizeAdversary r spend maxTopUp nf)

/-- **`FIX_ZERO_DEFAULT` is necessary for S10.** Without it, whenever both `spend` and `maxTopUp`
are positive, for every complete authenticator and any setting of the other rules, a
Client-initiated update credits `min spend maxTopUp > 0` with no grant from any Relying Party,
with probability one. -/
theorem finalize_game_eq_one (hauth : auth.Complete) (hz : D.fixes.zeroDefault = false) (r : R)
    {spend maxTopUp : U16} (hs : 0 < spend.val) (hm : 0 < maxTopUp.val) (nf : Nf) :
    Pr[finalize_game D auth r spend maxTopUp nf] = 1 := by
  unfold finalize_game S10_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hmem
  unfold finalizeAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, -, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd, rfl⟩ := step_finalize_client (pr := pr) h₃
    (by simp [State.presentationOf, Deployment.present, State.addChallenge, State.init, pr, x])
  have hs₃ : s₃ = _ := congrArg Prod.snd hupd
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hs₃, hza, decide_eq_true_eq]
  have hs' : (0 : U16) < spend := hs
  have hm' : (0 : U16) < maxTopUp := hm
  refine ⟨pr, ?_, by simp, ?_, ?_⟩
  · simp [Deployment.applyUpdate, State.addUpdate, Deployment.present, State.addChallenge,
      State.init, pr, x]
  · simp [State.credited, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, Deployment.defaultRefund, hz, p, Deployment.nextParams,
      pr, x, hs', hm']
  · simp [Deployment.applyUpdate, State.addUpdate, Deployment.present, State.addChallenge,
      State.init]

/-! ### Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`: two refunds for one presentation -/

/-- The adversary that answers one challenge of `r`, delivers the receipt twice, obtains two
refund contexts for amounts `amt₁` and `amt₂`, and submits both to `finalize`. -/
def doubleRefundAdversary (r : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c.1, c.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let g₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x amt₁)
    let g₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x amt₂)
    match g₁, g₂ with
    | some t₁, some t₂ => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
      pure ()
    | _, _ => pure ()

/-- The experiment of S10 against `doubleRefundAdversary`. -/
def double_refund_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) : Experiment :=
  S10_game D auth (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)

private theorem doubleRefund_support (hauth : auth.Complete) (hn : D.fixes.spendNonce = false)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16}
    (hne : amt₁ ≠ amt₂) (h₁s : amt₁ ≤ spend) (h₁m : amt₁ ≤ maxTopUp)
    (h₂s : amt₂ ≤ spend) (h₂m : amt₂ ≤ maxTopUp) (nf : Nf)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth
      (D.reduction (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf))).support) :
    ∃ (t rt t₁ t₂ : T),
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
      let pr : Presentation M R Nf T := ⟨r, x⟩
      z.1.2.presented = [pr] ∧
      z.1.2.grants = [⟨r, x, amt₁, t₁⟩, ⟨r, x, amt₂, t₂⟩] ∧
      z.1.2.updates = [⟨pr, amt₁, true⟩, ⟨pr, amt₂, true⟩] ∧
      z.2.corrupted = [] := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold doubleRefundAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨g₁, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_authorize_of_ok h₅
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      Deployment.present, State.addChallenge, State.init])
  obtain ⟨g₂, s₆, a₆, h₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, ht₂, rfl, rfl, rfl⟩ := step_authorize_of_ok h₆
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addGrant,
      State.addSession, Deployment.present, State.addChallenge, State.init])
  dsimp only at hrun
  obtain ⟨_, s₇, a₇, h₇, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_of_accepts (pr := pr) h₇
    (by simp [State.presentationOf, State.addGrant, State.addSession, Deployment.present,
      State.addChallenge, State.init, pr, x])
    ⟨h₁s, h₁m⟩ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₁ (by simp) (by simp [x]))
  have hs₇ : s₇ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, State.addGrant, State.addSession, Deployment.present,
    State.addChallenge, State.init, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
    exists_false, and_false] at hs₇
  subst hs₇
  obtain ⟨_, s₈, a₈, h₈, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) h₈
    (by simp [State.presentationOf, State.addUpdate, pr, x])
    ⟨h₂s, h₂m⟩ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₂ (by simp) (by simp [x]))
  have hs₈ : s₈ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addUpdate, List.nil_append, List.mem_singleton,
    exists_eq_left, true_and, hne, ↓reduceIte, hu, Bool.false_eq_true, false_and] at hs₈
  subst hs₈
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  exact ⟨t, rt, t₁, t₂, by simp [hzs, pr, x, p], by simp [hzs, x, p], by simp [hzs, pr, x, p],
    by simp [hza]⟩

/-- **At least one of `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE` is necessary for S10.** When both are
off, even with `FIX_ZERO_DEFAULT`, `FIX_ORIGIN`, and per-Relying-Party keys, two distinct positive
in-bounds refunds `amt₁ ≠ amt₂` for two sessions on one receipt are both credited, giving
`amt₁ + amt₂` and exceeding every grant with probability one. (Distinctness is needed because
`Deployment.applyUpdate` deduplicates repeated updates for the same amount; this uses 16-bit
amounts such as `1` and `2`.) -/
theorem double_refund_game_eq_one (hauth : auth.Complete) (hn : D.fixes.spendNonce = false)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16}
    (h₁pos : 0 < amt₁.val) (h₂pos : 0 < amt₂.val) (hne : amt₁ ≠ amt₂)
    (h₁s : amt₁ ≤ spend) (h₁m : amt₁ ≤ maxTopUp) (h₂s : amt₂ ≤ spend) (h₂m : amt₂ ≤ maxTopUp)
    (nf : Nf) : Pr[double_refund_game D auth r spend maxTopUp amt₁ amt₂ nf] = 1 := by
  unfold double_refund_game S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, t₁, t₂, hpr, hgr, hup, hcor⟩ :=
    doubleRefund_support hauth hn hu r hne h₁s h₁m h₂s h₂m nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set pr : Presentation M R Nf T := ⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩
  have hcred : z.1.2.credited pr = amt₁.val + amt₂.val := by
    simp [State.credited, hup, pr, p]
  refine ⟨pr, by simp [hpr, pr, p], by simp [hcor], by omega, fun g hg _ _ => ?_⟩
  rw [hgr] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> (dsimp only; omega)

/-- Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, two distinct in-bounds refunds summing past
`spend` (for example `1 + 2 > 2`) break the per-presentation refund cap with probability one,
even though every individual update passes `Deployment.CapOk`. -/
theorem double_refund_credited_cap_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁s : amt₁ ≤ spend) (h₁m : amt₁ ≤ maxTopUp) (h₂s : amt₂ ≤ spend) (h₂m : amt₂ ≤ maxTopUp)
    (hsum : spend.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[credited_cap_game D auth (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold credited_cap_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, _, _, hpr, -, hup, -⟩ :=
    doubleRefund_support hauth hn hu r hne h₁s h₁m h₂s h₂m nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  refine ⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩, by simp [hpr, p], Or.inl ?_⟩
  simp [State.credited, hup, p, Deployment.nextParams, hsum]

/-- Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, the same two refunds break aggregate refund
conservation with probability one. -/
theorem double_refund_conservation_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁s : amt₁ ≤ spend) (h₁m : amt₁ ≤ maxTopUp) (h₂s : amt₂ ≤ spend) (h₂m : amt₂ ≤ maxTopUp)
    (hsum : spend.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[refund_conservation_game D auth
      (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold refund_conservation_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, _, _, hpr, -, hup, -⟩ :=
    doubleRefund_support hauth hn hu r hne h₁s h₁m h₂s h₂m nf hz
  rw [decide_eq_true_eq]
  simp [TotalRefundExceedsSpend, hpr, hup, Deployment.nextParams, hsum]

/-! ### Without `FIX_ONE_UPDATE` and `FIX_ORIGIN`: `S10_game_nonce_le` needs origin binding -/

/-- The adversary that gets matching challenges from `r₁` and `r₂`, answers `r₁`'s challenge once,
delivers the receipt to both, obtains refund `amt₁` from `r₁` and `amt₂` from `r₂`, and submits
both to `finalize`. -/
def crossRPDoubleRefundAdversary (r₁ r₂ : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₁ spend maxTopUp)
  let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c₁.1 c₁.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₁ x)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ x)
    let g₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₁ x amt₁)
    let g₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₂ x amt₂)
    match g₁, g₂ with
    | some t₁, some t₂ => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
      pure ()
    | _, _ => pure ()

/-- The experiment of S10 against `crossRPDoubleRefundAdversary`. -/
def crossRP_double_refund_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (r₁ r₂ : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) : Experiment :=
  S10_game D auth (crossRPDoubleRefundAdversary r₁ r₂ spend maxTopUp amt₁ amt₂ nf)

/-- **`S10_game_nonce_le` needs origin binding.** Even when `FIX_ZERO_DEFAULT` and
`FIX_SPEND_NONCE` are both on, if `FIX_ONE_UPDATE` and `FIX_ORIGIN` are off and two distinct
Relying Parties share a key, each can grant a distinct positive refund on the same receipt and
both updates are credited, winning `S10_game` with probability one. -/
theorem crossRP_double_refund_game_eq_one (hauth : auth.Complete) (ho : D.fixes.origin = false)
    (hu : D.fixes.oneUpdate = false) {r₁ r₂ : R} (hr : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂)
    {spend maxTopUp amt₁ amt₂ : U16} (h₁pos : 0 < amt₁.val) (h₂pos : 0 < amt₂.val)
    (hne : amt₁ ≠ amt₂) (h₁s : amt₁ ≤ spend) (h₁m : amt₁ ≤ maxTopUp)
    (h₂s : amt₂ ≤ spend) (h₂m : amt₂ ≤ maxTopUp) (nf : Nf) :
    Pr[crossRP_double_refund_game D auth r₁ r₂ spend maxTopUp amt₁ amt₂ nf] = 1 := by
  unfold crossRP_double_refund_game S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold crossRPDoubleRefundAdversary at hrun
  obtain ⟨c₁, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨c₂, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, -, rfl, rfl, rfl⟩ := step_challenge h₂
  set p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
  have hp : D.nextParams ((State.init : State M R Nf T).addChallenge ⟨r₁, p, t₁⟩)
      r₂ spend maxTopUp = p := nextParams_second_eq ho hr hkey spend maxTopUp p t₁
  obtain ⟨rt, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₃
    ⟨rfl, fun h => by simp [ho] at h,
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp [p]) (fun _ => verdict_eq_true hauth hpk rfl ht₁ (by simp) (by simp [p]))
  dsimp only at hrun
  set x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r₁, x⟩
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, x, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨_, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₅
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨⟨⟨r₂, _, t₂⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl, hp⟩,
       by simp [State.Answered, State.addSession, Deployment.present, State.addChallenge,
            State.init, hr]⟩⟩
    (by simp [← hkey, x, p])
    (fun _ hok => by
      dsimp only [x] at hok
      rw [← hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]) hok)
  obtain ⟨g₁, s₆, a₆, h₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨u₁, hu₁, rfl, rfl, rfl⟩ := step_authorize_of_ok h₆
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      Deployment.present, State.addChallenge, State.init, hr.symm])
  obtain ⟨g₂, s₇, a₇, h₇, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨u₂, hu₂, rfl, rfl, rfl⟩ := step_authorize_of_ok h₇
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addGrant,
      State.addSession, Deployment.present, State.addChallenge, State.init, hr])
  dsimp only at hrun
  obtain ⟨_, s₈, a₈, h₈, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_of_accepts (pr := pr) h₈
    (by simp [State.presentationOf, State.addGrant, State.addSession, Deployment.present,
      State.addChallenge, State.init, pr, x])
    ⟨h₁s, h₁m⟩ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) hu₁ (by simp) (by simp [x]))
  have hs₈ : s₈ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, State.addGrant, State.addSession, Deployment.present,
    State.addChallenge, State.init, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
    exists_false, and_false] at hs₈
  subst hs₈
  obtain ⟨_, s₉, a₉, h₉, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) h₉
    (by simp [State.presentationOf, State.addUpdate, pr, x])
    ⟨h₂s, h₂m⟩ (by simp [pr, x, hkey])
    (fun _ hok => by
      dsimp only [pr] at hok
      rw [hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hu₂ (by simp) (by simp [x]) hok)
  have hs₉ : s₉ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addUpdate, List.nil_append, List.mem_singleton,
    exists_eq_left, true_and, hne, ↓reduceIte, hu, Bool.false_eq_true, false_and] at hs₉
  subst hs₉
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hza, decide_eq_true_eq]
  refine ⟨pr, by simp [pr, x], by simp, ?_, fun g hg _ _ => ?_⟩
  · simp only [State.credited, List.nil_append, List.cons_append, List.filter_cons,
      List.filter_nil, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega
  · simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [State.credited, List.nil_append, List.cons_append, List.filter_cons,
      List.filter_nil, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rcases hg with rfl | rfl <;> (dsimp only; omega)

/-! ### Without role separation: a spend context accepted as a refund context -/

section RoleConfusion

variable {W : Type}

/-- The adversary that asks `r` for a spend challenge, presents it to get a receipt, and then
submits the spend context itself as a refund context for `amount`, without ever calling `deliver`
or `authorize`. -/
def roleConfusionAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T)
      (.finalize ⟨⟨c.1, c.2, nf⟩, rt⟩ (some (amount, c.2)))
    pure ()

/-- The encoding `enc` sends the first spend challenge of `r` to the same encoded value as the
refund of `amount` for any receipt that `S` can issue in answer to it. -/
def ConfusesSpendWithRefund (D : Deployment I M R) (S : AuthScheme I K P W T)
    (enc : Msg M R Nf T → W) (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) : Prop :=
  let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  ∀ pk ∈ (ProbComp.eval S.keyGen).support,
    ∀ ctx ∈ (ProbComp.eval (S.issue (pk.2 (D.keyOf r)) [] (D.keyOf r) (enc (.spend p)))).support,
      ∀ rt ∈ (ProbComp.eval (S.issue (pk.2 (D.keyOf r)) [⟨D.keyOf r, enc (.spend p), ctx⟩]
        (D.keyOf r) (enc (.receipt ⟨p, ctx, nf⟩)))).support,
        enc (.spend p) = enc (.refund amount ⟨⟨p, ctx, nf⟩, rt⟩)

/-- The experiment of S10b against `roleConfusionAdversary` when the authenticator `S` is used
through the encoding `enc`. -/
def role_confusion_game (D : Deployment I M R) (S : AuthScheme I K P W T)
    (enc : Msg M R Nf T → W) (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) :
    Experiment :=
  S10b_game D (S.comap enc) (roleConfusionAdversary r spend maxTopUp nf amount)

private theorem roleConfusion_support {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (has : amount ≤ spend) (ham : amount ≤ maxTopUp)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law (S.comap enc)
      (D.reduction (roleConfusionAdversary r spend maxTopUp nf amount))).support) :
    ∃ (t rt : T),
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let pr : Presentation M R Nf T := ⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩
      z.1.2.presented = [pr] ∧ z.1.2.grants = [] ∧
      z.1.2.updates = [⟨pr, amount, true⟩] ∧ z.2.corrupted = [] := by
  have hauth : (S.comap enc).Complete := hS.comap enc
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold roleConfusionAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  have henc : enc (.spend p) = enc (.refund amount x) := hcol pk hpk t ht rt hrt
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd, rfl⟩ := step_finalize_of_verifies (pr := pr) h₃
    (by simp [State.presentationOf, Deployment.present, State.addChallenge, State.init, pr, x])
    ⟨has, ham⟩ (fun ok hok => by
      refine hS.verify_of_issue pk hpk [] (D.keyOf r) (enc (.spend p)) t ht
        ([⟨D.keyOf r, .spend p, t⟩, ⟨D.keyOf r, .receipt ⟨p, t, nf⟩, rt⟩].map (Issued.map enc))
        (by simp [Issued.map]) ok ?_
      simpa [Auth.Verdict, AuthScheme.comap, pr, x, ← henc] using hok)
  have hs₃ : s₃ = _ := congrArg Prod.snd hupd
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  refine ⟨t, rt, ?_, ?_, ?_, ?_⟩
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, pr, x, p]
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init]
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, pr, x, p]
  · simp [hza]

/-- **Role separation is necessary for S10b.** Even when every rule in `Fixes` is on and the
underlying authenticator `S` is complete and unforgeable, if `enc` identifies a spend context with
a refund context, `roleConfusionAdversary` obtains an ungranted update with probability one. -/
theorem role_confusion_game_eq_one {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (has : amount ≤ spend) (ham : amount ≤ maxTopUp)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount) :
    Pr[role_confusion_game D S enc r spend maxTopUp nf amount] = 1 := by
  unfold role_confusion_game S10b_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, -, hgr, hup, hcor⟩ :=
    roleConfusion_support hS r nf has ham hcol hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  exact ⟨⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩, amount, true⟩,
    by simp [hup, p], rfl, by simp [hcor], by simp [hgr]⟩

/-- When the confused refund amount is positive, `roleConfusionAdversary` also breaks `S10_game`
with probability one, even under `Fixes.all`. -/
theorem role_confusion_S10_eq_one {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (hpos : 0 < amount.val) (has : amount ≤ spend) (ham : amount ≤ maxTopUp)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount) :
    Pr[S10_game D (S.comap enc) (roleConfusionAdversary r spend maxTopUp nf amount)] = 1 := by
  unfold S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, hpr, hgr, hup, hcor⟩ :=
    roleConfusion_support hS r nf has ham hcol hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  exact ⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩,
    by simp [hpr, p], by simp [hcor], by simp [State.credited, hup, p, hpos], by simp [hgr]⟩

end RoleConfusion

/-! ### Without strong unforgeability: a mauled receipt opens a session -/

section MalleableSig

variable {SK VK W : Type}

/-- The adversary that answers one challenge of `r`, flips the trailing bit of the receipt's
signature, and delivers the modified receipt to `r`. -/
def malleableSigAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary (SK × VK) (I → VK) M R Nf (T × Bool) Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
    (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
    (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
      (.deliver r ⟨⟨c.1, c.2, nf⟩, (rt.1, !rt.2)⟩)
    pure ()

/-- The experiment of S7 against `malleableSigAdversary`, over a padded signature scheme
`sig.pad` and any encoding `enc`. -/
def malleable_sig_game (D : Deployment I M R) (sig : Deploy.Sig SK VK W T)
    (keyGen : ProbComp (I → SK × VK)) (enc : Msg M R Nf (T × Bool) → W) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S7_game D ((sig.pad.auth keyGen).comap enc) (malleableSigAdversary r spend maxTopUp nf)

/-- **Strong unforgeability is necessary for S7.** For every complete signature scheme `sig`,
every encoding `enc` (even injective), and every deployment `D` (even `Fixes.all` with
per-Relying-Party keys), flipping the ignored bit of a receipt signature under `sig.pad` causes
`r` to accept a receipt tag the Moderator never issued, winning `S7_game` with probability one.
(The accepted receipt has the same `spent` body as the genuine presentation and differs only in
its tag; together with `Deploy.Sig.pad_eufAdv`, this shows `S7_game_le` cannot weaken strong
unforgeability to existential unforgeability.) -/
theorem malleable_sig_game_eq_one {sig : Deploy.Sig SK VK W T}
    {keyGen : ProbComp (I → SK × VK)} (hsig : sig.Complete keyGen)
    (enc : Msg M R Nf (T × Bool) → W) (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Pr[malleable_sig_game D sig keyGen enc r spend maxTopUp nf] = 1 := by
  have hauth : ((sig.pad.auth keyGen).comap enc).Complete := hsig.pad.auth.comap enc
  unfold malleable_sig_game S7_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
      ((fun i => (keys i).2, keys) : (I → VK) × (I → SK × VK)) = pk := by
    simpa [AuthScheme.comap, Deploy.Sig.auth] using hpk
  unfold malleableSigAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf (T × Bool)) r spend maxTopUp
  obtain ⟨t₀, ht₀, rfl⟩ :
      ∃ t₀ ∈ (ProbComp.eval (sig.sign (keys (D.keyOf r)).1 (enc (.receipt ⟨p, t, nf⟩)))).support,
        (t₀, false) = rt := by
    simpa [Auth.Issues, AuthScheme.comap, Deploy.Sig.auth, Deploy.Sig.pad, p] using hrt
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_verifies h₃
    ⟨fun ho => by simp [p, Deployment.nextParams, ho], fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (fun ok hok => by
      have hok : ok = sig.verify (keys (D.keyOf r)).2 (enc (.receipt ⟨p, t, nf⟩)) t₀ := by
        simpa [Auth.Verdict, AuthScheme.comap, Deploy.Sig.auth, Deploy.Sig.pad, p] using hok
      rw [hok]
      exact hsig keys hkeys (D.keyOf r) _ t₀ ht₀)
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hza, decide_eq_true_eq]
  refine ⟨⟨r, ⟨⟨p, t, nf⟩, (t₀, true)⟩⟩,
    by simp [State.addSession, Deployment.present, State.addChallenge, State.init, p],
    by simp, ?_⟩
  simp [State.addSession, Deployment.present, State.addChallenge, State.init]

end MalleableSig

/-! ### Concrete consistency witnesses -/

namespace Witness

/-- One Moderator, one Relying Party, one key, with the chosen rules. -/
def single (fixes : Fixes) : Deployment Unit Unit Unit where
  keyOf _ := ()
  moderatorOf _ := ()
  fixes := fixes

/-- One Moderator and two Relying Parties (`Bool`) sharing one key, with the chosen rules. -/
def shared (fixes : Fixes) : Deployment Unit Unit Bool where
  keyOf _ := ()
  moderatorOf _ := ()
  fixes := fixes

/-- The perfectly unforgeable lookup authenticator for the single-Relying-Party deployment. -/
def singleLookup : AuthScheme Unit Unit Unit (Msg Unit Unit Unit ℕ) ℕ :=
  Deploy.lookup Unit (Msg Unit Unit Unit ℕ)

/-- The perfectly unforgeable lookup authenticator for the shared-key deployment. -/
def sharedLookup : AuthScheme Unit Unit Unit (Msg Unit Bool Unit ℕ) ℕ :=
  Deploy.lookup Unit (Msg Unit Bool Unit ℕ)

/-- With all four rules on and `singleLookup`, S7 holds with probability zero. -/
theorem all_fixes_S7_eq_zero {β : Type}
    (A : Adversary Unit Unit Unit Unit Unit ℕ β) :
    Pr[S7_game (single Fixes.all) singleLookup A] = 0 :=
  le_antisymm
    ((S7_game_le (single Fixes.all) singleLookup A).trans_eq (Deploy.lookup_ufAdv _))
    ENNReal.toReal_nonneg

/-- With all four rules on and `singleLookup`, S10 holds with probability zero. -/
theorem all_fixes_S10_eq_zero {β : Type}
    (A : Adversary Unit Unit Unit Unit Unit ℕ β) :
    Pr[S10_game (single Fixes.all) singleLookup A] = 0 :=
  le_antisymm
    ((S10_game_le (single Fixes.all) singleLookup A rfl rfl).trans_eq (Deploy.lookup_ufAdv _))
    ENNReal.toReal_nonneg

/-- Concrete witness for `replay_game_eq_one` (only `spendNonce` off, `ufAdv = 0`). -/
theorem replay_eq_one :
    Pr[replay_game (single { Fixes.all with spendNonce := false }) singleLookup () 1 1 ()] = 1 :=
  replay_game_eq_one Deploy.lookup_complete rfl () 1 1 ()

/-- Concrete witness for `crossRP_game_eq_one` (only `origin` off, shared key, `ufAdv = 0`). -/
theorem crossRP_eq_one :
    Pr[crossRP_game (shared { Fixes.all with origin := false }) sharedLookup false true 1 1 ()] =
      1 :=
  crossRP_game_eq_one Deploy.lookup_complete rfl Bool.false_ne_true rfl 1 1 ()

/-- Concrete witness for `finalize_game_eq_one` (only `zeroDefault` off, `ufAdv = 0`). -/
theorem finalize_eq_one :
    Pr[finalize_game (single { Fixes.all with zeroDefault := false }) singleLookup () 1 1 ()] =
      1 :=
  finalize_game_eq_one Deploy.lookup_complete rfl () (by decide) (by decide) ()

/-- Concrete witness for `double_refund_game_eq_one` (`spend = 2`, refunds `1` and `2`,
`zeroDefault` and `origin` on, `ufAdv = 0`). -/
theorem double_refund_eq_one :
    Pr[double_refund_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup () 2 2 1 2 ()] = 1 :=
  double_refund_game_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `double_refund_credited_cap_eq_one`: `1 + 2 = 3 > 2 = spend`. -/
theorem double_refund_credited_cap_eq_one :
    Pr[credited_cap_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup (doubleRefundAdversary () 2 2 1 2 ())] = 1 :=
  Moderation.double_refund_credited_cap_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `crossRP_double_refund_game_eq_one` (`zeroDefault` and `spendNonce` both
on, `origin` and `oneUpdate` off, shared key, `ufAdv = 0`). -/
theorem crossRP_double_refund_eq_one :
    Pr[crossRP_double_refund_game
      (shared { Fixes.all with origin := false, oneUpdate := false })
      sharedLookup false true 2 2 1 2 ()] = 1 :=
  crossRP_double_refund_game_eq_one Deploy.lookup_complete rfl rfl Bool.false_ne_true rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ()

/-- The first challenge parameters of `single Fixes.all` for spend `1` and top-up `1`. -/
def firstParams : SpendParams Unit Unit :=
  (single Fixes.all).nextParams (State.init : State Unit Unit Unit ℕ) () 1 1

/-- The receipt `singleLookup` returns when `firstParams` is presented immediately. -/
def firstReceipt : Receipt Unit Unit Unit ℕ := ⟨⟨firstParams, 0, ()⟩, 1⟩

/-- An encoding that is injective on every role, yet sends `.spend firstParams` to
`.refund 1 firstReceipt`. -/
def confusingEnc (v : Msg Unit Unit Unit ℕ) : Msg Unit Unit Unit ℕ :=
  if v = .spend firstParams then .refund 1 firstReceipt else v

/-- `confusingEnc` is injective within each role. -/
theorem confusingEnc_injective_of_role {u v : Msg Unit Unit Unit ℕ}
    (hrole : u.role = v.role) (h : confusingEnc u = confusingEnc v) : u = v := by
  unfold confusingEnc at h
  split_ifs at h with hu hv hv
  · exact hu.trans hv.symm
  · subst hu; subst h; cases hrole
  · subst hv; subst h; cases hrole
  · exact h

/-- Over `singleLookup`, `confusingEnc` has zero within-role forgery advantage and zero binding
advantage against every adversary. -/
theorem confusingLookup_ufRoleAdv_and_bindAdv {β : Type}
    (A : Auth.Adversary Unit Unit Unit (Msg Unit Unit Unit ℕ) ℕ β) :
    (singleLookup.comap confusingEnc).ufRoleAdv Msg.role A = 0 ∧
      (singleLookup.comap confusingEnc).bindAdv Msg.role A = 0 :=
  ⟨Deploy.lookup_comap_ufRoleAdv confusingEnc_injective_of_role A,
   Deploy.lookup_comap_bindAdv confusingEnc_injective_of_role A⟩

private theorem confusingEnc_collides :
    ConfusesSpendWithRefund (single Fixes.all) singleLookup confusingEnc () 1 1 () 1 := by
  intro pk _ ctx hctx rt hrt
  have hctx' : ctx = 0 := by simpa [singleLookup, Deploy.lookup] using hctx
  have hrt' : rt = 1 := by simpa [singleLookup, Deploy.lookup] using hrt
  rw [hctx', hrt']
  simp [confusingEnc, firstParams, firstReceipt]

/-- Concrete witness for `role_confusion_game_eq_one` under `Fixes.all`, with `ufRoleAdv = 0` and
`bindAdv = 0`. -/
theorem role_confusion_eq_one :
    Pr[role_confusion_game (single Fixes.all) singleLookup confusingEnc () 1 1 () 1] = 1 :=
  role_confusion_game_eq_one Deploy.lookup_complete () () le_rfl le_rfl confusingEnc_collides

/-- Concrete witness for `role_confusion_S10_eq_one` under `Fixes.all`, with `ufRoleAdv = 0` and
`bindAdv = 0`. -/
theorem role_confusion_S10_eq_one :
    Pr[S10_game (single Fixes.all) (singleLookup.comap confusingEnc)
      (roleConfusionAdversary () 1 1 () 1)] = 1 :=
  Moderation.role_confusion_S10_eq_one Deploy.lookup_complete () () (by decide) le_rfl le_rfl
    confusingEnc_collides

/-- A trivial always-accepting signature scheme, used only to witness that the completeness
hypothesis of `malleable_sig_game_eq_one` is inhabited. (It is not existentially unforgeable; the
separation from existential unforgeability is `Deploy.Sig.pad_eufAdv` together with
`malleable_sig_game_eq_one` for an arbitrary `sig`.) -/
def trivialSig (W : Type) : Deploy.Sig Unit Unit W Unit where
  sign _ _ := pure ()
  verify _ _ _ := true

/-- `trivialSig` is complete. -/
theorem trivialSig_complete (W : Type) :
    (trivialSig W).Complete (pure (fun _ : Unit => ((), ()))) :=
  fun _ _ _ _ _ _ => rfl

/-- Concrete inhabitation witness for `malleable_sig_game_eq_one` under `Fixes.all` and the
identity encoding. -/
theorem malleable_sig_eq_one :
    Pr[malleable_sig_game (single Fixes.all) (trivialSig (Msg Unit Unit Unit (Unit × Bool)))
      (pure fun _ => ((), ())) id () 1 1 ()] = 1 :=
  malleable_sig_game_eq_one (trivialSig_complete _) id () 1 1 ()

end Witness

end MoleSpec.Moderation
