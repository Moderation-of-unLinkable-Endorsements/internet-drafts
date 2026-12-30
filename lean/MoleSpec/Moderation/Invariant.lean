module

public import MoleSpec.Moderation.Frame

/-!
# The moderation protocol: the invariant

One invariant of the joint state carries every security theorem of this layer. It has three
parts.

* **Provenance.** Every record the authenticator issued under a key that is not corrupted was
  issued by an honest party for a step of the protocol: a spend context for a challenge, a
  receipt for a presentation, a refund context for a grant. Only a corrupted Relying Party can
  have anything else issued, and only under its own, corrupted, key.
* **Bookkeeping.** What the honest parties check before they write to their memory: a nullifier
  is presented once to a Moderator; each presentation names the Moderator holding its origin's
  key; under `FIX_ORIGIN` every challenge, presentation and session carries its own Relying
  Party's origin; under `FIX_SPEND_NONCE` every session answers an issued challenge (matching
  both `params` and `ctx`) and the sessions of a Relying Party have distinct nonces; a Relying
  Party grants at most one refund for each session; an update is for a presentation on record,
  within `Deployment.CapOk`, and not a repetition; under `FIX_ONE_UPDATE` a presentation has at
  most one update.
* **Authenticity.** As long as no strong forgery has been accepted, what an honest party accepted
  under an uncorrupted key was issued, and so, by provenance, was produced by an honest party:
  a presentation answers a challenge, a session is on the exact receipt of a presentation, and an
  update that a refund context asked for carries a refund that was granted. As long as no
  *existential* forgery has been accepted, a session under an uncorrupted key matches the `spent`
  payload of a presentation (possibly with a different tag).

The first two parts hold in every reachable state. The third is the only place where the
authenticator's security enters, through `Auth.State.mem_log_of_forged_verified_eq_false` and
`Auth.State.of_eufForged_verified_eq_false`.

## Main definitions

* `MoleSpec.Moderation.Inv`: the invariant.

## Main results

* `MoleSpec.Moderation.Inv.init`, `MoleSpec.Moderation.Inv.step`: the invariant holds initially
  and every request preserves it.
* `MoleSpec.Moderation.inv_of_mem_support`: the invariant holds of every reachable final state
  of every experiment.
* `MoleSpec.Moderation.corrupted_eq_map_of_mem_support`: the corrupted key indices are exactly
  the keys of the corrupted Relying Parties.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T β : Type} [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T] {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
  {s s' : State M R Nf T} {a a' : AState I K M R Nf T}

/-! ### Lists that grow by one element -/

private theorem exists_mem_append {α : Type} {p : α → Prop} {l : List α} (x : α)
    (h : ∃ y ∈ l, p y) : ∃ y ∈ l ++ [x], p y :=
  let ⟨y, hy, hp⟩ := h
  ⟨y, List.mem_append_left _ hy, hp⟩

private theorem exists_mem_append_self {α : Type} {p : α → Prop} (l : List α) {x : α}
    (h : p x) : ∃ y ∈ l ++ [x], p y :=
  ⟨x, List.mem_append_right _ (List.mem_singleton_self x), h⟩

private theorem forall_mem_append {α : Type} {p : α → Prop} {l : List α} {x : α}
    (h : ∀ y ∈ l, p y) (hx : p x) : ∀ y ∈ l ++ [x], p y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.mp hy]
    exact hx

private theorem nodup_map_append {α γ : Type} {f : α → γ} {l : List α} {x : α}
    (h : (l.map f).Nodup) (hx : ∀ y ∈ l, f y ≠ f x) : ((l ++ [x]).map f).Nodup := by
  rw [List.map_append, List.map_singleton]
  refine List.Nodup.append h (List.nodup_singleton _) ?_
  intro b hb hb'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact hx y hy (List.mem_singleton.mp hb')

/-! ### The invariant -/

/-- The invariant of the joint state of the honest parties (`s`) and the authenticator's
challenger (`a`). The first four fields are about corruption and provenance, the next thirteen
about the honest parties' bookkeeping, and the last four hold as long as no (strong or
existential) forgery has been accepted. -/
structure Inv (D : Deployment I M R) (s : State M R Nf T) (a : AState I K M R Nf T) : Prop where
  /-- The key index of a corrupted Relying Party is corrupted. -/
  corrupted : ∀ r ∈ s.corrupted, D.keyOf r ∈ a.corrupted
  /-- A spend context issued under an uncorrupted key is that of a challenge of a Relying Party
  with that key. -/
  log_spend : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ p, x.value = .spend p →
    ∃ c ∈ s.challenges, D.keyOf c.rp = x.key ∧ c.params = p ∧ c.ctx = x.tag
  /-- A receipt issued under an uncorrupted key is that of a presentation accepted under that
  key. -/
  log_receipt : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ y, x.value = .receipt y →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = x.key ∧ pr.receipt = ⟨y, x.tag⟩
  /-- A refund context issued under an uncorrupted key is that of a refund granted by a Relying
  Party with that key. -/
  log_refund : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ amount y, x.value = .refund amount y →
    ∃ g ∈ s.grants, D.keyOf g.rp = x.key ∧ g.receipt = y ∧ g.amount = amount ∧ g.ctx = x.tag
  /-- Under `FIX_ORIGIN`, every challenge names the Relying Party that issued it. -/
  challenge_origin : D.fixes.origin = true →
    ∀ c ∈ s.challenges, c.params.origin = some c.rp
  /-- No nullifier was presented twice to one Moderator. -/
  presented_nodup : (s.presented.map fun pr =>
    (pr.receipt.spent.params.moderator, pr.receipt.spent.nf)).Nodup
  /-- Under `FIX_ORIGIN`, every accepted presentation names the origin it was made for. -/
  presented_origin : D.fixes.origin = true →
    ∀ pr ∈ s.presented, pr.receipt.spent.params.origin = some pr.origin
  /-- Every accepted presentation names the Moderator holding its origin's key index. -/
  presented_moderator :
    ∀ pr ∈ s.presented, D.moderatorOf (D.keyOf pr.origin) = pr.receipt.spent.params.moderator
  /-- Under `FIX_ORIGIN`, a session is on a receipt for the Relying Party that opened it. -/
  session_origin : D.fixes.origin = true →
    ∀ q ∈ s.sessions, q.receipt.spent.params.origin = some q.rp
  /-- Under `FIX_SPEND_NONCE`, every session answers a challenge (matching both `params` and
  `ctx`) that its Relying Party issued. -/
  session_issued : D.fixes.spendNonce = true →
    ∀ q ∈ s.sessions, s.Issued q.rp q.receipt.spent.params q.receipt.spent.ctx
  /-- Under `FIX_SPEND_NONCE`, the sessions of a Relying Party are on challenges with different
  fresh values. -/
  session_nonce : D.fixes.spendNonce = true →
    (s.sessions.map fun q => (q.rp, q.receipt.spent.params.nonce)).Nodup
  /-- A Relying Party has granted at most as many refunds for a receipt as it has sessions on
  it. -/
  grant_count : ∀ r x, s.grantCount r x ≤ s.sessionCount r x
  /-- An update is for a presentation on record. -/
  update_presented : ∀ u ∈ s.updates, u.presentation ∈ s.presented
  /-- The refund of an update is within the bounds of the spend parameters. -/
  update_cap : ∀ u ∈ s.updates,
    Deployment.CapOk u.amount u.presentation.receipt.spent.params
  /-- An update that no Relying Party asked for carries the default refund. -/
  update_default : ∀ u ∈ s.updates, u.byRP = false →
    u.amount = D.defaultRefund u.presentation.receipt.spent.params
  /-- No update repeats another: the updates of a presentation carry different refunds. -/
  update_nodup : (s.updates.map fun u => (u.presentation, u.amount)).Nodup
  /-- Under `FIX_ONE_UPDATE`, a presentation has at most one update. -/
  update_one : D.fixes.oneUpdate = true → (s.updates.map fun u => u.presentation).Nodup
  /-- Without a forgery, a presentation accepted under an uncorrupted key answers a challenge
  of a Relying Party with that key. -/
  presented_auth : a.forged = false → ∀ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted →
    ∃ c ∈ s.challenges, D.keyOf c.rp = D.keyOf pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
  /-- Without a strong forgery, a session of a Relying Party with an uncorrupted key is on the
  exact receipt of a presentation accepted under that key. -/
  session_auth : a.forged = false → ∀ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt
  /-- Without an existential forgery (equivalently, when every recorded forgery reuses a value
  previously issued under the same key; see `Auth.State.eufForged_eq_false_iff`), a session of a
  Relying Party with an uncorrupted key carries the `spent` payload of a presentation accepted
  under that key (possibly with a different receipt tag). -/
  session_payload_auth :
    (∀ f ∈ a.forgeries, ∃ y ∈ f.before, y.key = f.record.key ∧ y.value = f.record.value) →
    ∀ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent
  /-- Without a forgery, an update that a refund context asked for, for a presentation under an
  uncorrupted key, carries a refund granted for its receipt by a Relying Party with that
  key. -/
  update_auth : a.forged = false → ∀ u ∈ s.updates, u.byRP = true →
    D.keyOf u.presentation.origin ∉ a.corrupted →
    ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

namespace Inv

/-- The invariant holds of empty memory and fresh keys. -/
theorem init (D : Deployment I M R) (keys : I → K) :
    Inv D (State.init : State M R Nf T) (Auth.State.init keys) := by
  constructor <;> simp [State.init, State.grantCount, State.sessionCount]

/-- The invariant reads the challenger's state only through its records, its corruptions, and
its recorded forgeries; accepting a forgery can only weaken what it asks. -/
theorem congr_auth (h : Inv D s a) (hlog : a'.log = a.log)
    (hcor : a'.corrupted = a.corrupted) (hf : a'.forged = false → a.forged = false)
    (hsub : ∀ f ∈ a.forgeries, f ∈ a'.forgeries) : Inv D s a' :=
  { h with
    corrupted := by rw [hcor]; exact h.corrupted
    log_spend := by rw [hlog, hcor]; exact h.log_spend
    log_receipt := by rw [hlog, hcor]; exact h.log_receipt
    log_refund := by rw [hlog, hcor]; exact h.log_refund
    presented_auth := fun hf' => by rw [hcor]; exact h.presented_auth (hf hf')
    session_auth := fun hf' => by rw [hcor]; exact h.session_auth (hf hf')
    session_payload_auth := fun he' => by
      rw [hcor]; exact h.session_payload_auth fun f hf' => he' f (hsub f hf')
    update_auth := fun hf' => by rw [hcor]; exact h.update_auth (hf hf') }

/-- Recording the verdict of a verification preserves the invariant. -/
theorem verified [DecidableEq I] (h : Inv D s a) (x : Issued I (Msg M R Nf T) T) (ok : Bool) :
    Inv D s (a.verified x ok) :=
  h.congr_auth (Auth.State.log_verified a x ok) (Auth.State.corrupted_verified a x ok)
    (fun hf => (Auth.State.of_forged_verified_eq_false hf).1)
    (fun f hf => by
      unfold Auth.State.verified
      split_ifs
      · exact List.mem_append_left _ hf
      · exact hf)

/-- A corruption preserves the invariant: fewer keys are uncorrupted. -/
theorem corrupt (h : Inv D s a) (r : R) :
    Inv D (s.addCorrupted r) (a.corrupt (D.keyOf r)) :=
  { h with
    corrupted := fun r' hr' => by
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.corrupted r' hr')
    log_spend := fun x hx hk => h.log_spend x hx fun hk' => hk (List.mem_cons_of_mem _ hk')
    log_receipt := fun x hx hk => h.log_receipt x hx fun hk' => hk (List.mem_cons_of_mem _ hk')
    log_refund := fun x hx hk => h.log_refund x hx fun hk' => hk (List.mem_cons_of_mem _ hk')
    presented_auth := fun hf pr hpr hk =>
      h.presented_auth hf pr hpr fun hk' => hk (List.mem_cons_of_mem _ hk')
    session_auth := fun hf q hq hk =>
      h.session_auth hf q hq fun hk' => hk (List.mem_cons_of_mem _ hk')
    session_payload_auth := fun he q hq hk =>
      h.session_payload_auth he q hq fun hk' => hk (List.mem_cons_of_mem _ hk')
    update_auth := fun hf u hu hb hk =>
      h.update_auth hf u hu hb fun hk' => hk (List.mem_cons_of_mem _ hk') }

/-- A value that a corrupted Relying Party has issued preserves the invariant: it is recorded
under a corrupted key. -/
theorem forge (h : Inv D s a) {r : R} (hr : r ∈ s.corrupted) (v : Msg M R Nf T) (t : T) :
    Inv D s (a.issued ⟨D.keyOf r, v, t⟩) :=
  { h with
    log_spend := fun x hx hk p hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_spend x hx hk p hv
      · rw [List.mem_singleton.mp hx] at hk
        exact absurd (h.corrupted r hr) hk
    log_receipt := fun x hx hk y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_receipt x hx hk y hv
      · rw [List.mem_singleton.mp hx] at hk
        exact absurd (h.corrupted r hr) hk
    log_refund := fun x hx hk amount y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_refund x hx hk amount y hv
      · rw [List.mem_singleton.mp hx] at hk
        exact absurd (h.corrupted r hr) hk }

/-- A challenge preserves the invariant, given that under `FIX_ORIGIN` its parameters name `r`. -/
theorem challenge (h : Inv D s a) (r : R) (p : SpendParams M R) (t : T)
    (horig : D.fixes.origin = true → p.origin = some r) :
    Inv D (s.addChallenge ⟨r, p, t⟩) (a.issued ⟨D.keyOf r, .spend p, t⟩) :=
  { h with
    log_spend := fun x hx hk q hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact exists_mem_append _ (h.log_spend x hx hk q hv)
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
        exact exists_mem_append_self _ ⟨rfl, rfl, rfl⟩
    log_receipt := fun x hx hk y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_receipt x hx hk y hv
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
    log_refund := fun x hx hk amount y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_refund x hx hk amount y hv
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
    challenge_origin := fun ho => forall_mem_append (h.challenge_origin ho) (horig ho)
    session_issued := fun hn q hq => exists_mem_append _ (h.session_issued hn q hq)
    presented_auth := fun hf pr hpr hk => exists_mem_append _ (h.presented_auth hf pr hpr hk) }

/-- An accepted presentation, without an immediate update, preserves the invariant, given that
the Moderator's checks passed and that the spend context, if its key is uncorrupted and no
forgery was accepted, was issued. -/
theorem present (h : Inv D s a) {o : R} {p : SpendParams M R} {ctx : T} {nf : Nf}
    (hc : D.PresentOk s o p nf) (rt : T)
    (hctx : a.forged = false → D.keyOf o ∉ a.corrupted →
      (⟨D.keyOf o, .spend p, ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log) :
    Inv D (D.present s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false)
      (a.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩) :=
  { h with
    log_spend := fun x hx hk q hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_spend x hx hk q hv
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
    log_receipt := fun x hx hk y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact exists_mem_append _ (h.log_receipt x hx hk y hv)
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
        exact exists_mem_append_self _ ⟨rfl, rfl⟩
    log_refund := fun x hx hk amount y hv => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h.log_refund x hx hk amount y hv
      · obtain rfl := List.mem_singleton.mp hx
        cases hv
    presented_nodup := nodup_map_append h.presented_nodup fun y hy heq =>
      hc.2.2 ⟨y, hy, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    presented_origin := fun ho => forall_mem_append (h.presented_origin ho) (hc.2.1 ho)
    presented_moderator := forall_mem_append h.presented_moderator hc.1
    update_presented := fun u hu => List.mem_append_left _ (h.update_presented u hu)
    presented_auth := fun hf => forall_mem_append (h.presented_auth hf) fun hk =>
      h.log_spend _ (hctx hf hk) hk p rfl
    session_auth := fun hf q hq hk => exists_mem_append _ (h.session_auth hf q hq hk)
    session_payload_auth := fun he q hq hk =>
      exists_mem_append _ (h.session_payload_auth he q hq hk) }

/-- An opened session preserves the invariant, given that the Relying Party's checks passed and
that the receipt (resp. its `spent` payload) was issued when its key is uncorrupted and no strong
(resp. existential) forgery was accepted. -/
theorem deliver (h : Inv D s a) {r : R} {x : Receipt M R Nf T} (hc : D.DeliverOk s r x)
    (hrec : a.forged = false → D.keyOf r ∉ a.corrupted →
      (⟨D.keyOf r, .receipt x.spent, x.tag⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hpay : (∀ f ∈ a.forgeries, ∃ y ∈ f.before, y.key = f.record.key ∧ y.value = f.record.value) →
      D.keyOf r ∉ a.corrupted →
      ∃ y ∈ a.log, y.key = D.keyOf r ∧ y.value = .receipt x.spent) :
    Inv D (s.addSession ⟨r, x⟩) a :=
  { h with
    session_origin := fun ho => forall_mem_append (h.session_origin ho) (hc.1 ho)
    session_issued := fun hn => forall_mem_append (h.session_issued hn) (hc.2 hn).1
    session_nonce := fun hn => nodup_map_append (h.session_nonce hn) fun q hq heq =>
      (hc.2 hn).2 ⟨q, hq, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    grant_count := fun r' x' =>
      (h.grant_count r' x').trans ((List.sublist_append_left _ _).count_le _)
    session_auth := fun hf => forall_mem_append (h.session_auth hf) fun hk =>
      h.log_receipt _ (hrec hf hk) hk x.spent rfl
    session_payload_auth := fun he => forall_mem_append (h.session_payload_auth he) fun hk => by
      obtain ⟨y, hy, hyk, hyv⟩ := hpay he hk
      obtain ⟨pr, hpr, hkey, hprrec⟩ := h.log_receipt y hy (hyk.symm ▸ hk) x.spent hyv
      exact ⟨pr, hpr, hkey.trans hyk, by rw [hprrec]⟩ }

/-- A granted refund preserves the invariant, given that the Relying Party had a session
awaiting a decision. -/
theorem authorize (h : Inv D s a) {r : R} {x : Receipt M R Nf T} (hc : s.AuthorizeOk r x)
    (amount : U16) (t : T) :
    Inv D (s.addGrant ⟨r, x, amount, t⟩) (a.issued ⟨D.keyOf r, .refund amount x, t⟩) :=
  { h with
    log_spend := fun y hy hk q hv => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h.log_spend y hy hk q hv
      · obtain rfl := List.mem_singleton.mp hy
        cases hv
    log_receipt := fun y hy hk z hv => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h.log_receipt y hy hk z hv
      · obtain rfl := List.mem_singleton.mp hy
        cases hv
    log_refund := fun y hy hk amount' z hv => by
      rcases List.mem_append.mp hy with hy | hy
      · exact exists_mem_append _ (h.log_refund y hy hk amount' z hv)
      · obtain rfl := List.mem_singleton.mp hy
        cases hv
        exact exists_mem_append_self _ ⟨rfl, rfl, rfl, rfl⟩
    grant_count := fun r' x' => by
      have hc' : s.grantCount r x < s.sessionCount r x := hc
      have hold := h.grant_count r' x'
      simp only [State.grantCount, State.addGrant, List.countP_append, List.countP_singleton,
        State.sessionCount] at hc' hold ⊢
      split_ifs with heq
      · simp only [decide_eq_true_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        omega
      · omega
    update_auth := fun hf u hu hb hk => exists_mem_append _ (h.update_auth hf u hu hb hk) }

/-- A new update preserves the invariant, given what the Moderator checked before making it. -/
theorem addUpdate (h : Inv D s a) {u : Update M R Nf T} (hpr : u.presentation ∈ s.presented)
    (hcap : Deployment.CapOk u.amount u.presentation.receipt.spent.params)
    (hdef : u.byRP = false → u.amount = D.defaultRefund u.presentation.receipt.spent.params)
    (hnew : ∀ v ∈ s.updates, ¬(v.presentation = u.presentation ∧ v.amount = u.amount))
    (hone : D.fixes.oneUpdate = true → ∀ v ∈ s.updates, v.presentation ≠ u.presentation)
    (hauth : a.forged = false → u.byRP = true → D.keyOf u.presentation.origin ∉ a.corrupted →
      ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
        g.receipt = u.presentation.receipt ∧ g.amount = u.amount) :
    Inv D (s.addUpdate u) a :=
  { h with
    update_presented := forall_mem_append h.update_presented hpr
    update_cap := forall_mem_append h.update_cap hcap
    update_default := forall_mem_append h.update_default hdef
    update_nodup := nodup_map_append h.update_nodup fun v hv heq =>
      hnew v hv ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    update_one := fun ho => nodup_map_append (h.update_one ho) (hone ho)
    update_auth := fun hf => forall_mem_append (h.update_auth hf) (hauth hf) }

/-- The Moderator's bookkeeping of an update preserves the invariant. -/
theorem applyUpdate (h : Inv D s a) {u : Update M R Nf T} (hpr : u.presentation ∈ s.presented)
    (hcap : Deployment.CapOk u.amount u.presentation.receipt.spent.params)
    (hdef : u.byRP = false → u.amount = D.defaultRefund u.presentation.receipt.spent.params)
    (hauth : a.forged = false → u.byRP = true → D.keyOf u.presentation.origin ∉ a.corrupted →
      ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
        g.receipt = u.presentation.receipt ∧ g.amount = u.amount) :
    Inv D (D.applyUpdate s u).2 a := by
  unfold Deployment.applyUpdate
  split_ifs with h₁ h₂
  · exact h
  · exact h
  · exact h.addUpdate hpr hcap hdef (fun v hv hvu => h₁ ⟨v, hv, hvu⟩)
      (fun ho v hv hvu => h₂ ⟨ho, v, hv, hvu⟩) hauth

/-- **Every request preserves the invariant.** -/
theorem step [DecidableEq I] (h : Inv D s a) {q : Query M R Nf T} {resp : q.Resp K}
    (hstep : Step D auth q s a resp s' a') : Inv D s' a' := by
  cases q with
  | challenge r spend maxTopUp =>
    obtain ⟨t, -, -, rfl, rfl⟩ := step_challenge hstep
    exact h.challenge r _ t fun ho => by simp [Deployment.nextParams, ho]
  | present o p ctx nf immediate =>
    rcases step_present hstep with ⟨-, rfl, rfl, -⟩ | ⟨hc, -, rt, -, -, rfl, rfl⟩
    · exact h
    · have h₁ := (h.verified ⟨D.keyOf o, .spend p, ctx⟩ true).present hc rt
        fun hf hk => Auth.State.mem_log_of_forged_verified_eq_false hf hk
      cases immediate
      · exact h₁
      · refine h₁.addUpdate (u := ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, D.defaultRefund p, false⟩)
          (List.mem_append_right _ (List.mem_singleton_self _))
          (D.capOk_defaultRefund p) (fun _ => rfl) (fun v hv hvu => ?_) (fun _ v hv hvu => ?_)
          (fun _ hb => absurd hb (by simp))
        · exact hc.2.2 ⟨_, h.update_presented v hv, by rw [hvu.1], by rw [hvu.1]⟩
        · exact hc.2.2 ⟨_, h.update_presented v hv, by rw [hvu], by rw [hvu]⟩
  | deliver r x =>
    rcases step_deliver hstep with ⟨-, rfl, rfl, -⟩ | ⟨hc, -, -, rfl, rfl⟩
    · exact h
    · exact (h.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true).deliver hc
        (fun hf hk => Auth.State.mem_log_of_forged_verified_eq_false hf hk)
        (fun he hk => by
          rw [Auth.State.log_verified]
          rw [Auth.State.corrupted_verified] at hk
          exact (Auth.State.of_eufForged_verified_eq_false
            (Auth.State.eufForged_eq_false_iff.mpr he)).2 rfl hk)
  | authorize r x amount =>
    rcases step_authorize hstep with ⟨-, rfl, rfl, -⟩ | ⟨hc, t, -, -, rfl, rfl⟩
    · exact h
    · exact h.authorize hc amount t
  | finalize x refund =>
    rcases step_finalize hstep with ⟨-, rfl, rfl, -⟩ | ⟨pr, hpr, -, heq, rfl⟩ |
      ⟨pr, amount, t, hpr, -, hcap, -, heq, rfl⟩
    · exact h
    · obtain ⟨hmem, rfl⟩ := State.of_presentationOf_eq_some hpr
      rw [show s' = (D.applyUpdate s ⟨pr, D.defaultRefund pr.receipt.spent.params, false⟩).2
        from congrArg Prod.snd heq]
      exact h.applyUpdate hmem (D.capOk_defaultRefund _) (fun _ => rfl)
        (fun _ hb => absurd hb (by simp))
    · obtain ⟨hmem, rfl⟩ := State.of_presentationOf_eq_some hpr
      rw [show s' = (D.applyUpdate s ⟨pr, amount, true⟩).2 from congrArg Prod.snd heq]
      have h₁ := h.verified ⟨D.keyOf pr.origin, .refund amount pr.receipt, t⟩ true
      refine h₁.applyUpdate hmem hcap (fun hb => absurd hb (by simp)) fun hf _ hk => ?_
      obtain ⟨g, hg, hkey, hrec, hamt, -⟩ := h₁.log_refund _
        (Auth.State.mem_log_of_forged_verified_eq_false hf hk) hk amount pr.receipt rfl
      exact ⟨g, hg, hkey, hrec, hamt⟩
  | corrupt r =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
    exact h.corrupt r
  | forge r v =>
    rcases step_forge hstep with ⟨-, rfl, rfl, -⟩ | ⟨hr, t, -, -, rfl, rfl⟩
    · exact h
    · exact h.forge hr v t

end Inv

/-- **The invariant holds of every reachable final state** of every experiment of the protocol,
for every authenticator and every adversary. -/
theorem inv_of_mem_support [DecidableEq I] {A : Adversary K P M R Nf T β}
    {z : (β × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth (D.reduction A)).support) : Inv D z.1.2 z.2 :=
  law_invariant (Inv D) (Inv.init D) (fun _ _ _ h _ _ _ hstep => h.step hstep) A z hz

/-- **Exact corruption tracking.** In every reachable final state, the key indices corrupted in
the authenticator's challenger are precisely the images under `D.keyOf` of the Relying Parties
the adversary corrupted. In particular, an index is uncorrupted if and only if no Relying Party
holding it was corrupted. -/
theorem corrupted_eq_map_of_mem_support [DecidableEq I] {A : Adversary K P M R Nf T β}
    {z : (β × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth (D.reduction A)).support) :
    z.2.corrupted = z.1.2.corrupted.map D.keyOf := by
  refine law_invariant (fun s a => a.corrupted = s.corrupted.map D.keyOf)
    (fun _ => rfl) (fun q s a h _ s' a' hstep => ?_) A z hz
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, rfl⟩ := step_challenge hstep; exact h
  | present =>
    rcases step_present hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, _, -, -, rfl, rfl⟩
    · exact h
    · simpa [Deployment.present] using h
  | deliver =>
    rcases step_deliver hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact h
    · simpa [State.addSession] using h
  | authorize =>
    rcases step_authorize hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩ <;> exact h
  | finalize =>
    have hs := hstep.corrupted_eq (fun _ => by simp)
    rcases step_finalize hstep with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, rfl⟩ |
      ⟨_, _, _, -, -, -, -, -, rfl⟩ <;> simp [hs, h]
  | corrupt r =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
    simp [State.addCorrupted, h]
  | forge =>
    rcases step_forge hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩ <;> exact h

/-- Every granted refund belongs to a session that the granting Relying Party opened on the same
receipt. -/
theorem Inv.session_of_mem_grants (h : Inv D s a) {g : Grant M R Nf T} (hg : g ∈ s.grants) :
    (⟨g.rp, g.receipt⟩ : Session M R Nf T) ∈ s.sessions := by
  have hpos : 0 < s.grantCount g.rp g.receipt :=
    List.countP_pos_iff.mpr ⟨g, hg, by simp⟩
  exact List.count_pos_iff.mp (hpos.trans_le (h.grant_count _ _))

/-- Every request preserves exact corruption tracking (`a.corrupted = s.corrupted.map D.keyOf`). -/
theorem corrupted_eq_map_step [DecidableEq I] (h : a.corrupted = s.corrupted.map D.keyOf)
    {q : Query M R Nf T} {resp : q.Resp K} (hstep : Step D auth q s a resp s' a') :
    a'.corrupted = s'.corrupted.map D.keyOf := by
  cases q with
  | challenge => obtain ⟨_, -, -, rfl, rfl⟩ := step_challenge hstep; exact h
  | present =>
    rcases step_present hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, _, -, -, rfl, rfl⟩
    · exact h
    · simpa [Deployment.present] using h
  | deliver =>
    rcases step_deliver hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact h
    · simpa [State.addSession] using h
  | authorize =>
    rcases step_authorize hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩ <;> exact h
  | finalize =>
    have hs := hstep.corrupted_eq (fun _ => by simp)
    rcases step_finalize hstep with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, rfl⟩ |
      ⟨_, _, _, -, -, -, -, -, rfl⟩ <;> simp [hs, h]
  | corrupt r =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
    simp [State.addCorrupted, h]
  | forge =>
    rcases step_forge hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩ <;> exact h

/-! ### Challenge-log tracking -/

/-- Every spend challenge recorded by a Relying Party (corrupted or not) was logged by the
authenticator's challenger under that Relying Party's key index. Kept separate from `Inv` so that
the fields of `Inv` stay unchanged; used for tag-collision bounds (`S8_ctx_game_le`,
`S8_global_ctx_game_le`) and the opaque-receipt bridge (`WireCodec.opaque_ufAdv_le`). -/
def ChallengeLogged (D : Deployment I M R) (s : State M R Nf T) (a : AState I K M R Nf T) :
    Prop :=
  ∀ c ∈ s.challenges,
    (⟨D.keyOf c.rp, .spend c.params, c.ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log

namespace ChallengeLogged

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `ChallengeLogged` holds initially of empty memory and fresh keys. -/
theorem init (D : Deployment I M R) (keys : I → K) :
    ChallengeLogged D (State.init : State M R Nf T) (Auth.State.init keys) := by
  intro c hc
  simp [State.init] at hc

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `ChallengeLogged` is preserved when `challenges` is unchanged and the authenticator's log only
grows. -/
theorem of_challenges_eq (h : ChallengeLogged D s a) (hs : s'.challenges = s.challenges)
    (hlog : ∀ x ∈ a.log, x ∈ a'.log) : ChallengeLogged D s' a' := by
  intro c hc
  rw [hs] at hc
  exact hlog _ (h c hc)

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- Recording a newly issued challenge and its authenticator log entry preserves
`ChallengeLogged`. -/
theorem addChallenge (h : ChallengeLogged D s a) (r : R) (p : SpendParams M R) (t : T) :
    ChallengeLogged D (s.addChallenge ⟨r, p, t⟩) (a.issued ⟨D.keyOf r, .spend p, t⟩) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact List.mem_append_left _ (h c hc)
  · obtain rfl := List.mem_singleton.mp hc
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Every protocol request preserves `ChallengeLogged`. -/
theorem step [DecidableEq I] (h : ChallengeLogged D s a) {q : Query M R Nf T} {resp : q.Resp K}
    (hstep : Step D auth q s a resp s' a') : ChallengeLogged D s' a' := by
  cases q with
  | challenge r _ _ =>
    obtain ⟨t, -, -, rfl, rfl⟩ := step_challenge hstep
    exact h.addChallenge r _ t
  | present =>
    rcases step_present hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, _, -, -, rfl, rfl⟩
    · exact h
    · exact h.of_challenges_eq rfl fun x hx =>
        List.mem_append_left _ (by simpa using hx)
  | deliver =>
    rcases step_deliver hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, -, rfl, rfl⟩
    · exact h
    · exact h.of_challenges_eq rfl fun x hx => by simpa using hx
  | authorize =>
    rcases step_authorize hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩
    · exact h
    · exact h.of_challenges_eq rfl fun x hx => List.mem_append_left _ hx
  | finalize =>
    have hs := hstep.challenges_eq (fun _ _ _ => by simp)
    rcases step_finalize hstep with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, rfl⟩ |
      ⟨_, _, _, -, -, -, -, -, rfl⟩
    · exact h.of_challenges_eq hs fun _ hx => hx
    · exact h.of_challenges_eq hs fun _ hx => hx
    · exact h.of_challenges_eq hs fun _ hx => by simpa using hx
  | corrupt =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
    exact h.of_challenges_eq rfl fun _ hx => hx
  | forge =>
    rcases step_forge hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩
    · exact h
    · exact h.of_challenges_eq rfl fun x hx => List.mem_append_left _ hx

end ChallengeLogged

/-- `ChallengeLogged` holds of every reachable final state of every protocol experiment. -/
theorem challengeLogged_of_mem_support [DecidableEq I] {A : Adversary K P M R Nf T β}
    {z : (β × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth (D.reduction A)).support) : ChallengeLogged D z.1.2 z.2 :=
  law_invariant (ChallengeLogged D) (ChallengeLogged.init D)
    (fun _ _ _ h _ _ _ hstep => h.step hstep) A z hz

end MoleSpec.Moderation
