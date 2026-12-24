module

public import MoleSpec.Composed.Defs
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: joint invariants and cross-layer accounting

This module defines and proves the joint invariant `JInv` of the unified three-layer game
`Config.jointGame` and its deterministic cross-layer spend-cap and revocation lemmas. (The
invariant `RevInv` of the separate honest-Client revocation game `Config.revGame` lives in
`MoleSpec.Composed.RevInvariant`.)

`JInv` combines the three single-layer invariants with three cross-layer linking invariants:

* `EndInv`: every honest Anchor key pair comes from `ihat.scheme.keyGen`, each Moderator's
  Endorsement replay ledger equals `Endorsement.replay` of its accepted attempts, and every
  recorded `Redemption` verifies under that Moderator's policy and recomputed binding.
* `Credential.Ledger.WellFormed`: every Moderator's Credential nullifier store is duplicate-free
  and aligned with its pending-update list.
* `Moderation.Inv`: provenance, bookkeeping and (absent an authenticator forgery) authenticity of
  the Moderation layer.
* `RedeemLink`: initial Credential issuances at Moderator `m` correspond one-to-one with accepted
  Endorsement redemptions at `m` (with distinct Endorsement nullifiers), and
  `granted (credCtx m) = (initBal m).val * (endLedger m).accepted.length`.
* `SpendLink`: Moderation presentations accepted at `m` correspond one-to-one with accepted
  Credential presentations at `m`, with matching nullifiers, spend amounts, `maxAllowedTopUp`
  compliance, and verified wire presentations bound to `spendChal`; refunds recorded in
  `Credential.Ledger` equal the sum of Moderation updates at `m`; un-updated presentations remain
  live in `Ledger.pending`; and every cached update lies in the support of `act.update`.
* `CorruptLink`: exact tracking of `auth.corrupted` and `mod.corrupted` against
  `directCorruptRPs` and `cred.corrupted`, showing that corrupting another Moderator `m' ≠ m`
  never corrupts any authenticator key of `m`.

## Main definitions

* `MoleSpec.Composed.EndInv`, `MoleSpec.Composed.RedeemLink`, `MoleSpec.Composed.SpendLink`,
  `MoleSpec.Composed.CorruptLink`, `MoleSpec.Composed.JInv`: the joint invariant of `jointGame`.

## Main results

* `MoleSpec.Composed.jinv_of_mem_support`, `MoleSpec.Composed.jinv_of_mem_support_bindingPrep`:
  `JInv` holds on every reachable final state of `jointGame` and every stage-0 `BindSnapshot`.
* `MoleSpec.Composed.CorruptLink.key_not_corrupted_of_honest`,
  `MoleSpec.Composed.JInv.corruption_honest_of_key_not_corrupted`: corrupting other Moderators or
  Relying Parties on other keys leaves a Relying Party's authenticator key uncorrupted.
* `MoleSpec.Composed.JInv.rp_spend_add_corrupt_le`,
  `MoleSpec.Composed.JInv.honest_rp_spend_le`,
  `MoleSpec.Composed.JInv.honest_rp_spend_le_of_noTopUp`,
  `MoleSpec.Composed.JInv.rp_spend_le_of_all_rps_honest`: the deterministic end-to-end
  rate-limit inequalities when none of the three layer-level bad events occurs.
* `MoleSpec.Composed.JInv.revoked_update_zero_of_nonce`,
  `MoleSpec.Composed.JInv.revoked_update_zero_of_all_zero`,
  `MoleSpec.Composed.JInv.revoked_replacement_balance_zero`: revocation forces zero-refund updates
  and, on a full-balance spend, a balance-zero replacement Credential.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent

/-! ### Small list helpers -/

private theorem sum_map_le_of_nodup_map {α γ : Type} {f : α → γ} {w : α → ℕ} {B : γ → ℕ} :
    ∀ {l : List α} {m : List γ}, (l.map f).Nodup →
      (∀ x ∈ l, f x ∈ m) → (∀ x ∈ l, w x ≤ B (f x)) →
      (l.map w).sum ≤ (m.map B).sum
  | [], _, _, _, _ => by simp
  | x :: l, m, hnd, hmem, hle => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem (hmem x List.mem_cons_self)
    have hrec : (l.map w).sum ≤ ((m₁ ++ m₂).map B).sum :=
      sum_map_le_of_nodup_map hnd.2 (fun y hy => by
        have hne : f y ≠ f x := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hy)
        rcases List.mem_append.mp (hmem y (List.mem_cons_of_mem _ hy)) with h₁ | h₂
        · exact List.mem_append_left _ h₁
        · rcases List.mem_cons.mp h₂ with h₂ | h₂
          · exact absurd h₂ hne
          · exact List.mem_append_right _ h₂)
        (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    have hx := hle x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
    omega

private theorem sum_map_add {α : Type} (f g : α → ℕ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_map_add f g xs
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_filter_add_not {α : Type} (p : α → Bool) (w : α → ℕ) :
    ∀ l : List α,
      ((l.filter p).map w).sum + ((l.filter fun x => !p x).map w).sum = (l.map w).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_filter_add_not p w xs
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

private theorem countP_le_sum_of_one_le {α : Type} (w : α → ℕ) :
    ∀ l : List α, l.countP (fun x => decide (1 ≤ w x)) ≤ (l.map w).sum
  | [] => by simp
  | x :: xs => by
    have ih := countP_le_sum_of_one_le w xs
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · have := of_decide_eq_true h; omega
    · omega

private theorem sum_le_countP_eq_one {α : Type} (w : α → U16) :
    ∀ l : List α, (∀ x ∈ l, (w x).val ≤ 1) →
      (l.map fun x => (w x).val).sum ≤ l.countP (fun x => decide (w x = Standing.ok.toBalance))
  | [], _ => by simp
  | x :: xs, h => by
    have ih := sum_le_countP_eq_one w xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases h1 : (w x).val = 1
    · have heq : w x = Standing.ok.toBalance := Fin.ext h1
      simp only [heq, Standing.val_toBalance_ok, decide_true, ↓reduceIte]
      omega
    · have h0 : (w x).val = 0 := by omega
      split_ifs <;> omega

private theorem foldl_addCorrupted_fields {K : Carriers} {M : ℕ} (rs : List K.RP)
    (s : ModMem K M) :
    (rs.foldl Moderation.State.addCorrupted s).presented = s.presented ∧
      (rs.foldl Moderation.State.addCorrupted s).updates = s.updates ∧
      ∀ r, r ∈ (rs.foldl Moderation.State.addCorrupted s).corrupted ↔
        r ∈ rs ∨ r ∈ s.corrupted := by
  induction rs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hp, hu, hm⟩ := ih (s.addCorrupted x)
    refine ⟨hp, hu, fun r => ?_⟩
    rw [List.foldl_cons, hm, Moderation.State.addCorrupted, List.mem_cons, List.mem_cons]
    tauto

private theorem foldl_corrupt_inv {K : Carriers} {M : ℕ}
    [DecidableEq K.RP] [DecidableEq K.cred.Nf] [DecidableEq K.Tag]
    {D : Moderation.Deployment K.KeyIdx (Fin M) K.RP} (rs : List K.RP)
    {s : ModMem K M} {a : AuthState K M} (h : Moderation.Inv D s a)
    (hc : a.corrupted = s.corrupted.map D.keyOf) :
    Moderation.Inv D (rs.foldl Moderation.State.addCorrupted s)
        (rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a) ∧
      (rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a).corrupted =
        (rs.foldl Moderation.State.addCorrupted s).corrupted.map D.keyOf := by
  induction rs generalizing s a with
  | nil => exact ⟨h, hc⟩
  | cons x xs ih =>
    exact ih (h.corrupt x) (by simp [Moderation.State.addCorrupted, hc])

private theorem verifyRedeem_nf_eq {C : IhatCarriers} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) {params : IHAT.RedeemParams (ihatTypes C)}
    {tok : (ihatTypes C).RedeemRequest} {nf : C.Nullifier}
    (h : S.scheme.verifyRedeem params tok = some nf) : tok.nf = nf := by
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT] at h
  split_ifs at h
  exact Option.some.inj h

/-! ### Components of the joint invariant -/

section InvariantDefs

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- The Endorsement-layer invariant of `JointState`: each honest Anchor key pair lies in the
support of `ihat.scheme.keyGen`, each Moderator's replay ledger equals `Endorsement.replay` of its
accepted attempts, and every recorded redemption verifies under that Moderator's policy and
recomputed binding. -/
structure EndInv (cfg : Config K N M) (st : JointState K N M) : Prop where
  /-- Every honest Anchor key pair was drawn from `cfg.ihat.scheme.keyGen`. -/
  anchorKeys_mem : ∀ k, st.anchorKeys k ∈ (ProbComp.eval cfg.ihat.scheme.keyGen).support
  /-- Each Moderator's replay ledger matches `Endorsement.replay` of its recorded attempts. -/
  ledger_eq : ∀ m, st.endLedger m =
    Endorsement.replay (cfg.endCheck st.anchorPKs m)
      (Endorsement.candidates cfg.bind m (st.attempts m))
  /-- Every recorded redemption verifies to its stored nullifier under the Moderator's policy and
  recomputed binding. -/
  redemption_valid : ∀ rd ∈ st.redemptions,
    cfg.ihat.scheme.verifyRedeem
      (cfg.bind.params (cfg.policy rd.moderator st.anchorPKs) (rd.moderator, rd.req))
      rd.token = some rd.nf

/-- The cross-layer link between Endorsement redemptions and initial Credential issuances. Every
initial Credential issued by Moderator `m` corresponds one-to-one with an accepted Endorsement
redemption at `m`, with distinct Endorsement nullifiers, and carries `cfg.initBal m`. -/
structure RedeemLink (cfg : Config K N M) (st : JointState K N M) : Prop where
  /-- Total initial credits granted in `credCtx m` equal `initBal m` times the number of accepted
  Endorsement redemptions at `m`. -/
  granted_eq : ∀ m, (st.cred.inst m).ledger.granted (cfg.credCtx m) =
    (cfg.initBal m).val * (st.endLedger m).accepted.length
  /-- No initial credits are ever granted outside `credCtx m`. -/
  granted_other : ∀ m ctx, ctx ≠ cfg.credCtx m → (st.cred.inst m).ledger.granted ctx = 0
  /-- The accepted redemptions at `m` have the exact nullifier list of `m`'s Endorsement replay
  ledger (which is duplicate-free by `EndInv`). -/
  redemptions_nf_eq : ∀ m, (st.redemptionsAt m).map (·.nf) = (st.endLedger m).spent
  /-- The number of initial issuances (recorded redemptions) at `m` equals the number of accepted
  entries in `m`'s Endorsement replay ledger. -/
  issuances_eq : ∀ m, (st.redemptionsAt m).length = (st.endLedger m).accepted.length

/-- The cross-layer link between Credential presentations/updates and Moderation
presentations/updates. -/
structure SpendLink (cfg : Config K N M) (st : JointState K N M) : Prop where
  /-- `presTable` is in exact order-preserving bijection with `mod.presented`. -/
  presTable_map : st.presTable.map (·.presentation) = st.mod.presented
  /-- `updCache` is in exact order-preserving bijection with `mod.updates`. -/
  updCache_map : st.updCache.map Prod.fst = st.mod.updates
  /-- Every accepted Moderation presentation obeys its Moderator's `maxAllowedTopUp` cap for its
  origin. (Moderator ownership and `FIX_ORIGIN` are tracked in `Moderation.Inv`.) -/
  presented_topUp : ∀ pr ∈ st.mod.presented,
    pr.receipt.spent.params.maxTopUp ≤
      cfg.maxAllowedTopUp pr.receipt.spent.params.moderator pr.origin
  /-- Each Moderator's Credential nullifier store equals the reverse of its accepted Moderation
  presentations' `(credCtx m, nf)` pairs (exact one-to-one correspondence). -/
  seen_eq : ∀ m, (st.cred.inst m).ledger.seen =
    ((st.presentedAt m).map fun pr => (cfg.credCtx m, pr.receipt.spent.nf)).reverse
  /-- Each Moderator's Credential `spent` counter in `credCtx m` equals the sum of spend amounts
  of its accepted Moderation presentations. -/
  spent_eq : ∀ m, (st.cred.inst m).ledger.spent (cfg.credCtx m) =
    ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum
  /-- Each Moderator's Credential `refunded` counter in `credCtx m` equals the sum of refund
  amounts of its recorded Moderation updates. -/
  refunded_eq : ∀ m, (st.cred.inst m).ledger.refunded (cfg.credCtx m) =
    ((st.updatesAt m).map fun u => u.amount.val).sum
  /-- Every entry's handle lies within its Moderator's `pending` list. -/
  handle_lt : ∀ e ∈ st.presTable,
    e.handle < (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending.length
  /-- Distinct entries at the same Moderator have distinct Credential handles. -/
  handle_inj : ∀ e₁ ∈ st.presTable, ∀ e₂ ∈ st.presTable,
    e₁.presentation.receipt.spent.params.moderator =
      e₂.presentation.receipt.spent.params.moderator →
    e₁.handle = e₂.handle → e₁ = e₂
  /-- Every presentation that has not yet been updated is still stored at its handle in its
  Moderator's `pending` list. -/
  pending_of_no_update : ∀ e ∈ st.presTable, hasUpdateIn st.mod e.presentation = false →
    (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending[e.handle]? =
      some (some (cfg.credCtx e.presentation.receipt.spent.params.moderator, e.pres))
  /-- Every recorded presentation carries a wire Credential presentation that verifies under its
  Moderator's key, context and `spendChal`, yielding the exact nullifier and spend amount. -/
  pres_verified : ∀ e ∈ st.presTable,
    let pr := e.presentation
    let m := pr.receipt.spent.params.moderator
    cfg.act.verify st.actPP (st.cred.inst m).sk (cfg.credCtx m)
      (cfg.spendChal pr.origin pr.receipt.spent.params pr.receipt.spent.ctx) e.pres =
      some (pr.receipt.spent.nf, pr.receipt.spent.params.spend.val)
  /-- Every cached Credential update lies in the support of `act.update` for its presentation's
  recorded wire presentation and refund amount. -/
  updCache_support : ∀ p ∈ st.updCache, ∃ e ∈ st.presTable, e.presentation = p.1.presentation ∧
    some p.2 ∈ (ProbComp.eval (cfg.act.update st.actPP
      (st.cred.inst e.presentation.receipt.spent.params.moderator).sk
      (cfg.credCtx e.presentation.receipt.spent.params.moderator)
      e.pres p.1.amount.val)).support

/-- Exact corruption tracking across the Credential, Moderation and authenticator layers. -/
structure CorruptLink (cfg : Config K N M) (corruptMods : Finset (Fin M))
    (directRPs : Finset K.RP) (mod : ModMem K M) (auth : AuthState K M) : Prop where
  /-- Corrupted authenticator key indices are precisely the images of `mod.corrupted`. -/
  auth_corrupted_eq : auth.corrupted = mod.corrupted.map cfg.deploy.keyOf
  /-- A Relying Party is in `mod.corrupted` iff it was directly corrupted or its Moderator was
  corrupted. -/
  mem_mod_corrupted_iff : ∀ r, r ∈ mod.corrupted ↔
    r ∈ directRPs ∨ cfg.deploy.moderatorOf (cfg.deploy.keyOf r) ∈ corruptMods

/-- The full joint invariant of the unified three-layer MOLE game `Config.jointGame`. -/
structure JInv (cfg : Config K N M) (st : JointState K N M) : Prop where
  /-- Endorsement-layer invariant. -/
  endorse : EndInv cfg st
  /-- Credential-layer ledger well-formedness at every Moderator. -/
  cred : ∀ m, (st.cred.inst m).ledger.WellFormed
  /-- Moderation-layer invariant. -/
  mod : Moderation.Inv cfg.deploy st.mod st.auth
  /-- One-to-one link from Endorsement redemptions to initial Credential issuances. -/
  redeem : RedeemLink cfg st
  /-- One-to-one link from Credential presentations and updates to Moderation records. -/
  spend : SpendLink cfg st
  /-- Exact cross-layer corruption tracking. -/
  corrupt : CorruptLink cfg st.cred.corrupted st.directCorruptRPs st.mod st.auth

end InvariantDefs

/-! ### Immediate consequences of the component invariants -/

section ComponentLemmas

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]

/-- A key index `i` is corrupted in `auth` iff some Relying Party `r` holds `i` (`keyOf r = i`)
and either `r` was directly corrupted or the Moderator owning `i` was corrupted. In particular, an
orphan key index outside `Set.range cfg.deploy.keyOf` is never in `auth.corrupted`, even after its
owning Moderator is corrupted, because `corruptModerator` reveals only keys of `cfg.rpsOf m`. -/
theorem CorruptLink.key_corrupted_iff {cfg : Config K N M} {cm : Finset (Fin M)}
    {dr : Finset K.RP} {mod : ModMem K M} {auth : AuthState K M}
    (h : CorruptLink cfg cm dr mod auth) (i : K.KeyIdx) :
    i ∈ auth.corrupted ↔
      ∃ r, cfg.deploy.keyOf r = i ∧ (r ∈ dr ∨ cfg.deploy.moderatorOf i ∈ cm) := by
  rw [h.auth_corrupted_eq, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, rfl, (h.mem_mod_corrupted_iff r).mp hr⟩
  · rintro ⟨r, rfl, hr⟩
    exact ⟨r, (h.mem_mod_corrupted_iff r).mpr hr, rfl⟩

/-- If Moderator `m` is uncorrupted and no Relying Party sharing `r`'s key was directly corrupted,
then `r`'s authenticator key is uncorrupted — regardless of how many other Moderators or other
Relying Parties are corrupted. -/
theorem CorruptLink.key_not_corrupted_of_honest {cfg : Config K N M} {cm : Finset (Fin M)}
    {dr : Finset K.RP} {mod : ModMem K M} {auth : AuthState K M}
    (h : CorruptLink cfg cm dr mod auth) {m : Fin M} {r : K.RP}
    (hm : m ∉ cm) (hrm : cfg.deploy.moderatorOf (cfg.deploy.keyOf r) = m)
    (hr : ∀ r', cfg.deploy.keyOf r' = cfg.deploy.keyOf r → r' ∉ dr) :
    cfg.deploy.keyOf r ∉ auth.corrupted := by
  intro hc
  obtain ⟨r', hkey, hdr | hcm⟩ := (h.key_corrupted_iff _).mp hc
  · exact hr r' hkey hdr
  · exact hm (hrm ▸ hcm)

/-- Conversely, an uncorrupted authenticator key for `r` guarantees that `r`'s Moderator is
uncorrupted and `r` was not directly corrupted. -/
theorem CorruptLink.honest_of_key_not_corrupted {cfg : Config K N M} {cm : Finset (Fin M)}
    {dr : Finset K.RP} {mod : ModMem K M} {auth : AuthState K M}
    (h : CorruptLink cfg cm dr mod auth) {r : K.RP}
    (hk : cfg.deploy.keyOf r ∉ auth.corrupted) :
    cfg.deploy.moderatorOf (cfg.deploy.keyOf r) ∉ cm ∧ r ∉ dr := by
  constructor
  · intro hm; exact hk ((h.key_corrupted_iff _).mpr ⟨r, rfl, Or.inr hm⟩)
  · intro hr; exact hk ((h.key_corrupted_iff _).mpr ⟨r, rfl, Or.inl hr⟩)

/-- Folding `corruptRPList` over `cfg.rpsOf m` preserves `Moderation.Inv` and `CorruptLink` (with
`m` inserted into the corrupted-Moderator set) and leaves `presented` and `updates` unchanged. -/
theorem CorruptLink.corruptModerator [DecidableEq K.RP] [DecidableEq K.cred.Nf] [DecidableEq K.Tag]
    {cfg : Config K N M} {cm : Finset (Fin M)} {dr : Finset K.RP}
    {mod : ModMem K M} {auth : AuthState K M}
    (hc : CorruptLink cfg cm dr mod auth) (hmod : Moderation.Inv cfg.deploy mod auth) (m : Fin M) :
    let mod' := (cfg.rpsOf m).foldl Moderation.State.addCorrupted mod
    let auth' := (cfg.rpsOf m).foldl (fun a' r => a'.corrupt (cfg.deploy.keyOf r)) auth
    Moderation.Inv cfg.deploy mod' auth' ∧
      CorruptLink cfg (insert m cm) dr mod' auth' ∧
      mod'.presented = mod.presented ∧ mod'.updates = mod.updates := by
  obtain ⟨hmod', hac'⟩ := foldl_corrupt_inv (cfg.rpsOf m) hmod hc.auth_corrupted_eq
  obtain ⟨hpres, hupd, hmem⟩ := foldl_addCorrupted_fields (cfg.rpsOf m) mod
  refine ⟨hmod', ⟨hac', fun r => ?_⟩, hpres, hupd⟩
  rw [hmem, cfg.mem_rpsOf, hc.mem_mod_corrupted_iff, Finset.mem_insert]
  tauto

/-- Each Moderator's Endorsement nullifier store is duplicate-free. -/
theorem EndInv.spent_nodup [DecidableEq K.endorse.Nullifier] {cfg : Config K N M}
    {st : JointState K N M}
    (h : EndInv cfg st) (m : Fin M) : (st.endLedger m).spent.Nodup := by
  rw [h.ledger_eq m]
  exact (Endorsement.replay_invariant _ _).2

/-- Every recorded redemption's wire nullifier equals its verified nullifier. -/
theorem EndInv.redemption_token_nf [DecidableEq K.endorse.Nullifier] {cfg : Config K N M}
    {st : JointState K N M}
    (h : EndInv cfg st) {rd : Redemption K M} (hrd : rd ∈ st.redemptions) :
    rd.token.nf = rd.nf :=
  verifyRedeem_nf_eq cfg.ihat (h.redemption_valid rd hrd)

/-- When Moderator `m`'s accepted Endorsement redemptions are at most `B`, its initial issuance
count is at most `B` and its granted credits in `credCtx m` are at most `(initBal m).val * B`. -/
theorem RedeemLink.granted_le_of_accepted_le {cfg : Config K N M} {st : JointState K N M}
    (h : RedeemLink cfg st) (m : Fin M) {B : ℕ}
    (hle : (st.endLedger m).accepted.length ≤ B) :
    (st.redemptionsAt m).length ≤ B ∧
      (st.cred.inst m).ledger.granted (cfg.credCtx m) ≤ (cfg.initBal m).val * B := by
  refine ⟨by rw [h.issuances_eq m]; exact hle, ?_⟩
  rw [h.granted_eq m]
  exact Nat.mul_le_mul_left _ hle

variable [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- A nullifier is used in the Moderation memory of `m` iff `(credCtx m, nf)` is in `m`'s
Credential nullifier store. -/
theorem SpendLink.used_iff_mem_seen {cfg : Config K N M} {st : JointState K N M}
    (h : SpendLink cfg st) (m : Fin M) (nf : K.cred.Nf) :
    st.mod.Used m nf ↔ (cfg.credCtx m, nf) ∈ (st.cred.inst m).ledger.seen := by
  rw [h.seen_eq m, List.mem_reverse, List.mem_map]
  simp only [Moderation.State.Used, JointState.presentedAt, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq, true_and]
  exact ⟨fun ⟨pr, hpr, hm, hnf⟩ => ⟨pr, ⟨hpr, hm⟩, hnf⟩,
    fun ⟨pr, ⟨hpr, hm⟩, hnf⟩ => ⟨pr, hpr, hm, hnf⟩⟩

/-- The number of Moderation presentations accepted at `m` equals the number of Credential
presentations accepted at `m`. -/
theorem SpendLink.length_presentedAt_eq {cfg : Config K N M} {st : JointState K N M}
    (h : SpendLink cfg st) (m : Fin M) :
    (st.presentedAt m).length = (st.cred.inst m).ledger.seen.length := by
  rw [h.seen_eq m, List.length_reverse, List.length_map]

/-- If `findPresIn` returns `some e`, then `e ∈ st.presTable`, `e.presentation ∈ st.mod.presented`,
and `e.presentation.receipt = x`. -/
theorem SpendLink.of_findPres_eq_some {cfg : Config K N M} {st : JointState K N M}
    (h : SpendLink cfg st) {x : Receipt K M} {e : PresEntry K M}
    (he : findPresIn st.presTable x = some e) :
    e ∈ st.presTable ∧ e.presentation ∈ st.mod.presented ∧ e.presentation.receipt = x := by
  dsimp only [findPresIn] at he
  have hmem := List.mem_of_find?_eq_some he
  have hd := List.find?_some he
  have hrec : e.presentation.receipt = x := of_decide_eq_true hd
  exact ⟨hmem, h.presTable_map ▸ List.mem_map_of_mem hmem, hrec⟩

/-- If `findCachedIn` returns `none`, no recorded Moderation update has `(pr, amt)`. -/
theorem SpendLink.of_findCached_eq_none {cfg : Config K N M} {st : JointState K N M}
    (h : SpendLink cfg st) {pr : Presentation K M} {amt : U16}
    (hc : findCachedIn st.updCache pr amt = none) :
    ∀ v ∈ st.mod.updates, ¬(v.presentation = pr ∧ v.amount = amt) := by
  intro v hv hvp
  rw [← h.updCache_map] at hv
  obtain ⟨⟨v', u⟩, hmem, rfl⟩ := List.mem_map.mp hv
  simp only [findCachedIn, Option.map_eq_none_iff, List.find?_eq_none] at hc
  exact hc (v', u) hmem (decide_eq_true hvp)

/-! ### Preservation of `JInv` -/

private theorem spendLink_congr {cfg : Config K N M} {st st' : JointState K N M}
    (h : SpendLink cfg st) (hpp : st'.actPP = st.actPP) (hinst : st'.cred.inst = st.cred.inst)
    (hpres : st'.mod.presented = st.mod.presented) (hupd : st'.mod.updates = st.mod.updates)
    (htbl : st'.presTable = st.presTable) (hcache : st'.updCache = st.updCache) :
    SpendLink cfg st' where
  presTable_map := by rw [htbl, hpres]; exact h.presTable_map
  updCache_map := by rw [hcache, hupd]; exact h.updCache_map
  presented_topUp := by rw [hpres]; exact h.presented_topUp
  seen_eq m := by simp only [JointState.presentedAt, hinst, hpres]; exact h.seen_eq m
  spent_eq m := by simp only [JointState.presentedAt, hinst, hpres]; exact h.spent_eq m
  refunded_eq m := by simp only [JointState.updatesAt, hinst, hupd]; exact h.refunded_eq m
  handle_lt := by rw [htbl, hinst]; exact h.handle_lt
  handle_inj := by rw [htbl]; exact h.handle_inj
  pending_of_no_update := by
    simp only [hasUpdateIn, htbl, hupd, hinst]; exact h.pending_of_no_update
  pres_verified := by rw [htbl, hpp, hinst]; exact h.pres_verified
  updCache_support := by rw [hcache, htbl, hpp, hinst]; exact h.updCache_support

end ComponentLemmas

section Preservation

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- `JInv` holds (and `st.actPP = pp`) for every initial state produced by `jointInitAt pp`. -/
theorem jinv_initAt (cfg : Config K N M) (pp : K.cred.PP) :
    ∀ ps ∈ (ProbComp.eval (cfg.jointInitAt pp)).support, JInv cfg ps.2 ∧ ps.2.actPP = pp := by
  intro ps hps
  simp only [Config.jointInitAt, Credential.multiGame, Credential.consGame] at hps
  supp_cases hps with ⟨akeys, hakeys, ⟨mpks, cred⟩, hcred, ⟨apub, akeys'⟩, -, rfl⟩
  rcases hcred with ⟨f, hf, hfeq⟩
  cases hfeq
  rw [OracleComp.replicateFin_eq_pi] at hakeys
  have hak := (ProbComp.mem_support_pi_iff _ akeys).mp hakeys
  have hledger : ∀ m, (f m).2.ledger = Credential.Ledger.empty := fun m => by
    have hm := (ProbComp.mem_support_pi_iff _ f).mp hf m
    supp_cases hm with ⟨⟨pk, sk⟩, -, hfm⟩
    rw [hfm]
  refine ⟨⟨?_, ?_, Moderation.Inv.init _ _, ?_, ?_, ⟨rfl, by simp [Moderation.State.init]⟩⟩, rfl⟩
  · exact ⟨hak, fun _ => rfl, by simp⟩
  · intro m; rw [hledger m]; exact Credential.Ledger.wellFormed_empty
  · exact ⟨fun m => by simp [hledger m, Credential.Ledger.empty],
      fun m ctx _ => by simp [hledger m, Credential.Ledger.empty],
      fun _ => rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, by simp [Moderation.State.init],
      fun m => by simp [hledger m, Credential.Ledger.empty, JointState.presentedAt,
        Moderation.State.init],
      fun m => by simp [hledger m, Credential.Ledger.empty, JointState.presentedAt,
        Moderation.State.init],
      fun m => by simp [hledger m, Credential.Ledger.empty, JointState.updatesAt,
        Moderation.State.init],
      by simp, by simp, by simp, by simp, by simp⟩

/-- `JInv` holds for every initial state produced by `jointInit`. -/
theorem jinv_init (cfg : Config K N M) :
    ∀ ps ∈ (ProbComp.eval cfg.jointInit).support, JInv cfg ps.2 := by
  intro ps hps
  simp only [Config.jointInit] at hps
  supp_cases hps with ⟨pp, -, hps⟩
  exact (jinv_initAt cfg pp ps hps).1

/-- `applyCredUpdate` preserves `JInv` and keeps `actPP` unchanged, given that `e` is recorded in
`presTable`, `amt` passes `CapOk`, and the update satisfies the default/authenticity condition. -/
theorem jinv_applyCredUpdate {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    {e : PresEntry K M} (he : e ∈ st.presTable) {amt : U16} {byRP : Bool}
    (hcap : Moderation.Deployment.CapOk amt e.presentation.receipt.spent.params)
    (hdef : byRP = false →
      amt = cfg.deploy.defaultRefund e.presentation.receipt.spent.params)
    (hauth : st.auth.forged = false → byRP = true →
      cfg.deploy.keyOf e.presentation.origin ∉ st.auth.corrupted →
      ∃ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf e.presentation.origin ∧
        g.receipt = e.presentation.receipt ∧ g.amount = amt) :
    ∀ z ∈ (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).support,
      JInv cfg z.2 ∧ z.2.actPP = st.actPP := by
  classical
  intro z hz
  simp only [Config.applyCredUpdate] at hz
  cases hfc : findCachedIn st.updCache e.presentation amt with
  | some upd =>
    simp only [hfc] at hz; supp_cases hz; exact ⟨h, rfl⟩
  | none =>
    simp only [hfc] at hz
    split_ifs at hz with hone
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact ⟨h, rfl⟩
    · supp_cases hz with ⟨ou, hou, hz⟩
      cases ou with
      | none => supp_cases hz; exact ⟨h, rfl⟩
      | some upd =>
        supp_cases hz
        set m := e.presentation.receipt.spent.params.moderator
        set u : Update K M := ⟨e.presentation, amt, byRP⟩
        have hpr_mem : e.presentation ∈ st.mod.presented :=
          h.spend.presTable_map ▸ List.mem_map_of_mem he
        have hnew := h.spend.of_findCached_eq_none hfc
        have hone' : cfg.deploy.fixes.oneUpdate = true →
            ∀ v ∈ st.mod.updates, v.presentation ≠ e.presentation := by
          intro h1 v hv hvp
          exact hone ⟨h1, List.any_eq_true.mpr ⟨v, hv, decide_eq_true hvp⟩⟩
        have hsk : ∀ m', (Function.update st.cred.inst m
            { st.cred.inst m with
              ledger := (st.cred.inst m).ledger.refund e.handle (cfg.credCtx m) amt.val } m').sk =
            (st.cred.inst m').sk := fun m' => by
          by_cases hm' : m' = m <;> simp [hm']
        refine ⟨⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
          ?_,
          h.mod.addUpdate hpr_mem hcap hdef hnew hone' hauth,
          ?_, ?_, ⟨h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩, rfl⟩
        · intro m'
          by_cases hm' : m' = m
          · subst hm'
            simp only [Function.update_self]
            exact ⟨(h.cred m).nodup_seen, by
              simp [Credential.Ledger.refund, (h.cred m).length_seen]⟩
          · simpa [hm'] using h.cred m'
        · refine ⟨fun m' => ?_, fun m' ctx hctx => ?_, h.redeem.redemptions_nf_eq,
            h.redeem.issuances_eq⟩
          · by_cases hm' : m' = m <;>
              simp [hm', Credential.Ledger.refund, h.redeem.granted_eq]
          · by_cases hm' : m' = m
            · subst hm'
              simpa [Credential.Ledger.refund] using h.redeem.granted_other m ctx hctx
            · simpa [hm'] using h.redeem.granted_other m' ctx hctx
        · refine ⟨h.spend.presTable_map, ?_, h.spend.presented_topUp,
            ?_, ?_, ?_, ?_, h.spend.handle_inj, ?_, ?_, ?_⟩
          · simp [Moderation.State.addUpdate, h.spend.updCache_map]
          · intro m'
            by_cases hm' : m' = m <;>
              simpa [hm', Credential.Ledger.refund, JointState.presentedAt,
                Moderation.State.addUpdate] using h.spend.seen_eq m'
          · intro m'
            by_cases hm' : m' = m <;>
              simpa [hm', Credential.Ledger.refund, JointState.presentedAt,
                Moderation.State.addUpdate] using h.spend.spent_eq m'
          · intro m'
            by_cases hm' : m' = m
            · subst hm'
              have hfilt : ((st.mod.updates ++ [u]).filter fun v =>
                  decide (v.presentation.receipt.spent.params.moderator = m)) =
                  st.updatesAt m ++ [u] := by
                simp [JointState.updatesAt, List.filter_append, u, m]
              simp only [Function.update_self, Credential.Ledger.refund, JointState.updatesAt,
                Moderation.State.addUpdate, hfilt, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton, h.spend.refunded_eq m]
              rfl
            · have hne : m ≠ m' := Ne.symm hm'
              simp only [Function.update_of_ne hm', JointState.updatesAt,
                Moderation.State.addUpdate, List.filter_append, List.filter_singleton,
                show decide (u.presentation.receipt.spent.params.moderator = m') = false from
                  decide_eq_false hne, Bool.cond_false, List.append_nil]
              exact h.spend.refunded_eq m'
          · intro e' he'
            by_cases hm' : e'.presentation.receipt.spent.params.moderator = m
            · simp only [hm', Function.update_self, Credential.Ledger.refund, List.length_set]
              simpa [hm'] using h.spend.handle_lt e' he'
            · simpa [hm'] using h.spend.handle_lt e' he'
          · intro e' he' hno
            simp only [hasUpdateIn, Moderation.State.addUpdate, List.any_append,
              List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hno
            have hold := h.spend.pending_of_no_update e' he' hno.1
            by_cases hm' : e'.presentation.receipt.spent.params.moderator = m
            · have hne_h : e.handle ≠ e'.handle := fun hh =>
                hno.2 (congrArg PresEntry.presentation (h.spend.handle_inj e he e' he' hm'.symm hh))
              simp only [hm', Function.update_self, Credential.Ledger.refund,
                List.getElem?_set_ne hne_h]
              simpa [hm'] using hold
            · simpa [hm'] using hold
          · intro e' he'
            dsimp only
            rw [hsk]
            exact h.spend.pres_verified e' he'
          · intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · obtain ⟨e', he', hpe, hsup⟩ := h.spend.updCache_support p hp
              exact ⟨e', he', hpe, by dsimp only; rw [hsk]; exact hsup⟩
            · obtain rfl := List.mem_singleton.mp hp
              exact ⟨e, he, rfl, by dsimp only; rw [hsk]; exact hou⟩

variable [DecidableEq K.KeyIdx]

omit [DecidableEq K.cred.Ctx] in
private theorem jinv_of_modStep {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    {mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag} {resp : mq.Resp K.AuthKey}
    {mod' : ModMem K M} {auth' : AuthState K M}
    (hs : Moderation.Step cfg.deploy cfg.auth mq st.mod st.auth resp mod' auth')
    (hnp : ∀ o p ctx nf imm, mq ≠ .present o p ctx nf imm)
    (hnf : ∀ x ref, mq ≠ .finalize x ref)
    (hcor : ∀ r, mq ≠ .corrupt r) :
    JInv cfg { st with mod := mod', auth := auth' } := by
  have hpres := hs.presented_eq hnp
  have hupd := hs.updates_eq (fun o p ctx nf => hnp o p ctx nf true) hnf
  have hmc := hs.corrupted_eq hcor
  have hac : auth'.corrupted = st.auth.corrupted := by
    cases mq with
    | challenge => obtain ⟨_, -, -, -, rfl⟩ := Moderation.step_challenge hs; rfl
    | present o p ctx nf imm => exact absurd rfl (hnp o p ctx nf imm)
    | deliver =>
      rcases Moderation.step_deliver hs with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, rfl⟩ <;> simp
    | authorize =>
      rcases Moderation.step_authorize hs with ⟨-, -, rfl, -⟩ | ⟨-, _, -, -, -, rfl⟩ <;> rfl
    | finalize x ref => exact absurd rfl (hnf x ref)
    | corrupt r => exact absurd rfl (hcor r)
    | forge =>
      rcases Moderation.step_forge hs with ⟨-, -, rfl, -⟩ | ⟨-, _, -, -, -, rfl⟩ <;> rfl
  refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
    h.mod.step hs,
    ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
      h.redeem.issuances_eq⟩,
    spendLink_congr h.spend rfl rfl hpres hupd rfl rfl, ?_⟩
  exact ⟨by rw [hac, hmc]; exact h.corrupt.auth_corrupted_eq,
    fun r => by rw [hmc]; exact h.corrupt.mem_mod_corrupted_iff r⟩

private theorem jinv_redeemIssue {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    (m : Fin M) (req : K.cred.IssueReq) (tok : (ihatTypes K.endorse).RedeemRequest) :
    ∀ z ∈ (ProbComp.eval (cfg.jointOracle (.redeemIssue m req tok) st)).support,
      JInv cfg z.2 ∧ z.2.actPP = st.actPP := by
  intro z hz
  simp only [Config.jointOracle] at hz
  cases hver : cfg.ihat.scheme.verifyRedeem
      (cfg.bind.params (cfg.policy m st.anchorPKs) (m, req)) tok with
  | none => simp only [hver] at hz; supp_cases hz; exact ⟨h, rfl⟩
  | some enf =>
    simp only [hver] at hz
    split_ifs at hz with hmem
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact ⟨h, rfl⟩
    · simp only [Credential.modOracle] at hz
      supp_cases hz with ⟨⟨oresp, mst'⟩, hmst, hz⟩
      rcases hmst with ⟨o, -, hmst⟩
      cases o with
      | none =>
        supp_cases hmst with ⟨rfl, rfl⟩
        supp_cases hz
        simp only [Function.update_eq_self]
        exact ⟨h, trivial⟩
      | some resp =>
        supp_cases hmst with ⟨rfl, rfl⟩
        supp_cases hz
        set r : IHAT.OmufRedemption (ihatTypes K.endorse) := ⟨tok, (cfg.bind.bind (m, req)).2⟩
        have hchk : cfg.endCheck st.anchorPKs m r = some enf := hver
        have hsk : ∀ m', (Function.update st.cred.inst m
            { st.cred.inst m with
              ledger := (st.cred.inst m).ledger.grant (cfg.credCtx m) (cfg.initBal m).val } m').sk =
            (st.cred.inst m').sk := fun m' => by by_cases hm' : m' = m <;> simp [hm']
        refine ⟨⟨?_, ?_, h.mod, ?_, ?_, h.corrupt⟩, rfl⟩
        · refine ⟨h.endorse.anchorKeys_mem, fun m' => ?_, fun rd hrd => ?_⟩
          · by_cases hm' : m' = m
            · subst hm'
              have hatt : attemptsOf (⟨m', req, tok, enf⟩ :: st.redemptions) m' =
                  (req, tok) :: st.attempts m' := by
                simp [attemptsOf, JointState.attempts]
              simp only [Function.update_self, JointState.attempts, hatt,
                Endorsement.candidates, List.map_cons, Endorsement.replay, List.foldr_cons]
              change Endorsement.Ledger.mk _ _ =
                Endorsement.record (cfg.endCheck st.anchorPKs m') r
                  (Endorsement.replay (cfg.endCheck st.anchorPKs m')
                    (Endorsement.candidates cfg.bind m' (st.attempts m')))
              rw [← h.endorse.ledger_eq m']
              simp [Endorsement.record, hchk, hmem]
            · have hatt : attemptsOf (⟨m, req, tok, enf⟩ :: st.redemptions) m' =
                  st.attempts m' := by
                simp [attemptsOf, JointState.attempts, Ne.symm hm']
              simp only [Function.update_of_ne hm', JointState.attempts, hatt]
              exact h.endorse.ledger_eq m'
          · rcases List.mem_cons.mp hrd with rfl | hrd
            · exact hver
            · exact h.endorse.redemption_valid rd hrd
        · intro m'
          by_cases hm' : m' = m
          · subst hm'
            simp only [Function.update_self]
            exact ⟨(h.cred m').nodup_seen, (h.cred m').length_seen⟩
          · simpa [hm'] using h.cred m'
        · refine ⟨fun m' => ?_, fun m' ctx hctx => ?_, fun m' => ?_, fun m' => ?_⟩
          · by_cases hm' : m' = m
            · subst hm'
              simp only [Function.update_self, Credential.Ledger.grant, List.length_cons,
                h.redeem.granted_eq m', Nat.mul_succ]
            · simpa [hm'] using h.redeem.granted_eq m'
          · by_cases hm' : m' = m
            · subst hm'
              simp only [Function.update_self, Credential.Ledger.grant, Function.update_of_ne hctx]
              exact h.redeem.granted_other m' ctx hctx
            · simpa [hm'] using h.redeem.granted_other m' ctx hctx
          · by_cases hm' : m' = m
            · subst hm'
              simp [JointState.redemptionsAt, ← h.redeem.redemptions_nf_eq m']
            · simp [JointState.redemptionsAt, hm', Ne.symm hm', ← h.redeem.redemptions_nf_eq m']
          · by_cases hm' : m' = m
            · subst hm'
              simp [JointState.redemptionsAt, ← h.redeem.issuances_eq m']
            · simp [JointState.redemptionsAt, hm', Ne.symm hm', ← h.redeem.issuances_eq m']
        · refine ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
            ?_, ?_, ?_, ?_, h.spend.handle_inj, ?_, ?_, ?_⟩
          · intro m'; by_cases hm' : m' = m <;>
              simpa [hm', Credential.Ledger.grant, JointState.presentedAt] using h.spend.seen_eq m'
          · intro m'; by_cases hm' : m' = m <;>
              simpa [hm', Credential.Ledger.grant, JointState.presentedAt] using h.spend.spent_eq m'
          · intro m'; by_cases hm' : m' = m <;>
              simpa [hm', Credential.Ledger.grant, JointState.updatesAt] using
                h.spend.refunded_eq m'
          · intro e he
            by_cases hm' : e.presentation.receipt.spent.params.moderator = m <;>
              simpa [hm', Credential.Ledger.grant] using h.spend.handle_lt e he
          · intro e he hno
            by_cases hm' : e.presentation.receipt.spent.params.moderator = m <;>
              simpa [hm', Credential.Ledger.grant] using h.spend.pending_of_no_update e he hno
          · intro e he; dsimp only; rw [hsk]; exact h.spend.pres_verified e he
          · intro p hp
            obtain ⟨e, he, hpe, hsup⟩ := h.spend.updCache_support p hp
            exact ⟨e, he, hpe, by dsimp only; rw [hsk]; exact hsup⟩

private theorem jinv_spend_accept {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    {origin : K.RP} {p : SpendParams K M} {spendCtx rt : K.Tag} {pres : K.cred.Pres}
    {nf : K.cred.Nf} (hpre : cfg.SpendPreOk origin p)
    (hver : cfg.act.verify st.actPP (st.cred.inst p.moderator).sk (cfg.credCtx p.moderator)
      (cfg.spendChal origin p spendCtx) pres = some (nf, p.spend.val))
    (hfresh : (cfg.credCtx p.moderator, nf) ∉ (st.cred.inst p.moderator).ledger.seen) :
    let m := p.moderator
    let mst₁ : Credential.ModState K.cred :=
      { st.cred.inst m with
        ledger := (st.cred.inst m).ledger.accept (cfg.credCtx m) nf p.spend.val pres }
    let pr : Presentation K M := ⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩
    let e : PresEntry K M := ⟨pr, (st.cred.inst m).ledger.pending.length, pres⟩
    let a₁ := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
    let a₂ := a₁.issued ⟨cfg.deploy.keyOf origin, .receipt ⟨p, spendCtx, nf⟩, rt⟩
    JInv cfg { st with
      cred := { st.cred with inst := Function.update st.cred.inst m mst₁ }
      mod := cfg.deploy.present st.mod pr false
      auth := a₂
      presTable := st.presTable ++ [e] } := by
  dsimp only
  set m := p.moderator
  set pr : Presentation K M := ⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩
  set e : PresEntry K M := ⟨pr, (st.cred.inst m).ledger.pending.length, pres⟩
  have hnotused : ¬st.mod.Used m nf := fun hu => hfresh ((h.spend.used_iff_mem_seen m nf).mp hu)
  have hpok : cfg.deploy.PresentOk st.mod origin p nf := ⟨hpre.1, hpre.2.1, hnotused⟩
  have hmod' := (h.mod.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true).present
    hpok rt fun hf hk => Auth.State.mem_log_of_forged_verified_eq_false hf hk
  have hsk : ∀ m', (Function.update st.cred.inst m
      { st.cred.inst m with
        ledger := (st.cred.inst m).ledger.accept (cfg.credCtx m) nf p.spend.val pres } m').sk =
      (st.cred.inst m').sk := fun m' => by by_cases hm' : m' = m <;> simp [hm']
  have hfilt_self : ((st.mod.presented ++ [pr]).filter fun q =>
      decide (q.receipt.spent.params.moderator = m)) = st.presentedAt m ++ [pr] := by
    simp [JointState.presentedAt, List.filter_append, pr, m]
  have hfilt_ne : ∀ m', m' ≠ m → ((st.mod.presented ++ [pr]).filter fun q =>
      decide (q.receipt.spent.params.moderator = m')) = st.presentedAt m' := fun m' hm' => by
    simp [JointState.presentedAt, List.filter_append, pr, m, Ne.symm hm']
  refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, ?_, hmod',
    ?_, ?_, ?_⟩
  · intro m'
    by_cases hm' : m' = m
    · subst hm'
      simp only [Function.update_self]
      exact ⟨List.nodup_cons.mpr ⟨hfresh, (h.cred m).nodup_seen⟩, by
        simp [Credential.Ledger.accept, (h.cred m).length_seen]⟩
    · simpa [hm'] using h.cred m'
  · refine ⟨fun m' => ?_, fun m' ctx hctx => ?_, h.redeem.redemptions_nf_eq,
      h.redeem.issuances_eq⟩
    · by_cases hm' : m' = m <;> simp [hm', Credential.Ledger.accept, h.redeem.granted_eq]
    · by_cases hm' : m' = m
      · subst hm'; simpa [Credential.Ledger.accept] using h.redeem.granted_other m ctx hctx
      · simpa [hm'] using h.redeem.granted_other m' ctx hctx
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Moderation.Deployment.present, h.spend.presTable_map, e]
    · simpa [Moderation.Deployment.present] using h.spend.updCache_map
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact h.spend.presented_topUp q hq
      · obtain rfl := List.mem_singleton.mp hq; exact hpre.2.2
    · intro m'
      by_cases hm' : m' = m
      · subst hm'
        simp only [Function.update_self, Credential.Ledger.accept, JointState.presentedAt,
          Moderation.Deployment.present, hfilt_self, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append, h.spend.seen_eq m]
        rfl
      · simp only [Function.update_of_ne hm', JointState.presentedAt,
          Moderation.Deployment.present, hfilt_ne m' hm']
        exact h.spend.seen_eq m'
    · intro m'
      by_cases hm' : m' = m
      · subst hm'
        simp only [Function.update_self, Credential.Ledger.accept, JointState.presentedAt,
          Moderation.Deployment.present, hfilt_self, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, h.spend.spent_eq m]
        rfl
      · simp only [Function.update_of_ne hm', JointState.presentedAt,
          Moderation.Deployment.present, hfilt_ne m' hm']
        exact h.spend.spent_eq m'
    · intro m'
      by_cases hm' : m' = m <;>
        simpa [hm', Credential.Ledger.accept, JointState.updatesAt,
          Moderation.Deployment.present] using h.spend.refunded_eq m'
    · intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · by_cases hm' : e'.presentation.receipt.spent.params.moderator = m
        · have hlt := h.spend.handle_lt e' he'
          simp only [hm', Function.update_self, Credential.Ledger.accept, List.length_append,
            List.length_singleton] at hlt ⊢
          omega
        · simpa [hm'] using h.spend.handle_lt e' he'
      · obtain rfl := List.mem_singleton.mp he'
        simp [e, pr, m, Credential.Ledger.accept]
    · intro e₁ h₁ e₂ h₂ hm12 hh
      rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
      · exact h.spend.handle_inj e₁ h₁ e₂ h₂ hm12 hh
      · obtain rfl := List.mem_singleton.mp h₂
        have hlt := h.spend.handle_lt e₁ h₁
        simp only [e, pr] at hm12 hh
        rw [hm12, hh] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · obtain rfl := List.mem_singleton.mp h₁
        have hlt := h.spend.handle_lt e₂ h₂
        simp only [e, pr] at hm12 hh
        rw [← hm12, ← hh] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]
    · intro e' he' hno
      rcases List.mem_append.mp he' with he' | he'
      · have hold := h.spend.pending_of_no_update e' he' hno
        by_cases hm' : e'.presentation.receipt.spent.params.moderator = m
        · have hlt := h.spend.handle_lt e' he'
          rw [hm'] at hlt hold
          simp only [hm', Function.update_self, Credential.Ledger.accept,
            List.getElem?_append_left hlt]
          exact hold
        · simpa [hm'] using hold
      · obtain rfl := List.mem_singleton.mp he'
        simp [e, pr, m, Credential.Ledger.accept]
    · intro e' he'
      dsimp only
      rw [hsk]
      rcases List.mem_append.mp he' with he' | he'
      · exact h.spend.pres_verified e' he'
      · obtain rfl := List.mem_singleton.mp he'; exact hver
    · intro q hq
      obtain ⟨e', he', hpe, hsup⟩ := h.spend.updCache_support q hq
      exact ⟨e', List.mem_append_left _ he', hpe, by dsimp only; rw [hsk]; exact hsup⟩
  · exact ⟨by simpa [Moderation.Deployment.present] using h.corrupt.auth_corrupted_eq,
      h.corrupt.mem_mod_corrupted_iff⟩

private theorem jinv_spend {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    (origin : K.RP) (p : SpendParams K M) (spendCtx : K.Tag) (pres : K.cred.Pres)
    (immediate : Bool) :
    ∀ z ∈ (ProbComp.eval (cfg.jointOracle (.spend origin p spendCtx pres immediate) st)).support,
      JInv cfg z.2 ∧ z.2.actPP = st.actPP := by
  intro z hz
  simp only [Config.jointOracle] at hz
  by_cases hpre : cfg.SpendPreOk origin p
  · simp only [hpre, ↓reduceIte, Auth.verifyOracle] at hz
    supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
    rcases ha₁ with ⟨ok', -, ha₁⟩; cases ha₁
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Auth.State.verified_false] at hz
      supp_cases hz; exact ⟨h, rfl⟩
    | true =>
      simp only [↓reduceIte, Credential.modOracle] at hz
      supp_cases hz with ⟨⟨ores, mst₁⟩, hmst, hz⟩
      have hverified : JInv cfg { st with
          auth := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true } :=
        ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
          h.mod.verified _ true,
          ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
            h.redeem.issuances_eq⟩,
          spendLink_congr h.spend rfl rfl rfl rfl rfl rfl,
          ⟨by simpa using h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩
      cases hver : cfg.act.verify st.actPP (st.cred.inst p.moderator).sk
          (cfg.credCtx p.moderator) (cfg.spendChal origin p spendCtx) pres with
      | none =>
        simp only [hver] at hmst; supp_cases hmst with ⟨rfl, rfl⟩
        supp_cases hz; simp only [Function.update_eq_self]; exact ⟨hverified, trivial⟩
      | some ns =>
        obtain ⟨nf, s'⟩ := ns
        simp only [hver] at hmst
        split_ifs at hmst with hc
        · supp_cases hmst with ⟨rfl, rfl⟩
          simp only [Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
          rcases ha₂ with ⟨rt', -, ha₂⟩; cases ha₂
          have h₁ := jinv_spend_accept h (rt := rt) hpre (hc.1 ▸ hver) hc.2
          cases immediate with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hz
            supp_cases hz; exact ⟨h₁, rfl⟩
          | true =>
            simp only [↓reduceIte] at hz
            supp_cases hz with ⟨⟨ou, st₂⟩, hst₂, hz⟩
            subst hz
            exact jinv_applyCredUpdate h₁
              (List.mem_append_right _ (List.mem_singleton_self _))
              (cfg.deploy.capOk_defaultRefund p) (fun _ => rfl)
              (fun _ hb => absurd hb (by simp)) (ou, st₂) hst₂
        · supp_cases hmst with ⟨rfl, rfl⟩
          supp_cases hz; simp only [Function.update_eq_self]; exact ⟨hverified, trivial⟩
  · simp only [hpre, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact ⟨h, rfl⟩

private theorem jinv_finalize {cfg : Config K N M} {st : JointState K N M} (h : JInv cfg st)
    (x : Receipt K M) (refund : Option (U16 × K.Tag)) :
    ∀ z ∈ (ProbComp.eval (cfg.jointOracle (.finalize x refund) st)).support,
      JInv cfg z.2 ∧ z.2.actPP = st.actPP := by
  intro z hz
  simp only [Config.jointOracle] at hz
  cases hfp : findPresIn st.presTable x with
  | none => simp only [hfp] at hz; supp_cases hz; exact ⟨h, rfl⟩
  | some e =>
    obtain ⟨he, -, hrec⟩ := h.spend.of_findPres_eq_some hfp
    rcases refund with _ | ⟨amt, t⟩
    · simp only [hfp] at hz
      exact jinv_applyCredUpdate h he
        (hrec ▸ cfg.deploy.capOk_defaultRefund x.spent.params)
        (fun _ => by rw [hrec]) (fun _ hb => absurd hb (by simp)) z hz
    · simp only [hfp] at hz
      split_ifs at hz with hcap
      · simp only [Auth.verifyOracle] at hz
        supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
        rcases ha₁ with ⟨ok', -, ha₁⟩; cases ha₁
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Auth.State.verified_false] at hz
          supp_cases hz; exact ⟨h, rfl⟩
        | true =>
          simp only [↓reduceIte] at hz
          have h₁ : JInv cfg { st with
              auth := st.auth.verified
                ⟨cfg.deploy.keyOf e.presentation.origin, .refund amt x, t⟩ true } :=
            ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
          h.mod.verified _ true,
              ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
                h.redeem.issuances_eq⟩,
              spendLink_congr h.spend rfl rfl rfl rfl rfl rfl,
              ⟨by simpa using h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩
          refine jinv_applyCredUpdate h₁ he (hrec ▸ hcap)
            (fun hb => absurd hb (by simp)) (fun hf _ hk => ?_) z hz
          obtain ⟨g, hg, hkey, hgr, hamt, -⟩ := h₁.mod.log_refund _
            (Auth.State.mem_log_of_forged_verified_eq_false hf hk) hk amt x rfl
          exact ⟨g, hg, hkey, hgr.trans hrec.symm, hamt⟩
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact ⟨h, rfl⟩

/-- Every oracle query of `jointOracle` preserves `JInv` and leaves `actPP` unchanged. -/
theorem jinv_oracle (cfg : Config K N M) (q : Query K N M) (st : JointState K N M)
    (h : JInv cfg st) :
    ∀ z ∈ (ProbComp.eval (cfg.jointOracle q st)).support,
      JInv cfg z.2 ∧ z.2.actPP = st.actPP := by
  cases q with
  | endorse q =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨resp, omuf'⟩, -, rfl⟩
    exact ⟨⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
      h.mod,
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
        h.redeem.issuances_eq⟩,
      spendLink_congr h.spend rfl rfl rfl rfl rfl rfl, h.corrupt⟩, rfl⟩
  | redeemIssue m req tok => exact jinv_redeemIssue h m req tok
  | challenge r s mt =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨resp, mod'⟩, auth'⟩, hs, rfl⟩
    exact ⟨jinv_of_modStep h (Config.mem_support_runMod_iff.mp hs)
      (by simp) (by simp) (by simp), rfl⟩
  | spend o p ctx pres imm => exact jinv_spend h o p ctx pres imm
  | deliver r x =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨resp, mod'⟩, auth'⟩, hs, rfl⟩
    exact ⟨jinv_of_modStep h (Config.mem_support_runMod_iff.mp hs)
      (by simp) (by simp) (by simp), rfl⟩
  | authorize r x amt =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨resp, mod'⟩, auth'⟩, hs, rfl⟩
    exact ⟨jinv_of_modStep h (Config.mem_support_runMod_iff.mp hs)
      (by simp) (by simp) (by simp), rfl⟩
  | finalize x ref => exact jinv_finalize h x ref
  | corruptRP r =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨k, mod'⟩, auth'⟩, hs, rfl⟩
    obtain ⟨-, rfl, rfl⟩ := Moderation.step_corrupt (Config.mem_support_runMod_iff.mp hs)
    refine ⟨⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
      h.mod.corrupt r,
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
        h.redeem.issuances_eq⟩,
      spendLink_congr h.spend rfl rfl rfl rfl rfl rfl, ?_⟩, rfl⟩
    refine ⟨by simp [Moderation.State.addCorrupted, h.corrupt.auth_corrupted_eq], fun r' => ?_⟩
    simp only [Moderation.State.addCorrupted, List.mem_cons, Finset.mem_insert,
      h.corrupt.mem_mod_corrupted_iff, or_assoc]
  | forge r v =>
    intro z hz; simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨resp, mod'⟩, auth'⟩, hs, rfl⟩
    exact ⟨jinv_of_modStep h (Config.mem_support_runMod_iff.mp hs)
      (by simp) (by simp) (by simp), rfl⟩
  | corruptModerator m =>
    intro z hz
    simp only [Config.jointOracle, runState_corruptRPList, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz
    obtain ⟨hmod', hcor', hpres, hupd⟩ := h.corrupt.corruptModerator h.mod m
    exact ⟨⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩, h.cred,
      hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
        h.redeem.issuances_eq⟩,
      spendLink_congr h.spend rfl rfl hpres hupd rfl rfl, hcor'⟩, rfl⟩

/-- Running any program over `jointOracle` from a state satisfying `JInv` preserves `JInv`. -/
theorem jinv_runState {α : Type} (cfg : Config K N M) (p : ProbOracleComp (Spec K N M) α)
    {st : JointState K N M} (h : JInv cfg st) :
    ∀ z ∈ (ProbComp.eval ((p.runState cfg.jointOracle).run st)).support, JInv cfg z.2 := by
  intro z hz
  rw [ProbOracleComp.eval_runState] at hz
  exact ProbOracleComp.runWith_invariant (fun q s => ProbComp.eval (cfg.jointOracle q s))
    (JInv cfg) (fun q s hs a s' hm => (jinv_oracle cfg q s hs (a, s') hm).1) p st h z.1 z.2 hz

/-- `JInv` holds on the joint state of every stage-0 snapshot produced by `Config.bindingPrep`. -/
theorem jinv_of_mem_support_bindingPrep (cfg : Config K N M) {σ₀ σ₁ : Type}
    (A : ComposedBinder cfg σ₀ σ₁) :
    ∀ snap ∈ (ProbComp.eval (cfg.bindingPrep A)).support, JInv cfg snap.state := by
  intro snap hsnap
  simp only [Config.bindingPrep] at hsnap
  supp_cases hsnap with ⟨⟨pub, st₀⟩, hst₀, ⟨⟨aux₀, oT⟩, st₁⟩, hst₁, rfl⟩
  exact jinv_runState cfg (A.choose pub) (jinv_init cfg (pub, st₀) hst₀) ((aux₀, oT), st₁) hst₁

/-- `JInv` holds on every reachable final state of `jointGame`. -/
theorem jinv_of_mem_support {β : Type} (cfg : Config K N M)
    (finish : β → JointState K N M → Bool) (A : Adversary K N M β) :
    ∀ z ∈ ((cfg.jointGame finish).law A).support, JInv cfg z.2 :=
  OracleGame.forall_mem_support_law (cfg.jointGame finish) (JInv cfg) (jinv_init cfg)
    (fun q s hs z hz => (jinv_oracle cfg q s hs z hz).1) A

/-- Folding Relying Party corruptions preserves `Moderation.ChallengeLogged`. -/
theorem foldl_corrupt_challengeLogged {K' : Carriers} {M' : ℕ}
    {D : Moderation.Deployment K'.KeyIdx (Fin M') K'.RP} (rs : List K'.RP)
    {s : ModMem K' M'} {a : AuthState K' M'} (h : Moderation.ChallengeLogged D s a) :
    Moderation.ChallengeLogged D (rs.foldl Moderation.State.addCorrupted s)
      (rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a) := by
  induction rs generalizing s a with
  | nil => exact h
  | cons _ _ ih => exact ih (h.of_challenges_eq rfl fun _ hx => hx)

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
private theorem challengeLogged_applyCredUpdate {cfg : Config K N M} {st : JointState K N M}
    (h : Moderation.ChallengeLogged cfg.deploy st.mod st.auth)
    (e : PresEntry K M) (amt : U16) (byRP : Bool) :
    ∀ z ∈ (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).support,
      Moderation.ChallengeLogged cfg.deploy z.2.mod z.2.auth := by
  intro z hz
  simp only [Config.applyCredUpdate] at hz
  cases hfc : findCachedIn st.updCache e.presentation amt with
  | some _ => simp only [hfc] at hz; supp_cases hz; exact h
  | none =>
    simp only [hfc] at hz
    split_ifs at hz
    · supp_cases hz; exact h
    · supp_cases hz with ⟨ou, -, hz⟩
      cases ou <;> supp_cases hz <;> exact h

/-- Every query of `jointOracle` preserves `Moderation.ChallengeLogged`. -/
theorem challengeLogged_jointOracle (cfg : Config K N M) (q : Query K N M)
    (st : JointState K N M) (h : Moderation.ChallengeLogged cfg.deploy st.mod st.auth) :
    ∀ z ∈ (ProbComp.eval (cfg.jointOracle q st)).support,
      Moderation.ChallengeLogged cfg.deploy z.2.mod z.2.auth := by
  intro z hz
  cases q with
  | endorse _ =>
    simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨_, _⟩, -, rfl⟩; exact h
  | redeemIssue m req tok =>
    simp only [Config.jointOracle] at hz
    cases hv : cfg.ihat.scheme.verifyRedeem
        (cfg.bind.params (cfg.policy m st.anchorPKs) (m, req)) tok with
    | none => rw [hv] at hz; supp_cases hz; exact h
    | some _ =>
      rw [hv] at hz
      dsimp only at hz
      split_ifs at hz
      · supp_cases hz; exact h
      · supp_cases hz with ⟨⟨oresp, _⟩, -, hz⟩
        cases oresp <;> supp_cases hz <;> exact h
  | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
    simp only [Config.jointOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, _⟩, hs, rfl⟩
    exact h.step (Config.mem_support_runMod_iff.mp hs)
  | spend o p ctx pres imm =>
    simp only [Config.jointOracle] at hz
    by_cases hpre : cfg.SpendPreOk o p
    · simp only [hpre, ↓reduceIte, Auth.verifyOracle] at hz
      supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
      rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
      have h₁ : Moderation.ChallengeLogged cfg.deploy st.mod
          (st.auth.verified ⟨cfg.deploy.keyOf o, .spend p, ctx⟩ ok) :=
        h.of_challenges_eq rfl fun _ hx => by simpa using hx
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₁
      | true =>
        simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨ores, _⟩, -, hz⟩
        rcases ores with _ | ⟨nf, _⟩
        · supp_cases hz; exact h₁
        · simp only [Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
          rcases ha₂ with ⟨_, -, ha₂⟩; cases ha₂
          have h₂ : Moderation.ChallengeLogged cfg.deploy
              (cfg.deploy.present st.mod ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false)
              ((st.auth.verified ⟨cfg.deploy.keyOf o, .spend p, ctx⟩ true).issued
                ⟨cfg.deploy.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩) :=
            h₁.of_challenges_eq rfl fun _ hx => List.mem_append_left _ hx
          cases imm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₂
          | true =>
            simp only [↓reduceIte] at hz
            supp_cases hz with ⟨⟨ou, st₂⟩, hu, rfl⟩
            exact challengeLogged_applyCredUpdate h₂ _ _ _ (ou, st₂) hu
    · simp only [hpre, ↓reduceIte] at hz; supp_cases hz; exact h
  | finalize x ref =>
    simp only [Config.jointOracle] at hz
    cases hf : findPresIn st.presTable x with
    | none => rw [hf] at hz; supp_cases hz; exact h
    | some e =>
      rw [hf] at hz
      rcases ref with _ | ⟨amt, t⟩
      · exact challengeLogged_applyCredUpdate h e _ false z hz
      · dsimp only at hz
        split_ifs at hz
        · simp only [Auth.verifyOracle] at hz
          supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
          rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
          have h₁ : Moderation.ChallengeLogged cfg.deploy st.mod
              (st.auth.verified ⟨cfg.deploy.keyOf e.presentation.origin, .refund amt x, t⟩ ok) :=
            h.of_challenges_eq rfl fun _ hx => by simpa using hx
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₁
          | true =>
            simp only [↓reduceIte] at hz
            exact challengeLogged_applyCredUpdate (st := { st with auth := _ }) h₁ e amt true z hz
        · supp_cases hz; exact h
  | corruptModerator m =>
    simp only [Config.jointOracle, runState_corruptRPList, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz
    exact foldl_corrupt_challengeLogged (cfg.rpsOf m) h

/-- `Moderation.ChallengeLogged` holds on every reachable final state of `jointGame` (kept separate
from `JInv` so `JInv`'s fields remain unchanged). -/
theorem challengeLogged_of_mem_support_joint {β : Type} (cfg : Config K N M)
    (finish : β → JointState K N M → Bool) (A : Adversary K N M β) :
    ∀ z ∈ ((cfg.jointGame finish).law A).support,
      Moderation.ChallengeLogged cfg.deploy z.2.mod z.2.auth := by
  refine OracleGame.forall_mem_support_law (cfg.jointGame finish)
    (fun st => Moderation.ChallengeLogged cfg.deploy st.mod st.auth) ?_
    (fun q s hs => challengeLogged_jointOracle cfg q s hs) A
  intro ps hps
  simp only [Config.jointGame, Config.jointInit] at hps
  supp_cases hps with ⟨pp, -, hps⟩
  simp only [Config.jointInitAt] at hps
  supp_cases hps with ⟨_, -, ⟨_, _⟩, -, ⟨_, _⟩, -, rfl⟩
  exact Moderation.ChallengeLogged.init _ _

end Preservation

/-! ### Cross-layer consequences of `JInv` -/

/-- If every accepted presentation at Moderator `m` has `maxTopUp = 0`
(`Moderation.State.ModNoTopUp m`), then `corruptPresentedTopUp` at `m` is `0`. -/
theorem JointState.corruptPresentedTopUp_eq_zero_of_modNoTopUp {K : Carriers} {N M : ℕ}
    [DecidableEq K.endorse.PK] [DecidableEq K.KeyIdx] (cfg : Config K N M)
    {st : JointState K N M} (m : Fin M) (hnt : st.mod.ModNoTopUp m) :
    st.corruptPresentedTopUp cfg m = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hpr₁, -⟩ := List.mem_filter.mp hpr
  obtain ⟨hpr₂, hm⟩ := List.mem_filter.mp hpr₁
  simp [hnt pr hpr₂ (of_decide_eq_true hm)]

namespace JInv

section Consequences

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]
  {cfg : Config K N M} {st : JointState K N M}

/-- Bridge to `MoleSpec.Corruption`: an uncorrupted authenticator key for `r` ensures
`r`'s Moderator and `r` itself are absent from `st.corruption`, while every Anchor in `Fin N` stays
uncorrupted (`st.corruption.anchors = ∅`). -/
theorem corruption_honest_of_key_not_corrupted (h : JInv cfg st) {r : K.RP}
    (hk : cfg.deploy.keyOf r ∉ st.auth.corrupted) :
    st.corruption.anchors = ∅ ∧
      cfg.deploy.moderatorOf (cfg.deploy.keyOf r) ∉ st.corruption.moderators ∧
      r ∉ st.corruption.relyingParties :=
  ⟨rfl, h.corrupt.honest_of_key_not_corrupted hk⟩

/-- Without an authenticator forgery, every session opened by an uncorrupted-key Relying Party is
backed by a recorded `PresEntry` whose origin shares `q.rp`'s key index, with matching receipt and
a verified Credential presentation matching its nullifier, spend amount and `spendChal` evaluated
at `e.presentation.origin` (not necessarily `q.rp` when keys are shared). -/
theorem session_backed_by_verified_pres (h : JInv cfg st) (hf : st.auth.forged = false)
    {q : Session K M} (hq : q ∈ st.mod.sessions)
    (hk : cfg.deploy.keyOf q.rp ∉ st.auth.corrupted) :
    ∃ e ∈ st.presTable, cfg.deploy.keyOf e.presentation.origin = cfg.deploy.keyOf q.rp ∧
      e.presentation.receipt = q.receipt ∧
      e.presentation.receipt.spent.params.moderator =
        cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) ∧
      (cfg.credCtx e.presentation.receipt.spent.params.moderator, q.receipt.spent.nf) ∈
        (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.seen ∧
      cfg.act.verify st.actPP
        (st.cred.inst e.presentation.receipt.spent.params.moderator).sk
        (cfg.credCtx e.presentation.receipt.spent.params.moderator)
        (cfg.spendChal e.presentation.origin q.receipt.spent.params q.receipt.spent.ctx)
        e.pres = some (q.receipt.spent.nf, q.receipt.spent.params.spend.val) := by
  classical
  obtain ⟨pr, hpr, hkey, hrec⟩ := h.mod.session_auth hf q hq hk
  have hpr' : pr ∈ st.presTable.map (·.presentation) := h.spend.presTable_map.symm ▸ hpr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpr'
  have hm : e.presentation.receipt.spent.params.moderator =
      cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) := by
    rw [← h.mod.presented_moderator _ hpr, hkey]
  have hseen : (cfg.credCtx e.presentation.receipt.spent.params.moderator, q.receipt.spent.nf) ∈
      (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.seen := by
    rw [← h.spend.used_iff_mem_seen]
    exact ⟨e.presentation, hpr, rfl, by rw [hrec]⟩
  have hver := h.spend.pres_verified e he
  dsimp only at hver
  refine ⟨e, he, hkey, hrec, hm, hseen, ?_⟩
  rw [hrec] at hver ⊢
  exact hver

/-- Under `FIX_SPEND_NONCE` and origin binding, and without an authenticator forgery, distinct
sessions of uncorrupted-key Relying Parties of `m` carry distinct receipts, so their total spend
is at most the spend of `m`'s accepted presentations under uncorrupted keys. -/
theorem honestRpSpend_le_honestPresented [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hf : st.auth.forged = false) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) :
    st.honestRpSpend cfg m ≤
      ((st.honestPresented cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum := by
  have hnd_sess : (st.honestSessions cfg m).Nodup :=
    ((h.mod.session_nonce hn).of_map _).filter _
  have hnd_rec : ((st.honestSessions cfg m).map fun q => q.receipt).Nodup := by
    refine hnd_sess.map_on fun q₁ hq₁ q₂ hq₂ hrec => ?_
    obtain ⟨hm₁, hpred₁⟩ := List.mem_filter.mp hq₁
    obtain ⟨hm₂, hpred₂⟩ := List.mem_filter.mp hq₂
    obtain ⟨-, hk₁⟩ := of_decide_eq_true hpred₁
    obtain ⟨-, hk₂⟩ := of_decide_eq_true hpred₂
    have hrp : q₁.rp = q₂.rp := by
      by_contra hne
      have hsh : Moderation.SharedReceipt cfg.deploy st.mod st.auth :=
        ⟨q₁, hm₁, q₂, hm₂, hne, congrArg Moderation.Receipt.spent hrec, hk₁, hk₂⟩
      exact horig.elim (fun ho => h.mod.not_sharedReceipt_of_origin ho hsh)
        (fun hinj => h.mod.not_sharedReceipt_of_injective hf hinj hsh)
    cases q₁; cases q₂; cases hrp; cases hrec; rfl
  have hle := sum_map_le_of_nodup_map (f := fun q : Session K M => q.receipt)
    (w := fun q => q.receipt.spent.params.spend.val)
    (B := fun x : Receipt K M => x.spent.params.spend.val)
    (m := (st.honestPresented cfg m).map fun pr => pr.receipt)
    hnd_rec (fun q hq => by
      obtain ⟨hqm, hpred⟩ := List.mem_filter.mp hq
      obtain ⟨hmod, hk⟩ := of_decide_eq_true hpred
      obtain ⟨pr, hpr, hkey, hrec⟩ := h.mod.session_auth hf q hqm hk
      refine List.mem_map.mpr ⟨pr, ?_, hrec⟩
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpr, decide_eq_true ?_⟩,
        decide_eq_true (hkey ▸ hk)⟩
      rw [← h.mod.presented_moderator pr hpr, hkey, hmod])
    (fun _ _ => le_rfl)
  simpa only [JointState.honestRpSpend, List.map_map, Function.comp_def] using hle

/-- Under `FIX_ZERO_DEFAULT` and without an authenticator forgery, the total refund issued by `m`
for presentations under uncorrupted keys is at most the total refund granted by uncorrupted-key
Relying Parties of `m`. -/
theorem honestUpdatedRefund_le_honestRpRefunds [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hf : st.auth.forged = false) (hz : cfg.deploy.fixes.zeroDefault = true) :
    ((st.honestUpdates cfg m).map fun u => u.amount.val).sum ≤ st.honestRpRefunds cfg m := by
  let us := st.honestUpdates cfg m
  let byRp := us.filter fun u => u.byRP
  let notRp := us.filter fun u => !u.byRP
  have hsplit := sum_filter_add_not (fun u : Update K M => u.byRP) (fun u => u.amount.val) us
  have hzero : (notRp.map fun u => u.amount.val).sum = 0 := by
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hu₁, hnb⟩ := List.mem_filter.mp hu
    obtain ⟨hu₂, -⟩ := List.mem_filter.mp hu₁
    obtain ⟨hu₃, -⟩ := List.mem_filter.mp hu₂
    have hb : u.byRP = false := by simpa using hnb
    rw [h.mod.update_default u hu₃ hb]
    simp [Moderation.Deployment.defaultRefund, hz]
  have hnd_u : byRp.Nodup := (((h.mod.update_nodup.of_map _).filter _).filter _).filter _
  have hnd_f : (byRp.map fun u => (u.presentation.receipt, u.amount)).Nodup := by
    refine hnd_u.map_on fun u₁ h₁ u₂ h₂ heq => ?_
    have hu₁ := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h₁).1).1).1
    have hu₂ := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h₂).1).1).1
    obtain ⟨hrec, hamt⟩ := Prod.mk.inj heq
    have hpr : u₁.presentation = u₂.presentation :=
      List.inj_on_of_nodup_map h.mod.presented_nodup
        (h.mod.update_presented u₁ hu₁) (h.mod.update_presented u₂ hu₂) (by rw [hrec])
    exact List.inj_on_of_nodup_map h.mod.update_nodup hu₁ hu₂ (Prod.ext hpr hamt)
  have hle := sum_map_le_of_nodup_map
    (f := fun u : Update K M => (u.presentation.receipt, u.amount))
    (w := fun u => u.amount.val)
    (B := fun x : Receipt K M × U16 => x.2.val)
    (m := (st.honestGrants cfg m).map fun g => (g.receipt, g.amount))
    hnd_f (fun u hu => by
      obtain ⟨h₁, hb⟩ := List.mem_filter.mp hu
      obtain ⟨h₂, hk⟩ := List.mem_filter.mp h₁
      obtain ⟨h₃, hm⟩ := List.mem_filter.mp h₂
      have hk' := of_decide_eq_true hk
      have hm' := of_decide_eq_true hm
      obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.mod.update_auth hf u h₃ hb hk'
      refine List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨?_, hkey ▸ hk'⟩⟩,
        Prod.ext hrec hamt⟩
      rw [hkey, h.mod.presented_moderator _ (h.mod.update_presented u h₃), hm'])
    (fun _ _ => le_rfl)
  simp only [List.map_map, Function.comp_def] at hle
  change (us.map fun u => u.amount.val).sum ≤ st.honestRpRefunds cfg m
  change (byRp.map fun u => u.amount.val).sum + (notRp.map fun u => u.amount.val).sum = _ at hsplit
  rw [hzero, Nat.add_zero] at hsplit
  exact hsplit.symm.le.trans hle

/-- Under `FIX_ONE_UPDATE`, refunds issued by `m` for presentations under corrupted keys do not
exceed the sum of `spend + maxTopUp` of those presentations (from `Moderation.Deployment.CapOk`,
`amount.val ≤ spend.val + maxTopUp.val`). -/
theorem corrupt_refund_le_spend_add_topUp [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hone : cfg.deploy.fixes.oneUpdate = true) :
    st.corruptUpdatedRefund cfg m ≤
      st.corruptPresentedSpend cfg m + st.corruptPresentedTopUp cfg m := by
  have hnd : ((st.corruptUpdates cfg m).map fun u => u.presentation).Nodup := by
    have hsub : (st.corruptUpdates cfg m).Sublist st.mod.updates :=
      (List.filter_sublist).trans List.filter_sublist
    exact (hsub.map _).nodup (h.mod.update_one hone)
  have hle : st.corruptUpdatedRefund cfg m ≤
      ((st.corruptPresented cfg m).map fun pr =>
        pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val).sum :=
    sum_map_le_of_nodup_map hnd (fun u hu => by
      obtain ⟨h₁, hk⟩ := List.mem_filter.mp hu
      obtain ⟨h₂, hm⟩ := List.mem_filter.mp h₁
      exact List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨h.mod.update_presented u h₂, hm⟩, hk⟩)
      (fun u hu => h.mod.update_cap u (List.mem_filter.mp (List.mem_filter.mp hu).1).1)
  rwa [sum_map_add] at hle

/-- If Moderator `m`'s `maxAllowedTopUp` policy forbids net top-ups for every origin, then
`corruptPresentedTopUp` at `m` is `0`. -/
theorem corruptPresentedTopUp_eq_zero_of_maxAllowedTopUp [DecidableEq K.KeyIdx]
    (h : JInv cfg st) (m : Fin M) (htop : ∀ r, cfg.maxAllowedTopUp m r = 0) :
    st.corruptPresentedTopUp cfg m = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hpr₁, -⟩ := List.mem_filter.mp hpr
  obtain ⟨hpr₂, hm⟩ := List.mem_filter.mp hpr₁
  have hle : pr.receipt.spent.params.maxTopUp.val ≤
      (cfg.maxAllowedTopUp pr.receipt.spent.params.moderator pr.origin).val :=
    h.spend.presented_topUp pr hpr₂
  rw [of_decide_eq_true hm, htop pr.origin] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- **Core three-layer accounting (independent of `CapOk`).** When `m` has accepted at most `B`
Endorsement redemptions, and absent Credential conservation failure and authenticator forgery,
honest-RP spend plus corrupted-key presentation spend at `m` is at most `(initBal m).val * B` plus
honest-RP authorized refunds plus corrupted-key issued refunds. -/
theorem rp_spend_add_corrupt_le [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (hf : st.auth.forged = false)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B) :
    st.honestRpSpend cfg m + st.corruptPresentedSpend cfg m ≤
      (cfg.initBal m).val * B + st.honestRpRefunds cfg m + st.corruptUpdatedRefund cfg m := by
  have hpsplit : ((st.honestPresented cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum +
      st.corruptPresentedSpend cfg m =
      ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum := by
    have hs := sum_filter_add_not
      (fun pr : Presentation K M => decide (cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted))
      (fun pr => pr.receipt.spent.params.spend.val) (st.presentedAt m)
    simpa [JointState.honestPresented, JointState.corruptPresented,
      JointState.corruptPresentedSpend] using hs
  have husplit : ((st.honestUpdates cfg m).map fun u => u.amount.val).sum +
      st.corruptUpdatedRefund cfg m =
      ((st.updatesAt m).map fun u => u.amount.val).sum := by
    have hs := sum_filter_add_not
      (fun u : Update K M => decide (cfg.deploy.keyOf u.presentation.origin ∉ st.auth.corrupted))
      (fun u => u.amount.val) (st.updatesAt m)
    simpa [JointState.honestUpdates, JointState.corruptUpdates,
      JointState.corruptUpdatedRefund] using hs
  have h1 := h.honestRpSpend_le_honestPresented m hf hn horig
  have h2 := h.honestUpdatedRefund_le_honestRpRefunds m hf hz
  have h3 := (h.redeem.granted_le_of_accepted_le m hend).2
  have h4 : (st.cred.inst m).ledger.spent (cfg.credCtx m) ≤
      (st.cred.inst m).ledger.granted (cfg.credCtx m) +
        (st.cred.inst m).ledger.refunded (cfg.credCtx m) := hcons
  rw [h.spend.spent_eq m, h.spend.refunded_eq m] at h4
  omega

/-- **End-to-end deterministic spend cap (with corrupted Relying Parties allowed at `m`).** Under
`FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`, `FIX_SPEND_NONCE` and origin binding, when `m` has accepted
at most `B` Endorsement redemptions, `corrupt_refund_le_spend_add_topUp` cancels corrupted-key
spend and leaves at most `corruptPresentedTopUp` net credits from corrupted-key Relying Parties
(matching `Moderation.Deployment.CapOk`'s `amount.val ≤ spend.val + maxTopUp.val`). -/
theorem honest_rp_spend_le [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (hf : st.auth.forged = false)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B) :
    st.honestRpSpend cfg m ≤
      (cfg.initBal m).val * B + st.honestRpRefunds cfg m + st.corruptPresentedTopUp cfg m := by
  have h1 := h.rp_spend_add_corrupt_le m hz hn horig hf hcons hend
  have h2 := h.corrupt_refund_le_spend_add_topUp m hone
  omega

/-- No-top-up specialization of `honest_rp_spend_le`: when Moderator `m` enforces
`maxAllowedTopUp m r = 0` for every origin `r`, corrupted-key Relying Parties cannot inject net
new credits, so `honestRpSpend ≤ (initBal m).val * B + honestRpRefunds`. -/
theorem honest_rp_spend_le_of_noTopUp [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (htop : ∀ r, cfg.maxAllowedTopUp m r = 0)
    (hf : st.auth.forged = false)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B) :
    st.honestRpSpend cfg m ≤ (cfg.initBal m).val * B + st.honestRpRefunds cfg m := by
  have hle := h.honest_rp_spend_le m hz hone hn horig hf hcons hend
  rwa [h.corruptPresentedTopUp_eq_zero_of_maxAllowedTopUp m htop, Nat.add_zero] at hle

/-- **End-to-end deterministic spend cap when all Relying Parties of `m` are honest** (does not
use `CapOk`, so there is no `corruptPresentedTopUp` term). -/
theorem rp_spend_le_of_all_rps_honest (h : JInv cfg st) (m : Fin M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (hf : st.auth.forged = false)
    (hm : m ∉ st.cred.corrupted)
    (hrps : ∀ r ∈ cfg.rpsOf m, r ∉ st.directCorruptRPs)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B) :
    st.rpSpend cfg m ≤ (cfg.initBal m).val * B + st.rpRefunds cfg m := by
  classical
  have hkey : ∀ r, cfg.deploy.moderatorOf (cfg.deploy.keyOf r) = m →
      cfg.deploy.keyOf r ∉ st.auth.corrupted := fun r hrm =>
    h.corrupt.key_not_corrupted_of_honest hm hrm fun r' hr' =>
      hrps r' ((cfg.mem_rpsOf m r').mpr (hr' ▸ hrm))
  have hsess : st.honestSessions cfg m = st.sessionsAt cfg m := by
    refine List.filter_congr fun q _ => ?_
    simp only [decide_eq_decide]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hkey q.rp hx⟩⟩
  have hgr : st.honestGrants cfg m = st.grantsAt cfg m := by
    refine List.filter_congr fun g _ => ?_
    simp only [decide_eq_decide]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hkey g.rp hx⟩⟩
  have hcu : st.corruptUpdates cfg m = [] := by
    refine List.filter_eq_nil_iff.mpr fun u hu => ?_
    obtain ⟨hum, hmod⟩ := List.mem_filter.mp hu
    have hrm : cfg.deploy.moderatorOf (cfg.deploy.keyOf u.presentation.origin) = m :=
      (h.mod.presented_moderator _ (h.mod.update_presented u hum)).trans (of_decide_eq_true hmod)
    simp [hkey _ hrm]
  have h1 := h.rp_spend_add_corrupt_le m hz hn horig hf hcons hend
  simp only [JointState.honestRpSpend, JointState.honestRpRefunds,
    JointState.corruptUpdatedRefund, hsess, hgr, hcu, List.map_nil, List.sum_nil,
    Nat.add_zero] at h1
  exact (Nat.le_add_right _ _).trans h1

/-- Binary-standing specialization of `honest_rp_spend_le`: when `initBal m = 1` and every
honest-key grant at `m` is at most `1`, the number of positive-spend sessions at uncorrupted-key
Relying Parties of `m` is at most `B + honestOkGrants + corruptPresentedTopUp`. -/
theorem honest_pos_sessions_le_binary [DecidableEq K.KeyIdx] (h : JInv cfg st) (m : Fin M)
    (hinit : cfg.initBal m = Standing.ok.toBalance)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (hf : st.auth.forged = false)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B)
    (hbin : ∀ g ∈ st.honestGrants cfg m, g.amount.val ≤ 1) :
    st.honestPosSessions cfg m ≤ B + st.honestOkGrants cfg m + st.corruptPresentedTopUp cfg m := by
  have h1 := countP_le_sum_of_one_le
    (fun q : Session K M => q.receipt.spent.params.spend.val) (st.honestSessions cfg m)
  have h2 := h.honest_rp_spend_le m hz hone hn horig hf hcons hend
  have h3 := sum_le_countP_eq_one (fun g : Grant K M => g.amount) (st.honestGrants cfg m) hbin
  simp only [hinit, Standing.val_toBalance_ok, one_mul] at h2
  exact h1.trans (h2.trans (Nat.add_le_add_right (Nat.add_le_add_left h3 B) _))

/-- Under `FIX_ZERO_DEFAULT` and without a forgery, if every grant under `pr.origin`'s key for
`pr.receipt` is zero (or none exists), every cached update issued for `pr` carries refund `0`. -/
theorem revoked_update_zero_of_all_zero (h : JInv cfg st) (hf : st.auth.forged = false)
    (hz : cfg.deploy.fixes.zeroDefault = true) {pr : Presentation K M}
    (hk : cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted)
    (hall : ∀ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf pr.origin →
      g.receipt = pr.receipt → g.amount = 0)
    {u : Update K M} {upd : K.cred.Upd} (hu : (u, upd) ∈ st.updCache)
    (hup : u.presentation = pr) : u.amount = 0 := by
  have hum : u ∈ st.mod.updates := h.spend.updCache_map ▸ List.mem_map_of_mem (f := Prod.fst) hu
  cases hb : u.byRP with
  | false =>
    rw [h.mod.update_default u hum hb]
    simp [Moderation.Deployment.defaultRefund, hz]
  | true =>
    obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.mod.update_auth hf u hum hb (hup ▸ hk)
    exact hamt.symm.trans (hall g hg (hup ▸ hkey) (hup ▸ hrec))

/-- **Strict single-RP revocation.** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE` and origin
binding, and without a forgery, once a Relying Party sharing `pr.origin`'s key grants refund `0`
for `pr.receipt`, that grant is unique, so every cached update issued for `pr` carries refund
`0`. -/
theorem revoked_update_zero_of_nonce (h : JInv cfg st) (hf : st.auth.forged = false)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) {pr : Presentation K M}
    (hk : cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted)
    {g₀ : Grant K M} (hg₀ : g₀ ∈ st.mod.grants)
    (hk₀ : cfg.deploy.keyOf g₀.rp = cfg.deploy.keyOf pr.origin)
    (hr₀ : g₀.receipt = pr.receipt) (ha₀ : g₀.amount = 0)
    {u : Update K M} {upd : K.cred.Upd} (hu : (u, upd) ∈ st.updCache)
    (hup : u.presentation = pr) : u.amount = 0 := by
  classical
  exact h.revoked_update_zero_of_all_zero hf hz hk (fun g hg hkg hrg => by
    rw [h.mod.grant_unique hn horig hg hg₀ (hkg.trans hk₀.symm) (hrg.trans hr₀.symm), ha₀])
    hu hup

/-- **Zero-refund update yields a balance-zero replacement on a full-balance spend.** If `cfg.act`
is correct and a cached update `(u, upd)` has `u.amount = 0` for an entry `e` whose wire
presentation `e.pres` came from a valid honest Credential `cred` spending its entire balance
`p.spend = act.balance cred` (for example, `Standing.ok` with `spend = 1`), then finalizing `upd`
produces a valid replacement Credential of balance `0`. -/
theorem revoked_replacement_balance_zero (h : JInv cfg st)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) {e : PresEntry K M} (he : e ∈ st.presTable)
    {u : Update K M} {upd : K.cred.Upd} (hu : (u, upd) ∈ st.updCache)
    (hup : u.presentation = e.presentation) (hzero : u.amount = 0)
    {pk : K.cred.PK} {cred : K.cred.Cred} {ps : K.cred.PresState} {chal : K.cred.Chal}
    (hv : Valid st.actPP pk
      (st.cred.inst e.presentation.receipt.spent.params.moderator).sk
      (cfg.credCtx e.presentation.receipt.spent.params.moderator) cred)
    (hfull : e.presentation.receipt.spent.params.spend = cfg.act.balance cred)
    (hpres : some (ps, e.pres) ∈ (ProbComp.eval (cfg.act.present st.actPP pk
      (cfg.credCtx e.presentation.receipt.spent.params.moderator) chal cred
      e.presentation.receipt.spent.params.spend.val)).support) :
    ∃ cred', cfg.act.finalizeUpdate st.actPP pk
        (cfg.credCtx e.presentation.receipt.spent.params.moderator) ps upd = some cred' ∧
      Valid st.actPP pk (st.cred.inst e.presentation.receipt.spent.params.moderator).sk
        (cfg.credCtx e.presentation.receipt.spent.params.moderator) cred' ∧
      cfg.act.balance cred' = 0 := by
  obtain ⟨e', he', he'p, hsup⟩ := h.spend.updCache_support (u, upd) hu
  have hnd : (st.presTable.map (·.presentation)).Nodup := by
    rw [h.spend.presTable_map]; exact h.mod.presented_nodup.of_map _
  have hee : e' = e := List.inj_on_of_nodup_map hnd he' he (he'p.trans hup)
  subst hee
  have hbal : (cfg.act.balance cred).update e'.presentation.receipt.spent.params.spend.val 0 =
      some (0 : U16) := by
    rw [Balance.update_eq_some_iff, hfull]
    exact ⟨le_rfl, by simp, by simp⟩
  rw [hzero] at hsup
  obtain ⟨upd', cred', hsome, -, hfin, hv', hbc⟩ := hact.update hv hpres hbal hsup
  cases Option.some.inj hsome
  exact ⟨cred', hfin, hv', hbc⟩

end Consequences

end JInv

end MoleSpec.Composed
