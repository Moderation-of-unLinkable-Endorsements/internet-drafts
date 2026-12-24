module

public import MoleSpec.Composed.Reductions
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# The composed protocol: end-to-end security theorems

Combining the joint invariants (`MoleSpec.Composed.Invariant` and `MoleSpec.Composed.RevInvariant`)
with the explicit single-layer (scheme-level) reductions (`MoleSpec.Composed.Reductions`) yields the
end-to-end security theorems of the three-layer MOLE protocol. Every bound is stated as a real
probability `Pr[...]` against explicit single-layer (scheme-level) advantages, accompanied by
explicit query-count upper bounds (and `ihatAdv` output-length upper bounds) in
`MoleSpec.Composed.Reductions`; see `MoleSpec.Composed.Discharge` for primitive-level discharge of
`VOLE-IHAT` and `VOLE-ACT`.

## Headline results

* **End-to-end rate limiting and spend cap:**
  * `e2e_rate_limit_u16`: at any uncorrupted Moderator `m` with an honest, well-formed Endorsement
    policy, even when other Moderators and *other* Relying Parties of `m` are adaptively
    corrupted, total spend across sessions of uncorrupted-key Relying Parties of `m` satisfies
    `honestRpSpend ≤ initBal * L * anchorGrants + honestRpRefunds + corruptPresentedTopUp` except
    with probability at most
    `ihatOneMoreAdv (ihatAdv m A) + actConservationAdv (actAdv m A) + auth.ufAdv (authAdv A)`.
    Because `Moderation.Deployment.CapOk` permits `amount.val ≤ spend.val + maxTopUp.val`, each
    accepted presentation under a corrupted key can add up to `maxTopUp` net credits, tracked by
    `corruptPresentedTopUp`.
  * `e2e_rate_limit_u16_noTopUp` and `e2e_rate_limit_u16_of_modNoTopUp`: drop
    `corruptPresentedTopUp` either when Moderator `m` enforces `∀ r, cfg.maxAllowedTopUp m r = 0`
    in `Config.SpendPreOk` or on the event `st.mod.ModNoTopUp m`.
  * `e2e_rate_limit_u16_of_policy` and `e2e_rate_limit_u16_of_policy_injective`: remove
    `PolicyHonest` from the event when it holds on all `keyGen`-supported (respectively, injective
    `keyGen`-supported) Anchor public-key vectors.
  * `e2e_rate_limit_u16_all_honest_rps`: when no Relying Party of `m` is directly corrupted,
    unfiltered `rpSpend ≤ initBal * L * anchorGrants + rpRefunds` holds with the same bound and
    without relying on `CapOk` (so there is no `corruptPresentedTopUp` term).
  * `e2e_rate_limit_u16_any`: simultaneous/adaptive bound over all `m : Fin M` (summing the
    Endorsement and Credential terms over `m`, with a single `auth.ufAdv` term, and including
    `corruptPresentedTopUp`).
  * `e2e_rate_limit_u16_no_refunds` and `e2e_rate_limit_u16_no_refunds_noTopUp`: when every
    honest-key grant at `m` is `0`, `honestRpSpend ≤ initBal * L * anchorGrants +
    corruptPresentedTopUp` (and without `corruptPresentedTopUp` when `maxAllowedTopUp m = 0`).
  * `e2e_rate_limit_binary` and `e2e_rate_limit_binary_noTopUp`: binary `Standing`
    (`initBal m = Standing.ok.toBalance = 1`) corollaries; when every honest-key grant `g` at `m`
    satisfies `g.amount.val ≤ 1`, positive-spend sessions at uncorrupted-key Relying Parties of `m`
    are at most `L * anchorGrants + honestOkGrants + corruptPresentedTopUp` (dropping
    `corruptPresentedTopUp` when `maxAllowedTopUp m = 0`).
  * `e2e_rate_limit_u16_role_split`: splits `auth.ufAdv` into `ufRoleAdv` (which excludes only
    exact-tag cross-role replays, still against an all-role oracle) plus `roleSepAdv`.
  * `e2e_S1`, `e2e_S2`, `e2e_S4`: per-layer Endorsement zero-grant unforgeability, bounded
    multishow, and Credential conservation lifted into `jointGame`. Note that `e2e_S1` and `e2e_S2`
    do not require `m` to be uncorrupted: they hold on the oracle-enforced `redeemIssue` ledger
    even after `corruptModerator m` (whereas a real-world corrupted Moderator need not check
    Endorsements or enforce its own ledger).
* **End-to-end issuance and origin binding:**
  * `e2e_S3a`, `e2e_S3b` (and `e2e_S3a_ideal`, `e2e_S3b_ideal`): in `Config.bindingExp`, after
    `jointInit` samples the live deployment keys and stage-0 `A.choose` selects a target `T` (with
    abortable `choose` and `issue`), `Query.redeemIssue` cannot accept a redemption under a
    `WellFormed` Moderator policy with the target's nullifier and a different `IssueReq` (`S3a`) or
    at a different Moderator (`S3b`), bounded by the expectation (`tsum`, summable by
    `summable_binding_bound` / `summable_binding_ideal_bound`) over `cfg.bindingPrep A` of
    `ihatMalleateAdv + crAdv` (or `ihatMalleateAdv`) for `cfg.bindingRedAt`. Each snapshot `snap`
    is embedded as non-uniform advice in `bindingRedAt`; inherits `Endorsement.Binding`'s
    single-target, single-show, same-nullifier, stored-issuer-index scope.
  * `e2e_spend_context`, `e2e_S7`, `e2e_S7_payload`, `e2e_S7_cred`, `e2e_S7_origin`: spend-context
    authenticity, tag-exact receipt authenticity (`ufAdv`), payload-level receipt authenticity
    (`eufAdv`), verified-Credential backing up to a key-sharing origin (with unconstrained
    `Config.spendChal`), and exact-origin attribution under `cfg.OriginBound` (`FIX_ORIGIN` or
    injective `keyOf`).
  * `e2e_S9`, `e2e_S9_eq_zero`: cross-Relying-Party receipt binding under `FIX_ORIGIN` (bound `0`)
    or injective `keyOf` (bound `ufAdv`).
* **Single-use, replay and end-to-end revocation enforcement:**
  * `e2e_S5`: no Moderator's oracle-enforced ledger reuses an Endorsement nullifier, a Credential
    `(ctx, nf)` pair, or a Moderation nullifier (probability `0`; `corruptModerator` leaks keys
    without bypassing the modeled oracle's ledger, whereas a real-world corrupted Moderator need
    not enforce its own store).
  * `e2e_S8`, `e2e_S8_nullifier`: under `FIX_SPEND_NONCE`, no Relying Party's oracle-enforced
    state opens two sessions on the same receipt body (probability `0`; after `corruptRP r`, a
    real-world corrupted Relying Party need not enforce `spendNonce`), and no uncorrupted-key
    Relying Party opens two sessions carrying the same nullifier except with probability at most
    `auth.eufAdv (authAdv A)`.
  * `e2e_S10`, `e2e_S10_nonce`, `e2e_S10b`: refund enforcement and refund-context authenticity in
    `jointGame` (both under `FIX_ZERO_DEFAULT + FIX_ONE_UPDATE` and under
    `FIX_ZERO_DEFAULT + FIX_SPEND_NONCE + OriginBound`).
  * `e2e_S10_revoke` (under `FIX_ZERO_DEFAULT + FIX_SPEND_NONCE + OriginBound`) and
    `e2e_S10_revoke_all_zero` (under `FIX_ZERO_DEFAULT`, when every grant is `0`): in `jointGame`,
    once an uncorrupted-key Relying Party revokes a receipt (granting `0`), every cached Credential
    update issued for that receipt carries refund `0` (so on a full-balance spend,
    `JInv.revoked_replacement_balance_zero` yields a balance-`0` replacement Credential).
  * `e2e_S6_mod`, `e2e_S6`, `e2e_S6_any`, `e2e_S6_cover`: in `revGame` (a **separate** game from
    `jointGame`; no single theorem yet composes `authorize r x 0 → finalize` in `jointGame` with
    `e2e_S6` in `revGame`), even after leaking every honest Client's Credential via `reveal`, no
    uncorrupted-key Relying Party of an uncorrupted Moderator `m` opens a positive-spend session
    whose nullifier satisfies `Credential.SpendsRevoked` against `m`'s *final* `notes` in
    `credCtx m` (at least one honest note in `credCtx m` has that nullifier and *all* such notes
    have balance `0`, excluding nullifier collisions with positive-balance honest notes rather than
    adding a birthday term), except with probability at most
    `actHonestZeroForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`.
    `e2e_S6_cover` covers fresh-nullifier or overspending sessions (`¬ Covered` in `credCtx m`).
    Because `RevQuery.honestSpend` takes `refund` directly from the adversary (settling atomically
    via `Credential.honestOracle`), `e2e_S6*` require none of `Moderation.Fixes` and do not
    themselves enforce `authorize r x 0 → refund = 0`; `RevQuery.finalize` exercises `.refund` tag
    verification and records `mod.updates` without calling `act.update`; `RevQuery.endorse` is
    decoupled from `honestIssue`; and `revGame` inherits `Credential.HonestQuery`'s scope (no raw
    malicious issuance, no update returned on `submitSpend`, atomic `honestSpend` settlement).
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal ENNReal

/-! ### Small union-bound helpers on `OracleGame` -/

private theorem pr_game_eq_zero {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, G.finish z.1 z.2 = false) : Pr[G.run A] = 0 := by
  rw [OracleGame.eval_run_true_eq_zero G A h, ENNReal.toReal_zero]

private theorem pr_game_le_one {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true → g z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤ Pr[(G.withFinish g).run A] :=
  pr_le_of_eval_le (OracleGame.eval_run_true_le_of_imp G f g A h)

private theorem pr_game_le_two {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g₁ g₂ : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤ Pr[(G.withFinish g₁).run A] + Pr[(G.withFinish g₂).run A] := by
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset Bool)
    (OracleGame.eval_run_true_le_sum Finset.univ G f (fun b => if b then g₁ else g₂) A
      fun z hz hf => by
        rcases h z hz hf with h1 | h2
        · exact ⟨true, Finset.mem_univ _, h1⟩
        · exact ⟨false, Finset.mem_univ _, h2⟩)
  simpa [Fintype.sum_bool] using hsum

private theorem pr_game_le_three {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g₁ g₂ g₃ : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true ∨ g₃ z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤
      Pr[(G.withFinish g₁).run A] + Pr[(G.withFinish g₂).run A] +
        Pr[(G.withFinish g₃).run A] := by
  refine (pr_game_le_two G f (fun o s => g₁ o s || g₂ o s) g₃ A fun z hz hf => ?_).trans ?_
  · rcases h z hz hf with h1 | h2 | h3
    · exact Or.inl (by simp [h1])
    · exact Or.inl (by simp [h2])
    · exact Or.inr h3
  · exact add_le_add_left (pr_game_le_two G _ g₁ g₂ A fun _ _ hb => by simpa using hb) _

/-! ### Violation predicates on `JointState` -/

section Violations

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- End-to-end 16-bit rate-limit violation at Moderator `m`: `m` is uncorrupted, its Endorsement
policy is well formed and trusts only honest Anchors, and total spend across sessions of
uncorrupted-key Relying Parties of `m` exceeds
`initBal * L * anchorGrants + honestRpRefunds + corruptPresentedTopUp` (accounting for net top-ups
permitted to corrupted-key Relying Parties by `Moderation.Deployment.CapOk`). -/
def RateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.honestRpRefunds cfg m +
      st.corruptPresentedTopUp cfg m < st.honestRpSpend cfg m

/-- Decidability of `RateLimitViolation`. -/
instance [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Decidable (RateLimitViolation cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- No-top-up end-to-end 16-bit rate-limit violation at Moderator `m`: like `RateLimitViolation`,
but without the `corruptPresentedTopUp` allowance (used when `maxAllowedTopUp m = 0` or under
`Moderation.State.ModNoTopUp m`). -/
def NoTopUpRateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.honestRpRefunds cfg m <
      st.honestRpSpend cfg m

/-- Decidability of `NoTopUpRateLimitViolation`. -/
instance [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Decidable (NoTopUpRateLimitViolation cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Unfiltered rate-limit violation at Moderator `m` when neither `m` nor any of `m`'s Relying
Parties was corrupted. -/
def AllHonestRateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ (∀ r ∈ cfg.rpsOf m, r ∉ st.directCorruptRPs) ∧
    cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.rpRefunds cfg m <
      st.rpSpend cfg m

/-- Decidability of `AllHonestRateLimitViolation`. -/
instance [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Decidable (AllHonestRateLimitViolation cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ (∀ r ∈ cfg.rpsOf m, _) ∧ _ ∧ _))

/-- Binary-standing rate-limit violation at Moderator `m`: every honest-key grant at `m` is at
most `1` (`Standing.blocked` or `Standing.ok`), yet the number of positive-spend sessions at
uncorrupted-key Relying Parties of `m` exceeds
`L * anchorGrants + honestOkGrants + corruptPresentedTopUp` (accounting for net top-ups permitted
to corrupted-key Relying Parties by `Moderation.Deployment.CapOk`). -/
def BinaryRateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (∀ g ∈ st.honestGrants cfg m, g.amount.val ≤ 1) ∧
    st.showLimit cfg m * st.anchorGrants cfg m + st.honestOkGrants cfg m +
      st.corruptPresentedTopUp cfg m < st.honestPosSessions cfg m

/-- Decidability of `BinaryRateLimitViolation`. -/
instance [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Decidable (BinaryRateLimitViolation cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (∀ g ∈ st.honestGrants cfg m, _) ∧ _))

/-- Three-layer nullifier reuse (`S5`): some Moderator accepted a duplicate Endorsement nullifier,
a duplicate Credential `(ctx, nf)` pair, or a duplicate Moderation `(moderator, nf)` pair. -/
def AnyNullifierReuse (st : JointState K N M) : Prop :=
  Moderation.NullifierReuse st.mod ∨
    (∃ m : Fin M, ¬(st.cred.inst m).ledger.seen.Nodup) ∨
    (∃ m : Fin M, ¬(st.endLedger m).spent.Nodup)

/-- Decidability of `AnyNullifierReuse`. -/
instance (st : JointState K N M) : Decidable (AnyNullifierReuse st) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- An uncorrupted-key Relying Party `q.rp` opened a session that is not backed by a recorded,
verified Credential presentation at its own Moderator for some origin `e.presentation.origin`
sharing `q.rp`'s key index (not necessarily `q.rp` itself; see `UnbackedOriginSession`), with
matching receipt, nullifier, spend amount, and `cfg.spendChal` evaluated at `e.presentation.origin`.
Note that `Config.spendChal` is unconstrained (no injectivity or collision-resistance assumption
is imposed, and no Credential-level challenge-binding theorem is proved here). -/
def UnbackedCredSession (cfg : Config K N M) (st : JointState K N M) : Prop :=
  ∃ q ∈ st.mod.sessions, cfg.deploy.keyOf q.rp ∉ st.auth.corrupted ∧
    ¬∃ e ∈ st.presTable,
      let m := cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp)
      cfg.deploy.keyOf e.presentation.origin = cfg.deploy.keyOf q.rp ∧
      e.presentation.receipt = q.receipt ∧
      (cfg.credCtx m, q.receipt.spent.nf) ∈ (st.cred.inst m).ledger.seen ∧
      cfg.act.verify st.actPP (st.cred.inst m).sk (cfg.credCtx m)
        (cfg.spendChal e.presentation.origin q.receipt.spent.params q.receipt.spent.ctx)
        e.pres = some (q.receipt.spent.nf, q.receipt.spent.params.spend.val)

/-- Decidability of `UnbackedCredSession`. -/
instance (cfg : Config K N M) (st : JointState K N M) : Decidable (UnbackedCredSession cfg st) :=
  inferInstanceAs (Decidable (∃ q ∈ st.mod.sessions, _))

/-- Exact-origin receipt-authenticity violation (`Moderation.UnbackedSessionExact`): an
uncorrupted-key Relying Party `q.rp` opened a session not backed by a presentation accepted for
`q.rp` itself (not merely a Relying Party sharing `q.rp`'s key). -/
abbrev UnbackedOriginSession (cfg : Config K N M) (st : JointState K N M) : Prop :=
  Moderation.UnbackedSessionExact cfg.deploy st.mod st.auth

/-- Strict revocation violation: a Relying Party sharing `p.1.presentation.origin`'s uncorrupted
key granted refund `0` for `p.1.presentation.receipt`, yet the Moderator issued and cached a
positive-refund Credential update for that presentation. -/
def RevokedPositiveUpdate (cfg : Config K N M) (st : JointState K N M) : Prop :=
  ∃ p ∈ st.updCache, cfg.deploy.keyOf p.1.presentation.origin ∉ st.auth.corrupted ∧
    p.1.amount ≠ 0 ∧
    ∃ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf p.1.presentation.origin ∧
      g.receipt = p.1.presentation.receipt ∧ g.amount = 0

/-- Decidability of `RevokedPositiveUpdate`. -/
instance (cfg : Config K N M) (st : JointState K N M) : Decidable (RevokedPositiveUpdate cfg st) :=
  inferInstanceAs (Decidable (∃ p ∈ st.updCache, _))

/-- All-zero revocation violation: every grant under `p.1.presentation.origin`'s uncorrupted key
for `p.1.presentation.receipt` is `0` (or no grant exists), yet the Moderator issued and cached a
positive-refund Credential update for that presentation. -/
def UnfundedPositiveUpdate (cfg : Config K N M) (st : JointState K N M) : Prop :=
  ∃ p ∈ st.updCache, cfg.deploy.keyOf p.1.presentation.origin ∉ st.auth.corrupted ∧
    p.1.amount ≠ 0 ∧
    ∀ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf p.1.presentation.origin →
      g.receipt = p.1.presentation.receipt → g.amount = 0

/-- Decidability of `UnfundedPositiveUpdate`. -/
instance (cfg : Config K N M) (st : JointState K N M) :
    Decidable (UnfundedPositiveUpdate cfg st) :=
  inferInstanceAs (Decidable (∃ p ∈ st.updCache, _))

end Violations

/-! ### Violation predicates on `RevState` -/

section RevViolations

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx]

/-- End-to-end `S6` violation at Moderator `m` in `revGame` (separate from `jointGame`): `m` is
uncorrupted, and some uncorrupted-key Relying Party of `m` opened a session spending at least `1`
credit on a nullifier satisfying `Credential.SpendsRevoked` against `m`'s *final* `notes` in
`cfg.credCtx m` (at least one honest note in `cfg.credCtx m` has that nullifier, and *all* such
notes have balance `0`, excluding nullifier collisions with positive-balance honest notes). -/
def RevokedRpSpend (cfg : Config K N M) (m : Fin M) (st : RevState K N M) : Prop :=
  m ∉ st.honest.corrupted ∧
    ∃ q ∈ st.mod.sessions,
      cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) = m ∧
      cfg.deploy.keyOf q.rp ∉ st.auth.corrupted ∧
      Credential.SpendsRevoked (st.honest.inst m).notes (cfg.credCtx m)
        q.receipt.spent.nf q.receipt.spent.params.spend.val

/-- Decidability of `RevokedRpSpend`. -/
instance (cfg : Config K N M) (m : Fin M) (st : RevState K N M) :
    Decidable (RevokedRpSpend cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ ∃ q ∈ st.mod.sessions, _))

/-- Stronger coverage violation at Moderator `m` in `revGame` (separate from `jointGame`): `m` is
uncorrupted, and some uncorrupted-key Relying Party of `m` opened a session not covered
(`¬ Credential.Covered`) by any honest note in `m`'s *final* `notes` with context `cfg.credCtx m`,
matching nullifier, and balance at least `spend` (so a nullifier collision with a higher-balance
honest note in `cfg.credCtx m` counts as covered). -/
def UncoveredRpSpend (cfg : Config K N M) (m : Fin M) (st : RevState K N M) : Prop :=
  m ∉ st.honest.corrupted ∧
    ∃ q ∈ st.mod.sessions,
      cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) = m ∧
      cfg.deploy.keyOf q.rp ∉ st.auth.corrupted ∧
      ¬Credential.Covered (st.honest.inst m).notes (cfg.credCtx m)
        q.receipt.spent.nf q.receipt.spent.params.spend.val

/-- Decidability of `UncoveredRpSpend`. -/
instance (cfg : Config K N M) (m : Fin M) (st : RevState K N M) :
    Decidable (UncoveredRpSpend cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ ∃ q ∈ st.mod.sessions, _))

end RevViolations

/-! ### Named experiments -/

section Experiments

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- End-to-end 16-bit rate-limit experiment at Moderator `m` (including
`corruptPresentedTopUp`). -/
def rateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (RateLimitViolation cfg m st)) A

/-- No-top-up end-to-end 16-bit rate-limit experiment at Moderator `m` (without
`corruptPresentedTopUp`). -/
def noTopUpRateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (NoTopUpRateLimitViolation cfg m st)) A

/-- End-to-end 16-bit rate-limit experiment when all Relying Parties of `m` are uncorrupted. -/
def allHonestRateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (AllHonestRateLimitViolation cfg m st)) A

/-- Simultaneous end-to-end 16-bit rate-limit experiment across all `M` Moderators. -/
def anyRateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (∃ m : Fin M, RateLimitViolation cfg m st)) A

/-- End-to-end binary-standing rate-limit experiment at Moderator `m`. -/
def binaryRateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (BinaryRateLimitViolation cfg m st)) A

/-- Composed `S5` experiment (nullifier reuse in any of the three layers). -/
def S5_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (AnyNullifierReuse st)) A

/-- Composed spend-context authenticity experiment. -/
def spendContext_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.UnbackedPresentation cfg.deploy st.mod st.auth)) A

/-- Composed `S7` experiment (tag-exact receipt authenticity). -/
def S7_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.UnbackedSession cfg.deploy st.mod st.auth)) A

/-- Composed payload-level `S7` experiment (receipt `spent`-payload authenticity, ignoring tag). -/
def S7_payload_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.UnbackedSessionPayload cfg.deploy st.mod st.auth)) A

/-- Composed `S7` experiment strengthened with verified-Credential backing. -/
def S7_cred_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (UnbackedCredSession cfg st)) A

/-- Composed `S7` experiment with exact Relying Party origin attribution. -/
def S7_origin_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (UnbackedOriginSession cfg st)) A

/-- Composed `S8` experiment (receipt replay at one Relying Party). -/
def S8_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.ReceiptReuse st.mod)) A

/-- Composed nullifier-level `S8` experiment (two sessions with the same nullifier at one
uncorrupted-key Relying Party). -/
def S8_nullifier_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.SessionNullifierReuse cfg.deploy st.mod st.auth)) A

/-- Composed `S9` experiment (cross-Relying-Party receipt sharing). -/
def S9_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.SharedReceipt cfg.deploy st.mod st.auth)) A

/-- Composed `S10` experiment (excess refund credited to a presentation). -/
def S10_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.ExcessRefund cfg.deploy st.mod st.auth)) A

/-- Composed strict-revocation `S10` experiment (positive update after a zero-refund grant). -/
def S10_revoke_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (RevokedPositiveUpdate cfg st)) A

/-- Composed all-zero-revocation `S10` experiment (positive update when no positive grant
exists). -/
def S10_unfunded_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (UnfundedPositiveUpdate cfg st)) A

/-- Composed `S10b` experiment (ungranted Relying-Party-initiated refund). -/
def S10b_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.UngrantedRefund cfg.deploy st.mod st.auth)) A

end Experiments

section RevExperiments

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Composed end-to-end `S6` experiment at Moderator `m` in `revGame` (positive-spend RP session on
a revoked balance-zero honest Credential's nullifier). -/
def S6_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (RevokedRpSpend cfg m st)) A

/-- Simultaneous composed `S6` experiment across all `M` Moderators in `revGame`. -/
def S6_any_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (∃ m : Fin M, RevokedRpSpend cfg m st)) A

/-- Composed `S6` coverage experiment at Moderator `m` in `revGame`. -/
def S6_cover_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (UncoveredRpSpend cfg m st)) A

end RevExperiments

/-! ### End-to-end rate limiting and per-layer conservation -/

private theorem rateLimitViolation_imp_bad {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    [DecidableEq K.endorse.Nullifier] [DecidableEq K.endorse.Context] [DecidableEq K.cred.Nf]
    [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]
    {cfg : Config K N M} {m : Fin M} {st : JointState K N M} (hinv : JInv cfg st)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (hbad : RateLimitViolation cfg m st) :
    cfg.ihatOverflow m st = true ∨ cfg.actBad m st = true ∨ st.auth.forged = true := by
  obtain ⟨hm, hpol, hlt⟩ := hbad
  by_cases hf : st.auth.forged = true
  · exact Or.inr (Or.inr hf)
  have hf' : st.auth.forged = false := by simpa using hf
  by_cases hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m)
  · by_cases hend : (st.endLedger m).accepted.length ≤
        st.showLimit cfg m * st.anchorGrants cfg m
    · have hle := hinv.honest_rp_spend_le m hz hone hn horig hf' hcons hend
      rw [← Nat.mul_assoc] at hle
      exact absurd hlt (not_lt.mpr hle)
    · exact Or.inl (decide_eq_true ⟨hpol, Nat.lt_of_not_ge hend⟩)
  · exact Or.inr (Or.inl (by simp [Config.actBad, hm, hcons]))

section RateLimit

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- **Composed `S1` (zero-grant Endorsement unforgeability).** At Moderator `m`, with an honest
well-formed policy and zero matching Anchor grants, accepting any `redeemIssue` occurs with
probability at most `ihatOneMoreAdv` of `cfg.ihatAdv m A`. Note that `m` is not required to be
uncorrupted: this holds on the oracle-enforced `redeemIssue` ledger even after `corruptModerator m`
(which models key leakage, unlike a real-world corrupted Moderator). Whenever `A` makes at most `q`
queries, `cfg.ihatAdv m A` makes at most `q` issuance queries (`Config.isQueryBounded_ihatAdv`) and
returns at most `q` redemptions (`Config.length_le_of_mem_support_ihatAdv`). -/
theorem e2e_S1 [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (cfg.PolicyHonest m st.anchorPKs ∧
        st.anchorGrants cfg m = 0 ∧ 0 < (st.redemptionsAt m).length)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => cfg.ihatOverflow m st) A fun z hz hbad => ?_).trans (cfg.pr_ihatOverflow_le m A)
  have hinv := jinv_of_mem_support cfg _ A z hz
  obtain ⟨hpol, hg0, hpos⟩ := of_decide_eq_true hbad
  refine decide_eq_true ⟨hpol, ?_⟩
  rw [hg0, Nat.mul_zero, ← hinv.redeem.issuances_eq m]
  exact hpos

/-- **Composed `S2` (bounded multishow on initial Credential issuances).** At Moderator `m`, with
an honest well-formed policy, the number of initial Credentials minted via `redeemIssue` exceeds
`L * anchorGrants` with probability at most `ihatOneMoreAdv` of `cfg.ihatAdv m A`. Note that `m` is
not required to be uncorrupted: this holds on the oracle-enforced `redeemIssue` ledger even after
`corruptModerator m` (which models key leakage, unlike a real-world corrupted Moderator). Whenever
`A` makes at most `q` queries, `cfg.ihatAdv m A` makes at most `q` issuance queries
(`Config.isQueryBounded_ihatAdv`) and returns at most `q` redemptions
(`Config.length_le_of_mem_support_ihatAdv`). -/
theorem e2e_S2 [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (cfg.PolicyHonest m st.anchorPKs ∧
        st.showLimit cfg m * st.anchorGrants cfg m < (st.redemptionsAt m).length)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => cfg.ihatOverflow m st) A fun z hz hbad => ?_).trans (cfg.pr_ihatOverflow_le m A)
  have hinv := jinv_of_mem_support cfg _ A z hz
  obtain ⟨hpol, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hpol, by rwa [← hinv.redeem.issuances_eq m]⟩

/-- **Composed `S4` (per-Moderator 16-bit credit conservation).** Under `FIX_ONE_UPDATE`, an
uncorrupted Moderator `m` violates Credential conservation in `cfg.credCtx m` with probability at
most `actConservationAdv` of `cfg.actAdv m A`. Whenever `A` makes at most `q` queries,
`cfg.actAdv m A` makes at most `2 * q` queries (`Config.isQueryBounded_actAdv`). -/
theorem e2e_S4 (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.actBad m st) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdv m A) :=
  cfg.pr_actBad_le_actConservationAdv hone m A

variable [DecidableEq K.endorse.Context]

/-- **End-to-end 16-bit rate limit (total Relying Party spend cap).** Under `FIX_ZERO_DEFAULT`,
`FIX_ONE_UPDATE`, `FIX_SPEND_NONCE` and origin binding (`FIX_ORIGIN` or injective `keyOf`), for
every fixed Moderator `m`, the probability that `m` stays uncorrupted with an honest well-formed
Endorsement policy yet its uncorrupted-key Relying Parties accept sessions spending strictly more
than `initBal * L * anchorGrants + honestRpRefunds + corruptPresentedTopUp` is at most the sum of
the three explicit single-layer (scheme-level) advantages.

Other Moderators and other Relying Parties of `m` may be adaptively corrupted. Because
`Moderation.Deployment.CapOk` permits `amount.val ≤ spend.val + maxTopUp.val`, cancelling
corrupted-key Relying Parties' refunds against their spends leaves `corruptPresentedTopUp` (bounded
by `cfg.maxAllowedTopUp` in `Config.SpendPreOk`; see `e2e_rate_limit_u16_noTopUp` when
`maxAllowedTopUp m = 0`). Whenever `A` makes at most `q` queries, the reductions make at most `q`
(`Config.isQueryBounded_ihatAdv`, outputting at most `q` redemptions by
`Config.length_le_of_mem_support_ihatAdv`), `2 * q` (`Config.isQueryBounded_actAdv`), and
`max 2 cfg.maxRps * q` (`Config.isQueryBounded_authAdv`) queries. -/
theorem e2e_rate_limit_u16 (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  have hunion := pr_game_le_three (cfg.jointGame fun _ _ => false)
    (fun _ st => decide (RateLimitViolation cfg m st))
    (fun _ st => cfg.ihatOverflow m st)
    (fun _ st => cfg.actBad m st)
    (fun _ st => st.auth.forged) A fun z hz' hbad =>
      rateLimitViolation_imp_bad (jinv_of_mem_support cfg _ A z hz') hz hone hn horig
        (of_decide_eq_true hbad)
  refine hunion.trans ?_
  rw [show Pr[((cfg.jointGame fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.authAdv A) from cfg.pr_authForged_eq_ufAdv A]
  exact add_le_add_left (add_le_add (cfg.pr_ihatOverflow_le m A)
    (cfg.pr_actBad_le_actConservationAdv hone m A)) _

/-- **No-top-up end-to-end 16-bit rate limit (Moderator-enforced policy).** When Moderator `m` sets
`cfg.maxAllowedTopUp m r = 0` for every origin `r`, `Config.SpendPreOk` rejects positive
`maxTopUp` requests so corrupted-key Relying Parties cannot mint net new credits under
`Moderation.Deployment.CapOk`; `honestRpSpend ≤ initBal * L * anchorGrants + honestRpRefunds` holds
under the same `Fixes` and three-term bound as `e2e_rate_limit_u16`. -/
theorem e2e_rate_limit_u16_noTopUp (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (htop : ∀ r, cfg.maxAllowedTopUp m r = 0) (A : Adversary K N M β) :
    Pr[noTopUpRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z hz' hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  have hinv := jinv_of_mem_support cfg _ A z hz'
  obtain ⟨hm, hpol, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm, hpol, by
    simpa [hinv.corruptPresentedTopUp_eq_zero_of_maxAllowedTopUp m htop] using hlt⟩

/-- **No-top-up end-to-end 16-bit rate limit (event-guarded).** Restricts `noTopUpRateLimitGame` to
executions where every accepted presentation at `m` has `maxTopUp = 0`
(`Moderation.State.ModNoTopUp m`), without restricting `cfg.maxAllowedTopUp`; same `Fixes` and
three-term bound as `e2e_rate_limit_u16`. -/
theorem e2e_rate_limit_u16_of_modNoTopUp (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (st.mod.ModNoTopUp m ∧
        NoTopUpRateLimitViolation cfg m st)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z _ hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  obtain ⟨hnt, hm, hpol, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm, hpol, by
    simpa [z.2.corruptPresentedTopUp_eq_zero_of_modNoTopUp cfg m hnt] using hlt⟩

/-- `e2e_rate_limit_u16` when `cfg.PolicyHonest m` holds for every vector of Anchor public keys
drawn from `cfg.ihat.scheme.keyGen`'s support, removing `PolicyHonest` from the event. Retains the
`+ corruptPresentedTopUp` term from `Moderation.Deployment.CapOk`
(`amount.val ≤ spend.val + maxTopUp.val`) and the same `Fixes` and three-term bound. -/
theorem e2e_rate_limit_u16_of_policy (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M)
    (hpol : ∀ pks : Fin N → K.endorse.PK,
      (∀ k, ∃ kp ∈ (ProbComp.eval cfg.ihat.scheme.keyGen).support, kp.pk = pks k) →
      cfg.PolicyHonest m pks)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m +
          st.honestRpRefunds cfg m + st.corruptPresentedTopUp cfg m <
          st.honestRpSpend cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z hz' hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  have hinv := jinv_of_mem_support cfg _ A z hz'
  obtain ⟨hm, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm,
    hpol z.2.anchorPKs (fun k => ⟨z.2.anchorKeys k, hinv.endorse.anchorKeys_mem k, rfl⟩), hlt⟩

/-- `e2e_rate_limit_u16` for non-deduplicating policies that satisfy `cfg.PolicyHonest m` on every
*injective* (collision-free), `keyGen`-supported vector of Anchor public keys, guarding
`Function.Injective st.anchorPKs` in the event. Retains the `+ corruptPresentedTopUp` term from
`Moderation.Deployment.CapOk` (`amount.val ≤ spend.val + maxTopUp.val`). -/
theorem e2e_rate_limit_u16_of_policy_injective (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M)
    (hpol : ∀ pks : Fin N → K.endorse.PK,
      (∀ k, ∃ kp ∈ (ProbComp.eval cfg.ihat.scheme.keyGen).support, kp.pk = pks k) →
      Function.Injective pks → cfg.PolicyHonest m pks)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        Function.Injective st.anchorPKs ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m +
          st.honestRpRefunds cfg m + st.corruptPresentedTopUp cfg m <
          st.honestRpSpend cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z hz' hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  have hinv := jinv_of_mem_support cfg _ A z hz'
  obtain ⟨hm, hinj, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm,
    hpol z.2.anchorPKs (fun k => ⟨z.2.anchorKeys k, hinv.endorse.anchorKeys_mem k, rfl⟩) hinj, hlt⟩

/-- **End-to-end 16-bit rate limit when all Relying Parties of `m` are honest.** Bounds the
unfiltered `rpSpend` by `initBal * L * anchorGrants + rpRefunds` without using
`Moderation.Deployment.CapOk` (so there is no `corruptPresentedTopUp` term; other Moderators and
their Relying Parties may still be adaptively corrupted). -/
theorem e2e_rate_limit_u16_all_honest_rps (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[allHonestRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  have hunion := pr_game_le_three (cfg.jointGame fun _ _ => false)
    (fun _ st => decide (AllHonestRateLimitViolation cfg m st))
    (fun _ st => cfg.ihatOverflow m st)
    (fun _ st => cfg.actBad m st)
    (fun _ st => st.auth.forged) A fun z hz' hbad => by
      have hinv := jinv_of_mem_support cfg _ A z hz'
      obtain ⟨hm, hrps, hpol, hlt⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact Or.inr (Or.inr hf)
      have hf' : z.2.auth.forged = false := by simpa using hf
      by_cases hcons : (z.2.cred.inst m).ledger.Conserved (cfg.credCtx m)
      · by_cases hend : (z.2.endLedger m).accepted.length ≤
            z.2.showLimit cfg m * z.2.anchorGrants cfg m
        · have hle := hinv.rp_spend_le_of_all_rps_honest m hz hn horig hf' hm hrps hcons hend
          rw [← Nat.mul_assoc] at hle
          exact absurd hlt (not_lt.mpr hle)
        · exact Or.inl (decide_eq_true ⟨hpol, Nat.lt_of_not_ge hend⟩)
      · exact Or.inr (Or.inl (by simp [Config.actBad, hm, hcons]))
  refine hunion.trans ?_
  rw [show Pr[((cfg.jointGame fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.authAdv A) from cfg.pr_authForged_eq_ufAdv A]
  exact add_le_add_left (add_le_add (cfg.pr_ihatOverflow_le m A)
    (cfg.pr_actBad_le_actConservationAdv hone m A)) _

/-- **Simultaneous end-to-end 16-bit rate limit across all `M` Moderators.** Under
`FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`, `FIX_SPEND_NONCE` and `OriginBound`, the adversary may
adaptively choose which uncorrupted, `PolicyHonest` Moderator violates `RateLimitViolation` (which
includes `+ corruptPresentedTopUp` from `Moderation.Deployment.CapOk`); the authenticator term is
paid only once. -/
theorem e2e_rate_limit_u16_any (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[anyRateLimitGame cfg A] ≤
      (∑ m : Fin M, ((Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A))) +
      cfg.auth.ufAdv (cfg.authAdv A) := by
  let G := cfg.jointGame (β := β) fun _ _ => false
  have h1 := pr_game_le_two G
    (fun _ st => decide (∃ m : Fin M, RateLimitViolation cfg m st))
    (fun _ st => decide (∃ m : Fin M,
      cfg.ihatOverflow m st = true ∨ cfg.actBad m st = true))
    (fun _ st => st.auth.forged) A fun z hz' hbad => by
      obtain ⟨m, hm⟩ := of_decide_eq_true hbad
      rcases rateLimitViolation_imp_bad (jinv_of_mem_support cfg _ A z hz') hz hone hn horig hm
        with hi | ha | hf
      · exact Or.inl (decide_eq_true ⟨m, Or.inl hi⟩)
      · exact Or.inl (decide_eq_true ⟨m, Or.inr ha⟩)
      · exact Or.inr hf
  have h2 := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G
      (fun _ st => decide (∃ m : Fin M,
        cfg.ihatOverflow m st = true ∨ cfg.actBad m st = true))
      (fun m _ st => cfg.ihatOverflow m st || cfg.actBad m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, by simpa using hm⟩)
  have h3 : ∑ m : Fin M,
      Pr[(G.withFinish fun _ st => cfg.ihatOverflow m st || cfg.actBad m st).run A] ≤
      ∑ m : Fin M, ((Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A)) :=
    Finset.sum_le_sum fun m _ =>
      (pr_game_le_two G _ (fun _ st => cfg.ihatOverflow m st) (fun _ st => cfg.actBad m st) A
        fun _ _ hb => by simpa using hb).trans
        (add_le_add (cfg.pr_ihatOverflow_le m A) (cfg.pr_actBad_le_actConservationAdv hone m A))
  refine h1.trans ?_
  rw [show Pr[(G.withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.authAdv A) from cfg.pr_authForged_eq_ufAdv A]
  exact add_le_add_left (h2.trans h3) _

/-- **Zero-refund (all-revoked) rate-limit corollary.** Under `FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`,
`FIX_SPEND_NONCE` and `OriginBound`, when Moderator `m` stays uncorrupted and `PolicyHonest` and
every honest-key Relying Party grant at `m` is `0` (or none is issued), total spend at
uncorrupted-key Relying Parties of `m` exceeds
`initBal * L * anchorGrants + corruptPresentedTopUp` (where `corruptPresentedTopUp` comes from
`Moderation.Deployment.CapOk`'s `amount.val ≤ spend.val + maxTopUp.val`) with probability at most
the three-term `e2e_rate_limit_u16` bound. See `e2e_rate_limit_u16_no_refunds_noTopUp` when
`maxAllowedTopUp m = 0`. -/
theorem e2e_rate_limit_u16_no_refunds (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        cfg.PolicyHonest m st.anchorPKs ∧
        (∀ g ∈ st.honestGrants cfg m, g.amount = 0) ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m +
          st.corruptPresentedTopUp cfg m < st.honestRpSpend cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z _ hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  obtain ⟨hm, hpol, hzero, hlt⟩ := of_decide_eq_true hbad
  have href : z.2.honestRpRefunds cfg m = 0 := List.sum_eq_zero fun n hn' => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn'
    simp [hzero g hg]
  exact decide_eq_true ⟨hm, hpol, by simpa [href] using hlt⟩

/-- **Zero-refund, no-top-up rate-limit corollary.** When Moderator `m` additionally enforces
`∀ r, cfg.maxAllowedTopUp m r = 0` (eliminating `corruptPresentedTopUp`), `honestRpSpend` exceeds
`initBal * L * anchorGrants` with probability at most the three-term `e2e_rate_limit_u16` bound. In
particular, when `L = 1` and `anchorGrants = 1` (no other grants or Clients), once a Client spends
`initBal` and receives only zero-refund grants, no further positive-spend session can succeed at an
uncorrupted-key Relying Party of an uncorrupted, `PolicyHonest` Moderator `m`, except with
probability at most that three-term bound. -/
theorem e2e_rate_limit_u16_no_refunds_noTopUp (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (htop : ∀ r, cfg.maxAllowedTopUp m r = 0) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        cfg.PolicyHonest m st.anchorPKs ∧
        (∀ g ∈ st.honestGrants cfg m, g.amount = 0) ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m <
          st.honestRpSpend cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (NoTopUpRateLimitViolation cfg m st)) A fun z _ hbad => ?_).trans
    (e2e_rate_limit_u16_noTopUp cfg hz hone hn horig m htop A)
  obtain ⟨hm, hpol, hzero, hlt⟩ := of_decide_eq_true hbad
  have href : z.2.honestRpRefunds cfg m = 0 := List.sum_eq_zero fun n hn' => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn'
    simp [hzero g hg]
  exact decide_eq_true ⟨hm, hpol, by simpa [href] using hlt⟩

/-- **End-to-end binary-standing rate limit (`ok = 1`, `blocked = 0`).** Under `FIX_ZERO_DEFAULT`,
`FIX_ONE_UPDATE`, `FIX_SPEND_NONCE` and `OriginBound`, when Moderator `m` issues initial
Credentials with `Standing.ok.toBalance` (`1`) and every honest-key grant `g` at `m` satisfies
`g.amount.val ≤ 1`, the number of positive-spend sessions at uncorrupted-key Relying Parties of an
uncorrupted, `PolicyHonest` Moderator `m` is at most
`L * anchorGrants + honestOkGrants + corruptPresentedTopUp` (where `corruptPresentedTopUp`
reflects `Moderation.Deployment.CapOk`'s `amount.val ≤ spend.val + maxTopUp.val`), except with the
three-term `e2e_rate_limit_u16` probability bound. -/
theorem e2e_rate_limit_binary (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (hinit : cfg.initBal m = Standing.ok.toBalance) (A : Adversary K N M β) :
    Pr[binaryRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  have hunion := pr_game_le_three (cfg.jointGame fun _ _ => false)
    (fun _ st => decide (BinaryRateLimitViolation cfg m st))
    (fun _ st => cfg.ihatOverflow m st)
    (fun _ st => cfg.actBad m st)
    (fun _ st => st.auth.forged) A fun z hz' hbad => by
      have hinv := jinv_of_mem_support cfg _ A z hz'
      obtain ⟨hm, hpol, hbin, hlt⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact Or.inr (Or.inr hf)
      have hf' : z.2.auth.forged = false := by simpa using hf
      by_cases hcons : (z.2.cred.inst m).ledger.Conserved (cfg.credCtx m)
      · by_cases hend : (z.2.endLedger m).accepted.length ≤
            z.2.showLimit cfg m * z.2.anchorGrants cfg m
        · exact absurd hlt (not_lt.mpr
            (hinv.honest_pos_sessions_le_binary m hinit hz hone hn horig hf' hcons hend hbin))
        · exact Or.inl (decide_eq_true ⟨hpol, Nat.lt_of_not_ge hend⟩)
      · exact Or.inr (Or.inl (by simp [Config.actBad, hm, hcons]))
  refine hunion.trans ?_
  rw [show Pr[((cfg.jointGame fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.authAdv A) from cfg.pr_authForged_eq_ufAdv A]
  exact add_le_add_left (add_le_add (cfg.pr_ihatOverflow_le m A)
    (cfg.pr_actBad_le_actConservationAdv hone m A)) _

/-- **No-top-up binary-standing rate limit.** When Moderator `m` additionally enforces
`∀ r, cfg.maxAllowedTopUp m r = 0` (eliminating `corruptPresentedTopUp`), `initBal m = 1`, and
every honest-key grant `g` at `m` satisfies `g.amount.val ≤ 1`, positive-spend sessions at
uncorrupted-key Relying Parties of an uncorrupted, `PolicyHonest` Moderator `m` are at most
`L * anchorGrants + honestOkGrants`, except with the three-term `e2e_rate_limit_u16` bound. -/
theorem e2e_rate_limit_binary_noTopUp (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (hinit : cfg.initBal m = Standing.ok.toBalance)
    (htop : ∀ r, cfg.maxAllowedTopUp m r = 0) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        cfg.PolicyHonest m st.anchorPKs ∧
        (∀ g ∈ st.honestGrants cfg m, g.amount.val ≤ 1) ∧
        st.showLimit cfg m * st.anchorGrants cfg m + st.honestOkGrants cfg m <
          st.honestPosSessions cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (BinaryRateLimitViolation cfg m st)) A fun z hz' hbad => ?_).trans
    (e2e_rate_limit_binary cfg hz hone hn horig m hinit A)
  have hinv := jinv_of_mem_support cfg _ A z hz'
  obtain ⟨hm, hpol, hbin, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm, hpol, hbin, by
    simpa [hinv.corruptPresentedTopUp_eq_zero_of_maxAllowedTopUp m htop] using hlt⟩

/-- `e2e_rate_limit_u16` (including its `+ corruptPresentedTopUp` term from
`Moderation.Deployment.CapOk`) with the authenticator term split via
`AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv` into `ufRoleAdv` (which still grants an all-role
oracle and excludes only exact-tag cross-role replays) and `roleSepAdv` (cross-role tag
reuse). -/
theorem e2e_rate_limit_u16_role_split (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        (cfg.auth.ufRoleAdv Moderation.Msg.role (cfg.authAdv A) +
          cfg.auth.roleSepAdv Moderation.Msg.role (cfg.authAdv A)) :=
  (e2e_rate_limit_u16 cfg hz hone hn horig m A).trans
    (add_le_add_right (cfg.auth.ufAdv_le_ufRoleAdv_add_roleSepAdv Moderation.Msg.role _) _)

end RateLimit

/-! ### End-to-end issuance and origin binding (`S3a`, `S3b`, `S7`, `S9`) -/

section Binding

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- The expectation series of `ihatMalleateAdv + crAdv` over `cfg.bindingPrep A` is unconditionally
summable (each term is bounded by `2` on the support), so its `tsum` in `e2e_S3a` and `e2e_S3b` is
a genuine expectation rather than the `0` default for a divergent series. -/
theorem summable_binding_bound [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) :
    Summable fun snap => (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
      match snap.target with
      | none => (0 : ℝ)
      | some T =>
        let R := cfg.bindingRedAt snap.state snap.aux T A field
        (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T R : ℝ) +
          (Endorsement.crAdv cfg.bind
            (Endorsement.collisionFinder cfg.ihat cfg.bind T R) : ℝ) := by
  refine Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 2) fun snap _ => ?_
  cases snap.target with
  | none => norm_num
  | some T =>
    dsimp only
    rw [abs_of_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)),
      Endorsement.ihatMalleateAdv, Endorsement.crAdv,
      Experiment.coe_succProbability, Experiment.coe_succProbability]
    have h1 := Probability.PMF.toReal_apply_le_one
      (ProbComp.eval (Endorsement.changed cfg.ihat cfg.bind T <$>
        Endorsement.bindingTrace cfg.ihat cfg.bind T
          (cfg.bindingRedAt snap.state snap.aux T A field) false)) true
    have h2 := Probability.PMF.toReal_apply_le_one
      (ProbComp.eval ((fun x => decide (x.1 ≠ x.2 ∧ cfg.bind.bind x.1 = cfg.bind.bind x.2)) <$>
        Endorsement.collisionFinder cfg.ihat cfg.bind T
          (cfg.bindingRedAt snap.state snap.aux T A field))) true
    linarith

/-- The expectation series of `ihatMalleateAdv` over `cfg.bindingPrep A` is unconditionally
summable (each term is bounded by `1`), so its `tsum` in `e2e_S3a_ideal` and `e2e_S3b_ideal` is a
genuine expectation rather than the `0` default for a divergent series. -/
theorem summable_binding_ideal_bound [DecidableEq K.endorse.Context]
    [DecidableEq K.endorse.Challenge] (cfg : Config K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) :
    Summable fun snap => (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
      match snap.target with
      | none => (0 : ℝ)
      | some T =>
        (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
          (cfg.bindingRedAt snap.state snap.aux T A field) : ℝ) := by
  refine Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun snap _ => ?_
  cases snap.target with
  | none => norm_num
  | some T =>
    rw [abs_of_nonneg (NNReal.coe_nonneg _), Endorsement.ihatMalleateAdv,
      Experiment.coe_succProbability]
    exact Probability.PMF.toReal_apply_le_one _ _

private theorem pr_bindingExp_le_of_snap (cfg : Config K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X)
    (bound : BindSnapshot cfg σ₀ → ℝ)
    (hsum : Summable fun snap => (ProbComp.eval (cfg.bindingPrep A) snap).toReal * bound snap)
    (hnone : ∀ snap, snap.target = none → 0 ≤ bound snap)
    (hsome : ∀ snap ∈ (ProbComp.eval (cfg.bindingPrep A)).support,
      ∀ T, snap.target = some T →
        (Experiment.succProbability (Endorsement.bindingGame cfg.ihat cfg.bind T
          (cfg.bindingRedAt snap.state snap.aux T A field) field) : ℝ) ≤ bound snap) :
    Pr[cfg.bindingExp A field] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal * bound snap := by
  rw [Config.bindingExp, ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  have hlhs : Summable fun snap => (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
      (ProbComp.eval (match snap.target with
        | none => pure false
        | some T => cfg.bindingExpAt snap.state snap.aux T A field) true).toReal :=
    Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun snap _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Probability.PMF.toReal_apply_le_one _ _
  refine Probability.PMF.tsum_toReal_mul_mono_support _ hlhs hsum fun snap hsnap => ?_
  cases ht : snap.target with
  | none => simpa [ProbComp.eval_pure] using hnone snap ht
  | some T =>
    dsimp only
    rw [cfg.eval_bindingExpAt_eq (jinv_of_mem_support_bindingPrep cfg A snap hsnap)
      snap.aux T A field, ← Experiment.coe_succProbability]
    exact hsome snap hsnap T ht

/-- **End-to-end `S3a` (issuance-request binding, live-key expectation form).** After `jointInit`
samples the live deployment keys and stage-0 `A.choose` selects an honest target `T` (or aborts),
an adversary interacting with the full three-layer game (including abortable `A.issue`,
`Query.endorse` on live Anchors, and adaptive Moderator/RP corruption) cannot have
`Query.redeemIssue` accept a redemption under a `WellFormed` Moderator policy with the target's
nullifier and a different `IssueReq`, except with probability at most the expectation over
`cfg.bindingPrep A` (summable by `summable_binding_bound`) of `ihatMalleateAdv + crAdv` for the
oracle-free reduction `cfg.bindingRedAt` (with `crAdv` on the fixed, unkeyed `cfg.bind`). Each
snapshot `snap` is embedded as non-uniform advice in `bindingRedAt` (a single uniform reduction
would require a stage-0 target-selection phase in `Endorsement.bindingGame`). Inherits
`Endorsement.Binding`'s single-target, single-show, same-nullifier, stored-issuer-index scope. -/
theorem e2e_S3a [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M) {σ₀ σ₁ : Type}
    (A : ComposedBinder cfg σ₀ σ₁) :
    Pr[cfg.bindingExp A Prod.snd] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          let R := cfg.bindingRedAt snap.state snap.aux T A Prod.snd
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T R : ℝ) +
            (Endorsement.crAdv cfg.bind
              (Endorsement.collisionFinder cfg.ihat cfg.bind T R) : ℝ) := by
  refine pr_bindingExp_le_of_snap cfg A Prod.snd _ (summable_binding_bound cfg A Prod.snd)
    (fun snap ht => by simp [ht]) fun snap _ T ht => ?_
  simp only [ht, ← NNReal.coe_add]
  exact_mod_cast Endorsement.S3a cfg.ihat cfg.bind T
    (cfg.bindingRedAt snap.state snap.aux T A Prod.snd)

/-- **End-to-end `S3b` (Moderator-origin binding, live-key expectation form).** After `jointInit`
samples the live deployment keys and stage-0 `A.choose` selects an honest target `T` (or aborts),
an adversary interacting with the full three-layer game (including abortable `A.issue`,
`Query.endorse` on live Anchors, and corrupting the intended Moderator `T.intent.1`) cannot have
`Query.redeemIssue` accept a redemption under a `WellFormed` Moderator policy with the target's
nullifier at a different Moderator `m' ≠ T.intent.1`, except with probability at most the
expectation over `cfg.bindingPrep A` (summable by `summable_binding_bound`) of
`ihatMalleateAdv + crAdv` for the oracle-free reduction `cfg.bindingRedAt` (with `crAdv` on the
fixed, unkeyed `cfg.bind`). Each snapshot `snap` is embedded as non-uniform advice in
`bindingRedAt`. Inherits `Endorsement.Binding`'s single-target, single-show, same-nullifier,
stored-issuer-index scope. -/
theorem e2e_S3b [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M) {σ₀ σ₁ : Type}
    (A : ComposedBinder cfg σ₀ σ₁) :
    Pr[cfg.bindingExp A Prod.fst] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          let R := cfg.bindingRedAt snap.state snap.aux T A Prod.fst
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T R : ℝ) +
            (Endorsement.crAdv cfg.bind
              (Endorsement.collisionFinder cfg.ihat cfg.bind T R) : ℝ) := by
  refine pr_bindingExp_le_of_snap cfg A Prod.fst _ (summable_binding_bound cfg A Prod.fst)
    (fun snap ht => by simp [ht]) fun snap _ T ht => ?_
  simp only [ht, ← NNReal.coe_add]
  exact_mod_cast Endorsement.S3b cfg.ihat cfg.bind T
    (cfg.bindingRedAt snap.state snap.aux T A Prod.fst)

/-- **End-to-end `S3a` for an injective binding function** (no collision term; live-key expectation
form, summable by `summable_binding_ideal_bound`). Same `WellFormed`-policy guard, abortable
`choose`/`issue`, non-uniform-advice `snap`, and single-target, single-show, same-nullifier,
stored-issuer-index scope as `e2e_S3a`. -/
theorem e2e_S3a_ideal [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M)
    (hinj : Function.Injective cfg.bind.bind) {σ₀ σ₁ : Type} (A : ComposedBinder cfg σ₀ σ₁) :
    Pr[cfg.bindingExp A Prod.snd] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
            (cfg.bindingRedAt snap.state snap.aux T A Prod.snd) : ℝ) := by
  refine pr_bindingExp_le_of_snap cfg A Prod.snd _ (summable_binding_ideal_bound cfg A Prod.snd)
    (fun snap ht => by simp [ht]) fun snap _ T ht => ?_
  simp only [ht]
  exact_mod_cast Endorsement.S3a_ideal cfg.ihat cfg.bind T
    (cfg.bindingRedAt snap.state snap.aux T A Prod.snd) hinj

/-- **End-to-end `S3b` for an injective binding function** (no collision term; live-key expectation
form, summable by `summable_binding_ideal_bound`). Same `WellFormed`-policy guard, abortable
`choose`/`issue`, non-uniform-advice `snap`, and single-target, single-show, same-nullifier,
stored-issuer-index scope as `e2e_S3b`. -/
theorem e2e_S3b_ideal [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    (cfg : Config K N M) (hinj : Function.Injective cfg.bind.bind) {σ₀ σ₁ : Type}
    (A : ComposedBinder cfg σ₀ σ₁) :
    Pr[cfg.bindingExp A Prod.fst] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
            (cfg.bindingRedAt snap.state snap.aux T A Prod.fst) : ℝ) := by
  refine pr_bindingExp_le_of_snap cfg A Prod.fst _ (summable_binding_ideal_bound cfg A Prod.fst)
    (fun snap ht => by simp [ht]) fun snap _ T ht => ?_
  simp only [ht]
  exact_mod_cast Endorsement.S3b_ideal cfg.ihat cfg.bind T
    (cfg.bindingRedAt snap.state snap.aux T A Prod.fst) hinj

private theorem pr_joint_le_ufAdv (cfg : Config K N M) (A : Adversary K N M β)
    {P : JointState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, JInv cfg st → st.auth.forged = false → ¬P st) :
    Pr[cfg.jointExp (fun _ st => decide (P st)) A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  rw [← cfg.pr_authForged_eq_ufAdv A]
  refine pr_game_le_one (cfg.jointGame fun _ _ => false) _ (fun _ st => st.auth.forged) A
    fun z hz hbad => ?_
  by_contra hf
  exact h z.2 (jinv_of_mem_support cfg _ A z hz) (by simpa using hf) (of_decide_eq_true hbad)

private theorem pr_joint_le_eufAdv (cfg : Config K N M) (A : Adversary K N M β)
    {P : JointState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, JInv cfg st → st.auth.eufForged = false → ¬P st) :
    Pr[cfg.jointExp (fun _ st => decide (P st)) A] ≤ cfg.auth.eufAdv (cfg.authAdv A) := by
  rw [← cfg.pr_authEufForged_eq_eufAdv A]
  refine pr_game_le_one (cfg.jointGame fun _ _ => false) _ (fun _ st => st.auth.eufForged) A
    fun z hz hbad => ?_
  by_contra hf
  exact h z.2 (jinv_of_mem_support cfg _ A z hz) (by simpa using hf) (of_decide_eq_true hbad)

private theorem pr_joint_eq_zero (cfg : Config K N M) (A : Adversary K N M β)
    {P : JointState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, JInv cfg st → ¬P st) :
    Pr[cfg.jointExp (fun _ st => decide (P st)) A] = 0 :=
  pr_game_eq_zero _ A fun z hz => decide_eq_false (h z.2 (jinv_of_mem_support cfg _ A z hz))

/-- **End-to-end spend-context authenticity.** A presentation accepted under an uncorrupted key
answers a challenge issued by a Relying Party sharing that key, except with probability at most
`cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_spend_context (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[spendContext_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_unbackedPresentation hf

/-- **End-to-end `S7` (tag-exact receipt authenticity).** A Relying Party with an uncorrupted key
opens a session only on a receipt (including its exact tag) issued for an accepted presentation
under that key, except with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S7 (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S7_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_unbackedSession hf

/-- **End-to-end payload-level `S7` (receipt `spent`-payload authenticity).** A Relying Party with
an uncorrupted key opens a session only on a receipt whose `spent` payload (ignoring the tag)
matches an accepted presentation under a Relying Party sharing that key, except with probability at
most `cfg.auth.eufAdv (cfg.authAdv A)` (existential, rather than strong, unforgeability). -/
theorem e2e_S7_payload (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S7_payload_game cfg A] ≤ cfg.auth.eufAdv (cfg.authAdv A) :=
  pr_joint_le_eufAdv cfg A fun _ h he => h.mod.not_unbackedSessionPayload he

/-- **End-to-end `S7` with verified-Credential backing.** Every session opened by an
uncorrupted-key Relying Party `q.rp` is backed by an accepted, verified Credential presentation at
its own Moderator for some origin `e.presentation.origin` sharing `q.rp`'s key index (not
necessarily `q.rp` itself; see `e2e_S7_origin`), matching its receipt, nullifier, spend amount, and
`cfg.spendChal` evaluated at `e.presentation.origin`, except with probability at most
`cfg.auth.ufAdv (cfg.authAdv A)`. Note that `Config.spendChal` is unconstrained (no injectivity or
collision-resistance assumption, and no Credential-level challenge-binding or non-malleability
theorem is proved here; the bound holds even if `spendChal` is constant). -/
theorem e2e_S7_cred (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S7_cred_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  refine pr_joint_le_ufAdv cfg A fun st h hf ⟨q, hq, hk, hno⟩ => hno ?_
  obtain ⟨e, he, hkey, hrec, hm, hseen, hver⟩ := h.session_backed_by_verified_pres hf hq hk
  rw [hm] at hseen hver
  exact ⟨e, he, hkey, hrec, hseen, hver⟩

/-- **End-to-end `S7` with exact-origin attribution.** Under `cfg.OriginBound` (`FIX_ORIGIN` or
injective `keyOf`), every session opened by an uncorrupted-key Relying Party `r` is backed by a
presentation accepted for `r` itself (not merely another Relying Party sharing `r`'s key), except
with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S7_origin (cfg : Config K N M) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[S7_origin_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_unbackedSessionExact hf horig

/-- **End-to-end `S9` (cross-Relying-Party origin binding).** Under `FIX_ORIGIN` or injective
`keyOf`, two distinct uncorrupted-key Relying Parties never open sessions on the same receipt
body, except with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S9 (cfg : Config K N M) (horig : cfg.OriginBound) (A : Adversary K N M β) :
    Pr[S9_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf =>
    horig.elim (fun ho => h.mod.not_sharedReceipt_of_origin ho)
      (fun hinj => h.mod.not_sharedReceipt_of_injective hf hinj)

/-- Under `FIX_ORIGIN`, the adversary wins `S9_game` with probability zero. -/
theorem e2e_S9_eq_zero (cfg : Config K N M) (ho : cfg.deploy.fixes.origin = true)
    (A : Adversary K N M β) : Pr[S9_game cfg A] = 0 :=
  pr_joint_eq_zero cfg A fun _ h => h.mod.not_sharedReceipt_of_origin ho

/-! ### Single-use, replay and revocation enforcement (`S5`, `S8`, `S10`, `S10b`) -/

/-- **End-to-end `S5` (single-use nullifiers across all three layers).** The adversary causes a
duplicate Endorsement nullifier, Credential `(ctx, nf)` pair, or Moderation nullifier in any
Moderator's oracle-enforced ledger with probability exactly zero, for every setting of `Fixes` and
every corruption pattern (here `corruptModerator` models key leakage, not an arbitrary corrupted
Moderator skipping its own nullifier store). -/
theorem e2e_S5 (cfg : Config K N M) (A : Adversary K N M β) : Pr[S5_game cfg A] = 0 := by
  refine pr_joint_eq_zero cfg A fun _ h hbad => ?_
  rcases hbad with hm | ⟨m, hc⟩ | ⟨m, he⟩
  · exact h.mod.not_nullifierReuse hm
  · exact hc (h.cred m).nodup_seen
  · exact he (h.endorse.spent_nodup m)

/-- **End-to-end `S8` (no receipt replay at one Relying Party).** Under `FIX_SPEND_NONCE`, the
adversary causes a Relying Party's oracle-enforced state to open two sessions on the same receipt
body with probability exactly zero (here `corruptRP` models key leakage; a real-world corrupted
Relying Party need not enforce `spendNonce`). -/
theorem e2e_S8 (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (A : Adversary K N M β) : Pr[S8_game cfg A] = 0 :=
  pr_joint_eq_zero cfg A fun _ h => h.mod.not_receiptReuse hn

/-- **End-to-end nullifier-level `S8`.** Under `FIX_SPEND_NONCE`, no uncorrupted-key Relying Party
opens two sessions carrying the same nullifier, except with probability at most
`cfg.auth.eufAdv (cfg.authAdv A)` (existential, rather than strong, unforgeability). -/
theorem e2e_S8_nullifier (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (A : Adversary K N M β) :
    Pr[S8_nullifier_game cfg A] ≤ cfg.auth.eufAdv (cfg.authAdv A) :=
  pr_joint_le_eufAdv cfg A fun _ h he => h.mod.not_sessionNullifierReuse he hn

/-- **End-to-end `S10` (refund enforcement under `FIX_ZERO_DEFAULT + FIX_ONE_UPDATE`).** No
presentation under an uncorrupted key is credited a positive refund exceeding every grant issued
for its receipt by a Relying Party sharing that key (so if no grant exists or every such grant is
`0`, it is credited `0`), except with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S10 (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hone : cfg.deploy.fixes.oneUpdate = true) (A : Adversary K N M β) :
    Pr[S10_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_excessRefund hf hz (Or.inl hone)

/-- **End-to-end `S10` without `FIX_ONE_UPDATE`.** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`
and origin binding (`FIX_ORIGIN` or injective `keyOf`), `S10_game` is won with probability at
most `cfg.auth.ufAdv (cfg.authAdv A)`, even though `jointGame` genuinely invokes `act.update`
again for distinct refund amounts when `oneUpdate = false` (relying on idempotent caching of
repeated `(presentation, amount)` requests). -/
theorem e2e_S10_nonce (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[S10_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_excessRefund hf hz (Or.inr ⟨hn, horig⟩)

/-- **End-to-end strict revocation (`S10_revoke`, in `jointGame`).** Under `FIX_ZERO_DEFAULT`,
`FIX_SPEND_NONCE` and origin binding (`cfg.OriginBound`), once a Relying Party sharing
`pr.origin`'s uncorrupted key grants refund `0` for `pr.receipt`, every Credential update issued
and cached for `pr` carries refund `0` (yielding a balance-`0` replacement on a full-balance spend
by `JInv.revoked_replacement_balance_zero`), except with probability at most
`cfg.auth.ufAdv (cfg.authAdv A)`. (Preventing a balance-`0` replacement from funding a future spend
is proved separately in `revGame` by `e2e_S6`; the two games are not yet composed into one.) -/
theorem e2e_S10_revoke (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[S10_revoke_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  refine pr_joint_le_ufAdv cfg A fun _ h hf ⟨⟨u, upd⟩, hu, hk, hne, g, hg, hkg, hrg, ha⟩ => ?_
  exact hne (h.revoked_update_zero_of_nonce hf hz hn horig hk hg hkg hrg ha hu rfl)

/-- **End-to-end all-zero revocation (`S10_unfunded`).** Under `FIX_ZERO_DEFAULT` (for any
`oneUpdate`, in particular `FIX_ZERO_DEFAULT + FIX_ONE_UPDATE`), whenever no positive refund is
granted for `pr.receipt` under `pr.origin`'s uncorrupted key, every Credential update issued and
cached for `pr` carries refund `0`, except with probability at most
`cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S10_revoke_all_zero (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (A : Adversary K N M β) :
    Pr[S10_unfunded_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  refine pr_joint_le_ufAdv cfg A fun _ h hf ⟨⟨u, upd⟩, hu, hk, hne, hall⟩ => ?_
  exact hne (h.revoked_update_zero_of_all_zero hf hz hk hall hu rfl)

/-- **End-to-end `S10b` (refund-context authenticity).** Every Relying-Party-initiated update
under an uncorrupted key carries a refund granted for that receipt by a Relying Party sharing
that key, except with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S10b (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S10b_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_ungrantedRefund hf

end Binding

/-! ### End-to-end revocation sticks (`S6`) -/

private theorem revokedRpSpend_imp_bad {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]
    {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    {m : Fin M} {st : RevState K N M} (hinv : RevInv cfg Valid st)
    (hbad : RevokedRpSpend cfg m st) :
    revActBad true m st = true ∨ st.auth.forged = true := by
  obtain ⟨hm, q, hq, hqm, hk, hrev⟩ := hbad
  by_cases hf : st.auth.forged = true
  · exact Or.inr hf
  have hf' : st.auth.forged = false := by simpa using hf
  obtain ⟨pr, hpr, hkey, hrec⟩ := hinv.mod.session_auth hf' q hq hk
  have hpm : pr.receipt.spent.params.moderator = m := by
    rw [← hinv.mod.presented_moderator pr hpr, hkey, hqm]
  have hkind := hinv.presented_origin_kind pr hpr
  dsimp only at hkind
  rw [hpm, hrec] at hkind
  rcases hkind with hcov | hacc
  · exact absurd hcov (Credential.not_covered_of_spendsRevoked hrev)
  · left
    simp only [revActBad, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hm, ⟨_, hacc, hrev⟩⟩

section Revocation

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- **Moderator-level `S6` in `revGame`.** An uncorrupted Moderator `m` accepts a submitted
presentation satisfying `Credential.SpendsRevoked` against `m`'s *final* `notes` (positive spend
on a nullifier held by at least one honest note in `cfg.credCtx m`, with all such notes of balance
`0`, excluding collisions with positive-balance honest notes) with probability at most
`actHonestZeroForgeAdv` of `cfg.revActAdv pnf m A` (does not require `ActScheme.Correct` or any
`Moderation.Fixes`). Whenever `A` makes at most `q` queries, `cfg.revActAdv pnf m A` makes at most
`q` queries (`Config.isQueryBounded_revActAdv`). Lives in `revGame` (separate from `jointGame`;
see `e2e_S6` for the `HonestQuery`, `finalize`, and decoupled-`endorse` scope). -/
theorem e2e_S6_mod (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => revActBad true m st) A] ≤
      Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) :=
  cfg.pr_revActBad_le_zeroForge pnf m A

/-- **End-to-end `S6` in `revGame` (a revoked Credential cannot fund a future Relying Party
spend).** For a correct Credential scheme with a public nullifier, even when the adversary reveals
every honest Client's Credential (including balance-`0` replacements produced by
`honestSpend_revoke_zero`) and adaptively corrupts other Moderators and Relying Parties, no
uncorrupted-key Relying Party of an uncorrupted Moderator `m` opens a positive-spend session whose
nullifier satisfies `Credential.SpendsRevoked` in `cfg.credCtx m` (at least one honest note in
`m`'s *final* `notes` carries `(cfg.credCtx m, nf)`, and every such note has balance `0` —
excluding collisions with positive-balance honest notes rather than paying a birthday term;
fresh-nullifier forgery is `e2e_S6_cover`), except with probability at most
`actHonestZeroForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`. Whenever `A` makes at
most `q` queries, `revActAdv` makes at most `q` (`Config.isQueryBounded_revActAdv`) and
`revAuthAdv` makes at most `max 2 cfg.maxRps * q` (`Config.isQueryBounded_revAuthAdv`).

**Scope (`revGame` vs. `jointGame`):** `revGame` is separate from `jointGame` (not composed with
`e2e_S10_revoke` in one game). Because `RevQuery.honestSpend` takes `refund` directly from `A` and
settles atomically, `e2e_S6` requires none of `Moderation.Fixes` and does not itself enforce
`authorize r x 0 → refund = 0`. `RevQuery.finalize` verifies `.refund` tags and records
`mod.updates` without calling `act.update`, `RevQuery.endorse` is decoupled from `honestIssue`, and
`revGame` inherits `Credential.HonestQuery`'s restrictions (no raw malicious issuance, no update on
`submitSpend`, atomic `honestSpend` settlement). -/
theorem e2e_S6 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[S6_game cfg pnf m A] ≤
      Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  have hunion := pr_game_le_two (cfg.revGame pnf fun _ _ => false)
    (fun _ st => decide (RevokedRpSpend cfg m st))
    (fun _ st => revActBad true m st)
    (fun _ st => st.auth.forged) A fun z hz hbad =>
      revokedRpSpend_imp_bad (revInv_of_mem_support hact pnf _ A z hz) (of_decide_eq_true hbad)
  refine hunion.trans ?_
  rw [show Pr[((cfg.revGame pnf fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (cfg.pr_revActBad_le_zeroForge pnf m A) _

/-- **Simultaneous end-to-end `S6` across all `M` Moderators in `revGame`.** The authenticator term
is paid only once. Shares all scope caveats of `e2e_S6`: `revGame` is separate from `jointGame`
(not composed with `e2e_S10_revoke`), requires no `Moderation.Fixes` (`honestSpend` takes `refund`
directly from `A`), `RevQuery.finalize` does not invoke `act.update`, `endorse` is decoupled from
`honestIssue`, `SpendsRevoked` is checked against each `m`'s *final* `notes` in `cfg.credCtx m`
(excluding collisions with positive-balance honest notes), and `Credential.HonestQuery` excludes
raw malicious issuance and updates on `submitSpend`. -/
theorem e2e_S6_any (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) :
    Pr[S6_any_game cfg pnf A] ≤
      (∑ m : Fin M, Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A)) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  let G := cfg.revGame (β := β) pnf fun _ _ => false
  have h1 := pr_game_le_two G
    (fun _ st => decide (∃ m : Fin M, RevokedRpSpend cfg m st))
    (fun _ st => decide (∃ m : Fin M, revActBad true m st = true))
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      obtain ⟨m, hm⟩ := of_decide_eq_true hbad
      rcases revokedRpSpend_imp_bad (revInv_of_mem_support hact pnf _ A z hz) hm with ha | hf
      · exact Or.inl (decide_eq_true ⟨m, ha⟩)
      · exact Or.inr hf
  have h2 := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G
      (fun _ st => decide (∃ m : Fin M, revActBad true m st = true))
      (fun m _ st => revActBad true m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, hm⟩)
  have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ =>
    cfg.pr_revActBad_le_zeroForge pnf m A
  refine h1.trans ?_
  rw [show Pr[(G.withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (h2.trans h3) _

/-- **End-to-end `S6` coverage in `revGame`.** Every session opened by an uncorrupted-key Relying
Party of an uncorrupted Moderator `m` is covered (`Credential.Covered`) by an honest note in `m`'s
*final* `notes` with context `cfg.credCtx m`, matching nullifier, and balance at least `spend`
(so collisions with higher-balance honest notes count as covered), except with probability at most
`actHonestForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`. Shares `e2e_S6`'s
`revGame` scope: separate from `jointGame`, independent of `Moderation.Fixes`, `RevQuery.finalize`
does not invoke `act.update`, `endorse` is decoupled from `honestIssue`, and
`Credential.HonestQuery` excludes raw malicious issuance and updates on `submitSpend` (with atomic
`honestSpend` settlement). -/
theorem e2e_S6_cover (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[S6_cover_game cfg pnf m A] ≤
      Credential.actHonestForgeAdv cfg.act (cfg.revActAdv pnf m A) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  have hunion := pr_game_le_two (cfg.revGame pnf fun _ _ => false)
    (fun _ st => decide (UncoveredRpSpend cfg m st))
    (fun _ st => revActBad false m st)
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      have hinv := revInv_of_mem_support hact pnf _ A z hz
      obtain ⟨hm, q, hq, hqm, hk, hnc⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact Or.inr hf
      have hf' : z.2.auth.forged = false := by simpa using hf
      obtain ⟨pr, hpr, hkey, hrec⟩ := hinv.mod.session_auth hf' q hq hk
      have hpm : pr.receipt.spent.params.moderator = m := by
        rw [← hinv.mod.presented_moderator pr hpr, hkey, hqm]
      have hkind := hinv.presented_origin_kind pr hpr
      dsimp only at hkind
      rw [hpm, hrec] at hkind
      rcases hkind with hcov | hacc
      · exact absurd hcov hnc
      · left
        simp only [revActBad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hm, ⟨_, hacc, hnc⟩⟩
  refine hunion.trans ?_
  rw [show Pr[((cfg.revGame pnf fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (cfg.pr_revActBad_le_forge pnf m A) _

end Revocation

/-! ### Simultaneous bounds, global/`(ctx, nf)` `S8`, exact-origin, 3-way splits, and `revGame`
moderation companions -/

section ExtendedJoint

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Presentation-level `S4` violation at Moderator `m` in `jointGame`: `m` is uncorrupted, yet the
sum of `spend` across `m`'s accepted Moderation presentations exceeds `initBal m` times the number
of accepted `redeemIssue` redemptions at `m` plus the sum of `m`'s recorded Moderation updates. -/
def PresentedSpendViolation (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧
    (cfg.initBal m).val * (st.redemptionsAt m).length +
      ((st.updatesAt m).map fun u => u.amount.val).sum <
      ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum

/-- Decidability of `PresentedSpendViolation`. -/
instance (cfg : Config K N M) (m : Fin M) (st : JointState K N M) :
    Decidable (PresentedSpendViolation cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ < _))

omit [DecidableEq K.cred.Ctx] [DecidableEq K.KeyIdx] in
private theorem presentedSpendViolation_imp_actBad {cfg : Config K N M} {m : Fin M}
    {st : JointState K N M} (hinv : JInv cfg st) (hbad : PresentedSpendViolation cfg m st) :
    cfg.actBad m st = true := by
  obtain ⟨hm, hlt⟩ := hbad
  have hnc : ¬(st.cred.inst m).ledger.Conserved (cfg.credCtx m) := by
    unfold Credential.Ledger.Conserved
    rw [hinv.spend.spent_eq m, hinv.redeem.granted_eq m, ← hinv.redeem.issuances_eq m,
      hinv.spend.refunded_eq m]
    exact not_le.mpr hlt
  simp [Config.actBad, hm, hnc]

private theorem pr_joint_le_collAdv (cfg : Config K N M) (A : Adversary K N M β)
    {P : JointState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, JInv cfg st → Moderation.ChallengeLogged cfg.deploy st.mod st.auth →
      st.auth.collided = false → ¬P st) :
    Pr[cfg.jointExp (fun _ st => decide (P st)) A] ≤ cfg.auth.collAdv (cfg.authAdv A) := by
  rw [← cfg.pr_authCollided_eq_collAdv A]
  refine pr_game_le_one (cfg.jointGame fun _ _ => false) _ (fun _ st => st.auth.collided) A
    fun z hz hbad => ?_
  by_contra hc
  exact h z.2 (jinv_of_mem_support cfg _ A z hz)
    (challengeLogged_of_mem_support_joint cfg _ A z hz) (by simpa using hc)
    (of_decide_eq_true hbad)

/-- **Simultaneous composed `S1`** across all `M` Moderators, via a union bound summing over
`m : Fin M` (factor `M`, unlike `Endorsement.adaptive_S1S2_le`'s factor-1 bound). -/
theorem e2e_S1_any [DecidableEq K.endorse.Context] (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (∃ m : Fin M, cfg.PolicyHonest m st.anchorPKs ∧
        st.anchorGrants cfg m = 0 ∧ 0 < (st.redemptionsAt m).length)) A] ≤
      ∑ m : Fin M, (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  let G := cfg.jointGame (β := β) fun _ _ => false
  refine (pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G _
      (fun m _ st => decide (cfg.PolicyHonest m st.anchorPKs ∧
        st.anchorGrants cfg m = 0 ∧ 0 < (st.redemptionsAt m).length)) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, decide_eq_true hm⟩)).trans ?_
  exact Finset.sum_le_sum fun m _ => e2e_S1 cfg m A

/-- **Simultaneous composed `S2`** across all `M` Moderators, via a union bound summing over
`m : Fin M` (factor `M`, unlike `Endorsement.adaptive_S1S2_le`'s factor-1 bound). -/
theorem e2e_S2_any [DecidableEq K.endorse.Context] (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (∃ m : Fin M, cfg.PolicyHonest m st.anchorPKs ∧
        st.showLimit cfg m * st.anchorGrants cfg m < (st.redemptionsAt m).length)) A] ≤
      ∑ m : Fin M, (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  let G := cfg.jointGame (β := β) fun _ _ => false
  refine (pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G _
      (fun m _ st => decide (cfg.PolicyHonest m st.anchorPKs ∧
        st.showLimit cfg m * st.anchorGrants cfg m < (st.redemptionsAt m).length)) A
      fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, decide_eq_true hm⟩)).trans ?_
  exact Finset.sum_le_sum fun m _ => e2e_S2 cfg m A

/-- **Simultaneous composed `S4`** across all `M` Moderators (under `FIX_ONE_UPDATE`). -/
theorem e2e_S4_any (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (∃ m : Fin M, cfg.actBad m st = true)) A] ≤
      ∑ m : Fin M, Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  let G := cfg.jointGame (β := β) fun _ _ => false
  refine (pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G _
      (fun m _ st => cfg.actBad m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, hm⟩)).trans ?_
  exact Finset.sum_le_sum fun m _ => e2e_S4 cfg hone m A

/-- **Composed `S4` stated directly on accepted Moderation presentations** (`st.presentedAt m`),
initial redemptions (`st.redemptionsAt m`), and recorded updates (`st.updatesAt m`). -/
theorem e2e_S4_presented (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (PresentedSpendViolation cfg m st)) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdv m A) :=
  (pr_game_le_one (cfg.jointGame fun _ _ => false) _ (fun _ st => cfg.actBad m st) A
    fun z hz hb => presentedSpendViolation_imp_actBad (jinv_of_mem_support cfg _ A z hz)
      (of_decide_eq_true hb)).trans (e2e_S4 cfg hone m A)

/-- **Simultaneous presentation-level composed `S4`** across all `M` Moderators. -/
theorem e2e_S4_presented_any (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (∃ m : Fin M, PresentedSpendViolation cfg m st)) A] ≤
      ∑ m : Fin M, Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  let G := cfg.jointGame (β := β) fun _ _ => false
  refine (pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G _
      (fun m _ st => decide (PresentedSpendViolation cfg m st)) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, decide_eq_true hm⟩)).trans ?_
  exact Finset.sum_le_sum fun m _ => e2e_S4_presented cfg hone m A

/-- **Composed `S4` with zero initial balance (blocked-only initial issuance).** When
`cfg.initBal m = 0` (permitted because `Config.initBal : Fin M → U16` is unconstrained), initial
`redeemIssue` calls contribute zero credits, so total presented spend at an uncorrupted Moderator
`m` exceeds recorded update refunds with probability at most `actConservationAdv` alone (no
`ihatOneMoreAdv` term and no `PolicyHonest` assumption). Zero total spend follows only when no
positive updates are recorded at `m`. -/
theorem e2e_S4_zero_init (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true)
    (m : Fin M) (hzero : cfg.initBal m = 0) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        ((st.updatesAt m).map fun u => u.amount.val).sum <
          ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum)) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (PresentedSpendViolation cfg m st)) A fun _ _ hb => ?_).trans
    (e2e_S4_presented cfg hone m A)
  obtain ⟨hm, hlt⟩ := of_decide_eq_true hb
  exact decide_eq_true ⟨hm, by simpa [hzero] using hlt⟩

/-- **End-to-end global `S8` (full `Spent` payload).** Under `FIX_SPEND_NONCE` and `FIX_ORIGIN`, no
two sessions anywhere in `jointGame` share a `Spent` receipt payload. -/
theorem e2e_S8_global (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (ho : cfg.deploy.fixes.origin = true) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (Moderation.GlobalReceiptReuse st.mod)) A] = 0 :=
  pr_joint_eq_zero cfg A fun _ h => h.mod.not_globalReceiptReuse hn ho

/-- **End-to-end per-Relying-Party `(ctx, nf)`-keyed `S8`.** Under `FIX_SPEND_NONCE`, no Relying
Party (including corrupted Relying Parties) opens two sessions with the same
`(spend_context, nullifier)` pair, except with probability at most
`cfg.auth.collAdv (cfg.authAdv A)`. Here `collAdv` is an undischarged **known-key**
collision-resistance assumption: it includes corrupted-key `issue` (and `forge`) queries after
`corruptRP` or `corruptModerator` reveals a key, so it is not implied by PRF or SUF-CMA security and
is trivially broken on CBC-MAC, CMAC, or GMAC once any single key is corrupted (see
`AuthScheme.collAdv`). -/
theorem e2e_S8_ctx (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (Moderation.CtxNfReuse st.mod)) A] ≤
      cfg.auth.collAdv (cfg.authAdv A) :=
  pr_joint_le_collAdv cfg A fun _ h hcl hc => h.mod.not_ctxNfReuse hcl hc hn

/-- **End-to-end global `(ctx, nf)`-keyed `S8`.** Under `FIX_SPEND_NONCE` and `cfg.OriginBound`, no
two sessions anywhere in `jointGame` (including corrupted Relying Parties' sessions) share
`(spend_context, nullifier)`, except with probability at most `cfg.auth.collAdv (cfg.authAdv A)`.
Here `collAdv` is an undischarged **known-key** collision-resistance assumption: it includes
corrupted-key `issue` (and `forge`) queries after `corruptRP` or `corruptModerator` reveals a key,
so it is not implied by PRF or SUF-CMA security and is trivially broken on CBC-MAC, CMAC, or GMAC
once any single key is corrupted (see `AuthScheme.collAdv`). -/
theorem e2e_S8_global_ctx (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (Moderation.GlobalCtxNfReuse st.mod)) A] ≤
      cfg.auth.collAdv (cfg.authAdv A) :=
  pr_joint_le_collAdv cfg A fun _ h hcl hc => h.mod.not_globalCtxNfReuse hcl hc hn horig

/-- **End-to-end exact-origin spend-context authenticity.** -/
theorem e2e_spend_context_exact (cfg : Config K N M) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st =>
        decide (Moderation.UnbackedPresentationExact cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_unbackedPresentationExact hf horig

/-- **End-to-end exact-origin `S10`.** -/
theorem e2e_S10_exact (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (horig : cfg.OriginBound)
    (hupd : cfg.deploy.fixes.oneUpdate = true ∨ cfg.deploy.fixes.spendNonce = true)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st =>
        decide (Moderation.ExcessRefundExact cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_excessRefundExact hf hz horig hupd

/-- **End-to-end exact-origin `S10b`.** -/
theorem e2e_S10b_exact (cfg : Config K N M) (horig : cfg.OriginBound) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st =>
        decide (Moderation.UngrantedRefundExact cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.authAdv A) :=
  pr_joint_le_ufAdv cfg A fun _ h hf => h.mod.not_ungrantedRefundExact hf horig

/-- Three-way authenticator-forgery split of `e2e_rate_limit_u16` (`freshAdv + crossRoleAdv +
rebindAdv`). -/
theorem e2e_rate_limit_u16_split [DecidableEq K.endorse.Context] (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        (cfg.auth.freshAdv (cfg.authAdv A) +
          cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
          cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A)) :=
  (e2e_rate_limit_u16 cfg hz hone hn horig m A).trans
    (add_le_add le_rfl (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A)))

/-- Three-way authenticator-forgery split of `e2e_S7`. -/
theorem e2e_S7_split (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S7_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S7 cfg A).trans (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

/-- Three-way authenticator-forgery split of `e2e_S7_origin`. -/
theorem e2e_S7_origin_split (cfg : Config K N M) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[S7_origin_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S7_origin cfg horig A).trans (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

/-- Three-way authenticator-forgery split of `e2e_S9`. -/
theorem e2e_S9_split (cfg : Config K N M) (horig : cfg.OriginBound) (A : Adversary K N M β) :
    Pr[S9_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S9 cfg horig A).trans (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

/-- Three-way authenticator-forgery split of `e2e_S10`. -/
theorem e2e_S10_split (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hone : cfg.deploy.fixes.oneUpdate = true) (A : Adversary K N M β) :
    Pr[S10_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S10 cfg hz hone A).trans (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

/-- Three-way authenticator-forgery split of `e2e_S10_nonce`. -/
theorem e2e_S10_nonce_split (cfg : Config K N M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : Adversary K N M β) :
    Pr[S10_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S10_nonce cfg hz hn horig A).trans
    (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

/-- Three-way authenticator-forgery split of `e2e_S10b`. -/
theorem e2e_S10b_split (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S10b_game cfg A] ≤
      cfg.auth.freshAdv (cfg.authAdv A) +
        cfg.auth.crossRoleAdv Moderation.Msg.role (cfg.authAdv A) +
        cfg.auth.rebindAdv Moderation.Msg.role (cfg.authAdv A) :=
  (e2e_S10b cfg A).trans (cfg.auth.ufAdv_le_split Moderation.Msg.role (cfg.authAdv A))

end ExtendedJoint

section ExtendedRevocation

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- **Simultaneous Moderator-level `S6` in `revGame`** across all `M` Moderators (does not require
`ActScheme.Correct` or any `Moderation.Fixes`). -/
theorem e2e_S6_mod_any (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => decide (∃ m : Fin M, revActBad true m st = true)) A] ≤
      ∑ m : Fin M, Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) := by
  let G := cfg.revGame (β := β) pnf fun _ _ => false
  refine (pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G _
      (fun m _ st => revActBad true m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, hm⟩)).trans ?_
  exact Finset.sum_le_sum fun m _ => e2e_S6_mod cfg pnf m A

/-- **Simultaneous end-to-end `S6` coverage in `revGame`** across all `M` Moderators (the
authenticator term is paid only once; shares `e2e_S6_cover`'s `revGame` scope). -/
theorem e2e_S6_cover_any (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => decide (∃ m : Fin M, UncoveredRpSpend cfg m st)) A] ≤
      (∑ m : Fin M, Credential.actHonestForgeAdv cfg.act (cfg.revActAdv pnf m A)) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  let G := cfg.revGame (β := β) pnf fun _ _ => false
  have h1 := pr_game_le_two G
    (fun _ st => decide (∃ m : Fin M, UncoveredRpSpend cfg m st))
    (fun _ st => decide (∃ m : Fin M, revActBad false m st = true))
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      have hinv := revInv_of_mem_support hact pnf _ A z hz
      obtain ⟨m, hm, q, hq, hqm, hk, hnc⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact Or.inr hf
      have hf' : z.2.auth.forged = false := by simpa using hf
      obtain ⟨pr, hpr, hkey, hrec⟩ := hinv.mod.session_auth hf' q hq hk
      have hpm : pr.receipt.spent.params.moderator = m := by
        rw [← hinv.mod.presented_moderator pr hpr, hkey, hqm]
      have hkind := hinv.presented_origin_kind pr hpr
      dsimp only at hkind
      rw [hpm, hrec] at hkind
      rcases hkind with hcov | hacc
      · exact absurd hcov hnc
      · refine Or.inl (decide_eq_true ⟨m, ?_⟩)
        simp only [revActBad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hm, ⟨_, hacc, hnc⟩⟩
  have h2 := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G
      (fun _ st => decide (∃ m : Fin M, revActBad false m st = true))
      (fun m _ st => revActBad false m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, hm⟩)
  have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ =>
    cfg.pr_revActBad_le_forge pnf m A
  refine h1.trans ?_
  rw [show Pr[(G.withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add (h2.trans h3) le_rfl

private theorem pr_rev_le_ufAdv (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β)
    {P : RevState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, RevInv cfg Valid st → st.auth.forged = false → ¬P st) :
    Pr[cfg.revExp pnf (fun _ st => decide (P st)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  rw [← cfg.pr_revAuthForged_eq_ufAdv pnf A]
  refine pr_game_le_one (cfg.revGame pnf fun _ _ => false) _ (fun _ st => st.auth.forged) A
    fun z hz hbad => ?_
  by_contra hf
  exact h z.2 (revInv_of_mem_support hact pnf _ A z hz) (by simpa using hf)
    (of_decide_eq_true hbad)

private theorem pr_rev_eq_zero (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β)
    {P : RevState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, RevInv cfg Valid st → ¬P st) :
    Pr[cfg.revExp pnf (fun _ st => decide (P st)) A] = 0 :=
  pr_game_eq_zero _ A fun z hz =>
    decide_eq_false (h z.2 (revInv_of_mem_support hact pnf _ A z hz))

/-- **`revGame` companion of `S5`:** no Moderator accepts a duplicate nullifier in `st.mod` during
`revGame` (separate from `jointGame`; `RevQuery.finalize` does not invoke `act.update`). Here `hact`
is carried only to reuse `revInv_of_mem_support`. -/
theorem e2e_rev_S5 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => decide (Moderation.NullifierReuse st.mod)) A] = 0 :=
  pr_rev_eq_zero cfg hact pnf A fun _ h => h.mod.not_nullifierReuse

/-- **`revGame` companion of `S7`** (tag-exact, up to shared key; `RevQuery.finalize` does not
invoke `act.update`; `hact` is carried only to reuse `revInv_of_mem_support`). -/
theorem e2e_rev_S7 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.UnbackedSession cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf => h.mod.not_unbackedSession hf

/-- **`revGame` companion of exact-origin `S7`** (`RevQuery.finalize` does not invoke
`act.update`; `hact` is carried only to reuse `revInv_of_mem_support`). -/
theorem e2e_rev_S7_origin (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (horig : cfg.OriginBound)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.UnbackedSessionExact cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf => h.mod.not_unbackedSessionExact hf horig

/-- **`revGame` companion of `S8`** (per-Relying-Party full `Spent` payload; separate from
`jointGame`, `RevQuery.finalize` does not invoke `act.update`, and `hact` is carried only to reuse
`revInv_of_mem_support`). -/
theorem e2e_rev_S8 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (hn : cfg.deploy.fixes.spendNonce = true) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => decide (Moderation.ReceiptReuse st.mod)) A] = 0 :=
  pr_rev_eq_zero cfg hact pnf A fun _ h => h.mod.not_receiptReuse hn

/-- **`revGame` companion of global `(ctx, nf)`-keyed `S8`**, bounded by
`cfg.auth.collAdv (cfg.revAuthAdv pnf A)` (separate from `jointGame`; `RevQuery.finalize` does not
invoke `act.update`; `hact` is carried only to reuse `revInv_of_mem_support`). Covers corrupted
Relying Parties' sessions too; `collAdv` is an undischarged **known-key** collision-resistance
assumption covering corrupted-key `issue` (and `forge`) queries after `corruptRP` or
`corruptModerator` reveals a key, so it is not implied by PRF or SUF-CMA security and is trivially
broken on CBC-MAC, CMAC, or GMAC once any single key is corrupted (see
`AuthScheme.collAdv`). -/
theorem e2e_rev_S8_global_ctx (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => decide (Moderation.GlobalCtxNfReuse st.mod)) A] ≤
      cfg.auth.collAdv (cfg.revAuthAdv pnf A) := by
  rw [← cfg.pr_revAuthCollided_eq_collAdv pnf A]
  refine pr_game_le_one (cfg.revGame pnf fun _ _ => false) _ (fun _ st => st.auth.collided) A
    fun z hz hbad => ?_
  by_contra hc
  exact (revInv_of_mem_support hact pnf _ A z hz).mod.not_globalCtxNfReuse
    (challengeLogged_of_mem_support_rev cfg pnf _ A z hz) (by simpa using hc) hn horig
    (of_decide_eq_true hbad)

/-- **`revGame` companion of `S9`** (cross-Relying-Party receipt uniqueness; separate from
`jointGame`, `RevQuery.finalize` does not invoke `act.update`, and `hact` is carried only to reuse
`revInv_of_mem_support`). -/
theorem e2e_rev_S9 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (horig : cfg.OriginBound)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.SharedReceipt cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf =>
    horig.elim (fun ho => h.mod.not_sharedReceipt_of_origin ho)
      (fun hinj => h.mod.not_sharedReceipt_of_injective hf hinj)

/-- **`revGame` companion of `S10`** (with `FIX_ONE_UPDATE`). Note: governs `st.mod.updates`
recorded by `RevQuery.finalize`, which does **not** invoke `act.update` (`RevQuery.honestSpend`
settles its Credential replacement atomically with an adversary-supplied `refund`). Here `hact` is
carried only to reuse `revInv_of_mem_support`. -/
theorem e2e_rev_S10 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.ExcessRefund cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf => h.mod.not_excessRefund hf hz (Or.inl hone)

/-- **`revGame` companion of `S10` without `FIX_ONE_UPDATE`** (governs `st.mod.updates`;
`RevQuery.finalize` does not invoke `act.update`; `hact` is carried only to reuse
`revInv_of_mem_support`). -/
theorem e2e_rev_S10_nonce (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.ExcessRefund cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf => h.mod.not_excessRefund hf hz (Or.inr ⟨hn, horig⟩)

/-- **`revGame` companion of `S10b`** (governs `st.mod.updates`; `RevQuery.finalize` does not
invoke `act.update`; `hact` is carried only to reuse `revInv_of_mem_support`). -/
theorem e2e_rev_S10b (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st =>
        decide (Moderation.UngrantedRefund cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) :=
  pr_rev_le_ufAdv cfg hact pnf A fun _ h hf => h.mod.not_ungrantedRefund hf

end ExtendedRevocation

end MoleSpec.Composed
