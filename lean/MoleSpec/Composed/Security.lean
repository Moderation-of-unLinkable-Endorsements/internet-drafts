module

public import MoleSpec.Composed.Reductions
import CslibFrontier.Probability.PMF.Event

/-!
# The composed protocol: end-to-end security theorems

Combining the joint invariants (`MoleSpec.Composed.Invariant`) with the explicit single-primitive
reductions (`MoleSpec.Composed.Reductions`) yields the end-to-end security theorems of the
three-layer MOLE protocol. Every bound is stated as a real probability `Pr[...]` against explicit
single-primitive advantages (with exact query-count bounds from `Reductions.lean`).

## Headline results

* **End-to-end rate limiting and spend cap:**
  * `e2e_rate_limit_u16`: at any uncorrupted Moderator `m` with an honest, well-formed Endorsement
    policy, even when other Moderators and *other* Relying Parties of `m` are adaptively
    corrupted, total spend across sessions of uncorrupted-key Relying Parties of `m` satisfies
    `honestRpSpend ≤ initBal * L * anchorGrants + honestRpRefunds` except with probability at most
    `ihatOneMoreAdv (ihatAdv m A) + actConservationAdv (actAdv m A) + auth.ufAdv (authAdv A)`.
    (Cancelling corrupted-key Relying Parties' refunds uses `Moderation.Deployment.CapOk`'s
    no-net-top-up bound `amount ≤ spend`.)
  * `e2e_rate_limit_u16_all_honest_rps`: when no Relying Party of `m` is directly corrupted,
    unfiltered `rpSpend ≤ initBal * L * anchorGrants + rpRefunds` holds with the same bound and
    without relying on `CapOk`'s `amount ≤ spend` bound.
  * `e2e_rate_limit_u16_any`: simultaneous/adaptive bound over all `m : Fin M` (summing the
    Endorsement and Credential terms over `m`, with a single `auth.ufAdv` term).
  * `e2e_rate_limit_u16_no_refunds`: when every honest-key grant at `m` is `0`,
    `honestRpSpend ≤ initBal * L * anchorGrants`.
  * `e2e_rate_limit_binary`: binary `Standing` (`initBal m = Standing.ok.toBalance = 1`)
    corollary bounding positive-spend sessions by `L * anchorGrants + honestOkGrants`.
  * `e2e_S1`, `e2e_S2`, `e2e_S4`: per-layer Endorsement zero-grant unforgeability, bounded
    multishow, and Credential conservation lifted into `jointGame`.
* **End-to-end issuance and origin binding:**
  * `e2e_S3a`, `e2e_S3b` (and `e2e_S3a_ideal`, `e2e_S3b_ideal`): an honest target Endorsement
    redemption cannot be accepted in `Query.redeemIssue` under a different `IssueReq` (`S3a`) or
    at a different Moderator (`S3b`) with the same nullifier, bounded by
    `ihatMalleateAdv + crAdv`.
  * `e2e_spend_context`, `e2e_S7`, `e2e_S7_cred`, `e2e_S7_origin`: spend-context authenticity,
    tag-exact receipt authenticity, verified-Credential backing for every honest-key Relying Party
    session, and exact-origin attribution under `FIX_ORIGIN`.
  * `e2e_S9`, `e2e_S9_eq_zero`: cross-Relying-Party receipt binding under `FIX_ORIGIN` (bound `0`)
    or injective `keyOf` (bound `ufAdv`).
* **Single-use, replay and end-to-end revocation enforcement:**
  * `e2e_S5`: no Moderator's oracle-enforced ledger reuses an Endorsement nullifier, a Credential
    `(ctx, nf)` pair, or a Moderation nullifier (probability `0`; `corruptModerator` leaks keys
    without bypassing the modeled oracle's ledger, whereas a real-world corrupted Moderator need
    not enforce its own store).
  * `e2e_S8`: under `FIX_SPEND_NONCE`, no Relying Party opens two sessions on the same receipt
    body (probability `0`).
  * `e2e_S10`, `e2e_S10_nonce`, `e2e_S10b`: refund enforcement and refund-context authenticity in
    `jointGame` (both under `FIX_ZERO_DEFAULT + FIX_ONE_UPDATE` and under
    `FIX_ZERO_DEFAULT + FIX_SPEND_NONCE + OriginBound`).
  * `e2e_S10_revoke`, `e2e_S10_revoke_all_zero`: once an uncorrupted-key Relying Party revokes a
    receipt (granting `0`), every cached Credential update issued for that receipt carries refund
    `0` (so on a full-balance spend, `JInv.revoked_replacement_balance_zero` yields a balance-`0`
    replacement Credential).
  * `e2e_S6_mod`, `e2e_S6`, `e2e_S6_any`, `e2e_S6_cover`: in `revGame`, even after leaking every
    honest Client's Credential via `reveal`, no uncorrupted-key Relying Party of an uncorrupted
    Moderator `m` opens a positive-spend session whose nullifier satisfies
    `Credential.SpendsRevoked` against `m`'s final `notes` in `credCtx m` (meaning at least one
    honest note in `credCtx m` has that nullifier and *all* such notes have balance `0`, excluding
    nullifier collisions with positive-balance honest notes rather than adding a birthday term),
    except with probability at most
    `actHonestZeroForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`.
    `e2e_S6_cover` covers fresh-nullifier or overspending sessions (`¬ Covered` in `credCtx m`).
    `revGame` inherits `Credential.HonestQuery`'s scope (no raw malicious issuance, no update
    returned on `submitSpend`, and atomic `honestSpend` settlement).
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
uncorrupted-key Relying Parties of `m` exceeds `initBal * L * anchorGrants + honestRpRefunds`. -/
def RateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.honestRpRefunds cfg m <
      st.honestRpSpend cfg m

/-- Decidability of `RateLimitViolation`. -/
instance [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Decidable (RateLimitViolation cfg m st) :=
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
uncorrupted-key Relying Parties of `m` exceeds `L * anchorGrants + honestOkGrants`. -/
def BinaryRateLimitViolation [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (st : JointState K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (∀ g ∈ st.honestGrants cfg m, g.amount.val ≤ 1) ∧
    st.showLimit cfg m * st.anchorGrants cfg m + st.honestOkGrants cfg m <
      st.honestPosSessions cfg m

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

/-- An uncorrupted-key Relying Party opened a session that is not backed by a recorded, verified
Credential presentation at its own Moderator with matching nullifier, spend amount and
`spendChal` (and matching key index and receipt). -/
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

/-- Exact-origin receipt-authenticity violation: an uncorrupted-key Relying Party `q.rp` opened a
session not backed by a presentation accepted for `q.rp` itself (not merely a Relying Party
sharing `q.rp`'s key). -/
def UnbackedOriginSession (cfg : Config K N M) (st : JointState K N M) : Prop :=
  ∃ q ∈ st.mod.sessions, cfg.deploy.keyOf q.rp ∉ st.auth.corrupted ∧
    ¬∃ pr ∈ st.mod.presented, pr.origin = q.rp ∧ pr.receipt = q.receipt

/-- Decidability of `UnbackedOriginSession`. -/
instance (cfg : Config K N M) (st : JointState K N M) : Decidable (UnbackedOriginSession cfg st) :=
  inferInstanceAs (Decidable (∃ q ∈ st.mod.sessions, _))

/-- Strict revocation violation: a Relying Party sharing `u.presentation.origin`'s uncorrupted key
granted refund `0` for `u.presentation.receipt`, yet the Moderator issued and cached a
positive-refund Credential update for that presentation. -/
def RevokedPositiveUpdate (cfg : Config K N M) (st : JointState K N M) : Prop :=
  ∃ p ∈ st.updCache, cfg.deploy.keyOf p.1.presentation.origin ∉ st.auth.corrupted ∧
    p.1.amount ≠ 0 ∧
    ∃ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf p.1.presentation.origin ∧
      g.receipt = p.1.presentation.receipt ∧ g.amount = 0

/-- Decidability of `RevokedPositiveUpdate`. -/
instance (cfg : Config K N M) (st : JointState K N M) : Decidable (RevokedPositiveUpdate cfg st) :=
  inferInstanceAs (Decidable (∃ p ∈ st.updCache, _))

/-- All-zero revocation violation: every grant under `u.presentation.origin`'s uncorrupted key for
`u.presentation.receipt` is `0` (or no grant exists), yet the Moderator issued and cached a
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

/-- End-to-end `S6` violation at Moderator `m`: `m` is uncorrupted, and some uncorrupted-key
Relying Party of `m` opened a session spending at least `1` credit on a nullifier belonging to
honest Credentials of `m` that all have balance `0`. -/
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

/-- Stronger coverage violation at Moderator `m`: `m` is uncorrupted, and some uncorrupted-key
Relying Party of `m` opened a session not covered by any honest Credential of `m` with matching
context, nullifier and balance at least `spend`. -/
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

/-- End-to-end 16-bit rate-limit experiment at Moderator `m`. -/
def rateLimitGame [DecidableEq K.endorse.Context] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (RateLimitViolation cfg m st)) A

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

/-- Composed `S7` experiment strengthened with verified-Credential backing. -/
def S7_cred_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (UnbackedCredSession cfg st)) A

/-- Composed `S7` experiment with exact Relying Party origin attribution. -/
def S7_origin_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (UnbackedOriginSession cfg st)) A

/-- Composed `S8` experiment (receipt replay at one Relying Party). -/
def S8_game (cfg : Config K N M) (A : Adversary K N M β) : Experiment :=
  cfg.jointExp (fun _ st => decide (Moderation.ReceiptReuse st.mod)) A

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

omit [DecidableEq K.endorse.Nullifier] in
/-- Composed end-to-end `S6` experiment at Moderator `m` (positive-spend RP session on a revoked
balance-zero honest Credential's nullifier). -/
def S6_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (RevokedRpSpend cfg m st)) A

omit [DecidableEq K.endorse.Nullifier] in
/-- Simultaneous composed `S6` experiment across all `M` Moderators. -/
def S6_any_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (∃ m : Fin M, RevokedRpSpend cfg m st)) A

omit [DecidableEq K.endorse.Nullifier] in
/-- Composed `S6` coverage experiment at Moderator `m`. -/
def S6_cover_game (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Experiment :=
  cfg.revExp pnf (fun _ st => decide (UncoveredRpSpend cfg m st)) A

end Experiments

/-! ### End-to-end rate limiting and per-layer conservation -/

section RateLimit

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- **Composed `S1` (zero-grant Endorsement unforgeability).** At Moderator `m`, with an honest
well-formed policy and zero matching Anchor grants, accepting any `redeemIssue` occurs with
probability at most `ihatOneMoreAdv` of `cfg.ihatAdv m A` (at most `q` queries). -/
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
`L * anchorGrants` with probability at most `ihatOneMoreAdv` of `cfg.ihatAdv m A`. -/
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
most `actConservationAdv` of `cfg.actAdv m A` (at most `2 * q` queries). -/
theorem e2e_S4 (cfg : Config K N M) (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M)
    (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.actBad m st) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdv m A) :=
  cfg.pr_actBad_le_actConservationAdv hone m A

variable [DecidableEq K.endorse.Context]

omit [DecidableEq K.cred.Ctx] in
private theorem rateLimitViolation_imp_bad {cfg : Config K N M} {m : Fin M}
    {st : JointState K N M} (hinv : JInv cfg st)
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

/-- **End-to-end 16-bit rate limit (total Relying Party spend cap).** Under `FIX_ZERO_DEFAULT`,
`FIX_ONE_UPDATE`, `FIX_SPEND_NONCE` and origin binding (`FIX_ORIGIN` or injective `keyOf`), for
every fixed Moderator `m`, the probability that `m` stays uncorrupted with an honest well-formed
Endorsement policy yet its uncorrupted-key Relying Parties accept sessions spending strictly more
than `initBal * L * anchorGrants + honestRpRefunds` is at most the sum of the three explicit
single-primitive advantages.

Other Moderators and other Relying Parties of `m` may be adaptively corrupted; cancelling refunds
for corrupted-key Relying Parties of `m` uses `Moderation.Deployment.CapOk`'s no-net-top-up
bound `amount ≤ spend`. For a `q`-query adversary `A`, the reductions make at most `q`
(`ihatAdv`), `2 * q` (`actAdv`), and `max 2 cfg.maxRps * q` (`authAdv`) queries. -/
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

/-- `e2e_rate_limit_u16` when `cfg.PolicyHonest m` holds for every vector of Anchor public keys,
removing `PolicyHonest` from the event. -/
theorem e2e_rate_limit_u16_of_policy (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (hpol : ∀ pks, cfg.PolicyHonest m pks) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m +
          st.honestRpRefunds cfg m < st.honestRpSpend cfg m)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  refine (pr_game_le_one (cfg.jointGame fun _ _ => false) _
    (fun _ st => decide (RateLimitViolation cfg m st)) A fun z _ hbad => ?_).trans
    (e2e_rate_limit_u16 cfg hz hone hn horig m A)
  obtain ⟨hm, hlt⟩ := of_decide_eq_true hbad
  exact decide_eq_true ⟨hm, hpol z.2.anchorPKs, hlt⟩

/-- **End-to-end 16-bit rate limit when all Relying Parties of `m` are honest.** Bounds the
unfiltered `rpSpend` by `initBal * L * anchorGrants + rpRefunds` without using `CapOk`'s
`amount ≤ spend` bound (other Moderators and their Relying Parties may still be corrupted). -/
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

/-- **Simultaneous end-to-end 16-bit rate limit across all `M` Moderators.** The adversary may
adaptively choose which uncorrupted Moderator to break; the authenticator term is paid only
once. -/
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

/-- **Zero-refund (all-revoked) rate-limit corollary.** When every honest-key Relying Party grant
at `m` is `0` (or none is issued), total honest-key RP spend at `m` cannot exceed
`initBal * L * anchorGrants` (in particular, once a single-grant `L = 1` Client spends `initBal`
and is revoked, no further positive-spend RP session can succeed). -/
theorem e2e_rate_limit_u16_no_refunds (cfg : Config K N M)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => decide (m ∉ st.cred.corrupted ∧
        cfg.PolicyHonest m st.anchorPKs ∧
        (∀ g ∈ st.honestGrants cfg m, g.amount = 0) ∧
        (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m <
          st.honestRpSpend cfg m)) A] ≤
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

/-- **End-to-end binary-standing rate limit (`ok = 1`, `blocked = 0`).** When Moderator `m` issues
initial Credentials with `Standing.ok.toBalance` (`1`) and honest-key Relying Parties grant only
binary refunds (`≤ 1`), the number of positive-spend sessions at uncorrupted-key Relying Parties
of `m` is at most `L * anchorGrants + honestOkGrants`, except with the `e2e_rate_limit_u16`
probability bound. -/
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

/-- `e2e_rate_limit_u16` with the authenticator term split into within-role unforgeability and
role separation via `AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv`. -/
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

/-- **End-to-end `S3a` (issuance-request binding).** For a fixed honest target Endorsement
redemption `T`, an adversary interacting with the full three-layer game (even corrupting
Moderators and Relying Parties) cannot have `Query.redeemIssue` accept a redemption with the
target's nullifier and a different `IssueReq`, except with probability at most
`ihatMalleateAdv + crAdv` of `cfg.bindingRed T A Prod.snd`. Inherits `Endorsement.Binding`'s
single-target, same-nullifier, non-aborting-`Binder` scope. -/
theorem e2e_S3a [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq) {σ : Type}
    (A : ComposedBinder cfg T σ) :
    Pr[cfg.bindingExp T A Prod.snd] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.snd) : ℝ) +
        (Endorsement.crAdv cfg.bind
          (Endorsement.collisionFinder cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.snd)) : ℝ) := by
  rw [cfg.eval_bindingExp_eq T A Prod.snd, ← Experiment.coe_succProbability, ← NNReal.coe_add]
  exact_mod_cast Endorsement.S3a cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.snd)

/-- **End-to-end `S3b` (Moderator-origin binding).** For a fixed honest target Endorsement
redemption `T`, an adversary interacting with the full three-layer game (including corrupting the
intended Moderator `T.intent.1`) cannot have `Query.redeemIssue` accept a redemption with the
target's nullifier at a different Moderator `m' ≠ T.intent.1`, except with probability at most
`ihatMalleateAdv + crAdv` of `cfg.bindingRed T A Prod.fst`. Inherits `Endorsement.Binding`'s
single-target, same-nullifier, non-aborting-`Binder` scope. -/
theorem e2e_S3b [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq) {σ : Type}
    (A : ComposedBinder cfg T σ) :
    Pr[cfg.bindingExp T A Prod.fst] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.fst) : ℝ) +
        (Endorsement.crAdv cfg.bind
          (Endorsement.collisionFinder cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.fst)) : ℝ) := by
  rw [cfg.eval_bindingExp_eq T A Prod.fst, ← Experiment.coe_succProbability, ← NNReal.coe_add]
  exact_mod_cast Endorsement.S3b cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.fst)

/-- **End-to-end `S3a` for an injective binding function** (no collision term). -/
theorem e2e_S3a_ideal [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    [DecidableEq K.cred.IssueReq] (cfg : Config K N M)
    (hinj : Function.Injective cfg.bind.bind)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq) {σ : Type}
    (A : ComposedBinder cfg T σ) :
    Pr[cfg.bindingExp T A Prod.snd] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.snd) : ℝ) := by
  rw [cfg.eval_bindingExp_eq T A Prod.snd, ← Experiment.coe_succProbability]
  exact_mod_cast Endorsement.S3a_ideal cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.snd) hinj

/-- **End-to-end `S3b` for an injective binding function** (no collision term). -/
theorem e2e_S3b_ideal [DecidableEq K.endorse.Context] [DecidableEq K.endorse.Challenge]
    (cfg : Config K N M) (hinj : Function.Injective cfg.bind.bind)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq) {σ : Type}
    (A : ComposedBinder cfg T σ) :
    Pr[cfg.bindingExp T A Prod.fst] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.fst) : ℝ) := by
  rw [cfg.eval_bindingExp_eq T A Prod.fst, ← Experiment.coe_succProbability]
  exact_mod_cast Endorsement.S3b_ideal cfg.ihat cfg.bind T (cfg.bindingRed T A Prod.fst) hinj

private theorem pr_joint_le_ufAdv (cfg : Config K N M) (A : Adversary K N M β)
    {P : JointState K N M → Prop} [∀ st, Decidable (P st)]
    (h : ∀ st, JInv cfg st → st.auth.forged = false → ¬P st) :
    Pr[cfg.jointExp (fun _ st => decide (P st)) A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  rw [← cfg.pr_authForged_eq_ufAdv A]
  refine pr_game_le_one (cfg.jointGame fun _ _ => false) _ (fun _ st => st.auth.forged) A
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

/-- **End-to-end `S7` with verified-Credential backing.** Every session opened by an
uncorrupted-key Relying Party is backed by an accepted, verified Credential presentation at its
own Moderator matching its nullifier, spend amount and `spendChal`, except with probability at
most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S7_cred (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[S7_cred_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  refine pr_joint_le_ufAdv cfg A fun st h hf ⟨q, hq, hk, hno⟩ => hno ?_
  obtain ⟨e, he, hkey, hrec, hm, hseen, hver⟩ := h.session_backed_by_verified_pres hf hq hk
  rw [hm] at hseen hver
  exact ⟨e, he, hkey, hrec, hseen, hver⟩

/-- **End-to-end `S7` with exact-origin attribution.** Under `FIX_ORIGIN`, every session opened by
an uncorrupted-key Relying Party `r` is backed by a presentation accepted for `r` itself (not
merely another Relying Party sharing `r`'s key), except with probability at most
`cfg.auth.ufAdv (cfg.authAdv A)`. -/
theorem e2e_S7_origin (cfg : Config K N M) (ho : cfg.deploy.fixes.origin = true)
    (A : Adversary K N M β) :
    Pr[S7_origin_game cfg A] ≤ cfg.auth.ufAdv (cfg.authAdv A) := by
  refine pr_joint_le_ufAdv cfg A fun st h hf ⟨q, hq, hk, hno⟩ => hno ?_
  obtain ⟨pr, hpr, -, hrec⟩ := h.mod.session_auth hf q hq hk
  have h1 := h.spend.presented_origin ho pr hpr
  have h2 := h.mod.session_origin ho q hq
  rw [hrec] at h1
  exact ⟨pr, hpr, Option.some.inj (h1.symm.trans h2), hrec⟩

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
adversary causes a Relying Party to open two sessions on the same receipt body with probability
exactly zero. -/
theorem e2e_S8 (cfg : Config K N M) (hn : cfg.deploy.fixes.spendNonce = true)
    (A : Adversary K N M β) : Pr[S8_game cfg A] = 0 :=
  pr_joint_eq_zero cfg A fun _ h => h.mod.not_receiptReuse hn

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

/-- **End-to-end strict revocation (`S10_revoke`).** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`
and origin binding, once a Relying Party sharing `pr.origin`'s uncorrupted key grants refund `0`
for `pr.receipt`, every Credential update issued and cached for `pr` carries refund `0` (yielding
a balance-`0` replacement on a full-balance spend by `JInv.revoked_replacement_balance_zero`),
except with probability at most `cfg.auth.ufAdv (cfg.authAdv A)`. -/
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

section Revocation

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- **Moderator-level `S6` in `revGame`.** An uncorrupted Moderator `m` accepts a submitted
presentation satisfying `Credential.SpendsRevoked` against `m`'s final `notes` (positive spend on
a nullifier held by at least one honest note in `credCtx m`, with all such notes of balance `0`)
with probability at most `actHonestZeroForgeAdv` of `cfg.revActAdv pnf m A` (at most `q` queries;
does not require `ActScheme.Correct`). -/
theorem e2e_S6_mod (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => Config.revActBad true m st) A] ≤
      Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) :=
  cfg.pr_revActBad_le_zeroForge pnf m A

omit [DecidableEq K.KeyIdx] in
private theorem revokedRpSpend_imp_bad {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    {m : Fin M} {st : RevState K N M} (hinv : RevInv cfg Valid st)
    (hbad : RevokedRpSpend cfg m st) :
    Config.revActBad true m st = true ∨ st.auth.forged = true := by
  obtain ⟨hm, q, hq, hqm, hk, hrev⟩ := hbad
  by_cases hf : st.auth.forged = true
  · exact Or.inr hf
  have hf' : st.auth.forged = false := by simpa using hf
  obtain ⟨pr, hpr, hkey, hrec⟩ := hinv.mod.session_auth hf' q hq hk
  have hpm : pr.receipt.spent.params.moderator = m := by
    rw [← hinv.presented_moderator pr hpr, hkey, hqm]
  have hkind := hinv.presented_origin_kind pr hpr
  dsimp only at hkind
  rw [hpm, hrec] at hkind
  rcases hkind with hcov | hacc
  · exact absurd hcov (Credential.not_covered_of_spendsRevoked hrev)
  · left
    simp only [Config.revActBad, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hm, ⟨_, hacc, hrev⟩⟩

/-- **End-to-end `S6` (a revoked Credential cannot fund a future Relying Party spend).** For a
correct Credential scheme with a public nullifier, even when the adversary reveals every honest
Client's Credential (including balance-`0` replacements produced by `honestSpend_revoke_zero`) and
adaptively corrupts other Moderators and Relying Parties, no uncorrupted-key Relying Party of an
uncorrupted Moderator `m` opens a positive-spend session whose nullifier satisfies
`Credential.SpendsRevoked` in `credCtx m` (at least one honest note in `m`'s final `notes` carries
that `(credCtx m, nf)`, and every such note has balance `0` — excluding collisions with
positive-balance honest notes rather than paying a birthday term; fresh-nullifier forgery is
`e2e_S6_cover`), except with probability at most
`actHonestZeroForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`. Inherits
`Credential.HonestQuery`'s restrictions (no raw malicious issuance, no update on `submitSpend`,
and atomic `honestSpend` settlement). -/
theorem e2e_S6 (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[S6_game cfg pnf m A] ≤
      Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  have hunion := pr_game_le_two (cfg.revGame pnf fun _ _ => false)
    (fun _ st => decide (RevokedRpSpend cfg m st))
    (fun _ st => Config.revActBad true m st)
    (fun _ st => st.auth.forged) A fun z hz hbad =>
      revokedRpSpend_imp_bad (revInv_of_mem_support hact pnf _ A z hz) (of_decide_eq_true hbad)
  refine hunion.trans ?_
  rw [show Pr[((cfg.revGame pnf fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (cfg.pr_revActBad_le_zeroForge pnf m A) _

/-- **Simultaneous end-to-end `S6` across all `M` Moderators.** The authenticator term is paid
only once. -/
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
    (fun _ st => decide (∃ m : Fin M, Config.revActBad true m st = true))
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      obtain ⟨m, hm⟩ := of_decide_eq_true hbad
      rcases revokedRpSpend_imp_bad (revInv_of_mem_support hact pnf _ A z hz) hm with ha | hf
      · exact Or.inl (decide_eq_true ⟨m, ha⟩)
      · exact Or.inr hf
  have h2 := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin M))
    (OracleGame.eval_run_true_le_sum Finset.univ G
      (fun _ st => decide (∃ m : Fin M, Config.revActBad true m st = true))
      (fun m _ st => Config.revActBad true m st) A fun _ _ hb => by
        obtain ⟨m, hm⟩ := of_decide_eq_true hb
        exact ⟨m, Finset.mem_univ _, hm⟩)
  have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ =>
    cfg.pr_revActBad_le_zeroForge pnf m A
  refine h1.trans ?_
  rw [show Pr[(G.withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (h2.trans h3) _

/-- **End-to-end `S6` coverage.** Every session opened by an uncorrupted-key Relying Party of an
uncorrupted Moderator `m` is covered by an honest Credential of `m` with matching context,
nullifier and balance at least `spend`, except with probability at most
`actHonestForgeAdv (revActAdv pnf m A) + auth.ufAdv (revAuthAdv pnf A)`. -/
theorem e2e_S6_cover (cfg : Config K N M)
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) :
    Pr[S6_cover_game cfg pnf m A] ≤
      Credential.actHonestForgeAdv cfg.act (cfg.revActAdv pnf m A) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  have hunion := pr_game_le_two (cfg.revGame pnf fun _ _ => false)
    (fun _ st => decide (UncoveredRpSpend cfg m st))
    (fun _ st => Config.revActBad false m st)
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      have hinv := revInv_of_mem_support hact pnf _ A z hz
      obtain ⟨hm, q, hq, hqm, hk, hnc⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact Or.inr hf
      have hf' : z.2.auth.forged = false := by simpa using hf
      obtain ⟨pr, hpr, hkey, hrec⟩ := hinv.mod.session_auth hf' q hq hk
      have hpm : pr.receipt.spent.params.moderator = m := by
        rw [← hinv.presented_moderator pr hpr, hkey, hqm]
      have hkind := hinv.presented_origin_kind pr hpr
      dsimp only at hkind
      rw [hpm, hrec] at hkind
      rcases hkind with hcov | hacc
      · exact absurd hcov hnc
      · left
        simp only [Config.revActBad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hm, ⟨_, hacc, hnc⟩⟩
  refine hunion.trans ?_
  rw [show Pr[((cfg.revGame pnf fun _ _ => false).withFinish fun _ st => st.auth.forged).run A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) from cfg.pr_revAuthForged_eq_ufAdv pnf A]
  exact add_le_add_left (cfg.pr_revActBad_le_forge pnf m A) _

end Revocation

end MoleSpec.Composed
