module

public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Credential.Privacy
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# The composed protocol: end-to-end unlinkability

This module composes Endorsement unlinkability (`P_GRANT`, `P_CROSS`, `P_MULTI` in
`MoleSpec.Endorsement.Privacy`) with Credential update-chain unlinkability (`P_CRED` in
`MoleSpec.Credential.Privacy`) across the Endorsement-to-Credential-to-spend flow
(architecture draft, `{#privacy-properties}`).

In the privacy threat model, **all** Anchors, Moderators and Relying Parties collude and may
deviate arbitrarily from the protocol. Because the adversary holds all Moderator and Relying Party
authenticator keys itself, it generates and inspects all `spend_context`s, receipts and
`refund_context`s locally using `ProbOracleComp.sample` and feeds the resulting challenges (for
example via `Config.spendChal`) into the honest Clients' `PrivQuery.present` and
`PrivQuery.presentPair` calls (subject to the shared-`chal` restriction noted below).

## The two-bit composed game and its two-hop hybrid

`e2ePrivGame` takes two hidden bits: `bEnd` (selecting the left or right Endorsement redemption
schedule) and `bCred` (selecting the presentation order in every `PrivQuery.presentPair` query):

1. **Preparation / `IssueRequest`:** sample `pp ← act.setup` and let the adversary query `k`
   honest Clients (for instance via `issueBatch`) to obtain `v` freshly generated Credential
   issuance requests `reqs : Fin v → CT.IssueReq` (or `none` to abort redemption).
2. **Endorsement issuance & bound redemption:** run `Endorsement.realView` on `withReqs P reqs`,
   binding each of the `v` Endorsement redemptions to `(m_i, reqs i)` — the exact `IssueReq`
   produced in stage 1 — against the colluding malicious Anchors `A.issuers`, under bit `bEnd`.
   (Passing `reqs` to `A.issuers` strengthens what `A.issuers` observes relative to an Anchor that
   signs before `reqs` are generated; however, because `A.prepare` finishes *before*
   `Endorsement.realView` begins, the colluding Moderator cannot inspect the `u` blinded
   Endorsement commitments `cs` or `A.issuers`'s signing responses/state `σ₂` before choosing
   `(pk, ctx, bal)` for `PrivQuery.issue` or choosing `reqs`, nor can it interleave `PrivQuery`
   calls between Anchor signing and Client redemption.)
3. **Credential finalization, spend & update:** pass the Anchors' state and the `v` bound
   Endorsement redemptions to `A.spend`, which continues querying the **same** `k` honest Clients
   (finishing `issueDone` on the pending `IssueReq`s, then driving arbitrary `present`, `update`,
   `presentPair` and `updatePair` rounds under `rule : PairRule` and bit `bCred`) and outputs a
   guess bit.

The proof hops from `(false, false)` to `(true, false)` (Hop 1, Endorsement unlinkability) and
from `(true, false)` to `(true, true)` (Hop 2, Credential unlinkability under
`rule ≠ .individual`). Each factor of `2` comes from passing through that layer's own ideal
simulator (`real false → ideal → real true`).

Two forms of the bound are proved on the same `e2ePrivGame`:

* **Explicit single-reduction, static-request form (`SeqPrivAdversary`, `e2e_unlinkability`,
  `e2e_unlinkability_add`, `e2e_unlinkability_seq_bits`, `e2e_P_GRANT`, `e2e_P_CROSS`,
  `e2e_P_MULTI`):** when the `v` bound `IssueReq`s are fixed in `P.intent` *before* `Sc.setup`
  (not produced by `PrivQuery.issue`) and `issuers` runs before `Sc.setup`, the bound is
  quantifier-free and names one explicit `Endorsement.ihatSimAdv` and one explicit `actSimAdvMax`
  (the maximum of `actSimAdv` on `lrAdv false` and `lrAdv true`):
  `e2ePrivAdv ≤ 2 * ihatSimAdv + 2 * actSimAdvMax` (and `e2e_unlinkability_add` gives the tighter
  sum `actSimAdv (lrAdv false) + actSimAdv (lrAdv true)`).
* **Dynamically bound-request, expectation form (`E2EPrivAdversary`, `e2e_ihat_hop`,
  `e2e_unlinkability_dynamic`, `e2e_unlinkability_bits`, `e2e_P_GRANT_dynamic`,
  `e2e_P_CROSS_dynamic`, `e2e_P_MULTI_dynamic`):** when `reqs` are freshly sampled by the honest
  Clients in stage 1, `Endorsement.Schedule` is indexed by `withReqs P reqs`, so Hop 1 bounds the
  advantage by **twice the expectation** `∑' snap, p(snap) * e2eSnapIhatSimAdv(snap)` over the
  stage-1 preparation distribution `e2ePrep` (with `0` when `snap.reqs = none`; unconditionally
  summable because each term lies in `[0, 1]`). Unlike a worst-case supremum over support, a rare
  bad `IssueReq` (such as a low-probability digest collision) contributes only in proportion to
  its probability. For convenience, `e2e_ihat_hop_of_forall` and
  `e2e_unlinkability_dynamic_of_forall` record the strictly weaker **worst-case-over-support**
  (supremum) corollaries. Note that in *both* the expectation and worst-case forms, `e2eIhatDist`
  and `A.issuers snap.pp snap.aux reqs` hardwire the snapshot `snap` (including `snap.pp`,
  `snap.aux`, `snap.reqs`, and `snap.clientState`) as **non-uniform advice**; obtaining a single
  uniform Endorsement reduction would require a stage-0 randomized-schedule
  `Endorsement.unlinkGame`.

## Scope boundaries and cross-layer gaps

* **Single Endorsement batch and independent setups:** `e2ePrivGame` runs only **one** Endorsement
  batch (no interleaved second Endorsement grant/redemption after stage-3 spends, such as
  re-issuance after revocation), and inherits `Endorsement.Schedule`'s static-batch,
  all-or-nothing issuance-abort model and stored-issuer-index rule. It also assumes `Se` and `Sc`
  share no setup, common reference string, or random oracle (so `e2eIhatDist` may hold
  `snap.clientState` and `e2eActAdv` may sample `Endorsement.realView` locally).
* **Credential-layer scope and `FIX_SPEND_NONCE` / shared-`chal` tension:** `e2ePrivGame` inherits
  `Credential.Privacy`'s scope: honestly sampled `pp`, no post-pair `reveal`, at most one pending
  `presentPair` at a time, and both Clients in `presentPair` sharing `pk`, `ctx`, spend amount `s`,
  and `chal`. Under `FIX_SPEND_NONCE` (required by `e2e_rate_limit_u16` and `e2e_S8`), two
  compliant Relying Party challenges carry distinct nonces and hence distinct `spend_context`s,
  and two distinct Relying Parties have distinct `origin`s; whenever `Config.spendChal` is
  injective in `(origin, p, spendCtx)`, `presentPair` therefore **cannot** represent two
  distinct-nonce or cross-origin MOLE presentations (only a colluding Relying Party reusing one
  `chal`). Lifting that restriction requires generalizing `Credential.PrivQuery.presentPair` to
  accept distinct `(chal₀, chal₁)`.
* **Selective-failure rule:** `rule ≠ .individual` allows `PairRule.joint` or `PairRule.retire`.
  `PairRule.joint` is a game-level admissibility restriction (also requiring matching refunds and
  suppressing differential-overflow probing), not a local rule two independent Clients can execute.
  `e2e_selective_failure_links_spend` (for any `s ≤ c.val`) and `e2e_selective_failure_links`
  (`s = r = 0`) show that under `PairRule.individual`, a 7-query adversary distinguishes
  `(bEnd₀, false)` from `(bEnd₁, true)` with advantage `1` purely via `bCred`.
* **Computational vs. information-theoretic `hCred`:** `e2e_unlinkability_le_two_mul` quantifies
  `hCred` over all (computationally unbounded) `(q₁ + q₂)`-query `PrivAdversary`s, making its
  Credential hypothesis information-theoretic. For computational assumptions, use
  `e2e_unlinkability_le_two_mul_of_class` (over an adversary class `Adm` closed under `lrAdv`),
  the explicit single-layer `SeqPrivAdversary` theorems (`e2e_unlinkability`,
  `e2e_unlinkability_add`), or `e2e_unlinkability_dynamic` (for non-uniform Endorsement
  assumptions) together with `isQueryBounded_e2eActLrAdv` / `isQueryBounded_seqActLrAdv`.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### Rebinding a schedule to freshly generated `IssueReq`s -/

section Rebind

variable {EC : IhatCarriers} [DecidableEq EC.PK] {M Req : Type} {u v : ℕ}
  {S : Endorsement.IhatScheme EC} {H : Endorsement.Binding EC M Req}

/-- Replace the request half of every `P.intent i` with `reqs i`, keeping every Moderator origin,
policy, slot, issuer and show index unchanged. All `Schedule` obligations (including `fresh`,
which reads only `(P.intent i).1`) continue to hold verbatim. -/
def withReqs (P : Endorsement.Schedule S H u v) (reqs : Fin v → Req) :
    Endorsement.Schedule S H u v :=
  { P with intent := fun i => ((P.intent i).1, reqs i) }

/-- Rebinding a schedule to its own requests is the identity. -/
@[simp] theorem withReqs_self (P : Endorsement.Schedule S H u v) :
    withReqs P (fun i => (P.intent i).2) = P := by
  rcases P with ⟨⟨⟩, _⟩
  rfl

/-- Rebinding preserves `Endorsement.CrossChallenge`. -/
def withReqsCross [Fintype EC.NfKey] [Nonempty EC.NfKey] {Sp : Endorsement.IhatPrivScheme EC}
    (Q : Endorsement.CrossChallenge Sp H u) (reqs : Fin 2 → Req) :
    Endorsement.CrossChallenge Sp H u :=
  ⟨withReqs Q.plan reqs, Q.distinct, Q.same, Q.different⟩

/-- Rebinding preserves `Endorsement.MultiChallenge`. -/
def withReqsMulti [Fintype EC.NfKey] [Nonempty EC.NfKey] {Sp : Endorsement.IhatPrivScheme EC}
    (Q : Endorsement.MultiChallenge Sp H u v) (reqs : Fin v → Req) :
    Endorsement.MultiChallenge Sp H u v :=
  ⟨withReqs Q.plan reqs, Q.multiple, Q.sameModerator, Q.sameGrant, Q.different⟩

end Rebind

/-! ### Batch `IssueRequest` helper -/

/-- Ask `v` honest Clients (at indices `slots i`) to generate fresh Credential issuance requests,
returning `some reqs` if every Client answered `some` and `none` otherwise. -/
def issueBatch {w k : ℕ} {CT : Credential.ActTypes} :
    ∀ {v : ℕ}, (Fin v → Fin k) → (Fin v → CT.PK) → (Fin v → CT.Ctx) → (Fin v → Balance w) →
      ProbOracleComp (Credential.PrivQuery.Reply (w := w) (T := CT) (k := k))
        (Option (Fin v → CT.IssueReq))
  | 0, _, _, _, _ => pure (some Fin.elim0)
  | _ + 1, slots, pks, ctxs, bals => do
    let o ← ProbOracleComp.query (Credential.PrivQuery.issue (slots 0) (pks 0) (ctxs 0) (bals 0))
    match o with
    | none => pure none
    | some r₀ =>
      let rest ← issueBatch (slots ∘ Fin.succ) (pks ∘ Fin.succ) (ctxs ∘ Fin.succ)
        (bals ∘ Fin.succ)
      pure (rest.map fun rs => Fin.cons r₀ rs)

/-- `issueBatch` makes at most `v` queries to the Credential privacy oracle. -/
theorem isQueryBounded_issueBatch {w k : ℕ} {CT : Credential.ActTypes} :
    ∀ {v : ℕ} (slots : Fin v → Fin k) (pks : Fin v → CT.PK) (ctxs : Fin v → CT.Ctx)
      (bals : Fin v → Balance w),
      (issueBatch slots pks ctxs bals).IsQueryBounded v
  | 0, _, _, _, _ => OracleComp.IsCostBounded.pure _ 0
  | v + 1, slots, pks, ctxs, bals => by
    dsimp only [issueBatch]
    refine OracleComp.IsCostBounded.mono ?_ (Nat.add_comm 1 v).le
    refine (ProbOracleComp.IsQueryBounded.query
      (spec := Credential.PrivQuery.Reply (w := w) (T := CT) (k := k))
      (.issue (slots 0) (pks 0) (ctxs 0) (bals 0))).bind (m := v) fun o => ?_
    cases o with
    | none => exact OracleComp.IsCostBounded.pure _ v
    | some r₀ =>
      refine OracleComp.IsCostBounded.mono ?_ (Nat.add_zero v).le
      refine (isQueryBounded_issueBatch (slots ∘ Fin.succ) (pks ∘ Fin.succ)
        (ctxs ∘ Fin.succ) (bals ∘ Fin.succ)).bind fun rest => ?_
      exact OracleComp.IsCostBounded.pure _ 0

/-! ### The composed end-to-end privacy game -/

section E2EPrivacy

variable {EC : IhatCarriers} [DecidableEq EC.PK] [Fintype EC.NfKey] [Nonempty EC.NfKey]
  {CT : Credential.ActTypes} {M : Type} {w u v k : ℕ} {H : Endorsement.Binding EC M CT.IssueReq}

/-- A three-stage colluding adversary (playing all Anchors, Moderators and Relying Parties)
against end-to-end unlinkability, with dynamically generated `IssueReq`s bound into the
Endorsement redemptions. Stage 1 (`prepare`) completes before stage 2 (`issuers`) sees the
blinded Endorsement commitments, so `prepare` cannot depend on those commitments. -/
structure E2EPrivAdversary (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) (w k : ℕ) (σ₁ σ₂ : Type) where
  /-- Stage 1: given `act` public parameters, query the `k` honest Clients (e.g. via `issueBatch`)
  and return retained state plus the `v` `IssueReq`s to bind (or `none` to skip redemption). -/
  prepare : CT.PP → ProbOracleComp (Credential.PrivQuery.Reply (w := w) (T := CT) (k := k))
    (σ₁ × Option (Fin v → CT.IssueReq))
  /-- Stage 2: malicious Anchors answering the `u` blinded Endorsement requests. -/
  issuers : CT.PP → σ₁ → (reqs : Fin v → CT.IssueReq) →
    Endorsement.Issuers (withReqs P reqs) σ₂
  /-- Stage 3: colluding Moderators and Relying Parties continuing to query the same `k` honest
  Clients (finalizing issuance and running spend/update chains) after seeing the Endorsement view,
  and outputting a guess bit. -/
  spend : CT.PP → σ₁ → Option ((Fin v → CT.IssueReq) × Endorsement.View EC v σ₂) →
    ProbOracleComp (Credential.PrivQuery.Reply (w := w) (T := CT) (k := k)) Bool

/-- A sequential (fixed-request-schedule) colluding adversary: the `v` bound `IssueReq`s are
fixed constants in `P.intent` chosen *before* `act.setup` (not produced by `PrivQuery.issue`), the
malicious Anchors run before `act.setup`, and the colluding Moderators and Relying Parties then run
`Credential.PrivAdversary` on the resulting Endorsement view. -/
structure SeqPrivAdversary (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) (w k : ℕ) (σ : Type) where
  /-- Malicious Anchors answering the `u` blinded Endorsement requests. -/
  issuers : Endorsement.Issuers P σ
  /-- Colluding Moderators and Relying Parties driving the `k` honest Clients given the
  Endorsement view. -/
  spend : Endorsement.View EC v σ → Credential.PrivAdversary w CT k

/-- Embed a `SeqPrivAdversary` into `E2EPrivAdversary` with an empty stage 1 that binds `P`'s own
fixed, pre-`setup` requests. -/
def SeqPrivAdversary.toE2E {Se : Endorsement.IhatPrivScheme EC}
    {P : Endorsement.Schedule Se.toIhatScheme H u v} {σ : Type}
    (A : SeqPrivAdversary Se P w k σ) : E2EPrivAdversary Se P w k Unit σ where
  prepare _ := pure ((), some fun i => (P.intent i).2)
  issuers _ _ _ := A.issuers
  spend pp _ mid :=
    match mid with
    | none => pure false
    | some (_, view) => A.spend view pp

/-- Snapshot produced by stage 1 of `e2ePrivGame` before the Endorsement phase runs. -/
structure PrepSnapshot (w : ℕ) (CT : Credential.ActTypes) (v k : ℕ) (σ₁ : Type) where
  /-- Sampled Credential public parameters. -/
  pp : CT.PP
  /-- Adversary state retained from stage 1. -/
  aux : σ₁
  /-- The `v` `IssueReq`s to bind into Endorsement redemptions, or `none`. -/
  reqs : Option (Fin v → CT.IssueReq)
  /-- State of the `k` honest Credential Clients at the end of stage 1. -/
  clientState : Credential.RealState w CT k

/-- The explicit, computable Credential-layer privacy reduction running `Endorsement.realView` (for
fixed `bEnd`) internally as a `ProbOracleComp.sample` between `A.prepare` and `A.spend`. -/
def e2eActAdv (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) {σ₁ σ₂ : Type}
    (bEnd : Bool) (A : E2EPrivAdversary Se P w k σ₁ σ₂) :
    Credential.PrivAdversary w CT k := fun pp => do
  let (s₁, oreqs) ← A.prepare pp
  match oreqs with
  | none => A.spend pp s₁ none
  | some reqs =>
    let z ← ProbOracleComp.sample
      (Endorsement.realView Se (withReqs P reqs) (A.issuers pp s₁ reqs) bEnd)
    A.spend pp s₁ (some (reqs, z.2))

/-- `e2eActAdv` makes at most `q₁ + q₂` queries when `A.prepare` makes at most `q₁` and `A.spend`
makes at most `q₂`. -/
theorem isQueryBounded_e2eActAdv (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) {σ₁ σ₂ : Type}
    (bEnd : Bool) {A : E2EPrivAdversary Se P w k σ₁ σ₂} {q₁ q₂ : ℕ}
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂) (pp : CT.PP) :
    (e2eActAdv Se P bEnd A pp).IsQueryBounded (q₁ + q₂) := by
  refine (h₁ pp).bind fun ⟨s₁, oreqs⟩ => ?_
  cases oreqs with
  | none => exact h₂ pp s₁ none
  | some reqs =>
    exact ProbOracleComp.isCostBounded_sample_bind fun z => h₂ pp s₁ (some (reqs, z.2))

/-- Both `lrAdv` wrappers of `e2eActAdv` make at most `q₁ + q₂` queries. -/
theorem isQueryBounded_e2eActLrAdv (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) {σ₁ σ₂ : Type}
    (bEnd bCred : Bool) {A : E2EPrivAdversary Se P w k σ₁ σ₂} {q₁ q₂ : ℕ}
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂) (pp : CT.PP) :
    (Credential.lrAdv bCred (e2eActAdv Se P bEnd A) pp).IsQueryBounded (q₁ + q₂) :=
  Credential.isQueryBounded_lrAdv bCred (isQueryBounded_e2eActAdv Se P bEnd h₁ h₂) pp

/-- Query-count upper bound for the Credential reduction of a `SeqPrivAdversary`: at most `q`
queries when `A.spend view pp` makes at most `q` queries. -/
theorem isQueryBounded_seqActLrAdv (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) {σ : Type}
    (bEnd bCred : Bool) {A : SeqPrivAdversary Se P w k σ} {q : ℕ}
    (hA : ∀ view pp, (A.spend view pp).IsQueryBounded q) (pp : CT.PP) :
    (Credential.lrAdv bCred (e2eActAdv Se P bEnd A.toE2E) pp).IsQueryBounded q := by
  have h := isQueryBounded_e2eActLrAdv Se P bEnd bCred (A := A.toE2E) (q₁ := 0) (q₂ := q)
    (fun _ => OracleComp.IsCostBounded.pure _ 0)
    (fun pp' _ mid => by
      cases mid with
      | none => exact OracleComp.IsCostBounded.pure _ q
      | some rv => exact hA rv.2 pp') pp
  rwa [Nat.zero_add] at h

/-- Sequential selective-failure adversary in `e2ePrivGame` with spend and refund `s`: aborts the
Endorsement phase (`fun _ => pure ((), none)`) and delegates stage 3 to
`Credential.selectiveFailureSpendAdv`, distinguishing purely via `bCred`. -/
def e2eSelectiveFailureSpendAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (ctx : CT.Ctx) (chal : CT.Chal) (c : Balance w) (s k : ℕ) :
    SeqPrivAdversary Se P w (k + 2) Unit :=
  ⟨fun _ => pure ((), none),
   fun _ => Credential.selectiveFailureSpendAdv Sc ctx chal c s k⟩

/-- `e2eSelectiveFailureSpendAdv` makes at most `7` Credential privacy queries in stage 3 (and `0`
in stage 1 when embedded via `SeqPrivAdversary.toE2E`). -/
theorem isQueryBounded_e2eSelectiveFailureSpendAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (ctx : CT.Ctx) (chal : CT.Chal) (c : Balance w) (s k : ℕ)
    (view : Endorsement.View EC v Unit) (pp : CT.PP) :
    ((e2eSelectiveFailureSpendAdv Se Sc P ctx chal c s k).spend view pp).IsQueryBounded 7 :=
  Credential.isQueryBounded_selectiveFailureSpendAdv Sc ctx chal c s k pp

variable [DecidableEq CT.PK] [DecidableEq CT.Ctx]

/-- The larger of the two Credential simulation advantages of `lrAdv false B` and `lrAdv true B`,
mirroring `Endorsement.ihatSimAdv`. -/
noncomputable def actSimAdvMax (Sc : Credential.ActPrivScheme w CT)
    (rule : Credential.PairRule) (k : ℕ) (B : Credential.PrivAdversary w CT k) : ℝ≥0 :=
  max (Credential.actSimAdv Sc rule k (Credential.lrAdv false B))
    (Credential.actSimAdv Sc rule k (Credential.lrAdv true B))

/-- Stage 1 of `e2ePrivGame` as an explicit `ProbComp` sampling `PrepSnapshot`. -/
def e2ePrep (Sc : Credential.ActPrivScheme w CT) (rule : Credential.PairRule)
    {Se : Endorsement.IhatPrivScheme EC} {P : Endorsement.Schedule Se.toIhatScheme H u v}
    {σ₁ σ₂ : Type} (bCred : Bool) (A : E2EPrivAdversary Se P w k σ₁ σ₂) :
    ProbComp (PrepSnapshot w CT v k σ₁) := do
  let pp ← Sc.setup
  let O := ((Credential.privRealGame Sc.toActScheme rule k pp).comap
    (Credential.lrHandler bCred)).oracle
  let ((s₁, oreqs), st₁) ← ((A.prepare pp).runState O).run ⟨fun _ => .idle, none⟩
  pure ⟨pp, s₁, oreqs, st₁⟩

/-- The explicit Endorsement-layer distinguisher continuing stage 3 from a fixed `PrepSnapshot`
and `reqs`. Because `snap` (including `snap.aux` and `snap.clientState`) is fixed as a parameter,
it acts as non-uniform advice to the Endorsement distinguisher. -/
def e2eIhatDist (Sc : Credential.ActPrivScheme w CT) (rule : Credential.PairRule)
    {Se : Endorsement.IhatPrivScheme EC} {P : Endorsement.Schedule Se.toIhatScheme H u v}
    {σ₁ σ₂ : Type} (bCred : Bool) (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (snap : PrepSnapshot w CT v k σ₁) (reqs : Fin v → CT.IssueReq) :
    Endorsement.View EC v σ₂ → Experiment := fun view => do
  let O := ((Credential.privRealGame Sc.toActScheme rule k snap.pp).comap
    (Credential.lrHandler bCred)).oracle
  let (out, _) ← ((A.spend snap.pp snap.aux (some (reqs, view))).runState O).run snap.clientState
  pure out

/-- **The composed end-to-end unlinkability experiment** with Endorsement bit `bEnd` and
Credential bit `bCred`. Runs a single Endorsement batch with independent `Se` and `Sc` setups;
see the module docstring for the late-binding ordering and shared-`chal` scope notes. -/
def e2ePrivGame (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (bEnd bCred : Bool) : Experiment := do
  let snap ← e2ePrep Sc rule bCred A
  let O := ((Credential.privRealGame Sc.toActScheme rule k snap.pp).comap
    (Credential.lrHandler bCred)).oracle
  match snap.reqs with
  | none => do
    let (out, _) ← ((A.spend snap.pp snap.aux none).runState O).run snap.clientState
    pure out
  | some reqs => do
    let z ← Endorsement.realView Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs) bEnd
    let (out, _) ←
      ((A.spend snap.pp snap.aux (some (reqs, z.2))).runState O).run snap.clientState
    pure out

/-- The end-to-end unlinkability advantage: distinguishing `(false, false)` from
`(true, true)`. (See `e2e_unlinkability_bits` and `e2e_unlinkability_seq_bits` for arbitrary pairs
of bit pairs.) -/
noncomputable def e2ePrivAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂) : ℝ≥0 :=
  Adv[e2ePrivGame Se Sc P rule A false false, e2ePrivGame Se Sc P rule A true true]

/-- **Exact equality with `Credential.pCredExperiment`.** For every fixed `bEnd`, `e2ePrivGame`
equals `pCredExperiment` played by `e2eActAdv Se P bEnd A` (by monad and state-runner laws). -/
theorem e2ePrivGame_eq_pCredExperiment (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (bEnd bCred : Bool) :
    e2ePrivGame Se Sc P rule A bEnd bCred =
      Credential.pCredExperiment Sc rule k bCred (e2eActAdv Se P bEnd A) := by
  simp only [e2ePrivGame, e2ePrep, Credential.pCredExperiment, OracleGame.run,
    OracleGame.init_comap, OracleGame.finish_comap, Credential.privRealGame, e2eActAdv,
    ProbOracleComp.runState_bind, StateT.run_bind, bind_assoc, pure_bind]
  refine congrArg _ (funext fun pp => congrArg _ (funext fun ⟨⟨s₁, oreqs⟩, st₁⟩ => ?_))
  cases oreqs with
  | none => rfl
  | some reqs =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind]

/-- **Hop 2 (Credential unlinkability / `e2e_P_CRED`).** For every fixed Endorsement bit `bEnd`
and `rule ≠ .individual` (`.joint` or `.retire`), flipping `bCred` changes the adversary's output
probability by at most `actSimAdv (lrAdv false) + actSimAdv (lrAdv true)` (and hence
`2 * actSimAdvMax`). Inherits `Credential.Privacy`'s scope (including shared `chal` in
`presentPair` and game-level `PairRule.joint`). -/
theorem e2e_P_CRED (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (bEnd : Bool) :
    Adv[e2ePrivGame Se Sc P rule A bEnd false, e2ePrivGame Se Sc P rule A bEnd true] ≤
      Credential.actSimAdv Sc rule k (Credential.lrAdv false (e2eActAdv Se P bEnd A)) +
        Credential.actSimAdv Sc rule k (Credential.lrAdv true (e2eActAdv Se P bEnd A)) := by
  rw [e2ePrivGame_eq_pCredExperiment, e2ePrivGame_eq_pCredExperiment]
  exact Credential.pCredAdv_le Sc rule hrule k (e2eActAdv Se P bEnd A)

/-- `e2e_P_CRED` written with `2 * actSimAdvMax`. -/
theorem e2e_act_hop (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (bEnd : Bool) :
    Adv[e2ePrivGame Se Sc P rule A bEnd false, e2ePrivGame Se Sc P rule A bEnd true] ≤
      2 * actSimAdvMax Sc rule k (e2eActAdv Se P bEnd A) := by
  rw [two_mul]
  exact (e2e_P_CRED Se Sc P rule hrule A bEnd).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

/-- **Sharpness of `PairRule.individual` in `e2ePrivGame` for any spend `s ≤ c.val`.** Under
`PairRule.individual`, against every correct Credential scheme, every schedule `P`, and any pair of
Endorsement bits `(bEnd₀, bEnd₁)`, `e2eSelectiveFailureSpendAdv` (aborting the Endorsement phase
and running `Credential.selectiveFailureSpendAdv` with spend and refund `s`, at most `7` queries by
`isQueryBounded_e2eSelectiveFailureSpendAdv`) distinguishes `(bEnd₀, false)` from `(bEnd₁, true)`
with advantage `1`, purely via `bCred`. Taking `s = 1` covers deployments forbidding `s = 0`. -/
theorem e2e_selective_failure_links_spend (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT)
    {Valid : CT.PP → CT.PK → CT.SK → CT.Ctx → CT.Cred → Prop}
    (hSc : Sc.toActScheme.Correct Valid)
    (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (ctx : CT.Ctx) (chal : CT.Chal) (c : Balance w) (s : ℕ) (hs : s ≤ c.val) (k : ℕ)
    (bEnd₀ bEnd₁ : Bool) :
    let A := e2eSelectiveFailureSpendAdv Se Sc.toActScheme P ctx chal c s k
    Adv[e2ePrivGame Se Sc P .individual A.toE2E bEnd₀ false,
        e2ePrivGame Se Sc P .individual A.toE2E bEnd₁ true] = 1 := by
  intro A
  have heq (bEnd bCred : Bool) :
      ProbComp.eval (e2ePrivGame Se Sc P .individual A.toE2E bEnd bCred) =
        ProbComp.eval (Credential.pCredExperiment Sc .individual (k + 2) bCred
          (Credential.selectiveFailureSpendAdv Sc.toActScheme ctx chal c s k)) := by
    rw [e2ePrivGame_eq_pCredExperiment]
    simp only [Credential.pCredExperiment, OracleGame.run, OracleGame.init_comap,
      OracleGame.finish_comap, Credential.privRealGame, e2eActAdv, SeqPrivAdversary.toE2E, A,
      e2eSelectiveFailureSpendAdv, pure_bind, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc,
      ProbComp.eval_bind, PMF.bind_const]
  rw [heq bEnd₀ false, heq bEnd₁ true]
  exact Credential.selective_failure_links_spend Sc hSc ctx chal c s hs k

/-- **Sharpness of `PairRule.individual` in `e2ePrivGame` (`s = 0, r = 0`).** Under
`PairRule.individual`, against every correct Credential scheme and every schedule `P`, a colluding
adversary (aborting the Endorsement phase via `fun _ => pure ((), none)` and running
`Credential.selectiveFailureAdv` at `s = r = 0`, at most `7` queries by
`isQueryBounded_e2eSelectiveFailureSpendAdv`) distinguishes `(false, false)` from `(true, true)`
with advantage `1`, purely via `bCred`. See `e2e_selective_failure_links_spend` for `s > 0` and
arbitrary `(bEnd₀, bEnd₁)`. -/
theorem e2e_selective_failure_links (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT)
    {Valid : CT.PP → CT.PK → CT.SK → CT.Ctx → CT.Cred → Prop}
    (hSc : Sc.toActScheme.Correct Valid)
    (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (ctx : CT.Ctx) (chal : CT.Chal) (c : Balance w) (k : ℕ) :
    let A : SeqPrivAdversary Se P w (k + 2) Unit :=
      ⟨fun _ => pure ((), none),
       fun _ => Credential.selectiveFailureAdv Sc.toActScheme ctx chal c k⟩
    e2ePrivAdv Se Sc P .individual A.toE2E = 1 :=
  e2e_selective_failure_links_spend Se Sc hSc P ctx chal c 0 (Nat.zero_le _) k false true

/-- The single explicit Endorsement distinguisher for a `SeqPrivAdversary`: given the Endorsement
view, run `Credential.pCredExperiment` with bit `bCred` and `A.spend view`. -/
def seqIhatDist (Sc : Credential.ActPrivScheme w CT) (rule : Credential.PairRule)
    {Se : Endorsement.IhatPrivScheme EC} {P : Endorsement.Schedule Se.toIhatScheme H u v}
    {σ : Type} (bCred : Bool) (A : SeqPrivAdversary Se P w k σ) :
    Endorsement.View EC v σ → Experiment :=
  fun view => Credential.pCredExperiment Sc rule k bCred (A.spend view)

/-- For a `SeqPrivAdversary` (fixed, pre-`setup` `IssueReq`s in `P.intent`), `e2ePrivGame` has the
exact same outcome distribution as `Endorsement.unlinkGame` against `seqIhatDist`. -/
theorem eval_e2ePrivGame_seq_eq_unlinkGame (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ : Type} (A : SeqPrivAdversary Se P w k σ)
    (bEnd bCred : Bool) :
    ProbComp.eval (e2ePrivGame Se Sc P rule A.toE2E bEnd bCred) =
      ProbComp.eval (Endorsement.unlinkGame Se P A.issuers
        (seqIhatDist Sc rule bCred A) bEnd) := by
  simp only [e2ePrivGame, e2ePrep, SeqPrivAdversary.toE2E,
    Endorsement.unlinkGame, seqIhatDist, Credential.pCredExperiment, OracleGame.run,
    OracleGame.init_comap, OracleGame.finish_comap, Credential.privRealGame,
    ProbOracleComp.runState_pure, StateT.run_pure, bind_assoc, pure_bind, ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

variable [Fintype EC.Nullifier] [Nonempty EC.Nullifier]

/-! ### Expectation-form dynamic-request theorems (`E2EPrivAdversary`) -/

/-- Per-snapshot Endorsement simulation advantage for `e2ePrivGame`: `0` when stage 1 returned
`snap.reqs = none` (skipping the Endorsement phase), and otherwise `Endorsement.ihatSimAdv` on the
rebound schedule `withReqs P reqs` against `A.issuers snap.pp snap.aux reqs` and
`e2eIhatDist Sc rule bCred A snap reqs` (which embeds `snap`, including `snap.clientState`, as
non-uniform advice). -/
noncomputable def e2eSnapIhatSimAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (bCred : Bool)
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (snap : PrepSnapshot w CT v k σ₁) : ℝ≥0 :=
  match snap.reqs with
  | none => 0
  | some reqs =>
    Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
      (e2eIhatDist Sc rule bCred A snap reqs)

/-- Every per-snapshot Endorsement simulation advantage is at most `1`. -/
theorem e2eSnapIhatSimAdv_le_one (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (bCred : Bool)
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (snap : PrepSnapshot w CT v k σ₁) :
    e2eSnapIhatSimAdv Se Sc P rule bCred A snap ≤ 1 := by
  unfold e2eSnapIhatSimAdv
  cases snap.reqs with
  | none => exact zero_le_one
  | some _ => exact max_le (Game.advantage_le_one _ _) (Game.advantage_le_one _ _)

/-- The expectation series of `e2eSnapIhatSimAdv` over `e2ePrep` is unconditionally summable (so
its `tsum` is a genuine expectation, never the `0` default for a divergent series). -/
theorem summable_e2eSnapIhatSimAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (bCred : Bool)
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) :
    Summable fun snap => (ProbComp.eval (e2ePrep Sc rule bCred A) snap).toReal *
      (e2eSnapIhatSimAdv Se Sc P rule bCred A snap : ℝ) :=
  Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun snap _ => by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast e2eSnapIhatSimAdv_le_one Se Sc P rule bCred A snap

private theorem coe_advantage_bind_le_tsum_real {α : Type} (p : ProbComp α)
    (f g : α → Experiment) {err : α → ℝ} (hsumErr : Summable fun a => (p.eval a).toReal * err a)
    (h : ∀ a ∈ p.eval.support, (Adv[f a, g a] : ℝ) ≤ 2 * err a) :
    (Adv[p >>= f, p >>= g] : ℝ) ≤ 2 * ∑' a, (p.eval a).toReal * err a := by
  set μ := p.eval
  have hsum (e : α → Experiment) : Summable fun a => (μ a).toReal * ((e a).eval true).toReal :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ (fun a => ((e a).eval true).toReal) (C := 1)
      fun a _ => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact Probability.PMF.toReal_apply_le_one _ _
  have hdiff_le : ∀ a ∈ μ.support, |((f a).eval true).toReal - ((g a).eval true).toReal| ≤ 1 := by
    intro a _
    rw [← MoleSpec.coe_advantage (f a) (g a)]
    exact_mod_cast Game.advantage_le_one _ _
  have hsumAbs : Summable fun a =>
      (μ a).toReal * |((f a).eval true).toReal - ((g a).eval true).toReal| :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun a ha =>
      (abs_abs _).trans_le (hdiff_le a ha)
  have hsum2 : Summable fun a => (μ a).toReal * (2 * err a) := by
    simpa only [mul_left_comm _ (2 : ℝ)] using hsumErr.mul_left 2
  rw [MoleSpec.coe_advantage, ProbComp.eval_bind, ProbComp.eval_bind,
    Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    ← (hsum f).tsum_sub (hsum g)]
  have hcongr : (fun a => (μ a).toReal * ((f a).eval true).toReal -
      (μ a).toReal * ((g a).eval true).toReal) =
      fun a => (μ a).toReal * (((f a).eval true).toReal - ((g a).eval true).toReal) :=
    funext fun _ => (mul_sub _ _ _).symm
  rw [hcongr]
  calc |∑' a, (μ a).toReal * (((f a).eval true).toReal - ((g a).eval true).toReal)|
      ≤ ∑' a, (μ a).toReal * |((f a).eval true).toReal - ((g a).eval true).toReal| :=
        Probability.PMF.abs_tsum_toReal_mul_le μ hdiff_le
    _ ≤ ∑' a, (μ a).toReal * (2 * err a) :=
        Probability.PMF.tsum_toReal_mul_mono_support μ hsumAbs hsum2 fun a ha => by
          rw [← MoleSpec.coe_advantage (f a) (g a)]
          exact h a ha
    _ = 2 * ∑' a, (μ a).toReal * err a := by
        simp only [mul_left_comm _ (2 : ℝ), tsum_mul_left]

/-- **Hop 1 (Endorsement unlinkability, dynamic bound `IssueReq`s, expectation form).** For every
fixed Credential bit `bCred`, flipping `bEnd` changes the adversary's output probability by at
most twice the **expected** `e2eSnapIhatSimAdv` over `e2ePrep` (unconditionally summable by
`summable_e2eSnapIhatSimAdv`, with `0` on `snap.reqs = none`). Rare bad `IssueReq`s contribute
only proportionally to their probability. Note that `e2eIhatDist` embeds `snap` (including
`snap.aux` and `snap.clientState`) as non-uniform advice; a single uniform reduction would require
a stage-0 randomized-schedule `Endorsement.unlinkGame`. -/
theorem e2e_ihat_hop (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (bCred : Bool) :
    (Adv[e2ePrivGame Se Sc P rule A false bCred, e2ePrivGame Se Sc P rule A true bCred] : ℝ) ≤
      2 * ∑' snap, (ProbComp.eval (e2ePrep Sc rule bCred A) snap).toReal *
        (e2eSnapIhatSimAdv Se Sc P rule bCred A snap : ℝ) := by
  unfold e2ePrivGame
  refine coe_advantage_bind_le_tsum_real _ _ _
    (summable_e2eSnapIhatSimAdv Se Sc P rule bCred A) fun snap _ => ?_
  unfold e2eSnapIhatSimAdv
  cases hr : snap.reqs with
  | none => simp
  | some reqs =>
    have hu := Endorsement.unlinkability Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
      (e2eIhatDist Sc rule bCred A snap reqs)
    exact_mod_cast hu

/-- **Worst-case-over-support (non-uniform) corollary of `e2e_ihat_hop`.** Requires `ihatSimAdv ≤
εEnd` on *every* positive-probability snapshot `snap` of `e2ePrep` (a supremum, not an average;
even a rare bad `IssueReq` dominates `εEnd`), with `snap` embedded as non-uniform advice in
`e2eIhatDist`. Prefer `e2e_ihat_hop` when rare snapshots may have larger simulation gap. -/
theorem e2e_ihat_hop_of_forall (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (bCred : Bool) (εEnd : ℝ≥0)
    (hEnd : ∀ snap ∈ (ProbComp.eval (e2ePrep Sc rule bCred A)).support,
      ∀ reqs, snap.reqs = some reqs →
        Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
          (e2eIhatDist Sc rule bCred A snap reqs) ≤ εEnd) :
    Adv[e2ePrivGame Se Sc P rule A false bCred, e2ePrivGame Se Sc P rule A true bCred] ≤
      2 * εEnd := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
  refine (e2e_ihat_hop Se Sc P rule A bCred).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Probability.PMF.tsum_toReal_mul_le_of_support _
    (summable_e2eSnapIhatSimAdv Se Sc P rule bCred A) fun snap hsnap => ?_
  unfold e2eSnapIhatSimAdv
  cases hr : snap.reqs with
  | none => exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ εEnd)
  | some reqs => exact_mod_cast hEnd snap hsnap reqs hr

/-- **End-to-end unlinkability (dynamic bound `IssueReq`s, expectation form, 2-hop hybrid).**
Under `rule ≠ .individual`, composes `e2e_ihat_hop` and `e2e_act_hop` across
`(false, false) → (true, false) → (true, true)`, bounding `e2ePrivAdv` by twice the expected
`e2eSnapIhatSimAdv` over `e2ePrep` (summable by `summable_e2eSnapIhatSimAdv`) plus
`2 * actSimAdvMax`. Note that `e2eIhatDist` embeds each `snap` (including `snap.clientState`) as
non-uniform advice; see `isQueryBounded_e2eActLrAdv` for the Credential query-count upper bound,
and the module docstring for the single-batch, independent-setup, late-binding-order, and
shared-`chal` scope boundaries. -/
theorem e2e_unlinkability_dynamic (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) :
    (e2ePrivAdv Se Sc P rule A : ℝ) ≤
      2 * (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
        (e2eSnapIhatSimAdv Se Sc P rule false A snap : ℝ)) +
        2 * (actSimAdvMax Sc rule k (e2eActAdv Se P true A) : ℝ) := by
  have htri : (e2ePrivAdv Se Sc P rule A : ℝ) ≤
      (Adv[e2ePrivGame Se Sc P rule A false false, e2ePrivGame Se Sc P rule A true false] : ℝ) +
        (Adv[e2ePrivGame Se Sc P rule A true false, e2ePrivGame Se Sc P rule A true true] : ℝ) := by
    exact_mod_cast advantage_triangle (e2ePrivGame Se Sc P rule A false false)
      (e2ePrivGame Se Sc P rule A true false) (e2ePrivGame Se Sc P rule A true true)
  have hact : (Adv[e2ePrivGame Se Sc P rule A true false,
      e2ePrivGame Se Sc P rule A true true] : ℝ) ≤
      2 * (actSimAdvMax Sc rule k (e2eActAdv Se P true A) : ℝ) := by
    exact_mod_cast e2e_act_hop Se Sc P rule hrule A true
  exact htri.trans (add_le_add (e2e_ihat_hop Se Sc P rule A false) hact)

/-- **Worst-case-over-support (non-uniform) corollary of `e2e_unlinkability_dynamic`.** Requires
`ihatSimAdv ≤ εEnd` at *every* positive-probability snapshot of `e2ePrep` (a supremum, not an
expectation), with `snap` embedded as non-uniform advice in `e2eIhatDist`. Prefer
`e2e_unlinkability_dynamic` for the expectation bound. -/
theorem e2e_unlinkability_dynamic_of_forall (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (εEnd : ℝ≥0)
    (hEnd : ∀ snap ∈ (ProbComp.eval (e2ePrep Sc rule false A)).support,
      ∀ reqs, snap.reqs = some reqs →
        Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
          (e2eIhatDist Sc rule false A snap reqs) ≤ εEnd) :
    e2ePrivAdv Se Sc P rule A ≤
      2 * εEnd + 2 * actSimAdvMax Sc rule k (e2eActAdv Se P true A) :=
  (advantage_triangle _ (e2ePrivGame Se Sc P rule A true false) _).trans
    (add_le_add (e2e_ihat_hop_of_forall Se Sc P rule A false εEnd hEnd)
      (e2e_act_hop Se Sc P rule hrule A true))

/-- **End-to-end unlinkability for any pair of challenge-bit pairs** `(bEnd₀, bCred₀)` and
`(bEnd₁, bCred₁)` (dynamic bound `IssueReq`s, expectation form). Same non-uniform-advice `snap`
and scope notes as `e2e_unlinkability_dynamic`. -/
theorem e2e_unlinkability_bits (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (bEnd₀ bCred₀ bEnd₁ bCred₁ : Bool) :
    (Adv[e2ePrivGame Se Sc P rule A bEnd₀ bCred₀, e2ePrivGame Se Sc P rule A bEnd₁ bCred₁] : ℝ) ≤
      2 * (∑' snap, (ProbComp.eval (e2ePrep Sc rule bCred₀ A) snap).toReal *
        (e2eSnapIhatSimAdv Se Sc P rule bCred₀ A snap : ℝ)) +
        2 * (actSimAdvMax Sc rule k (e2eActAdv Se P bEnd₁ A) : ℝ) := by
  have htri : (Adv[e2ePrivGame Se Sc P rule A bEnd₀ bCred₀,
      e2ePrivGame Se Sc P rule A bEnd₁ bCred₁] : ℝ) ≤
      (Adv[e2ePrivGame Se Sc P rule A bEnd₀ bCred₀,
        e2ePrivGame Se Sc P rule A bEnd₁ bCred₀] : ℝ) +
      (Adv[e2ePrivGame Se Sc P rule A bEnd₁ bCred₀,
        e2ePrivGame Se Sc P rule A bEnd₁ bCred₁] : ℝ) := by
    exact_mod_cast advantage_triangle (e2ePrivGame Se Sc P rule A bEnd₀ bCred₀)
      (e2ePrivGame Se Sc P rule A bEnd₁ bCred₀) (e2ePrivGame Se Sc P rule A bEnd₁ bCred₁)
  have hnn : 0 ≤ ∑' snap, (ProbComp.eval (e2ePrep Sc rule bCred₀ A) snap).toReal *
      (e2eSnapIhatSimAdv Se Sc P rule bCred₀ A snap : ℝ) :=
    Probability.PMF.tsum_toReal_mul_nonneg _ fun _ _ => NNReal.coe_nonneg _
  refine htri.trans (add_le_add ?_ ?_)
  · cases bEnd₀ <;> cases bEnd₁
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnn
    · exact e2e_ihat_hop Se Sc P rule A bCred₀
    · rw [Game.advantage_comm]; exact e2e_ihat_hop Se Sc P rule A bCred₀
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnn
  · cases bCred₀ <;> cases bCred₁
    · simp
    · exact_mod_cast e2e_act_hop Se Sc P rule hrule A bEnd₁
    · rw [Game.advantage_comm]; exact_mod_cast e2e_act_hop Se Sc P rule hrule A bEnd₁
    · simp

/-- **Dynamic end-to-end `P_GRANT` + `P_CRED` (expectation form):** a single challenge redemption
bound to a freshly generated stage-1 `IssueReq` (from either of two eligible grants, possibly
from distinct Anchors), composed with Credential spend/update-chain unlinkability under
`rule ≠ .individual`. Each `snap` is embedded as non-uniform advice in `e2eIhatDist`. -/
theorem e2e_P_GRANT_dynamic (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.Schedule Se.toIhatScheme H u 1)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se Q w k σ₁ σ₂) :
    (e2ePrivAdv Se Sc Q rule A : ℝ) ≤
      2 * (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
        (e2eSnapIhatSimAdv Se Sc Q rule false A snap : ℝ)) +
        2 * (actSimAdvMax Sc rule k (e2eActAdv Se Q true A) : ℝ) :=
  e2e_unlinkability_dynamic Se Sc Q rule hrule A

/-- **Dynamic end-to-end `P_CROSS` + `P_CRED` (expectation form):** cross-Moderator Endorsement
unlinkability on dynamically rebound `CrossChallenge`s `withReqsCross Q reqs` (one grant reused
across two distinct Moderator origins versus two distinct grants), composed with Credential
spend/update-chain unlinkability under `rule ≠ .individual`. Each `snap` is embedded as
non-uniform advice in `e2eIhatDist`. -/
theorem e2e_P_CROSS_dynamic (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.CrossChallenge Se H u)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se Q.plan w k σ₁ σ₂) :
    (e2ePrivAdv Se Sc Q.plan rule A : ℝ) ≤
      2 * (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
        match snap.reqs with
        | none => 0
        | some reqs =>
          (Endorsement.ihatSimAdv Se (withReqsCross Q reqs).plan
            (A.issuers snap.pp snap.aux reqs) (e2eIhatDist Sc rule false A snap reqs) : ℝ)) +
        2 * (actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A) : ℝ) := by
  refine (e2e_unlinkability_dynamic Se Sc Q.plan rule hrule A).trans_eq ?_
  congr 2
  refine tsum_congr fun snap => ?_
  unfold e2eSnapIhatSimAdv
  cases snap.reqs <;> rfl

/-- **Dynamic end-to-end `P_MULTI` + `P_CRED` (expectation form):** multishow Endorsement
unlinkability at one Moderator on dynamically rebound `MultiChallenge`s `withReqsMulti Q reqs`
(`v ≥ 2` shows of one grant versus `v` distinct grants), composed with Credential
spend/update-chain unlinkability under `rule ≠ .individual`. Each `snap` is embedded as
non-uniform advice in `e2eIhatDist`. -/
theorem e2e_P_MULTI_dynamic (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.MultiChallenge Se H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se Q.plan w k σ₁ σ₂) :
    (e2ePrivAdv Se Sc Q.plan rule A : ℝ) ≤
      2 * (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
        match snap.reqs with
        | none => 0
        | some reqs =>
          (Endorsement.ihatSimAdv Se (withReqsMulti Q reqs).plan
            (A.issuers snap.pp snap.aux reqs) (e2eIhatDist Sc rule false A snap reqs) : ℝ)) +
        2 * (actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A) : ℝ) := by
  refine (e2e_unlinkability_dynamic Se Sc Q.plan rule hrule A).trans_eq ?_
  congr 2
  refine tsum_congr fun snap => ?_
  unfold e2eSnapIhatSimAdv
  cases snap.reqs <;> rfl

/-- **End-to-end unlinkability in one `2 * εEnd + 2 * εCred` bound over an adversary class `Adm`**
(mirroring `Credential.pCredAdv_le_two_mul_of_class`). Takes an **expectation** bound `hEnd` on
`e2eSnapIhatSimAdv` over `e2ePrep` (with `snap` still embedded as non-uniform advice in
`e2eIhatDist`) and a Credential simulation bound `hCred` restricted to `(q₁ + q₂)`-query
adversaries in `Adm`, where `Adm` is closed under `Credential.lrAdv` and contains
`e2eActAdv Se P true A`. -/
theorem e2e_unlinkability_le_two_mul_of_class (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) {q₁ q₂ : ℕ}
    (Adm : Credential.PrivAdversary w CT k → Prop)
    (hclosed : ∀ b B, Adm B → Adm (Credential.lrAdv b B))
    (hAdm : Adm (e2eActAdv Se P true A)) (εEnd εCred : ℝ≥0)
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂)
    (hEnd : (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
      (e2eSnapIhatSimAdv Se Sc P rule false A snap : ℝ)) ≤ (εEnd : ℝ))
    (hCred : ∀ B, Adm B → (∀ pp, (B pp).IsQueryBounded (q₁ + q₂)) →
      Credential.actSimAdv Sc rule k B ≤ εCred) :
    e2ePrivAdv Se Sc P rule A ≤ 2 * εEnd + 2 * εCred := by
  have hmax : actSimAdvMax Sc rule k (e2eActAdv Se P true A) ≤ εCred :=
    max_le
      (hCred _ (hclosed false _ hAdm) (isQueryBounded_e2eActLrAdv Se P true false h₁ h₂))
      (hCred _ (hclosed true _ hAdm) (isQueryBounded_e2eActLrAdv Se P true true h₁ h₂))
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]
  exact (e2e_unlinkability_dynamic Se Sc P rule hrule A).trans
    (add_le_add (mul_le_mul_of_nonneg_left hEnd (by norm_num))
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmax) (by norm_num)))

/-- **End-to-end unlinkability in one `2 * εEnd + 2 * εCred` bound (information-theoretic
`hCred`, expectation `hEnd`).** Takes an expectation bound `hEnd` on `e2eSnapIhatSimAdv` over
`e2ePrep` (with `snap` embedded as non-uniform advice in `e2eIhatDist`) and quantifies `hCred`
over all (computationally unbounded) `(q₁ + q₂)`-query `PrivAdversary`s, so `hCred` holds with
small `εCred` only for statistically private Credential schemes. For computational Credential
schemes, use `e2e_unlinkability_le_two_mul_of_class` or `e2e_unlinkability_dynamic` with
`isQueryBounded_e2eActLrAdv`. -/
theorem e2e_unlinkability_le_two_mul (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) {q₁ q₂ : ℕ} (εEnd εCred : ℝ≥0)
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂)
    (hEnd : (∑' snap, (ProbComp.eval (e2ePrep Sc rule false A) snap).toReal *
      (e2eSnapIhatSimAdv Se Sc P rule false A snap : ℝ)) ≤ (εEnd : ℝ))
    (hCred : ∀ B : Credential.PrivAdversary w CT k,
      (∀ pp, (B pp).IsQueryBounded (q₁ + q₂)) → Credential.actSimAdv Sc rule k B ≤ εCred) :
    e2ePrivAdv Se Sc P rule A ≤ 2 * εEnd + 2 * εCred :=
  e2e_unlinkability_le_two_mul_of_class Se Sc P rule hrule A (fun _ => True)
    (fun _ _ _ => trivial) trivial εEnd εCred h₁ h₂ hEnd (fun B _ => hCred B)

/-! ### Explicit single-reduction theorems (`SeqPrivAdversary`, static pre-`setup` `IssueReq`s) -/

/-- **End-to-end unlinkability (static-request `SeqPrivAdversary`, additive Credential terms).**
Applies to a `SeqPrivAdversary` whose `v` bound `IssueReq`s are fixed constants in `P.intent`
chosen *before* `Sc.setup` (not generated by `PrivQuery.issue`; see `e2e_unlinkability_dynamic`
for freshly sampled `IssueReq`s). Under `rule ≠ .individual`, distinguishing `(false, false)` from
`(true, true)` is bounded by `2 * ihatSimAdv + (actSimAdv (lrAdv false) + actSimAdv (lrAdv true))`
for explicit single-layer reductions (query bound: `isQueryBounded_seqActLrAdv`). -/
theorem e2e_unlinkability_add (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se P w k σ) :
    e2ePrivAdv Se Sc P rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se P A.issuers (seqIhatDist Sc rule false A) +
        (Credential.actSimAdv Sc rule k
            (Credential.lrAdv false (e2eActAdv Se P true A.toE2E)) +
          Credential.actSimAdv Sc rule k
            (Credential.lrAdv true (e2eActAdv Se P true A.toE2E))) := by
  refine (advantage_triangle _ (e2ePrivGame Se Sc P rule A.toE2E true false) _).trans
    (add_le_add ?_ (e2e_P_CRED Se Sc P rule hrule A.toE2E true))
  rw [eval_e2ePrivGame_seq_eq_unlinkGame, eval_e2ePrivGame_seq_eq_unlinkGame]
  exact Endorsement.unlinkability Se P A.issuers (seqIhatDist Sc rule false A)

/-- **End-to-end unlinkability (static-request `SeqPrivAdversary`,
`2 * ihatSimAdv + 2 * actSimAdvMax`).** Applies to a `SeqPrivAdversary` whose `v` bound
`IssueReq`s are fixed constants in `P.intent` chosen *before* `Sc.setup` (not generated by
`PrivQuery.issue`; see `e2e_unlinkability_dynamic` for freshly sampled `IssueReq`s). Under
`rule ≠ .individual` (`.joint` or `.retire`), the two-hop hybrid bounds `e2ePrivAdv` by
`2 * ihatSimAdv + 2 * actSimAdvMax` for explicit single-layer reductions (query bound:
`isQueryBounded_seqActLrAdv`). -/
theorem e2e_unlinkability (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se P w k σ) :
    e2ePrivAdv Se Sc P rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se P A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se P true A.toE2E) := by
  refine (e2e_unlinkability_add Se Sc P rule hrule A).trans (add_le_add_right ?_ _)
  rw [two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- **Static-request end-to-end unlinkability for any pair of challenge-bit pairs**
`(bEnd₀, bCred₀)` and `(bEnd₁, bCred₁)`. Applies to a `SeqPrivAdversary` with fixed, pre-`setup`
`IssueReq`s in `P.intent` under `rule ≠ .individual` (see `e2e_unlinkability_bits` for dynamically
sampled `IssueReq`s). -/
theorem e2e_unlinkability_seq_bits (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se P w k σ) (bEnd₀ bCred₀ bEnd₁ bCred₁ : Bool) :
    Adv[e2ePrivGame Se Sc P rule A.toE2E bEnd₀ bCred₀,
        e2ePrivGame Se Sc P rule A.toE2E bEnd₁ bCred₁] ≤
      2 * Endorsement.ihatSimAdv Se P A.issuers (seqIhatDist Sc rule bCred₀ A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se P bEnd₁ A.toE2E) := by
  refine (advantage_triangle _ (e2ePrivGame Se Sc P rule A.toE2E bEnd₁ bCred₀) _).trans
    (add_le_add ?_ ?_)
  · have hi : Adv[e2ePrivGame Se Sc P rule A.toE2E false bCred₀,
        e2ePrivGame Se Sc P rule A.toE2E true bCred₀] ≤
        2 * Endorsement.ihatSimAdv Se P A.issuers (seqIhatDist Sc rule bCred₀ A) := by
      rw [eval_e2ePrivGame_seq_eq_unlinkGame, eval_e2ePrivGame_seq_eq_unlinkGame]
      exact Endorsement.unlinkability Se P A.issuers (seqIhatDist Sc rule bCred₀ A)
    cases bEnd₀ <;> cases bEnd₁
    · simp
    · exact hi
    · rw [Game.advantage_comm]; exact hi
    · simp
  · cases bCred₀ <;> cases bCred₁
    · simp
    · exact e2e_act_hop Se Sc P rule hrule A.toE2E bEnd₁
    · rw [Game.advantage_comm]; exact e2e_act_hop Se Sc P rule hrule A.toE2E bEnd₁
    · simp

/-- **Static-request end-to-end `P_GRANT` + `P_CRED`:** a single challenge redemption from either
of two eligible grants (possibly from distinct Anchors), composed with Credential
spend/update-chain unlinkability under `rule ≠ .individual`. Applies to a `SeqPrivAdversary` with
a fixed, pre-`setup` `IssueReq` in `Q.intent` (not produced by `PrivQuery.issue`); see
`e2e_P_GRANT_dynamic` for freshly sampled `IssueReq`s. -/
theorem e2e_P_GRANT (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.Schedule Se.toIhatScheme H u 1)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q w k σ) :
    e2ePrivAdv Se Sc Q rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q true A.toE2E) :=
  e2e_unlinkability Se Sc Q rule hrule A

/-- **Static-request end-to-end `P_CROSS` + `P_CRED`:** cross-Moderator Endorsement unlinkability
(one grant reused across two distinct Moderator origins versus two distinct grants), composed with
Credential spend/update-chain unlinkability under `rule ≠ .individual`. Applies to a
`SeqPrivAdversary` with fixed, pre-`setup` `IssueReq`s in `Q.plan.intent` (not produced by
`PrivQuery.issue`); see `e2e_P_CROSS_dynamic` for freshly sampled `IssueReq`s. -/
theorem e2e_P_CROSS (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.CrossChallenge Se H u)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q.plan w k σ) :
    e2ePrivAdv Se Sc Q.plan rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q.plan A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A.toE2E) :=
  e2e_unlinkability Se Sc Q.plan rule hrule A

/-- **Static-request end-to-end `P_MULTI` + `P_CRED`:** multishow Endorsement unlinkability at one
Moderator (`v ≥ 2` shows of one grant versus `v` distinct grants), composed with Credential
spend/update-chain unlinkability under `rule ≠ .individual`. Applies to a `SeqPrivAdversary` with
fixed, pre-`setup` `IssueReq`s in `Q.plan.intent` (not produced by `PrivQuery.issue`); see
`e2e_P_MULTI_dynamic` for freshly sampled `IssueReq`s. -/
theorem e2e_P_MULTI (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.MultiChallenge Se H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q.plan w k σ) :
    e2ePrivAdv Se Sc Q.plan rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q.plan A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A.toE2E) :=
  e2e_unlinkability Se Sc Q.plan rule hrule A

end E2EPrivacy

end MoleSpec.Composed
