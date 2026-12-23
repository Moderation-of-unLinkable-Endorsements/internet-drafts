module

public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Credential.Privacy
public import MoleSpec.Composed.Defs

/-!
# The composed protocol: end-to-end unlinkability

This module composes Endorsement unlinkability (`P_GRANT`, `P_CROSS`, `P_MULTI` in
`MoleSpec.Endorsement.Privacy`) with Credential update-chain unlinkability (`P_CRED` in
`MoleSpec.Credential.Privacy`) across the full Endorsement-to-Credential-to-spend flow
(architecture draft, `{#privacy-properties}`).

In the privacy threat model, **all** Anchors, Moderators and Relying Parties collude and may
deviate arbitrarily from the protocol. Because the adversary holds all Moderator and Relying Party
authenticator keys itself, it generates and inspects all `spend_context`s, receipts and
`refund_context`s locally using `ProbOracleComp.sample` and feeds the resulting challenges (for
example via `Config.spendChal`) into the honest Clients' `PrivQuery.present` and
`PrivQuery.presentPair` calls.

## The two-bit composed game and its two-hop hybrid

`e2ePrivGame` takes two hidden bits: `bEnd` (selecting the left or right Endorsement redemption
schedule) and `bCred` (selecting the presentation order in every `PrivQuery.presentPair` query):

1. **Preparation / `IssueRequest`:** sample `pp ← act.setup` and let the adversary query `k`
   honest Clients (for instance via `issueBatch`) to obtain `v` freshly generated Credential
   issuance requests `reqs : Fin v → CT.IssueReq` (or `none` to abort redemption).
2. **Endorsement issuance & bound redemption:** run `Endorsement.realView` on `withReqs P reqs`,
   binding each of the `v` Endorsement redemptions to `(m_i, reqs i)` — the exact `IssueReq`
   produced in stage 1 — against the colluding malicious Anchors `A.issuers`, under bit `bEnd`.
   (Passing `reqs` to `A.issuers` only strengthens the adversary; an Anchor that signs before the
   Client picks `reqs` simply ignores that argument.)
3. **Credential finalization, spend & update:** pass the Anchors' state and the `v` bound
   Endorsement redemptions to `A.spend`, which continues querying the **same** `k` honest Clients
   (finishing `issueDone` on the pending `IssueReq`s, then driving arbitrary `present`, `update`,
   `presentPair` and `updatePair` rounds under `rule : PairRule` and bit `bCred`) and outputs a
   guess bit.

The proof hops from `(false, false)` to `(true, false)` (Hop 1, Endorsement unlinkability:
`≤ 2 * ihatSimAdv`) and from `(true, false)` to `(true, true)` (Hop 2, Credential unlinkability
under `rule ≠ .individual`: `≤ 2 * actSimAdv`). Each factor of `2` comes from passing through that
layer's own ideal simulator (`real false → ideal → real true`).

Two forms of the bound are proved on the same `e2ePrivGame`:

* **Explicit single-reduction form (`SeqPrivAdversary`, `e2e_unlinkability`):** when the `v`
  bound `IssueReq`s are fixed in `P.intent` and `issuers` runs before `act.setup`, the bound is
  quantifier-free and names one explicit `Endorsement.ihatSimAdv` and one explicit
  `actSimAdvMax` (the maximum of `actSimAdv` on `lrAdv false` and `lrAdv true`):
  `e2ePrivAdv ≤ 2 * ihatSimAdv + 2 * actSimAdvMax` (and `e2e_unlinkability_add` gives the tighter
  sum `actSimAdv (lrAdv false) + actSimAdv (lrAdv true)`).
* **Dynamically bound-request form (`E2EPrivAdversary`, `e2e_unlinkability_dynamic`,
  `e2e_unlinkability_le_two_mul`):** when `reqs` are freshly sampled by the honest Clients in
  stage 1, `Endorsement.Schedule` is indexed by `withReqs P reqs`, so Hop 1 averages over the
  explicit preparation distribution `e2ePrep` via `Experiment.advantage_bind_le_of_support`,
  giving `e2ePrivAdv ≤ 2 * εEnd + 2 * εCred` whenever `ihatSimAdv` is at most `εEnd` at every
  supported preparation snapshot and `actSimAdv` is at most `εCred` on `(q₁ + q₂)`-query
  adversaries.

Scope note: `e2ePrivGame` inherits `Endorsement.Schedule`'s static-batch, all-or-nothing
issuance-abort model for the Endorsement stage, and `Credential.Privacy`'s scope for the Credential
stage: honestly sampled `pp`, at most one pending `presentPair` at a time (both Clients sharing
`pk`, `ctx`, spend amount and `chal`), and `PairRule` with `rule ≠ .individual` (`.joint` or
`.retire`). In particular, `PairRule.joint` is a game-level admissibility restriction (also
requiring matching refunds and suppressing differential-overflow probing), not a local rule two
independent Clients can execute. `e2e_selective_failure_links` shows that dropping to
`rule = .individual` yields advantage `1` against every correct Credential scheme (using
`Credential.selectiveFailureAdv`, which spends and refunds `0`). Note also that
`e2e_unlinkability_le_two_mul` quantifies `hCred` over all (computationally unbounded)
`(q₁ + q₂)`-query `PrivAdversary`s, making it an information-theoretic corollary; for
computational assumptions, use the explicit-reduction theorems `e2e_unlinkability`,
`e2e_unlinkability_add`, or `e2e_unlinkability_dynamic` together with
`isQueryBounded_e2eActLrAdv` / `isQueryBounded_seqActLrAdv`.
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
  cases P; rfl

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
Endorsement redemptions. -/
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
fixed in `P.intent`, the malicious Anchors run before `act.setup`, and the colluding Moderators
and Relying Parties then run `Credential.PrivAdversary` on the resulting Endorsement view. -/
structure SeqPrivAdversary (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) (w k : ℕ) (σ : Type) where
  /-- Malicious Anchors answering the `u` blinded Endorsement requests. -/
  issuers : Endorsement.Issuers P σ
  /-- Colluding Moderators and Relying Parties driving the `k` honest Clients given the
  Endorsement view. -/
  spend : Endorsement.View EC v σ → Credential.PrivAdversary w CT k

/-- Embed a `SeqPrivAdversary` into `E2EPrivAdversary` with an empty stage 1 that binds `P`'s own
requests. -/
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

/-- The explicit Credential-layer privacy reduction running `Endorsement.realView` (for fixed
`bEnd`) internally as a `ProbOracleComp.sample` between `A.prepare` and `A.spend`. -/
noncomputable def e2eActAdv (Se : Endorsement.IhatPrivScheme EC)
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
    have hs := (ProbOracleComp.IsQueryBounded.sample
      (spec := Credential.PrivQuery.Reply (w := w) (T := CT) (k := k))
      (Endorsement.realView Se (withReqs P reqs) (A.issuers pp s₁ reqs) bEnd)).bind
      fun z => h₂ pp s₁ (some (reqs, z.2))
    simpa using hs

/-- Both `lrAdv` wrappers of `e2eActAdv` make at most `q₁ + q₂` queries. -/
theorem isQueryBounded_e2eActLrAdv (Se : Endorsement.IhatPrivScheme EC)
    (P : Endorsement.Schedule Se.toIhatScheme H u v) {σ₁ σ₂ : Type}
    (bEnd bCred : Bool) {A : E2EPrivAdversary Se P w k σ₁ σ₂} {q₁ q₂ : ℕ}
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂) (pp : CT.PP) :
    (Credential.lrAdv bCred (e2eActAdv Se P bEnd A) pp).IsQueryBounded (q₁ + q₂) :=
  Credential.isQueryBounded_lrAdv bCred (isQueryBounded_e2eActAdv Se P bEnd h₁ h₂) pp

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
and `reqs`. -/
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
Credential bit `bCred`. -/
noncomputable def e2ePrivGame (Se : Endorsement.IhatPrivScheme EC)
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
`(true, true)`. -/
noncomputable def e2ePrivAdv (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂) : ℝ≥0 :=
  Adv[e2ePrivGame Se Sc P rule A false false, e2ePrivGame Se Sc P rule A true true]

/-- **Exact equality with `Credential.pCredExperiment`.** For every fixed `bEnd`, `e2ePrivGame` is
syntactically `pCredExperiment` played by `e2eActAdv Se P bEnd A`. -/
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
and `rule ≠ .individual`, flipping `bCred` changes the adversary's output probability by at most
`actSimAdv (lrAdv false) + actSimAdv (lrAdv true)` (and hence `2 * actSimAdvMax`). -/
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

/-- **Sharpness of the selective-failure rule in `e2ePrivGame`.** Under `PairRule.individual`,
against every correct Credential scheme and every schedule `P`, a colluding adversary (ignoring
the Endorsement phase via an aborting issuer `fun _ => pure ((), none)` and running
`Credential.selectiveFailureAdv`) distinguishes `(false, false)` from `(true, true)` with
advantage `1`. -/
theorem e2e_selective_failure_links (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT)
    {Valid : CT.PP → CT.PK → CT.SK → CT.Ctx → CT.Cred → Prop}
    (hSc : Sc.toActScheme.Correct Valid)
    (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (ctx : CT.Ctx) (chal : CT.Chal) (c : Balance w) (k : ℕ) :
    let A : SeqPrivAdversary Se P w (k + 2) Unit :=
      ⟨fun _ => pure ((), none),
       fun _ => Credential.selectiveFailureAdv Sc.toActScheme ctx chal c k⟩
    e2ePrivAdv Se Sc P .individual A.toE2E = 1 := by
  intro A
  have heq (bEnd bCred : Bool) :
      ProbComp.eval (e2ePrivGame Se Sc P .individual A.toE2E bEnd bCred) =
        ProbComp.eval (Credential.pCredExperiment Sc .individual (k + 2) bCred
          (Credential.selectiveFailureAdv Sc.toActScheme ctx chal c k)) := by
    rw [e2ePrivGame_eq_pCredExperiment]
    simp only [Credential.pCredExperiment, OracleGame.run, OracleGame.init_comap,
      OracleGame.finish_comap, Credential.privRealGame, e2eActAdv, SeqPrivAdversary.toE2E, A,
      pure_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, ProbComp.eval_bind, PMF.bind_const]
  unfold e2ePrivAdv
  rw [heq false false, heq true true]
  exact Credential.selective_failure_links Sc hSc ctx chal c k

variable [Fintype EC.Nullifier] [Nonempty EC.Nullifier]

/-- **Hop 1 (Endorsement unlinkability, dynamic bound `IssueReq`s).** For every fixed Credential
bit `bCred`, if `ihatSimAdv` is at most `εEnd` on every supported stage-1 snapshot, flipping
`bEnd` changes the adversary's output probability by at most `2 * εEnd`. -/
theorem e2e_ihat_hop (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) {σ₁ σ₂ : Type} (A : E2EPrivAdversary Se P w k σ₁ σ₂)
    (bCred : Bool) (εEnd : ℝ≥0)
    (hEnd : ∀ snap ∈ (ProbComp.eval (e2ePrep Sc rule bCred A)).support,
      ∀ reqs, snap.reqs = some reqs →
        Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
          (e2eIhatDist Sc rule bCred A snap reqs) ≤ εEnd) :
    Adv[e2ePrivGame Se Sc P rule A false bCred, e2ePrivGame Se Sc P rule A true bCred] ≤
      2 * εEnd := by
  unfold e2ePrivGame
  refine Experiment.advantage_bind_le_of_support _ _ _ fun snap hsnap => ?_
  cases hr : snap.reqs with
  | none =>
    simp only [Experiment.advantage, Game.advantage_self]
    exact zero_le
  | some reqs =>
    exact (Endorsement.unlinkability Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
      (e2eIhatDist Sc rule bCred A snap reqs)).trans
      (mul_le_mul_of_nonneg_left (hEnd snap hsnap reqs hr) zero_le)

/-- **End-to-end unlinkability (dynamic bound `IssueReq`s, 2-hop hybrid).** Composes
`e2e_ihat_hop` and `e2e_act_hop` across `(false, false) → (true, false) → (true, true)`. -/
theorem e2e_unlinkability_dynamic (Se : Endorsement.IhatPrivScheme EC)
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
    (add_le_add (e2e_ihat_hop Se Sc P rule A false εEnd hEnd)
      (e2e_act_hop Se Sc P rule hrule A true))

/-- **End-to-end unlinkability for any pair of challenge-bit pairs** `(bEnd₀, bCred₀)` and
`(bEnd₁, bCred₁)`. -/
theorem e2e_unlinkability_bits (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) (bEnd₀ bCred₀ bEnd₁ bCred₁ : Bool) (εEnd : ℝ≥0)
    (hEnd : ∀ snap ∈ (ProbComp.eval (e2ePrep Sc rule bCred₀ A)).support,
      ∀ reqs, snap.reqs = some reqs →
        Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
          (e2eIhatDist Sc rule bCred₀ A snap reqs) ≤ εEnd) :
    Adv[e2ePrivGame Se Sc P rule A bEnd₀ bCred₀, e2ePrivGame Se Sc P rule A bEnd₁ bCred₁] ≤
      2 * εEnd + 2 * actSimAdvMax Sc rule k (e2eActAdv Se P bEnd₁ A) := by
  refine (advantage_triangle _ (e2ePrivGame Se Sc P rule A bEnd₁ bCred₀) _).trans
    (add_le_add ?_ ?_)
  · cases bEnd₀ <;> cases bEnd₁
    · simp
    · exact e2e_ihat_hop Se Sc P rule A bCred₀ εEnd hEnd
    · rw [Game.advantage_comm]; exact e2e_ihat_hop Se Sc P rule A bCred₀ εEnd hEnd
    · simp
  · cases bCred₀ <;> cases bCred₁
    · simp
    · exact e2e_act_hop Se Sc P rule hrule A bEnd₁
    · rw [Game.advantage_comm]; exact e2e_act_hop Se Sc P rule hrule A bEnd₁
    · simp

/-- **End-to-end unlinkability in one `2 * εEnd + 2 * εCred` bound** with explicit `(q₁ + q₂)`
Credential query budget. Because `hCred` quantifies over all (computationally unbounded)
`(q₁ + q₂)`-query `PrivAdversary`s, this corollary applies directly to statistically private
Credential schemes; for computational schemes, apply `e2e_unlinkability_dynamic` directly to
`lrAdv false/true (e2eActAdv Se P true A)` with `isQueryBounded_e2eActLrAdv`. -/
theorem e2e_unlinkability_le_two_mul (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (P : Endorsement.Schedule Se.toIhatScheme H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ₁ σ₂ : Type}
    (A : E2EPrivAdversary Se P w k σ₁ σ₂) {q₁ q₂ : ℕ} (εEnd εCred : ℝ≥0)
    (h₁ : ∀ pp, (A.prepare pp).IsQueryBounded q₁)
    (h₂ : ∀ pp s₁ mid, (A.spend pp s₁ mid).IsQueryBounded q₂)
    (hEnd : ∀ snap ∈ (ProbComp.eval (e2ePrep Sc rule false A)).support,
      ∀ reqs, snap.reqs = some reqs →
        Endorsement.ihatSimAdv Se (withReqs P reqs) (A.issuers snap.pp snap.aux reqs)
          (e2eIhatDist Sc rule false A snap reqs) ≤ εEnd)
    (hCred : ∀ B : Credential.PrivAdversary w CT k,
      (∀ pp, (B pp).IsQueryBounded (q₁ + q₂)) → Credential.actSimAdv Sc rule k B ≤ εCred) :
    e2ePrivAdv Se Sc P rule A ≤ 2 * εEnd + 2 * εCred := by
  refine (e2e_unlinkability_dynamic Se Sc P rule hrule A εEnd hEnd).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le) _)
  exact max_le
    (hCred _ (isQueryBounded_e2eActLrAdv Se P true false h₁ h₂))
    (hCred _ (isQueryBounded_e2eActLrAdv Se P true true h₁ h₂))

/-! ### Explicit single-reduction theorems (`SeqPrivAdversary`) -/

/-- The single explicit Endorsement distinguisher for a `SeqPrivAdversary`: given the Endorsement
view, run `Credential.pCredExperiment` with bit `bCred` and `A.spend view`. -/
def seqIhatDist (Sc : Credential.ActPrivScheme w CT) (rule : Credential.PairRule)
    {Se : Endorsement.IhatPrivScheme EC} {P : Endorsement.Schedule Se.toIhatScheme H u v}
    {σ : Type} (bCred : Bool) (A : SeqPrivAdversary Se P w k σ) :
    Endorsement.View EC v σ → Experiment :=
  fun view => Credential.pCredExperiment Sc rule k bCred (A.spend view)

omit [Fintype EC.Nullifier] [Nonempty EC.Nullifier] in
/-- For a `SeqPrivAdversary`, `e2ePrivGame` has the exact same outcome distribution as
`Endorsement.unlinkGame` against `seqIhatDist`. -/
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

/-- **End-to-end unlinkability (explicit single-reduction form, additive Credential terms).**
Under `rule ≠ .individual`, distinguishing `(false, false)` from `(true, true)` is bounded by
`2 * ihatSimAdv + (actSimAdv (lrAdv false) + actSimAdv (lrAdv true))`. -/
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

/-- **End-to-end unlinkability (`2 * ihatSimAdv + 2 * actSimAdvMax`).** Under the
selective-failure rule `rule ≠ .individual` (`.joint` or `.retire`), the two-hop hybrid bounds
end-to-end distinguishing advantage by `2 * ihatSimAdv + 2 * actSimAdvMax` for explicit
single-primitive reductions. -/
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

/-- **End-to-end `P_GRANT` + `P_CRED`:** a single challenge redemption from either of two eligible
grants (possibly from distinct Anchors, hiding the issuing Anchor), composed with Credential
spend/update-chain unlinkability. -/
theorem e2e_P_GRANT (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.Schedule Se.toIhatScheme H u 1)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q w k σ) :
    e2ePrivAdv Se Sc Q rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q true A.toE2E) :=
  e2e_unlinkability Se Sc Q rule hrule A

/-- **End-to-end `P_CROSS` + `P_CRED`:** cross-Moderator Endorsement unlinkability (one grant
reused across two distinct Moderator origins versus two distinct grants), composed with Credential
spend/update-chain unlinkability. -/
theorem e2e_P_CROSS (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.CrossChallenge Se H u)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q.plan w k σ) :
    e2ePrivAdv Se Sc Q.plan rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q.plan A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A.toE2E) :=
  e2e_unlinkability Se Sc Q.plan rule hrule A

/-- **End-to-end `P_MULTI` + `P_CRED`:** multishow Endorsement unlinkability at one Moderator
(`v ≥ 2` shows of one grant versus `v` distinct grants), composed with Credential
spend/update-chain unlinkability. -/
theorem e2e_P_MULTI (Se : Endorsement.IhatPrivScheme EC)
    (Sc : Credential.ActPrivScheme w CT) (Q : Endorsement.MultiChallenge Se H u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual) {σ : Type}
    (A : SeqPrivAdversary Se Q.plan w k σ) :
    e2ePrivAdv Se Sc Q.plan rule A.toE2E ≤
      2 * Endorsement.ihatSimAdv Se Q.plan A.issuers (seqIhatDist Sc rule false A) +
        2 * actSimAdvMax Sc rule k (e2eActAdv Se Q.plan true A.toE2E) :=
  e2e_unlinkability Se Sc Q.plan rule hrule A

omit [DecidableEq CT.PK] [DecidableEq CT.Ctx] [Fintype EC.Nullifier] [Nonempty EC.Nullifier] in
/-- Query bound for the Credential reduction of a `SeqPrivAdversary`: at most `q` queries when
`A.spend view pp` makes at most `q` queries. -/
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

end E2EPrivacy

end MoleSpec.Composed
