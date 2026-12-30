module

public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Binding
public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Endorsement.KeySecrecy
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Adaptive, multi-Moderator, and multi-client Endorsement games

`MoleSpec.Endorsement.{Security,Binding,Privacy,KeySecrecy}` prove primitive-discharged bounds for
a fixed Moderator and policy (`S1`, `S2`), a single-target single-show binding game (`S3a`, `S3b`),
and a static batch privacy schedule with all-or-nothing issuance abort (`P_GRANT`, `P_CROSS`,
`P_MULTI`, `H1`). This module adds the complementary **interactive, adaptive** formulations
without modifying any existing declaration:

1. **Single-target joint `S3`:** `S3_joint`, `S3_joint_ideal`, and `S3_joint_of_digest_injective`
   instantiate `bindingGame` with `id : M × R → M × R`, bounding simultaneous Moderator-origin and
   request-bytes binding in one term.
2. **Interactive multi-Anchor, multi-Moderator, multi-client, multi-show `S1`/`S2` and `S3`:**
   `AdaptiveQuery` offers `grant` (raw Anchor issuance), `enroll` (honest Client issuance),
   `clientRedeem` (honest Client multishow redemption using the draft's stored-`pk` rule,
   `{#vole-ihat-finalization}`), and `redeem` (Moderator verification with per-Moderator nullifier
   replay checking).
   * `adaptive_S1S2_le` and `adaptive_S1_le` quantify over **all** Moderators `m : M` simultaneously
     and reduce with **factor 1** (no union bound over `M`, even when `M` is infinite) to
     `ihatOneMoreAdv` via `adaptiveOmufRed`, keeping query budget `≤ q`
     (`isQueryBounded_adaptiveOmufRed`) and output batch length `≤ q`
     (`length_le_adaptiveOmufRed`). `adaptive_S1S2_discharge` chains `ihatOneMoreAdv_le` to obtain
     the full primitive-level bound.
   * `adaptive_S3_le` bounds simultaneous multi-client, multi-show same-nullifier `(m, req)`
     malleability by `adaptiveMalleateAdv + crAdv`, with ideal corollaries `adaptive_S3_ideal` and
     `adaptive_S3_of_digest_injective`. **Scope note:** unlike single-target `ihatMalleateAdv`
     (discharged by `malleability_discharge` in `MoleSpec.Endorsement.Target`, via
     `ihatMalleateAdv_le` in `MoleSpec.Endorsement.Extraction`), `adaptiveMalleateAdv` is a
     **named, undischarged** interactive assumption (same-nullifier mismatches only; `H.bind` is
     unkeyed, `.enroll` uses only honest Anchors in `Fin N`, and `adaptiveMalleateAdv` absorbs
     `deriveNf` collision/preimage resistance, including `grant`-issued and external keys in
     `policy m pks`).
3. **Adaptive interactive unlinkability and key secrecy (`H1`):** `AdaptivePrivQuery` lets a
   malicious Anchor/Moderator adversary dynamically call `newClient`, per-client `finalize` (a
   rejected signature aborts only that client, not the whole batch), `redeem`, and repeated
   `challenge j₀ j₁ pol m req₁ req₂` for any two distinct eligible clients with
   `n₀ < L ∧ n₁ < L` (generalizing `n₀ = n₁ ∧ n₀ < L`, because both clients advance their
   per-`ctx_red` show count by `1` regardless of the hidden bit `b`).
   * `adaptive_unlinkability` bounds distinguishing advantage by
     `adaptiveSimAdv S (adaptivePrivRed H false A) + adaptiveSimAdv S (adaptivePrivRed H true A)`
     (with `≤ 4 * q` queries, using the `checkKey`-free oracle `AdaptiveOQ`).
   * `adaptive_H1` lets the adversary adaptively pick `(j, g) : ℕ × C.NfKey` and bounds key-guessing
     success by `adaptiveSimKeyAdv S (adaptiveH1Dist H b A)` (`≤ 4 * q + 1` total queries and `≤ 1`
     `checkKey` query via `isCostBounded_checkKey_adaptiveH1Dist`, with `adaptive_H1_ideal_eq_zero`,
     making `adaptive_H1` an exact equality). **Scope note:** `adaptiveSimAdv` and
     `adaptiveSimKeyAdv` are separate **named, undischarged** interactive simulation assumptions
     (unlike static-batch `ihatSimAdv_le` and `H1_discharge`). Because `adaptiveKeyIdealOracle`
     always answers `checkKey` with `false`, `adaptiveSimKeyAdv` absorbs up to `q_ck / |C.NfKey|`
     for a general distinguisher making `q_ck` `checkKey` queries (up to `1` once
     `q_ck ≥ |C.NfKey|`; `1 / |C.NfKey|` for a single `checkKey` query such as `adaptiveH1Dist`).
     `adaptive_H1_ideal_uniform_le` is a standalone lemma recording the `1 / |C.NfKey|` baseline
     against an independent uniform key in the `checkKey`-free ideal game (not chained to
     `adaptiveH1Game` or `adaptiveSimAdv`).
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent IHAT
open scoped NNReal

/-! ### Single-target joint `S3` -/

section JointS3

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK] [DecidableEq C.Context]
  [DecidableEq C.Challenge] [DecidableEq M] [DecidableEq R]
  (S : IhatScheme C) (H : Binding C M R) (T : Target S M R) (A : Binder S T σ)

/-- **Joint `S3` (concrete, single-target, single-show, same-nullifier).** Both the intended
Moderator origin and the exact `IssuanceRequest` bytes match simultaneously, except with
probability at most `ihatMalleateAdv + crAdv`. -/
theorem S3_joint :
    Experiment.succProbability (bindingGame S H T A id) ≤
      ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) :=
  bindingGame_le S H T A id

/-- **Joint `S3` for an injective `H.bind`.** -/
theorem S3_joint_ideal (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A id) ≤ ihatMalleateAdv S H T A :=
  bindingGame_ideal S H T A id hinj

/-- **Joint `S3` when `fun x => H.digest (H.red x.1) x.2` is injective.** -/
theorem S3_joint_of_digest_injective
    (hinj : Function.Injective fun x : M × R => H.digest (H.red x.1) x.2) :
    Experiment.succProbability (bindingGame S H T A id) ≤ ihatMalleateAdv S H T A :=
  S3_joint_ideal S H T A fun _ _ h => hinj (Prod.mk.inj h).2

end JointS3

/-! ### Interactive multi-Moderator, multi-client, multi-show security game -/

/-- Requests in the interactive Endorsement security game (`S1`/`S2` and `S3`). -/
inductive AdaptiveQuery (C : IhatCarriers) (N : ℕ) (M R : Type) where
  /-- Issue a raw Endorsement from an honest Anchor (the adversary plays a corrupt Client). -/
  | grant (q : OmufQuery (ihatTypes C) N)
  /-- Enroll a fresh honest Client with honest Anchor `anchor` under `ctxIss`. -/
  | enroll (anchor : Fin N) (ctxIss : C.Context)
  /-- Have honest Client `j` redeem at Moderator `m` for request `req` using its next show index
  for `H.red m` and the stored-`pk` rule. -/
  | clientRedeem (j : ℕ) (m : M) (req : R)
  /-- Submit a candidate redemption `tok` for request `req` to Moderator `m`. -/
  | redeem (m : M) (req : R) (tok : (ihatTypes C).RedeemRequest)

/-- Response type of each `AdaptiveQuery`. -/
@[reducible] def AdaptiveQuery.Resp {C : IhatCarriers} {N : ℕ} {M R : Type} :
    AdaptiveQuery C N M R → Type
  | .grant _ => Option (ihatTypes C).IssueResponse
  | .enroll .. => Option (ℕ × (ihatTypes C).IssueRequest × (ihatTypes C).IssueResponse)
  | .clientRedeem .. => Option (ihatTypes C).RedeemRequest
  | .redeem .. => Option C.Nullifier

/-- Oracle interface of the interactive Endorsement security game. -/
abbrev AdaptiveSpec (C : IhatCarriers) (N : ℕ) (M R : Type) :
    AdaptiveQuery C N M R → Type :=
  AdaptiveQuery.Resp

/-- Adversary against the interactive Endorsement security game. -/
abbrev AdaptiveAdversary (C : IhatCarriers) (N : ℕ) (M R β : Type) : Type :=
  (Fin N → C.PK) → ProbOracleComp (AdaptiveSpec C N M R) β

/-- A finalized honest Client's stored Endorsement and per-`ctx_red` show history. -/
structure HonestGrant (C : IhatCarriers) (N : ℕ) where
  /-- Honest Anchor that issued this Endorsement. -/
  anchor : Fin N
  /-- Issuance context under which the Endorsement was obtained. -/
  ctxIss : C.Context
  /-- Finalized IHAT token holding `(nfKey, r, sig)`. -/
  tok : IhatToken C.NfKey C.Opening C.Sig
  /-- Redemption contexts at which this Client has already presented (one entry per show). -/
  shows : List C.Context

/-- A presentation emitted by an honest Client via `AdaptiveQuery.clientRedeem`. -/
structure HonestShow (C : IhatCarriers) (M R : Type) where
  /-- Index of the honest Client. -/
  client : ℕ
  /-- Intended Moderator origin. -/
  moderator : M
  /-- Intended exact `IssuanceRequest` bytes. -/
  req : R
  /-- Revealed nullifier. -/
  nf : C.Nullifier
  /-- Emitted redemption proof. -/
  proof : C.RedeemProof

/-- A redemption accepted by a Moderator via `AdaptiveQuery.redeem`. -/
structure AcceptedRedeem (C : IhatCarriers) (M R : Type) where
  /-- Accepting Moderator origin. -/
  moderator : M
  /-- Submitted `IssuanceRequest` bytes. -/
  req : R
  /-- Accepted redemption request `(nf, proof)`. -/
  token : (ihatTypes C).RedeemRequest
  /-- Verified nullifier returned by `verifyRedeem`. -/
  nf : C.Nullifier

/-- Local state maintained by `adaptiveHandler` on top of the `IHAT-OMUF` issuance oracle. -/
structure AdaptiveState (C : IhatCarriers) (N : ℕ) (M R : Type) where
  /-- Enrolled honest Clients, in order of creation. -/
  clients : List (HonestGrant C N) := []
  /-- Presentations emitted by honest Clients, most recent first. -/
  honestShows : List (HonestShow C M R) := []
  /-- Redemptions accepted by Moderators, most recent first. -/
  accepted : List (AcceptedRedeem C M R) := []
  /-- Mirror of the `IHAT-OMUF` challenger's `issuedLog`. -/
  issuedLog : List (Fin N × C.Context) := []

/-- Terminal transcript of an interactive Endorsement security run. -/
structure AdaptiveTrace (C : IhatCarriers) (N : ℕ) (M R β : Type) where
  /-- Public keys of the `N` honest Anchors. -/
  pks : Fin N → C.PK
  /-- Adversary output. -/
  out : β
  /-- Final local state of `adaptiveHandler`. -/
  state : AdaptiveState C N M R
  /-- Final state of the `IHAT-OMUF` issuance oracle. -/
  omuf : OmufState (ihatTypes C) N

section AdaptiveSecurity

variable {C : IhatCarriers} {N : ℕ} {M R β : Type}
  [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Nullifier] [DecidableEq M]

/-- Redemptions accepted by Moderator `m`, most recent first. -/
def AdaptiveState.acceptedAt (st : AdaptiveState C N M R) (m : M) :
    List (AcceptedRedeem C M R) :=
  st.accepted.filter fun e => decide (e.moderator = m)

/-- Accepted redemptions at Moderator `m` formatted as `Attempts`. -/
def AdaptiveState.attemptsAt (st : AdaptiveState C N M R) (m : M) : Attempts C R :=
  (st.acceptedAt m).map fun e => (e.req, e.token)

/-- Stateful handler interpreting `AdaptiveQuery` against the `IHAT-OMUF` issuance oracle
`Issue C N`. Only `grant` and `enroll` call the outer oracle (at most once each). -/
def adaptiveHandler (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (pks : Fin N → C.PK) :
    (q : AdaptiveQuery C N M R) →
      StateT (AdaptiveState C N M R) (ProbOracleComp (Issue C N)) q.Resp
  | .grant q => fun st => do
    let resp? ← ProbOracleComp.query (spec := Issue C N) q
    match resp? with
    | none => pure (none, st)
    | some resp => pure (some resp, { st with issuedLog := (q.anchor, q.ctxIss) :: st.issuedLog })
  | .enroll a ctxIss => fun st => do
    let (pend, req) ← ProbOracleComp.sample (S.scheme.issueReq ctxIss)
    let resp? ← ProbOracleComp.query (spec := Issue C N) ⟨a, req, ctxIss⟩
    match resp? with
    | none => pure (none, st)
    | some resp =>
      let st₁ := { st with issuedLog := (a, ctxIss) :: st.issuedLog }
      match S.scheme.finalizeIssue pend (pks a) ctxIss resp with
      | none => pure (none, st₁)
      | some tok =>
        pure (some (st.clients.length, req, resp),
          { st₁ with clients := st.clients ++ [⟨a, ctxIss, tok, []⟩] })
  | .clientRedeem j m req => fun st =>
    match st.clients[j]? with
    | none => pure (none, st)
    | some cl =>
      let pol := policy m pks
      let params := H.params pol (m, req)
      let idx := cl.shows.count (H.red m)
      if pol.WellFormed ∧ cl.ctxIss = pol.issuanceContext ∧ pks cl.anchor ∈ pol.anchorSet ∧
          S.cfg.withinCaps params = true ∧ idx < pol.presentationLimit then do
        let nf := S.cfg.deriveNf cl.tok.nfKey (H.red m) idx
        let pf ← ProbOracleComp.sample (S.cfg.redeemSys.prove
          (IhatRedeemStmt.ofParams params nf)
          ⟨pol.anchorSet.idxOf (pks cl.anchor), cl.tok.nfKey, cl.tok.r, idx, cl.tok.sig⟩)
        let cl' : HonestGrant C N := { cl with shows := H.red m :: cl.shows }
        pure (some ⟨nf, pf⟩,
          { st with
            clients := st.clients.set j cl'
            honestShows := ⟨j, m, req, nf, pf⟩ :: st.honestShows })
      else pure (none, st)
  | .redeem m req tok => fun st =>
    let pol := policy m pks
    if pol.WellFormed then
      match S.scheme.verifyRedeem (H.params pol (m, req)) tok with
      | none => pure (none, st)
      | some nf =>
        if st.accepted.any (fun e => decide (e.moderator = m ∧ e.nf = nf)) then
          pure (none, st)
        else
          pure (some nf, { st with accepted := ⟨m, req, tok, nf⟩ :: st.accepted })
    else pure (none, st)

/-- Every `adaptiveHandler` step makes at most one `IHAT-OMUF` issuance query. -/
theorem adaptiveHandler_isQueryBounded (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (pks : Fin N → C.PK)
    (q : AdaptiveQuery C N M R) (st : AdaptiveState C N M R) :
    (adaptiveHandler S H policy pks q st).IsQueryBounded 1 := by
  cases q with
  | grant _ =>
    exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0
  | enroll _ _ =>
    refine ProbOracleComp.isCostBounded_sample_bind fun ⟨pend, req⟩ => ?_
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => ?_
    cases r with
    | none => exact .pure _ 0
    | some resp =>
      dsimp only
      cases S.scheme.finalizeIssue pend _ _ resp <;> exact .pure _ 0
  | clientRedeem j _ _ =>
    simp only [adaptiveHandler]
    cases st.clients[j]? with
    | none => exact .pure _ 1
    | some _ =>
      dsimp only
      split_ifs
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
      · exact .pure _ 1
  | redeem m req tok =>
    simp only [adaptiveHandler]
    split_ifs
    · cases S.scheme.verifyRedeem (H.params (policy m pks) (m, req)) tok with
      | none => exact .pure _ 1
      | some _ => dsimp only; split_ifs <;> exact .pure _ 1
    · exact .pure _ 1

/-- Run `A` through `adaptiveHandler` against freshly generated honest Anchor keys and
`IHAT.omufOracle`. -/
def adaptiveTrace (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) : ProbComp (AdaptiveTrace C N M R β) := do
  let keys ← OracleComp.replicateFin N S.scheme.keyGen
  let pks : Fin N → C.PK := fun k => (keys k).pk
  let z ← (((ProbOracleComp.simulateState (adaptiveHandler S H policy pks) (A pks)).run {}).runState
    (omufOracle S.scheme keys)).run ⟨[]⟩
  return ⟨pks, z.1.1, z.1.2, z.2⟩

/-- Computable check that Moderator `m` has an honest, well-formed policy and exceeded its
`presentationLimit * budgetOn` allowance according to `st.issuedLog`. -/
def adaptiveOverflowsAt (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (pks : Fin N → C.PK) (st : AdaptiveState C N M R) (m : M) : Bool :=
  let p := policy m pks
  decide (p.WellFormed ∧ allHonestAnchors pks p.anchorSet = true ∧
    p.presentationLimit *
      (OmufState.mk (T := ihatTypes C) st.issuedLog).budgetOn pks p.anchorSet p.issuanceContext <
      (st.acceptedAt m).length)

/-- Pick the first violating Moderator in `st.accepted` and emit its accepted redemptions as an
`OmufOutput`, falling back to an empty output using `default : C.Context` if none exists. -/
def pickAdaptiveOmufOutput [Inhabited C.Context] (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (pks : Fin N → C.PK) (st : AdaptiveState C N M R) : OmufOutput (ihatTypes C) :=
  match st.accepted.find? (fun e => adaptiveOverflowsAt policy pks st e.moderator) with
  | some e =>
    let p := policy e.moderator pks
    ⟨p.anchorSet, p.issuanceContext, H.red e.moderator, p.presentationLimit,
      candidates H e.moderator (st.attemptsAt e.moderator)⟩
  | none => ⟨[], default, default, 0, []⟩

/-- **Factor-1 `IHAT-OMUF` reduction** for the interactive multi-Moderator game: simulates honest
Clients and all Moderators locally, forwarding only `grant` and `enroll` to `Issue C N`, and scans
`st.accepted` at the end for a violating Moderator. -/
def adaptiveOmufRed [Inhabited C.Context] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) : OmufAdversary (ihatTypes C) N := fun pks =>
  (fun z => pickAdaptiveOmufOutput H policy pks z.2) <$>
    (ProbOracleComp.simulateState (adaptiveHandler S H policy pks) (A pks)).run {}

/-- `adaptiveOmufRed` makes at most `q` issuance queries whenever `A` makes at most `q` queries. -/
theorem isQueryBounded_adaptiveOmufRed [Inhabited C.Context] (S : IhatScheme C)
    (H : Binding C M R) (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : AdaptiveAdversary C N M R β} {q : ℕ} (hA : ∀ pks, (A pks).IsQueryBounded q)
    (pks : Fin N → C.PK) :
    (adaptiveOmufRed S H policy A pks).IsQueryBounded q := by
  unfold adaptiveOmufRed
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  simpa only [Nat.one_mul] using ProbOracleComp.simulateState_isQueryBounded
    (adaptiveHandler S H policy pks) (adaptiveHandler_isQueryBounded S H policy pks) (hA pks) {}

private theorem adaptiveHandler_accepted_le {τ : Type} (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (pks : Fin N → C.PK)
    (O : (q : OmufQuery (ihatTypes C) N) → StateT τ ProbComp (Issue C N q))
    (q : AdaptiveQuery C N M R) (st : AdaptiveState C N M R) (t : τ) :
    ∀ z ∈ (ProbComp.eval (((adaptiveHandler S H policy pks q st).runState O).run t)).support,
      z.1.2.accepted.length ≤ st.accepted.length + 1 := by
  intro z hz
  cases q with
  | grant _ =>
    simp only [adaptiveHandler, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at hz
    supp_cases hz with ⟨⟨r, t'⟩, -, hz⟩
    cases r <;> simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz <;>
      supp_cases hz <;> exact Nat.le_succ _
  | enroll a ctxIss =>
    simp only [adaptiveHandler, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hz
    supp_cases hz with ⟨⟨pend, req⟩, -, ⟨r, t'⟩, -, hz⟩
    cases r with
    | none =>
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact Nat.le_succ _
    | some resp =>
      dsimp only at hz
      cases hf : S.scheme.finalizeIssue pend (pks a) ctxIss resp <;>
        rw [hf] at hz <;>
        simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz <;>
        supp_cases hz <;> exact Nat.le_succ _
  | clientRedeem j _ _ =>
    simp only [adaptiveHandler] at hz
    cases hc : st.clients[j]? with
    | none =>
      rw [hc] at hz
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact Nat.le_succ _
    | some _ =>
      rw [hc] at hz
      dsimp only at hz
      split_ifs at hz
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          bind_assoc, pure_bind] at hz
        supp_cases hz with ⟨_, -, rfl⟩; exact Nat.le_succ _
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
        supp_cases hz; exact Nat.le_succ _
  | redeem m req tok =>
    simp only [adaptiveHandler] at hz
    split_ifs at hz
    · cases hv : S.scheme.verifyRedeem (H.params (policy m pks) (m, req)) tok with
      | none =>
        rw [hv] at hz
        simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
        supp_cases hz; exact Nat.le_succ _
      | some _ =>
        rw [hv] at hz
        dsimp only at hz
        split_ifs at hz <;> simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz <;>
          supp_cases hz
        · exact Nat.le_succ _
        · exact le_rfl
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact Nat.le_succ _

private theorem simulateState_adaptive_accepted_le {τ α : Type} (S : IhatScheme C)
    (H : Binding C M R) (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (pks : Fin N → C.PK)
    (O : (q : OmufQuery (ihatTypes C) N) → StateT τ ProbComp (Issue C N q))
    {prog : ProbOracleComp (AdaptiveSpec C N M R) α} {q : ℕ} (hp : prog.IsQueryBounded q) :
    ∀ (st : AdaptiveState C N M R) (t : τ),
      ∀ z ∈ (ProbComp.eval
        (((ProbOracleComp.simulateState (adaptiveHandler S H policy pks) prog).run st).runState
          O |>.run t)).support,
        z.1.2.accepted.length ≤ st.accepted.length + q := by
  induction hp with
  | pure a n =>
    intro st t z hz
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure, ProbOracleComp.runState_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact Nat.le_add_right _ _
  | liftBind qr cont n _ ih =>
    intro st t z hz
    rcases qr with k | qr
    · change z ∈ (ProbComp.eval (((ProbOracleComp.simulateState (adaptiveHandler S H policy pks)
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).run st).runState O
          |>.run t)).support at hz
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample] at hz
      supp_cases hz with ⟨x, hz⟩
      simpa using ih x st t z hz
    · change z ∈ (ProbComp.eval (((ProbOracleComp.simulateState (adaptiveHandler S H policy pks)
          (ProbOracleComp.query qr >>= cont)).run st).runState O |>.run t)).support at hz
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, ProbOracleComp.runState_bind] at hz
      supp_cases hz with ⟨⟨⟨r, st₁⟩, t₁⟩, h₁, h₂⟩
      have hlen₁ := adaptiveHandler_accepted_le S H policy pks O qr st t _ h₁
      have hlen₂ := ih r st₁ t₁ z h₂
      dsimp only at hlen₁ hlen₂ ⊢
      simp only [Sum.elim_inr]
      omega

/-- Every transcript of `adaptiveOmufRed` (matching `redeemExtract_length_le`) outputs at most `q`
redemptions whenever `A` makes at most `q` queries. -/
theorem length_le_adaptiveOmufRed [Inhabited C.Context] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : AdaptiveAdversary C N M R β} {q : ℕ} (hA : ∀ pks, (A pks).IsQueryBounded q) :
    ∀ tr ∈ (runIhatOmufTranscript S.cfg N (adaptiveOmufRed S H policy A)).eval.support,
      tr.2.1.redemptions.length ≤ q := by
  intro tr htr
  simp only [runIhatOmufTranscript, ProbOracleComp.run_simulateState, adaptiveOmufRed,
    ProbOracleComp.runState_map, StateT.run_map] at htr
  simp only [← bind_pure_comp, bind_assoc, pure_bind] at htr
  supp_cases htr with ⟨keys, -, ⟨⟨out, st⟩, log⟩, hrun, rfl⟩
  have hacc := simulateState_adaptive_accepted_le S H policy (fun k => (keys k).1)
    (fun qr s => ((ihatOmufSignHandler S.cfg N qr).run s).run
      fun sq => S.cfg.mint.sig.sign (keys sq.slot).2 sq.msg)
    (hA _) {} [] _ hrun
  dsimp only at hacc ⊢
  unfold pickAdaptiveOmufOutput
  cases st.accepted.find? _ with
  | none => exact Nat.zero_le _
  | some e =>
    simp only [candidates, AdaptiveState.attemptsAt, AdaptiveState.acceptedAt, List.length_map]
    exact (List.length_filter_le _ _).trans (by simpa using hacc)

/-- Invariant of `adaptiveHandler` coupled with `IHAT.omufOracle`. -/
structure AdaptiveInv (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (pks : Fin N → C.PK)
    (st : AdaptiveState C N M R) (omuf : OmufState (ihatTypes C) N) : Prop where
  /-- The handler's mirrored issuance log equals the `IHAT-OMUF` challenger's log. -/
  log_eq : st.issuedLog = omuf.issuedLog
  /-- Every accepted redemption passed `WellFormed` and `verifyRedeem` to its stored nullifier. -/
  acc_valid : ∀ e ∈ st.accepted,
    (policy e.moderator pks).WellFormed ∧
      S.scheme.verifyRedeem (H.params (policy e.moderator pks) (e.moderator, e.req)) e.token =
        some e.nf
  /-- Accepted `(moderator, nf)` pairs are duplicate-free. -/
  acc_nodup : (st.accepted.map fun e => (e.moderator, e.nf)).Nodup

private theorem adaptiveInv_step (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (keys : Fin N → KeyPair C.PK C.SK) (q : AdaptiveQuery C N M R)
    (st : AdaptiveState C N M R) (omuf : OmufState (ihatTypes C) N)
    (h : AdaptiveInv S H policy (fun k => (keys k).pk) st omuf) :
    ∀ z ∈ (ProbComp.eval (((adaptiveHandler S H policy (fun k => (keys k).pk) q st).runState
        (omufOracle S.scheme keys)).run omuf)).support,
      AdaptiveInv S H policy (fun k => (keys k).pk) z.1.2 z.2 := by
  intro z hz
  cases q with
  | grant gq =>
    simp only [adaptiveHandler, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at hz
    supp_cases hz with ⟨⟨r, omuf'⟩, hr, hz⟩
    simp only [StateT.run, omufOracle] at hr
    supp_cases hr with ⟨resp?, -, hr⟩
    cases resp? with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact h
    | some resp =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz
      exact ⟨by simp [h.log_eq], h.acc_valid, h.acc_nodup⟩
  | enroll a ctxIss =>
    simp only [adaptiveHandler, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hz
    supp_cases hz with ⟨⟨pend, req⟩, -, ⟨r, omuf'⟩, hr, hz⟩
    simp only [StateT.run, omufOracle] at hr
    supp_cases hr with ⟨resp?, -, hr⟩
    cases resp? with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact h
    | some resp =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      dsimp only at hz
      cases hf : S.scheme.finalizeIssue pend (keys a).pk ctxIss resp <;>
        rw [hf] at hz <;>
        simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz <;>
        supp_cases hz <;> exact ⟨by simp [h.log_eq], h.acc_valid, h.acc_nodup⟩
  | clientRedeem j _ _ =>
    simp only [adaptiveHandler] at hz
    cases hc : st.clients[j]? with
    | none =>
      rw [hc] at hz
      simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact h
    | some _ =>
      rw [hc] at hz
      dsimp only at hz
      split_ifs at hz
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          bind_assoc, pure_bind] at hz
        supp_cases hz with ⟨_, -, rfl⟩
        exact ⟨h.log_eq, h.acc_valid, h.acc_nodup⟩
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
        supp_cases hz; exact h
  | redeem m req tok =>
    simp only [adaptiveHandler] at hz
    split_ifs at hz with hwf
    · cases hv : S.scheme.verifyRedeem
          (H.params (policy m fun k => (keys k).pk) (m, req)) tok with
      | none =>
        rw [hv] at hz
        simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
        supp_cases hz; exact h
      | some nf =>
        rw [hv] at hz
        dsimp only at hz
        split_ifs at hz with hdup
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
          supp_cases hz; exact h
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
          supp_cases hz
          refine ⟨h.log_eq, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨hwf, hv⟩
            · exact h.acc_valid e he
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, h.acc_nodup⟩
            intro hm
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
            exact hdup (List.any_eq_true.mpr ⟨e, he, decide_eq_true (Prod.mk.inj heq)⟩)
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure] at hz
      supp_cases hz; exact h

private theorem adaptiveInv_run (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (keys : Fin N → KeyPair C.PK C.SK) {α : Type}
    (prog : ProbOracleComp (AdaptiveSpec C N M R) α) :
    ∀ st omuf, AdaptiveInv S H policy (fun k => (keys k).pk) st omuf →
      ∀ z ∈ (ProbComp.eval
        (((ProbOracleComp.simulateState (adaptiveHandler S H policy (fun k => (keys k).pk))
          prog).run st).runState (omufOracle S.scheme keys) |>.run omuf)).support,
        AdaptiveInv S H policy (fun k => (keys k).pk) z.1.2 z.2 := by
  induction prog with
  | pure a =>
    intro st omuf h z hz
    change z ∈ (ProbComp.eval
      (((ProbOracleComp.simulateState (adaptiveHandler S H policy (fun k => (keys k).pk))
        (pure a)).run st).runState (omufOracle S.scheme keys) |>.run omuf)).support at hz
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure, ProbOracleComp.runState_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact h
  | liftBind qr cont ih =>
    intro st omuf h z hz
    rcases qr with k | qr
    · change z ∈ (ProbComp.eval
          (((ProbOracleComp.simulateState (adaptiveHandler S H policy (fun k => (keys k).pk))
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).run st).runState
            (omufOracle S.scheme keys) |>.run omuf)).support at hz
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample] at hz
      supp_cases hz with ⟨x, hz⟩
      exact ih x st omuf h z hz
    · change z ∈ (ProbComp.eval
          (((ProbOracleComp.simulateState (adaptiveHandler S H policy (fun k => (keys k).pk))
            (ProbOracleComp.query qr >>= cont)).run st).runState
            (omufOracle S.scheme keys) |>.run omuf)).support at hz
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, ProbOracleComp.runState_bind] at hz
      supp_cases hz with ⟨⟨⟨r, st₁⟩, omuf₁⟩, h₁, h₂⟩
      exact ih r st₁ omuf₁ (adaptiveInv_step S H policy keys qr st omuf h _ h₁) z h₂

/-- `AdaptiveInv` holds on every reachable transcript of `adaptiveTrace`. -/
theorem adaptiveInv_of_mem_support (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) :
    ∀ t ∈ (adaptiveTrace S H policy A).eval.support,
      AdaptiveInv S H policy t.pks t.state t.omuf := by
  intro t ht
  simp only [adaptiveTrace] at ht
  supp_cases ht with ⟨keys, -, z, hz, rfl⟩
  exact adaptiveInv_run S H policy keys (A _) {} ⟨[]⟩
    ⟨rfl, fun _ he => absurd he List.not_mem_nil, List.nodup_nil⟩ z hz

private theorem mapM_verify_eq_some {α γ : Type} (f : α → Option γ) (g : α → γ) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.mapM_cons, h x List.mem_cons_self,
      mapM_verify_eq_some f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Simultaneous (`∃ m : M`) rate-violation event on an `AdaptiveTrace`. -/
noncomputable def adaptiveRateEvent
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (bad : ℕ → ℕ → ℕ → Prop) (t : AdaptiveTrace C N M R β) : Bool :=
  open Classical in
  decide (∃ m : M,
    let p := policy m t.pks
    p.WellFormed ∧ allHonestAnchors t.pks p.anchorSet = true ∧
      bad p.presentationLimit (t.omuf.budgetOn t.pks p.anchorSet p.issuanceContext)
        (t.state.acceptedAt m).length)

/-- Interactive simultaneous multi-Moderator rate experiment. -/
noncomputable def adaptiveRateGame (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) (bad : ℕ → ℕ → ℕ → Prop) : Experiment :=
  adaptiveRateEvent policy bad <$> adaptiveTrace S H policy A

/-- Any simultaneous multi-Moderator rate violation implying `l * g < a` reduces with **factor 1**
to `ihatOneMoreAdv S (adaptiveOmufRed S H policy A)`. -/
theorem adaptiveRateGame_le [Inhabited C.Context] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) (bad : ℕ → ℕ → ℕ → Prop)
    (imp : ∀ l g a, bad l g a → l * g < a) :
    Experiment.succProbability (adaptiveRateGame S H policy A bad) ≤
      ihatOneMoreAdv S (adaptiveOmufRed S H policy A) := by
  let win : AdaptiveTrace C N M R β → Bool := fun t =>
    omufAccept S.scheme t.pks t.omuf (pickAdaptiveOmufOutput H policy t.pks t.state)
  have heq : omufExperiment S.scheme N (adaptiveOmufRed S H policy A) =
      win <$> adaptiveTrace S H policy A := by
    simp only [omufExperiment, adaptiveOmufRed, adaptiveTrace, ProbOracleComp.runState_map,
      StateT.run_map]
    simp only [← bind_pure_comp, bind_assoc, pure_bind, win]
  unfold ihatOneMoreAdv adaptiveRateGame
  rw [heq]
  apply Game.succProbability_mono
  rw [ProbComp.eval_map, ProbComp.eval_map]
  refine PMF.map_true_mono _ fun t ht hbad => ?_
  have hinv := adaptiveInv_of_mem_support S H policy A t ht
  have hex : ∃ e ∈ t.state.accepted,
      adaptiveOverflowsAt policy t.pks t.state e.moderator = true := by
    classical
    simp only [adaptiveRateEvent, decide_eq_true_eq] at hbad
    obtain ⟨m, hwf, hh, hb⟩ := hbad
    have hlt := imp _ _ _ hb
    have hpos : 0 < (t.state.acceptedAt m).length := lt_of_le_of_lt (Nat.zero_le _) hlt
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hem, hmeq⟩ := List.mem_filter.mp he
    have hmeq' : e.moderator = m := of_decide_eq_true hmeq
    refine ⟨e, hem, ?_⟩
    rw [hmeq', adaptiveOverflowsAt, decide_eq_true_eq, hinv.log_eq]
    exact ⟨hwf, hh, hlt⟩
  have hsome : (t.state.accepted.find?
      fun e => adaptiveOverflowsAt policy t.pks t.state e.moderator).isSome :=
    List.find?_isSome.mpr hex
  dsimp only [win, pickAdaptiveOmufOutput]
  cases hf : t.state.accepted.find?
      (fun e => adaptiveOverflowsAt policy t.pks t.state e.moderator) with
  | none => simp [hf] at hsome
  | some e =>
    have hov := List.find?_some hf
    simp only [adaptiveOverflowsAt, decide_eq_true_eq, hinv.log_eq] at hov
    obtain ⟨hwf, hh, hlt⟩ := hov
    set m := e.moderator
    set p := policy m t.pks
    have hmapM : (candidates H m (t.state.attemptsAt m)).mapM
        (fun r => S.scheme.verifyRedeem
          ⟨p.anchorSet, p.issuanceContext, H.red m, r.chal, p.presentationLimit⟩ r.req) =
        some ((t.state.acceptedAt m).map (·.nf)) := by
      simp only [candidates, AdaptiveState.attemptsAt, List.map_map, List.mapM_map,
        Function.comp_def]
      refine mapM_verify_eq_some _ (·.nf) (t.state.acceptedAt m) fun x hx => ?_
      obtain ⟨hxm, hxeq⟩ := List.mem_filter.mp hx
      have hxeq' : x.moderator = m := of_decide_eq_true hxeq
      have hv := (hinv.acc_valid x hxm).2
      simpa only [Binding.params, hxeq', p] using hv
    have hnd : ((t.state.acceptedAt m).map (·.nf)).Nodup := by
      have hsub : (t.state.acceptedAt m).Sublist t.state.accepted := List.filter_sublist
      have hnd₀ : (t.state.acceptedAt m).Nodup := hsub.nodup (hinv.acc_nodup.of_map _)
      refine hnd₀.map_on fun x hx y hy hnf => ?_
      obtain ⟨hxm, hxe⟩ := List.mem_filter.mp hx
      obtain ⟨hym, hye⟩ := List.mem_filter.mp hy
      exact List.inj_on_of_nodup_map hinv.acc_nodup hxm hym
        (Prod.ext ((of_decide_eq_true hxe).trans (of_decide_eq_true hye).symm) hnf)
    change omufAccept S.scheme t.pks t.omuf
      ⟨p.anchorSet, p.issuanceContext, H.red m, p.presentationLimit,
        candidates H m (t.state.attemptsAt m)⟩ = true
    have hwf' : p.WellFormed := hwf
    have hh' : allHonestAnchors t.pks p.anchorSet = true := hh
    simp only [omufAccept, OmufOutput.redeemParams, hwf'.validAnchorSet, hh',
      hwf'.one_le_presentationLimit, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    rw [hmapM]
    refine decide_eq_true ⟨hnd, ?_⟩
    simpa only [candidates, AdaptiveState.attemptsAt, List.length_map] using hlt

/-- **Interactive simultaneous `S1`/`S2` (bounded multishow across all Moderators).** Even with
interleaved `grant`, `enroll`, `clientRedeem`, and `redeem` queries across `N` honest Anchors and
arbitrarily many Moderators `M`, the probability that *any* honest-policy Moderator exceeds
`presentationLimit * budgetOn` accepted redemptions is at most `ihatOneMoreAdv` of
`adaptiveOmufRed` (factor 1, no union bound over `M`). -/
theorem adaptive_S1S2_le [Inhabited C.Context] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) :
    Experiment.succProbability (adaptiveRateGame S H policy A fun l g a => l * g < a) ≤
      ihatOneMoreAdv S (adaptiveOmufRed S H policy A) :=
  adaptiveRateGame_le S H policy A _ fun _ _ _ h => h

/-- **Interactive simultaneous `S1` (zero-grant unforgeability across all Moderators).** -/
theorem adaptive_S1_le [Inhabited C.Context] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) :
    Experiment.succProbability (adaptiveRateGame S H policy A fun _ g a => g = 0 ∧ 0 < a) ≤
      ihatOneMoreAdv S (adaptiveOmufRed S H policy A) :=
  adaptiveRateGame_le S H policy A _ fun _ _ _ ⟨hg, ha⟩ => by simpa [hg] using ha

/-- The single-Anchor `eufCmaExperiment` forger in `adaptive_S1S2_discharge` makes at most `q`
signing queries whenever `A` makes at most `q` queries. -/
theorem isQueryBounded_ihatSingleKeyForger_adaptiveOmufRed [Inhabited C.Context]
    [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig]
    (S : IhatScheme C) (ext : Extractor C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : AdaptiveAdversary C N M R β} {q : ℕ} (hA : ∀ pks, (A pks).IsQueryBounded q)
    (pk : C.PK) :
    (ihatOmufSingleKeyForger S.cfg N ext (adaptiveOmufRed S H policy A) pk).IsQueryBounded q :=
  ihatOmufSingleKeyForger_queryBound _ _ _ _
    (isQueryBounded_adaptiveOmufRed S H policy hA) pk

/-- **Primitive-level discharge of `adaptive_S1S2_le`** via `ihatOneMoreAdv_le`. Inherits the same
plain-model, **stateless**, straight-line `Extractor` and salted-signature scope caveats, with **no
running-time bound** on `ext` or the reductions. Incurs a factor-`N` loss in the number of honest
Anchors on the signature term (contrasting with factor `1` in `M`). See
`isQueryBounded_adaptiveOmufRed`, `isQueryBounded_ihatSingleKeyForger_adaptiveOmufRed`, and
`length_le_adaptiveOmufRed` for the `q` query and batch-length bounds. -/
theorem adaptive_S1S2_discharge [Inhabited C.Context] [DecidableEq C.Target] [Inhabited C.Target]
    [Inhabited C.Sig] [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (S : IhatScheme C) (ext : Extractor C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) :
    Experiment.succProbability (adaptiveRateGame S H policy A fun l g a => l * g < a) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment
          (ihatOmufSingleKeyForger S.cfg N ext (adaptiveOmufRed S H policy A))) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg
          (ihatOmufTagCollider S.cfg N ext (adaptiveOmufRed S H policy A))) +
      Experiment.succProbability (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder S.cfg N (fun _ _ => none) ext (adaptiveOmufRed S H policy A))) +
      Experiment.succProbability (multiExtractFailExperiment S.cfg.redeemSys ext
        (ihatOmufRedeemExtractAdv S.cfg N (adaptiveOmufRed S H policy A))) :=
  (adaptive_S1S2_le S H policy A).trans (ihatOneMoreAdv_le S ext _)

/-! #### Interactive multi-client, multi-show `S3` -/

section AdaptiveS3

variable [DecidableEq C.Challenge] [DecidableEq R]

/-- Interactive `S3` violation: some Moderator accepted a redemption carrying the same nullifier as
an honest Client presentation, but for a different `(moderator, req)` pair. -/
def adaptiveS3Event (t : AdaptiveTrace C N M R β) : Bool :=
  decide (∃ hs ∈ t.state.honestShows, ∃ e ∈ t.state.accepted,
    e.nf = hs.nf ∧ (hs.moderator, hs.req) ≠ (e.moderator, e.req))

/-- Interactive `S3` experiment. -/
def adaptiveS3Game (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) : Experiment :=
  adaptiveS3Event <$> adaptiveTrace S H policy A

/-- Interactive transcript-malleability event: some Moderator accepted a redemption sharing an
honest Client presentation's nullifier with a *different* derived `H.bind (moderator, req)`. -/
def adaptiveMalleateEvent (H : Binding C M R) (t : AdaptiveTrace C N M R β) : Bool :=
  decide (∃ hs ∈ t.state.honestShows, ∃ e ∈ t.state.accepted,
    e.nf = hs.nf ∧ H.bind (hs.moderator, hs.req) ≠ H.bind (e.moderator, e.req))

/-- **Named, undischarged interactive multi-client, multi-show non-malleability advantage**
(same-nullifier). Unlike single-target `ihatMalleateAdv` (discharged by `malleability_discharge` in
`MoleSpec.Endorsement.Target`, via `ihatMalleateAdv_le` in `MoleSpec.Endorsement.Extraction`), this
interactive assumption is **not** discharged to primitives here. Note that `.enroll` uses only
honest Anchors in `Fin N` (unlike `bindingGame`'s malicious-Anchor issuance), and
`adaptiveMalleateAdv` absorbs `deriveNf` collision and preimage resistance (including `grant`-issued
keys and external keys in `policy m pks`, since `adaptiveS3Event` and `adaptiveMalleateEvent` do not
filter `allHonestAnchors`). -/
noncomputable def adaptiveMalleateAdv (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) : ℝ≥0 :=
  Experiment.succProbability (adaptiveMalleateEvent H <$> adaptiveTrace S H policy A)

/-- Concrete `H.bind` collision finder scanning `honestShows × accepted` of `adaptiveTrace`. -/
def adaptiveCollisionFinder [Inhabited M] [Inhabited R] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) : ProbComp ((M × R) × (M × R)) :=
  (fun t =>
    let pairs := t.state.honestShows.flatMap fun hs =>
      t.state.accepted.map fun e => ((hs.moderator, hs.req), (e.moderator, e.req))
    match pairs.find? (fun p => decide (p.1 ≠ p.2 ∧ H.bind p.1 = H.bind p.2)) with
    | some p => p
    | none => ((default, default), (default, default))) <$> adaptiveTrace S H policy A

/-- **Interactive `S3` (concrete).** Any accepted redemption reusing an honest Client's nullifier
for a different `(moderator, req)` either breaks `adaptiveMalleateAdv` or yields a collision of the
unkeyed map `H.bind` for `adaptiveCollisionFinder`. Here `adaptiveMalleateAdv` is a **named,
undischarged** interactive assumption (equal to `Experiment.succProbability (adaptiveS3Game ...)`
when `H.bind` is injective); `.enroll` uses only honest Anchors in `Fin N` (unlike `bindingGame`'s
malicious-Anchor issuance), and `adaptiveMalleateAdv` absorbs `deriveNf` collision/preimage
resistance (including `grant`-issued keys and external keys in `policy m pks`, since
`adaptiveS3Event` does not filter `allHonestAnchors`). -/
theorem adaptive_S3_le [Inhabited M] [Inhabited R] (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) :
    Experiment.succProbability (adaptiveS3Game S H policy A) ≤
      adaptiveMalleateAdv S H policy A + crAdv H (adaptiveCollisionFinder S H policy A) := by
  unfold adaptiveS3Game adaptiveMalleateAdv crAdv adaptiveCollisionFinder
  rw [Functor.map_map]
  apply test_union
  intro t ht
  obtain ⟨hs, hhs, e, he, hnf, hne⟩ := of_decide_eq_true ht
  by_cases hb : H.bind (hs.moderator, hs.req) = H.bind (e.moderator, e.req)
  · right
    dsimp only [Function.comp_def]
    set pairs := t.state.honestShows.flatMap fun hs =>
      t.state.accepted.map fun e => ((hs.moderator, hs.req), (e.moderator, e.req))
    have hmem : ((hs.moderator, hs.req), (e.moderator, e.req)) ∈ pairs :=
      List.mem_flatMap.mpr ⟨hs, hhs, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    have hsome : (pairs.find? fun p => decide (p.1 ≠ p.2 ∧ H.bind p.1 = H.bind p.2)).isSome :=
      List.find?_isSome.mpr ⟨_, hmem, decide_eq_true ⟨hne, hb⟩⟩
    rw [decide_eq_true_eq]
    obtain ⟨p, hf⟩ := Option.isSome_iff_exists.mp hsome
    rw [hf]
    have hp := List.find?_some hf
    exact of_decide_eq_true hp
  · exact Or.inl (decide_eq_true ⟨hs, hhs, e, he, hnf, hb⟩)

/-- **Interactive `S3` for an injective `H.bind`** (no `crAdv` term). Here `adaptiveMalleateAdv` is
a **named, undischarged** interactive assumption, and because the unkeyed map `H.bind` is injective
this bound is in fact an exact equality. Note that `.enroll` uses only honest Anchors in `Fin N`
(unlike `bindingGame`'s malicious-Anchor issuance), and `adaptiveMalleateAdv` absorbs `deriveNf`
collision/preimage resistance (including `grant`-issued keys and external keys in `policy m pks`,
since `adaptiveS3Event` does not filter `allHonestAnchors`). -/
theorem adaptive_S3_ideal (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β) (hinj : Function.Injective H.bind) :
    Experiment.succProbability (adaptiveS3Game S H policy A) ≤
      adaptiveMalleateAdv S H policy A := by
  apply test_mono
  intro t ht
  obtain ⟨hs, hhs, e, he, hnf, hne⟩ := of_decide_eq_true ht
  exact decide_eq_true ⟨hs, hhs, e, he, hnf, fun hb => hne (hinj hb)⟩

/-- **Interactive `S3` when `fun x => H.digest (H.red x.1) x.2` is injective.** Here
`adaptiveMalleateAdv` is a **named, undischarged** interactive assumption, and because the unkeyed
map `H.bind` is then injective this bound is in fact an exact equality. Note that `.enroll` uses
only honest Anchors in `Fin N` (unlike `bindingGame`'s malicious-Anchor issuance), and
`adaptiveMalleateAdv` absorbs `deriveNf` collision/preimage resistance (including `grant`-issued
keys and external keys in `policy m pks`, since `adaptiveS3Event` does not filter
`allHonestAnchors`). -/
theorem adaptive_S3_of_digest_injective (S : IhatScheme C) (H : Binding C M R)
    (policy : M → (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : AdaptiveAdversary C N M R β)
    (hinj : Function.Injective fun x : M × R => H.digest (H.red x.1) x.2) :
    Experiment.succProbability (adaptiveS3Game S H policy A) ≤
      adaptiveMalleateAdv S H policy A :=
  adaptive_S3_ideal S H policy A fun _ _ h => hinj (Prod.mk.inj h).2

end AdaptiveS3

end AdaptiveSecurity

/-! ### Adaptive interactive privacy (unlinkability) and key secrecy (`H1`) -/

/-- Low-level (`checkKey`-free) oracle queries for adaptive Endorsement simulation. -/
inductive AdaptiveOQ (C : IhatCarriers) where
  /-- Create a new pending Client under `ctxIss`, returning its handle and blinded commitment. -/
  | gen (ctxIss : C.Context)
  /-- Finalize pending Client `j` with Anchor public key `apk` and signature `sig` (per-client:
  failure aborts only slot `j`). -/
  | fin (j : ℕ) (apk : C.PK) (sig : C.Sig)
  /-- Query whether Client `j` is ready and eligible to present under `pol` at `ctxRed`, returning
  its current show count `n < pol.presentationLimit` if so. -/
  | status (j : ℕ) (pol : EndorsementPolicy C.PK C.Context) (ctxRed : C.Context)
  /-- Have eligible Client `j` present under `pol` at `(ctxRed, chal)` and increment its
  per-`ctxRed` show count. -/
  | prove (j : ℕ) (pol : EndorsementPolicy C.PK C.Context) (ctxRed : C.Context) (chal : C.Challenge)

/-- Response type of `AdaptiveOQ`. -/
@[reducible] def AdaptiveOQ.Resp {C : IhatCarriers} : AdaptiveOQ C → Type
  | .gen _ => ℕ × C.Com
  | .fin .. => Bool
  | .status .. => Option ℕ
  | .prove .. => Option (C.Nullifier × C.RedeemProof)

/-- Oracle interface for `AdaptiveOQ`. -/
abbrev AdaptiveOSpec (C : IhatCarriers) : AdaptiveOQ C → Type := AdaptiveOQ.Resp

/-- `AdaptiveOQ` extended with a `checkKey` query for adaptive `H1` key secrecy. -/
inductive AdaptiveKeyOQ (C : IhatCarriers) where
  /-- Forward a base `AdaptiveOQ` query. -/
  | base (q : AdaptiveOQ C)
  /-- Test whether `g` equals Client `j`'s secret nullifier key (always `false` in the ideal
  oracle). -/
  | checkKey (j : ℕ) (g : C.NfKey)

/-- Response type of `AdaptiveKeyOQ`. -/
@[reducible] def AdaptiveKeyOQ.Resp {C : IhatCarriers} : AdaptiveKeyOQ C → Type
  | .base q => q.Resp
  | .checkKey .. => Bool

/-- Oracle interface for `AdaptiveKeyOQ`. -/
abbrev AdaptiveKeySpec (C : IhatCarriers) : AdaptiveKeyOQ C → Type := AdaptiveKeyOQ.Resp

/-- Real-world state of one adaptive Client slot. -/
inductive AdaptiveRealSlot (C : IhatCarriers) where
  /-- Awaiting an Anchor signature. -/
  | pending (ctxIss : C.Context) (com : C.Com) (nfKey : C.NfKey) (opn : C.Opening)
  /-- Finalization rejected the Anchor signature (only this slot aborted). -/
  | aborted (nfKey : C.NfKey)
  /-- Finalized and ready to present, storing the issuing Anchor key `apk` and show history. -/
  | ready (ctxIss : C.Context) (com : C.Com) (nfKey : C.NfKey) (opn : C.Opening)
      (apk : C.PK) (sig : C.Sig) (shows : List C.Context)

/-- The secret nullifier key held by a real Client slot (including pending and aborted slots). -/
def AdaptiveRealSlot.key {C : IhatCarriers} : AdaptiveRealSlot C → C.NfKey
  | .pending _ _ k _ => k
  | .aborted k => k
  | .ready _ _ k _ _ _ _ => k

/-- Ideal-world state of one adaptive Client slot (holds no `nfKey` or opening). -/
inductive AdaptiveIdealSlot (C : IhatCarriers) where
  /-- Awaiting an Anchor signature on a dummy commitment. -/
  | pending (ctxIss : C.Context) (com : C.Com)
  /-- Finalization rejected the Anchor signature. -/
  | aborted
  /-- Finalized and ready to present, retaining only public metadata and show history. -/
  | ready (ctxIss : C.Context) (apk : C.PK) (shows : List C.Context)

/-- Real-world challenger state for `AdaptiveOQ` / `AdaptiveKeyOQ`. -/
structure AdaptiveRealState (C : IhatCarriers) where
  /-- Next fresh Client handle. -/
  next : ℕ := 0
  /-- Client slots indexed by handle. -/
  slots : ℕ → Option (AdaptiveRealSlot C) := fun _ => none

/-- Ideal-world challenger state for `AdaptiveOQ` / `AdaptiveKeyOQ`. -/
structure AdaptiveIdealState (C : IhatCarriers) where
  /-- Next fresh Client handle. -/
  next : ℕ := 0
  /-- Client slots indexed by handle. -/
  slots : ℕ → Option (AdaptiveIdealSlot C) := fun _ => none

/-- Queries of the adaptive interactive Endorsement unlinkability game. -/
inductive AdaptivePrivQuery (C : IhatCarriers) (M R : Type) where
  /-- Create a new honest Client under `ctxIss`. -/
  | newClient (ctxIss : C.Context)
  /-- Deliver a (possibly malicious) Anchor key and signature to Client `j` (per-client abort). -/
  | finalize (j : ℕ) (apk : C.PK) (sig : C.Sig)
  /-- Have Client `j` redeem under adversary-chosen policy `pol` at `(m, req)`. -/
  | redeem (j : ℕ) (pol : EndorsementPolicy C.PK C.Context) (m : M) (req : R)
  /-- Left-or-right pair challenge: if `j₀ ≠ j₁` and both are eligible at `(pol, H.red m)` (with
  `n₀ < L ∧ n₁ < L`, not requiring `n₀ = n₁`), present `(j₀, j₁)` (if `b = false`) or `(j₁, j₀)`
  (if `b = true`) on `(req₁, req₂)` respectively. -/
  | challenge (j₀ j₁ : ℕ) (pol : EndorsementPolicy C.PK C.Context) (m : M) (req₁ req₂ : R)

/-- Response type of `AdaptivePrivQuery`. -/
@[reducible] def AdaptivePrivQuery.Resp {C : IhatCarriers} {M R : Type} :
    AdaptivePrivQuery C M R → Type
  | .newClient _ => ℕ × C.Com
  | .finalize .. => Bool
  | .redeem .. => Option (C.Nullifier × C.RedeemProof)
  | .challenge .. => Option ((C.Nullifier × C.RedeemProof) × (C.Nullifier × C.RedeemProof))

/-- Oracle interface of the adaptive interactive Endorsement privacy game. -/
abbrev AdaptivePrivSpec (C : IhatCarriers) (M R : Type) : AdaptivePrivQuery C M R → Type :=
  AdaptivePrivQuery.Resp

section AdaptivePrivacy

variable {C : IhatCarriers} [DecidableEq C.PK] [DecidableEq C.Context]

/-- Public eligibility check for a finalized Client slot under `pol` and `ctxRed`. -/
def slotEligible (S : IhatScheme C) (ctxIss : C.Context) (apk : C.PK) (shows : List C.Context)
    (pol : EndorsementPolicy C.PK C.Context) (ctxRed : C.Context) : Bool :=
  decide (pol.WellFormed ∧ ctxIss = pol.issuanceContext ∧ apk ∈ pol.anchorSet ∧
    withinCap S.cfg.maxShowsCap pol.presentationLimit = true ∧
    withinCap S.cfg.maxAnchorsCap pol.anchorSet.length = true ∧
    shows.count ctxRed < pol.presentationLimit)

variable [Fintype C.NfKey] [Nonempty C.NfKey]

/-- Real adaptive Endorsement oracle (uses real `nfKey`, `openSample`, `com.eval`, `deriveNf`, and
`redeemSys.prove` with the stored issuing Anchor index `pol.anchorSet.idxOf apk`). -/
def adaptiveRealOracle (S : IhatPrivScheme C) :
    (q : AdaptiveOQ C) → StateT (AdaptiveRealState C) ProbComp q.Resp
  | .gen ctxIss => fun st => do
    let k ← S.cfg.nfKeyGen
    let r ← S.cfg.mint.com.openSample
    let c := S.cfg.mint.com.eval ⟨k, ctxIss⟩ r
    pure ((st.next, c), ⟨st.next + 1, Function.update st.slots st.next
      (some (.pending ctxIss c k r))⟩)
  | .fin j apk sig => fun st =>
    match st.slots j with
    | some (.pending ctxIss c k r) =>
      if S.cfg.mint.sig.verify apk (S.cfg.mint.tag c ctxIss) sig then
        pure (true, { st with
          slots := Function.update st.slots j (some (.ready ctxIss c k r apk sig [])) })
      else
        pure (false, { st with slots := Function.update st.slots j (some (.aborted k)) })
    | _ => pure (false, st)
  | .status j pol ctxRed => fun st =>
    match st.slots j with
    | some (.ready ctxIss _ _ _ apk _ shows) =>
      if slotEligible S.toIhatScheme ctxIss apk shows pol ctxRed then
        pure (some (shows.count ctxRed), st)
      else pure (none, st)
    | _ => pure (none, st)
  | .prove j pol ctxRed chal => fun st =>
    match st.slots j with
    | some (.ready ctxIss c k r apk sig shows) =>
      if slotEligible S.toIhatScheme ctxIss apk shows pol ctxRed then do
        let n := shows.count ctxRed
        let nf := S.cfg.deriveNf k ctxRed n
        let params : RedeemParams (ihatTypes C) :=
          ⟨pol.anchorSet, pol.issuanceContext, ctxRed, chal, pol.presentationLimit⟩
        let pf ← S.cfg.redeemSys.prove (IhatRedeemStmt.ofParams params nf)
          ⟨pol.anchorSet.idxOf apk, k, r, n, sig⟩
        pure (some (nf, pf), { st with
          slots := Function.update st.slots j
            (some (.ready ctxIss c k r apk sig (ctxRed :: shows))) })
      else pure (none, st)
    | _ => pure (none, st)

/-- Real adaptive Endorsement oracle extended with `checkKey`. -/
def adaptiveKeyRealOracle [DecidableEq C.NfKey] (S : IhatPrivScheme C) :
    (q : AdaptiveKeyOQ C) → StateT (AdaptiveRealState C) ProbComp q.Resp
  | .base q => adaptiveRealOracle S q
  | .checkKey j g => fun st =>
    match st.slots j with
    | some sl => pure (decide (sl.key = g), st)
    | none => pure (false, st)

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- Ideal adaptive Endorsement oracle (commits to `S.dummy`, samples fresh uniform nullifiers, and
runs `redeemSys.simProve` with no secret keys or openings). -/
noncomputable def adaptiveIdealOracle (S : IhatPrivScheme C) :
    (q : AdaptiveOQ C) → StateT (AdaptiveIdealState C) ProbComp q.Resp
  | .gen ctxIss => fun st => do
    let r ← S.cfg.mint.com.openSample
    let c := S.cfg.mint.com.eval S.dummy r
    pure ((st.next, c), ⟨st.next + 1, Function.update st.slots st.next
      (some (.pending ctxIss c))⟩)
  | .fin j apk sig => fun st =>
    match st.slots j with
    | some (.pending ctxIss c) =>
      if S.cfg.mint.sig.verify apk (S.cfg.mint.tag c ctxIss) sig then
        pure (true, { st with
          slots := Function.update st.slots j (some (.ready ctxIss apk [])) })
      else
        pure (false, { st with slots := Function.update st.slots j (some .aborted) })
    | _ => pure (false, st)
  | .status j pol ctxRed => fun st =>
    match st.slots j with
    | some (.ready ctxIss apk shows) =>
      if slotEligible S.toIhatScheme ctxIss apk shows pol ctxRed then
        pure (some (shows.count ctxRed), st)
      else pure (none, st)
    | _ => pure (none, st)
  | .prove j pol ctxRed chal => fun st =>
    match st.slots j with
    | some (.ready ctxIss apk shows) =>
      if slotEligible S.toIhatScheme ctxIss apk shows pol ctxRed then do
        let nf ← ProbComp.uniform C.Nullifier
        let params : RedeemParams (ihatTypes C) :=
          ⟨pol.anchorSet, pol.issuanceContext, ctxRed, chal, pol.presentationLimit⟩
        let pf ← S.cfg.redeemSys.simProve (IhatRedeemStmt.ofParams params nf)
        pure (some (nf, pf), { st with
          slots := Function.update st.slots j (some (.ready ctxIss apk (ctxRed :: shows))) })
      else pure (none, st)
    | _ => pure (none, st)

/-- Ideal adaptive Endorsement oracle extended with `checkKey` (always returns `false`). -/
noncomputable def adaptiveKeyIdealOracle (S : IhatPrivScheme C) :
    (q : AdaptiveKeyOQ C) → StateT (AdaptiveIdealState C) ProbComp q.Resp
  | .base q => adaptiveIdealOracle S q
  | .checkKey _ _ => fun st => pure (false, st)

/-- Real `OracleGame` for `AdaptiveOQ`. -/
def adaptiveRealGame (S : IhatPrivScheme C) :
    OracleGame (AdaptiveOSpec C) (AdaptiveRealState C) Unit Bool where
  init := pure ((), {})
  oracle := adaptiveRealOracle S
  finish b _ := b

/-- Ideal `OracleGame` for `AdaptiveOQ`. -/
noncomputable def adaptiveIdealGame (S : IhatPrivScheme C) :
    OracleGame (AdaptiveOSpec C) (AdaptiveIdealState C) Unit Bool where
  init := pure ((), {})
  oracle := adaptiveIdealOracle S
  finish b _ := b

/-- **Named interactive simulation advantage** (`checkKey`-free). Unlike static-batch
`ihatSimAdv_le`, this adaptive assumption is **not** discharged to ZK + hiding + PRF here. -/
noncomputable def adaptiveSimAdv (S : IhatPrivScheme C)
    (D : ProbOracleComp (AdaptiveOSpec C) Bool) : ℝ≥0 :=
  Experiment.advantage
    ((adaptiveRealGame S).run fun _ => D)
    ((adaptiveIdealGame S).run fun _ => D)

/-- Real `OracleGame` for `AdaptiveKeyOQ`. -/
def adaptiveKeyRealGame [DecidableEq C.NfKey] (S : IhatPrivScheme C) :
    OracleGame (AdaptiveKeySpec C) (AdaptiveRealState C) Unit Bool where
  init := pure ((), {})
  oracle := adaptiveKeyRealOracle S
  finish b _ := b

/-- Ideal `OracleGame` for `AdaptiveKeyOQ`. -/
noncomputable def adaptiveKeyIdealGame (S : IhatPrivScheme C) :
    OracleGame (AdaptiveKeySpec C) (AdaptiveIdealState C) Unit Bool where
  init := pure ((), {})
  oracle := adaptiveKeyIdealOracle S
  finish b _ := b

/-- **Named, undischarged interactive simulation advantage with `checkKey`** (separate from the
`checkKey`-free `adaptiveSimAdv`). Because `adaptiveKeyIdealOracle` always answers `checkKey` with
`false`, this advantage absorbs up to `q_ck / |C.NfKey|` for a distinguisher `D` making `q_ck`
`checkKey` queries (up to `1` once `q_ck ≥ |C.NfKey|`; `1 / |C.NfKey|` for a single `checkKey`
query such as `adaptiveH1Dist`), unlike static-batch `H1_discharge`, which separates the baseline
and discharges to primitives. -/
noncomputable def adaptiveSimKeyAdv [DecidableEq C.NfKey] (S : IhatPrivScheme C)
    (D : ProbOracleComp (AdaptiveKeySpec C) Bool) : ℝ≥0 :=
  Experiment.advantage
    ((adaptiveKeyRealGame S).run fun _ => D)
    ((adaptiveKeyIdealGame S).run fun _ => D)

/-- Stateless handler implementing `AdaptivePrivQuery` for hidden bit `b` over `AdaptiveOQ`. -/
def adaptivePrivHandler {M R : Type} (H : Binding C M R) (b : Bool) :
    (q : AdaptivePrivQuery C M R) → ProbOracleComp (AdaptiveOSpec C) q.Resp
  | .newClient ctxIss => ProbOracleComp.query (spec := AdaptiveOSpec C) (.gen ctxIss)
  | .finalize j apk sig => ProbOracleComp.query (spec := AdaptiveOSpec C) (.fin j apk sig)
  | .redeem j pol m req =>
    ProbOracleComp.query (spec := AdaptiveOSpec C)
      (.prove j pol (H.red m) (H.digest (H.red m) req))
  | .challenge j₀ j₁ pol m req₁ req₂ =>
    if j₀ = j₁ then pure none
    else do
      let s₀ ← ProbOracleComp.query (spec := AdaptiveOSpec C) (.status j₀ pol (H.red m))
      let s₁ ← ProbOracleComp.query (spec := AdaptiveOSpec C) (.status j₁ pol (H.red m))
      match s₀, s₁ with
      | some _, some _ =>
        let a := if b then j₁ else j₀
        let c := if b then j₀ else j₁
        let r₁ ← ProbOracleComp.query (spec := AdaptiveOSpec C)
          (.prove a pol (H.red m) (H.digest (H.red m) req₁))
        let r₂ ← ProbOracleComp.query (spec := AdaptiveOSpec C)
          (.prove c pol (H.red m) (H.digest (H.red m) req₂))
        match r₁, r₂ with
        | some p₁, some p₂ => pure (some (p₁, p₂))
        | _, _ => pure none
      | _, _ => pure none

/-- Translate an adaptive privacy adversary into a distinguisher against `AdaptiveOQ` for bit
`b`. -/
def adaptivePrivRed {M R α : Type} (H : Binding C M R) (b : Bool)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) α) : ProbOracleComp (AdaptiveOSpec C) α :=
  ProbOracleComp.simulate (adaptivePrivHandler H b) A

private lemma isCostBounded_scale_priv {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost program n) (k : ℕ) :
    OracleComp.IsCostBounded (fun q => k * cost q) program (k * n) := by
  induction h with
  | pure a n => exact .pure a (k * n)
  | liftBind q cont n _ ih => exact Nat.mul_add k n (cost q) ▸ .liftBind q cont (k * n) ih

omit [DecidableEq C.PK] [DecidableEq C.Context] [Fintype C.NfKey] [Nonempty C.NfKey]
  [Fintype C.Nullifier] [Nonempty C.Nullifier] in
/-- `adaptivePrivRed` makes at most `4 * q` queries to `AdaptiveOQ` (`challenge` uses two `status`
and two `prove` queries; all other queries use one). -/
theorem isQueryBounded_adaptivePrivRed {M R α : Type} (H : Binding C M R) (b : Bool)
    {A : ProbOracleComp (AdaptivePrivSpec C M R) α} {q : ℕ} (hA : A.IsQueryBounded q) :
    (adaptivePrivRed H b A).IsQueryBounded (4 * q) := by
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 4) (fun qr => ?_) ?_
  · cases qr with
    | newClient _ | finalize _ _ _ | redeem _ _ _ _ =>
      exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    | challenge j₀ j₁ _ _ _ _ =>
      simp only [adaptivePrivHandler]
      by_cases h : j₀ = j₁
      · simp only [h, ↓reduceIte]; exact .pure none 4
      · simp only [h, ↓reduceIte]
        refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun s₀ =>
          (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun s₁ => ?_).mono (by omega)
        cases s₀ with
        | none => exact .pure none 2
        | some _ =>
          cases s₁ with
          | none => exact .pure none 2
          | some _ =>
            refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun r₁ =>
              (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r₂ => ?_
            cases r₁ <;> cases r₂ <;> exact .pure _ 0
  · exact (isCostBounded_scale_priv hA 4).of_le fun qr => by cases qr <;> simp

/-- Real adaptive interactive unlinkability experiment for hidden bit `b`. -/
def adaptiveUnlinkGame {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R) (b : Bool)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) Bool) : Experiment :=
  (adaptiveRealGame S).run fun _ => adaptivePrivRed H b A

/-- Ideal adaptive interactive unlinkability experiment for hidden bit `b`. -/
noncomputable def adaptiveUnlinkIdealGame {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (b : Bool) (A : ProbOracleComp (AdaptivePrivSpec C M R) Bool) : Experiment :=
  (adaptiveIdealGame S).run fun _ => adaptivePrivRed H b A

/-- Adaptive interactive unlinkability advantage. -/
noncomputable def adaptiveUnlinkAdv {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) Bool) : ℝ≥0 :=
  Experiment.advantage (adaptiveUnlinkGame S H false A) (adaptiveUnlinkGame S H true A)

/-- **The ideal adaptive unlinkability game is independent of the hidden bit `b`**, even when
`j₀` and `j₁` have different prior show counts `n₀ ≠ n₁` (both `< pol.presentationLimit`) and
different issuing Anchors, because both slots advance by one show at `H.red m` and `j₀ ≠ j₁`
commutes `Function.update`. -/
theorem eval_adaptiveIdeal_indep {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) Bool) :
    ProbComp.eval (adaptiveUnlinkIdealGame S H false A) =
      ProbComp.eval (adaptiveUnlinkIdealGame S H true A) := by
  unfold adaptiveUnlinkIdealGame adaptivePrivRed
  rw [← OracleGame.eval_run_comap (adaptiveIdealGame S) (adaptivePrivHandler H false) (fun _ => A),
    ← OracleGame.eval_run_comap (adaptiveIdealGame S) (adaptivePrivHandler H true) (fun _ => A)]
  refine OracleGame.eval_run_eq_of_represent
    ((adaptiveIdealGame S).comap (adaptivePrivHandler H false))
    ((adaptiveIdealGame S).comap (adaptivePrivHandler H true))
    id ?_ ?_ (fun _ _ => rfl) (fun _ => A)
  · simp [OracleGame.init_comap, adaptiveIdealGame, PMF.pure_map]
  · intro q st
    rw [OracleGame.oracleLaw_comap, OracleGame.oracleLaw_comap, Prod.map_id, PMF.map_id, id_eq]
    cases q with
    | newClient _ | finalize _ _ _ | redeem _ _ _ _ => rfl
    | challenge j₀ j₁ pol m req₁ req₂ =>
      simp only [adaptivePrivHandler]
      by_cases hne : j₀ = j₁
      · simp [hne]
      · simp only [hne, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          OracleGame.oracleLaw, adaptiveIdealGame, adaptiveIdealOracle]
        cases h0 : st.slots j₀ with
        | none => simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
        | some sl₀ =>
          cases sl₀ with
          | pending _ _ | aborted =>
            simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
          | ready ci₀ apk₀ sh₀ =>
            dsimp only
            cases he₀ : slotEligible S.toIhatScheme ci₀ apk₀ sh₀ pol (H.red m) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
                ProbOracleComp.runWith_pure]
            | true =>
              simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
              cases h1 : st.slots j₁ with
              | none => simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
              | some sl₁ =>
                cases sl₁ with
                | pending _ _ | aborted =>
                  simp only [ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure]
                | ready ci₁ apk₁ sh₁ =>
                  dsimp only
                  cases he₁ : slotEligible S.toIhatScheme ci₁ apk₁ sh₁ pol (H.red m) with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
                      ProbOracleComp.runWith_pure]
                  | true =>
                    have hne' : j₁ ≠ j₀ := Ne.symm hne
                    simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
                    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
                      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
                      OracleGame.oracleLaw, adaptiveIdealOracle, h0, h1, he₀, he₁,
                      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
                      Function.update_of_ne hne, Function.update_of_ne hne']
                    refine congrArg _ (funext fun nf₁ => congrArg _ (funext fun pf₁ =>
                      congrArg _ (funext fun nf₂ => congrArg _ (funext fun pf₂ => ?_))))
                    refine congrArg (fun sl => PMF.pure (some ((nf₁, pf₁), (nf₂, pf₂)),
                      { st with slots := sl })) (funext fun k => ?_)
                    by_cases hk0 : k = j₀
                    · subst hk0
                      rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
                    · by_cases hk1 : k = j₁
                      · subst hk1
                        rw [Function.update_self, Function.update_of_ne hne', Function.update_self]
                      · rw [Function.update_of_ne hk1, Function.update_of_ne hk0,
                          Function.update_of_ne hk0, Function.update_of_ne hk1]

/-- **Adaptive interactive Endorsement unlinkability** (per-client `finalize`, arbitrary
adversary-chosen policies and requests, repeated `challenge` queries with `n₀ < L ∧ n₁ < L`).
Bounded by two calls to the **named, undischarged** interactive assumption `adaptiveSimAdv`. Note
that `adaptiveRealOracle` uses the stored-`pk` rule (`pol.anchorSet.idxOf apk`, with no
`S.scheme.redeemReq` bridge) and counts shows per `H.red m` (so a constant `H.red` does not break
`adaptive_unlinkability`, unlike `fixedCtxRed_breaks_P_CROSS`). -/
theorem adaptive_unlinkability {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) Bool) :
    adaptiveUnlinkAdv S H A ≤
      adaptiveSimAdv S (adaptivePrivRed H false A) +
        adaptiveSimAdv S (adaptivePrivRed H true A) := by
  unfold adaptiveUnlinkAdv
  refine (advantage_triangle _ (adaptiveUnlinkIdealGame S H false A) _).trans (add_le_add le_rfl ?_)
  rw [eval_adaptiveIdeal_indep S H A, Game.advantage_comm]
  exact le_rfl

/-- Adaptive `H1` distinguisher: runs `A` through `adaptivePrivHandler H b` (lifted into
`AdaptiveKeyOQ.base`) and queries `checkKey j g` on `A`'s returned `(j, g)`. -/
def adaptiveH1Dist {M R : Type} (H : Binding C M R) (b : Bool)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) :
    ProbOracleComp (AdaptiveKeySpec C) Bool := do
  let jg ← ProbOracleComp.simulate
    (fun q : AdaptiveOQ C => ProbOracleComp.query (spec := AdaptiveKeySpec C) (.base q))
    (adaptivePrivRed H b A)
  ProbOracleComp.query (spec := AdaptiveKeySpec C) (.checkKey jg.1 jg.2)

omit [DecidableEq C.PK] [DecidableEq C.Context] [Fintype C.NfKey] [Nonempty C.NfKey]
  [Fintype C.Nullifier] [Nonempty C.Nullifier] in
/-- `adaptiveH1Dist` makes at most `4 * q + 1` total queries to `AdaptiveKeyOQ` (of which at most
`1` is a `checkKey` query; see `isCostBounded_checkKey_adaptiveH1Dist`). -/
theorem isQueryBounded_adaptiveH1Dist {M R : Type} (H : Binding C M R) (b : Bool)
    {A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)} {q : ℕ}
    (hA : A.IsQueryBounded q) :
    (adaptiveH1Dist H b A).IsQueryBounded (4 * q + 1) :=
  (ProbOracleComp.IsQueryBounded.simulate
    (fun q : AdaptiveOQ C => ProbOracleComp.IsQueryBounded.query (AdaptiveKeyOQ.base q))
    (isQueryBounded_adaptivePrivRed H b hA)).bind
    fun _ => ProbOracleComp.IsQueryBounded.query _

/-- Query cost on `AdaptiveKeyOQ` charging `1` for `.checkKey` and `0` for `.base`. -/
def checkKeyCost : AdaptiveKeyOQ C → ℕ
  | .base _ => 0
  | .checkKey .. => 1

private theorem isCostBounded_zero_cost {ι : Type} {spec : ι → Type} {α : Type}
    (cost : ι → ℕ) (hcost : ∀ q, cost q = 0) (p : OracleComp spec α) :
    OracleComp.IsCostBounded cost p 0 := by
  induction p with
  | pure a => exact OracleComp.IsCostBounded.pure a 0
  | liftBind q cont ih =>
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by rw [hcost q], fun a => by rw [hcost q]; exact ih a⟩

omit [DecidableEq C.PK] [DecidableEq C.Context] [Fintype C.NfKey] [Nonempty C.NfKey]
  [Fintype C.Nullifier] [Nonempty C.Nullifier] in
/-- `adaptiveH1Dist` issues at most `1` `checkKey` query to `AdaptiveKeyOQ` (even for an unbounded
`A`). -/
theorem isCostBounded_checkKey_adaptiveH1Dist {M R : Type} (H : Binding C M R) (b : Bool)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) checkKeyCost) (adaptiveH1Dist H b A) 1 := by
  have hsim : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) checkKeyCost)
      (ProbOracleComp.simulate
        (fun q : AdaptiveOQ C => ProbOracleComp.query (spec := AdaptiveKeySpec C) (.base q))
        (adaptivePrivRed H b A)) 0 :=
    ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0)
      (fun q => ProbOracleComp.isCostBounded_query checkKeyCost (.base q))
      (isCostBounded_zero_cost _ (fun q => by cases q <;> rfl) _)
  unfold adaptiveH1Dist
  have hq : ∀ jg : ℕ × C.NfKey,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) checkKeyCost)
        (ProbOracleComp.query (spec := AdaptiveKeySpec C) (.checkKey jg.1 jg.2)) 1 :=
    fun jg => ProbOracleComp.isCostBounded_query (spec := AdaptiveKeySpec C)
      checkKeyCost (.checkKey jg.1 jg.2)
  have h := hsim.bind hq
  rw [Nat.zero_add] at h
  exact h

/-- Real adaptive `H1` key-secrecy experiment: `A` interacts adaptively via `AdaptivePrivQuery` and
outputs `(j, g)`, winning iff slot `j` exists and its secret `nfKey` equals `g`. -/
def adaptiveH1Game {M R : Type} [DecidableEq C.NfKey] (S : IhatPrivScheme C) (H : Binding C M R)
    (b : Bool) (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) : Experiment :=
  (adaptiveKeyRealGame S).run fun _ => adaptiveH1Dist H b A

/-- Ideal adaptive `H1` experiment (where `checkKey` always returns `false`). -/
noncomputable def adaptiveH1IdealGame {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (b : Bool) (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) : Experiment :=
  (adaptiveKeyIdealGame S).run fun _ => adaptiveH1Dist H b A

/-- In the ideal `AdaptiveKeyOQ` game, `adaptiveH1IdealGame` succeeds with probability `0`. -/
theorem adaptive_H1_ideal_eq_zero {M R : Type} (S : IhatPrivScheme C) (H : Binding C M R)
    (b : Bool) (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) :
    Experiment.succProbability (adaptiveH1IdealGame S H b A) = 0 := by
  have hzero : ∀ o ∈ (ProbComp.eval (adaptiveH1IdealGame S H b A)).support, o = false := by
    intro o ho
    simp only [adaptiveH1IdealGame, OracleGame.run, adaptiveKeyIdealGame, adaptiveH1Dist,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      pure_bind, bind_assoc] at ho
    supp_cases ho with ⟨⟨jg, st⟩, -, ⟨res, st'⟩, hres, rfl⟩
    simp only [StateT.run, adaptiveKeyIdealOracle, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
    exact hres.1
  have h0 : ProbComp.eval (adaptiveH1IdealGame S H b A) true = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hm => Bool.noConfusion (hzero true hm)
  simp [Experiment.succProbability, Game.succProbability, h0]

/-- **Adaptive `H1` (Endorsement key secrecy).** An adaptive adversary outputting `(j, g)` guesses
Client `j`'s nullifier key with probability at most `adaptiveSimKeyAdv S (adaptiveH1Dist H b A)`.
Here `adaptiveSimKeyAdv` is a **named, undischarged** interactive assumption, separate from
`adaptiveSimAdv`. Because `adaptive_H1_ideal_eq_zero` gives `0`, this inequality is in fact an
**exact equality**. Since `adaptiveH1Dist` makes at most `1` `checkKey` query
(`isCostBounded_checkKey_adaptiveH1Dist`), it absorbs the `1 / |C.NfKey|` random-guessing baseline
(whereas a general distinguisher making `q_ck` `checkKey` queries absorbs up to `q_ck / |C.NfKey|`).
See `adaptive_H1_ideal_uniform_le` (standalone) and static-batch `H1_discharge`. -/
theorem adaptive_H1 {M R : Type} [DecidableEq C.NfKey] (S : IhatPrivScheme C) (H : Binding C M R)
    (b : Bool) (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) :
    Experiment.succProbability (adaptiveH1Game S H b A) ≤
      adaptiveSimKeyAdv S (adaptiveH1Dist H b A) := by
  have h0 := adaptive_H1_ideal_eq_zero S H b A
  unfold Experiment.succProbability at h0 ⊢
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (adaptiveH1IdealGame S H b A).eval) le_rfl).trans_eq ?_
  rw [h0, zero_add]
  rfl

/-- **Standalone** `1 / |C.NfKey|` baseline in the `checkKey`-free ideal adaptive game: comparing
`A`'s guessed key `g` against an independent uniform `k ← ProbComp.uniform C.NfKey` succeeds with
probability at most `1 / |C.NfKey|`. This lemma is not chained to `adaptiveH1Game` or
`adaptiveSimAdv`. -/
theorem adaptive_H1_ideal_uniform_le {M R : Type} [DecidableEq C.NfKey] (S : IhatPrivScheme C)
    (H : Binding C M R) (b : Bool)
    (A : ProbOracleComp (AdaptivePrivSpec C M R) (ℕ × C.NfKey)) :
    Experiment.succProbability (do
      let (jg, _) ← ((adaptivePrivRed H b A).runState (adaptiveIdealOracle S)).run {}
      let k ← ProbComp.uniform C.NfKey
      return decide (jg.2 = k)) ≤ 1 / (Fintype.card C.NfKey : ℝ≥0) := by
  refine Experiment.succProbability_bind_le_of_support _ _ fun ⟨jg, _⟩ _ => ?_
  simp only [Experiment.succProbability, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, uniform_match, one_div, le_refl]

end AdaptivePrivacy

end MoleSpec.Endorsement
