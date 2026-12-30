module

public import MoleSpec.Credential.Discharge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Credentials: adaptive unlinkability over continuing chains (`P_CRED_ADAPT`)

`MoleSpec.Credential.Privacy` proves unlinkability (`pCredAdv`) for update chains under two
simplifying restrictions: at most one pending pair at a time (`pair : Option (Fin k × Fin k)`),
and both Clients of a pair query present under the same challenge `chal`.

This module adds an additive adaptive unlinkability game and primitive-level VOLE-ACT discharge
over continuing Credential chains that lifts both restrictions while preserving `Privacy.lean`
untouched:

* **Distinct per-slot challenges:** `AdaptivePrivQuery.presentPair i j chal₁ chal₂ s` lets the
  adversary supply distinct challenges `chal₁` and `chal₂` for the two presentations in the pair
  (hidden bit `b = false` assigns `(i ↦ chal₁, j ↦ chal₂)` and `b = true` assigns
  `(j ↦ chal₁, i ↦ chal₂)`, so presentation 1 always binds to `chal₁` and presentation 2 always
  binds to `chal₂`).
* **Concurrent pending pairs and arbitrary adaptive interleaving:** `pairs` is a list of active
  pair handles `pid : ℕ`, so the adversary may hold arbitrarily many concurrent pending pairs,
  resolve any pending pair `updatePair pid u₁ u₂` in any adaptive order, and continue issuing,
  presenting, updating, and re-pairing the same or other Clients across continuing chains.
* **Admissibility guard (`PairRule`):** As in `Privacy.lean`, `PairRule.joint` keeps both Clients'
  replacements only when both updates finalize to live Credentials and carry `sameRefund`, and
  `PairRule.retire` retires both Credentials immediately (`PairRule.individual` remains vulnerable
  to selective failure).

## Main definitions

* `MoleSpec.Credential.AdaptivePrivQuery`, `MoleSpec.Credential.AdaptiveRealState`,
  `MoleSpec.Credential.AdaptiveIdealState`, `MoleSpec.Credential.adaptivePrivRealGame`,
  `MoleSpec.Credential.adaptivePrivIdealGame`: the real and ideal multi-pair adaptive games.
* `MoleSpec.Credential.actAdaptiveSimAdv`: simulation advantage in the adaptive multi-pair game.
* `MoleSpec.Credential.adaptiveLrHandler`, `MoleSpec.Credential.adaptiveLrAdv`,
  `MoleSpec.Credential.pCredAdaptiveExperiment`, `MoleSpec.Credential.pCredAdaptiveAdv`: the
  adaptive continuing-chain unlinkability game with hidden bit `b`.
* `MoleSpec.Credential.adaptiveToPrivRed`, `MoleSpec.Credential.adaptiveToPrivAdv`: stateful
  reduction translating any `q`-query adaptive multi-pair adversary for `voleAct` into a
  `(2 * q)`-query adversary against `PrivQuery` (`≤ q` underlying slots, `.retire`).

## Main results

* `MoleSpec.Credential.isQueryBounded_adaptiveLrAdv`: `adaptiveLrAdv` preserves any query bound.
* `MoleSpec.Credential.eval_adaptivePrivIdealExperiment_lrAdv`: under `PairRule.joint` or
  `PairRule.retire`, the ideal adaptive experiment is independent of the hidden bit `b`, even with
  distinct challenges `chal₁ ≠ chal₂`, concurrent pending pairs, and continuing chains.
* `MoleSpec.Credential.pCredAdaptiveAdv_le`, `MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul`,
  `MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul_of_class`: abstract adaptive unlinkability
  bounds in terms of `actAdaptiveSimAdv`.
* `MoleSpec.Credential.isQueryBounded_adaptiveToPrivAdv`,
  `MoleSpec.Credential.actAdaptiveSimAdv_voleAct_eq`,
  `MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le`,
  `MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le_hiding`,
  `MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le`,
  `MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le_hiding`,
  `MoleSpec.Credential.pCredAdaptiveAdv_voleAct_u16_le`: primitive-level VOLE-ACT discharges
  reducing adaptive continuing-chain unlinkability to multi-theorem adaptive `zkAdv` and
  commitment hiding (`hideAdv` / single-commitment `Commitment.Scheme.hidingExperiment`).
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open scoped NNReal

variable {w : ℕ} {T : ActTypes} {k : ℕ}

/-! ### Adaptive multi-pair Clients' side -/

/-- Queries of a Moderator to `k` honest Clients in the adaptive continuing-chain unlinkability
game, supporting distinct per-slot challenges and arbitrarily many concurrent pending pairs. -/
inductive AdaptivePrivQuery (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- Have Client `i` request a Credential of balance `c` under `pk` and `ctx`. -/
  | issue (i : Fin k) (pk : T.PK) (ctx : T.Ctx) (c : Balance w)
  /-- Answer Client `i`'s issuance request. -/
  | issueDone (i : Fin k) (resp : T.IssueResp)
  /-- Have Client `i` present under `chal`, spending `s`. -/
  | present (i : Fin k) (chal : T.Chal) (s : ℕ)
  /-- Answer Client `i`'s single-Client update request, or decline (`none`). -/
  | update (i : Fin k) (upd : Option T.Upd)
  /-- Have distinct Clients `i` and `j` present under (possibly distinct) challenges `chal₁` and
  `chal₂`, spending `s` each, returning `(pid, pres₁, pres₂)` when both share `pk` and `ctx` and
  cover `s`. Multiple pairs may be pending concurrently. -/
  | presentPair (i j : Fin k) (chal₁ chal₂ : T.Chal) (s : ℕ)
  /-- Resolve pending pair handle `pid` with updates `(u₁, u₂)` in presentation order. -/
  | updatePair (pid : ℕ) (u₁ u₂ : Option T.Upd)

/-- Reply type of `AdaptivePrivQuery`. -/
abbrev AdaptivePrivQuery.Reply : AdaptivePrivQuery w T k → Type
  | .issue .. => Option T.IssueReq
  | .issueDone .. => Bool
  | .present .. => Option T.Pres
  | .update .. => Bool
  | .presentPair .. => Option (ℕ × T.Pres × T.Pres)
  | .updatePair .. => Bool

/-- Real challenger state of the adaptive continuing-chain game: `k` Clients plus a list of active
pending pair handles (`none` once resolved or retired). -/
structure AdaptiveRealState (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- State of each honest Client. -/
  clients : Fin k → RealClient w T
  /-- Pending pairs indexed by handle `pid`, each in presentation order. -/
  pairs : List (Option (Fin k × Fin k))

/-- Ideal challenger state of the adaptive continuing-chain game. -/
structure AdaptiveIdealState (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- Ideal state of each honest Client. -/
  clients : Fin k → IdealClient w T
  /-- Pending pairs indexed by handle `pid`, recording both presentations in order. -/
  pairs : List (Option (Fin k × Fin k × T.Pres × T.Pres))

section AbstractAdaptive

variable [DecidableEq T.PK] [DecidableEq T.Ctx]

/-- Real oracle for the adaptive continuing-chain unlinkability game. -/
def adaptivePrivRealOracle (S : ActScheme w T) (rule : PairRule) (pp : T.PP) :
    (q : AdaptivePrivQuery w T k) → StateT (AdaptiveRealState w T k) ProbComp q.Reply
  | .issue i pk ctx c => fun st =>
    match st.clients i with
    | .idle => do
      let (ist, req) ← S.issueReq pp pk ctx c
      pure (some req, { st with clients := Function.update st.clients i (.issuing pk ctx c ist) })
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.clients i with
    | .issuing pk ctx c ist =>
      match S.finalizeIssue pp pk ctx c ist resp with
      | some cred =>
        if S.balance cred = c then
          pure (true, { st with clients := Function.update st.clients i (.live pk ctx cred) })
        else pure (false, { st with clients := Function.update st.clients i .idle })
      | none => pure (false, { st with clients := Function.update st.clients i .idle })
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.clients i with
    | .live pk ctx cred =>
      if s ≤ (S.balance cred).val then do
        match ← S.present pp pk ctx chal cred s with
        | some (ps, pres) =>
          pure (some pres,
            { st with clients := Function.update st.clients i (.presenting pk ctx ps) })
        | none => pure (none, { st with clients := Function.update st.clients i .idle })
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.clients i with
    | .presenting pk ctx ps =>
      let cl := realFinalize S pp pk ctx ps u
      pure (cl.isLive, { st with clients := Function.update st.clients i cl })
    | _ => pure (false, st)
  | .presentPair i j chal₁ chal₂ s => fun st =>
    match st.clients i, st.clients j with
    | .live pk ctx cred, .live pk' ctx' cred' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ (S.balance cred).val ∧
          s ≤ (S.balance cred').val then do
        let o₁ ← S.present pp pk ctx chal₁ cred s
        let o₂ ← S.present pp pk ctx chal₂ cred' s
        let pid := st.pairs.length
        match o₁, o₂ with
        | some (ps₁, pres₁), some (ps₂, pres₂) =>
          if rule = .retire then
            pure (some (pid, pres₁, pres₂),
              ⟨Function.update (Function.update st.clients i .idle) j .idle,
                st.pairs ++ [none]⟩)
          else
            pure (some (pid, pres₁, pres₂),
              ⟨Function.update (Function.update st.clients i (.paired pk ctx ps₁)) j
                (.paired pk ctx ps₂), st.pairs ++ [some (i, j)]⟩)
        | _, _ =>
          pure (none, { st with
            clients := Function.update (Function.update st.clients i .idle) j .idle })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .updatePair pid u₁ u₂ => fun st =>
    match st.pairs[pid]? with
    | some (some (a, b)) =>
      match st.clients a, st.clients b with
      | .paired pk ctx ps₁, .paired pk' ctx' ps₂ =>
        let ca := realFinalize S pp pk ctx ps₁ u₁
        let cb := realFinalize S pp pk' ctx' ps₂ u₂
        let pairs' := st.pairs.set pid none
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            ⟨Function.update (Function.update st.clients a ca) b cb, pairs'⟩)
        else if ca.isLive && cb.isLive && sameRefund S u₁ u₂ then
          pure (true, ⟨Function.update (Function.update st.clients a ca) b cb, pairs'⟩)
        else
          pure (false, ⟨Function.update (Function.update st.clients a .idle) b .idle, pairs'⟩)
      | _, _ => pure (false, { st with pairs := st.pairs.set pid none })
    | _ => pure (false, st)

/-- Real game for adaptive continuing-chain unlinkability. -/
def adaptivePrivRealGame (S : ActScheme w T) (rule : PairRule) (k : ℕ) (pp : T.PP) :
    OracleGame (AdaptivePrivQuery.Reply (w := w) (T := T) (k := k)) (AdaptiveRealState w T k)
      Unit Bool where
  init := pure ((), ⟨fun _ => .idle, []⟩)
  oracle := adaptivePrivRealOracle S rule pp
  finish b _ := b

/-- Ideal oracle for the adaptive continuing-chain unlinkability game. -/
def adaptivePrivIdealOracle (P : ActPrivScheme w T) (rule : PairRule) (pp : T.PP) (td : T.SimTrap) :
    (q : AdaptivePrivQuery w T k) → StateT (AdaptiveIdealState w T k) ProbComp q.Reply
  | .issue i pk ctx c => fun st =>
    match st.clients i with
    | .idle => do
      let req ← P.simIssueReq pp td pk ctx c
      pure (some req, { st with clients := Function.update st.clients i (.issuing pk ctx c req) })
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.clients i with
    | .issuing pk ctx c req =>
      if P.validIssue pp pk ctx c req resp then
        pure (true, { st with clients := Function.update st.clients i (.live pk ctx c) })
      else pure (false, { st with clients := Function.update st.clients i .idle })
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.clients i with
    | .live pk ctx bal =>
      if s ≤ bal.val then do
        let pres ← P.simPresent pp td pk ctx chal s
        pure (some pres, { st with
          clients := Function.update st.clients i (.presenting pk ctx (bal.val - s) pres) })
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.clients i with
    | .presenting pk ctx bal pres =>
      let cl := idealFinalize P pp pk ctx bal pres u
      pure (cl.isLive, { st with clients := Function.update st.clients i cl })
    | _ => pure (false, st)
  | .presentPair i j chal₁ chal₂ s => fun st =>
    match st.clients i, st.clients j with
    | .live pk ctx bal, .live pk' ctx' bal' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val then do
        let pres₁ ← P.simPresent pp td pk ctx chal₁ s
        let pres₂ ← P.simPresent pp td pk ctx chal₂ s
        let pid := st.pairs.length
        if rule = .retire then
          pure (some (pid, pres₁, pres₂),
            ⟨Function.update (Function.update st.clients i .idle) j .idle,
              st.pairs ++ [none]⟩)
        else
          pure (some (pid, pres₁, pres₂),
            ⟨Function.update (Function.update st.clients i (.paired pk ctx (bal.val - s))) j
              (.paired pk ctx (bal'.val - s)), st.pairs ++ [some (i, j, pres₁, pres₂)]⟩)
      else pure (none, st)
    | _, _ => pure (none, st)
  | .updatePair pid u₁ u₂ => fun st =>
    match st.pairs[pid]? with
    | some (some (a, b, pres₁, pres₂)) =>
      match st.clients a, st.clients b with
      | .paired pk ctx bal, .paired pk' ctx' bal' =>
        let ca := idealFinalize P pp pk ctx bal pres₁ u₁
        let cb := idealFinalize P pp pk' ctx' bal' pres₂ u₂
        let pairs' := st.pairs.set pid none
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            ⟨Function.update (Function.update st.clients a ca) b cb, pairs'⟩)
        else if ca.isLive && cb.isLive && sameRefund P.toActScheme u₁ u₂ then
          pure (true, ⟨Function.update (Function.update st.clients a ca) b cb, pairs'⟩)
        else
          pure (false, ⟨Function.update (Function.update st.clients a .idle) b .idle, pairs'⟩)
      | _, _ => pure (false, { st with pairs := st.pairs.set pid none })
    | _ => pure (false, st)

/-- Ideal game for adaptive continuing-chain unlinkability. -/
def adaptivePrivIdealGame (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ) (pp : T.PP)
    (td : T.SimTrap) :
    OracleGame (AdaptivePrivQuery.Reply (w := w) (T := T) (k := k)) (AdaptiveIdealState w T k)
      Unit Bool where
  init := pure ((), ⟨fun _ => .idle, []⟩)
  oracle := adaptivePrivIdealOracle P rule pp td
  finish b _ := b

/-- An adversary against `k` honest Clients in the adaptive continuing-chain game. -/
abbrev AdaptivePrivAdversary (w : ℕ) (T : ActTypes) (k : ℕ) : Type :=
  T.PP → ProbOracleComp (AdaptivePrivQuery.Reply (w := w) (T := T) (k := k)) Bool

/-- Real experiment for adaptive continuing-chain unlinkability. -/
def adaptivePrivRealExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : AdaptivePrivAdversary w T k) : Experiment :=
  P.setup >>= fun pp => (adaptivePrivRealGame P.toActScheme rule k pp).run fun _ => A pp

/-- Ideal experiment for adaptive continuing-chain unlinkability. -/
def adaptivePrivIdealExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : AdaptivePrivAdversary w T k) : Experiment :=
  P.simSetup >>= fun ppt =>
    (adaptivePrivIdealGame P rule k ppt.1 ppt.2).run fun _ => A ppt.1

/-- **Adaptive multi-pair simulation advantage** of `A`. -/
noncomputable def actAdaptiveSimAdv (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : AdaptivePrivAdversary w T k) : ℝ≥0 :=
  Adv[adaptivePrivRealExperiment P rule k A, adaptivePrivIdealExperiment P rule k A]

/-! ### Hidden-bit wrapper (`adaptiveLrHandler`, `pCredAdaptiveAdv`) -/

/-- Hidden-bit wrapper for the adaptive continuing-chain game: when `b = true`, every `presentPair`
query exchanges which Client produces the presentation for `chal₁` versus `chal₂`. -/
def adaptiveLrHandler (b : Bool) :
    (q : AdaptivePrivQuery w T k) →
      ProbOracleComp (AdaptivePrivQuery.Reply (w := w) (T := T) (k := k)) q.Reply
  | .presentPair i j chal₁ chal₂ s =>
    if b then ProbOracleComp.query (AdaptivePrivQuery.presentPair j i chal₁ chal₂ s)
    else ProbOracleComp.query (AdaptivePrivQuery.presentPair i j chal₁ chal₂ s)
  | .issue i pk ctx c => ProbOracleComp.query (AdaptivePrivQuery.issue i pk ctx c)
  | .issueDone i resp => ProbOracleComp.query (AdaptivePrivQuery.issueDone i resp)
  | .present i chal s => ProbOracleComp.query (AdaptivePrivQuery.present i chal s)
  | .update i u => ProbOracleComp.query (AdaptivePrivQuery.update i u)
  | .updatePair pid u₁ u₂ => ProbOracleComp.query (AdaptivePrivQuery.updatePair pid u₁ u₂)

/-- Adversary running `A` under hidden bit `b`. -/
def adaptiveLrAdv (b : Bool) (A : AdaptivePrivAdversary w T k) : AdaptivePrivAdversary w T k :=
  fun pp => ProbOracleComp.simulate (adaptiveLrHandler b) (A pp)

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- `adaptiveLrAdv` preserves any query bound `q`. -/
theorem isQueryBounded_adaptiveLrAdv (b : Bool) {A : AdaptivePrivAdversary w T k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (pp : T.PP) :
    (adaptiveLrAdv b A pp).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun qry => by
      cases qry <;> simp only [adaptiveLrHandler]
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact ProbOracleComp.IsQueryBounded.query _
      · split_ifs <;> exact ProbOracleComp.IsQueryBounded.query _
      · exact ProbOracleComp.IsQueryBounded.query _)
    (hA pp)

/-- Adaptive continuing-chain unlinkability experiment with hidden bit `b`. -/
def pCredAdaptiveExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ) (b : Bool)
    (A : AdaptivePrivAdversary w T k) : Experiment :=
  P.setup >>= fun pp =>
    ((adaptivePrivRealGame P.toActScheme rule k pp).comap (adaptiveLrHandler b)).run fun _ => A pp

/-- **Adaptive continuing-chain unlinkability advantage (`P_CRED_ADAPT`)**: distinguishing advantage
over continuing Credential chains with distinct per-slot challenges and concurrent pending pairs. -/
noncomputable def pCredAdaptiveAdv (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : AdaptivePrivAdversary w T k) : ℝ≥0 :=
  Adv[pCredAdaptiveExperiment P rule k false A, pCredAdaptiveExperiment P rule k true A]

/-! ### Ideal-world hidden-bit invariance -/

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem runState_adaptiveLrHandler_false {σ : Type}
    (O : (q : AdaptivePrivQuery w T k) → StateT σ ProbComp q.Reply)
    (q : AdaptivePrivQuery w T k) :
    (adaptiveLrHandler false q).runState O = O q := by
  cases q <;> simp [adaptiveLrHandler]

/-- Exchange the two Client indices in every active pending pair. -/
private def AdaptiveIdealState.swap (st : AdaptiveIdealState w T k) :
    AdaptiveIdealState w T k :=
  ⟨st.clients, st.pairs.map (Option.map fun x => (x.2.1, x.1, x.2.2))⟩

/-- Invariant on `AdaptiveIdealState`: every active pending pair consists of two distinct Clients
currently in `.paired` under the same `(pk, ctx)`, and distinct active pairs hold disjoint Clients.
-/
private structure AdaptiveIdealState.WellPaired (st : AdaptiveIdealState w T k) : Prop where
  paired : ∀ (pid : ℕ) a b p₁ p₂, st.pairs[pid]? = some (some (a, b, p₁, p₂)) →
    a ≠ b ∧ ∃ pk ctx bal bal',
      st.clients a = .paired pk ctx bal ∧ st.clients b = .paired pk ctx bal'
  disjoint : ∀ (pid₁ pid₂ : ℕ) a₁ b₁ p₁ p₂ a₂ b₂ q₁ q₂,
    pid₁ ≠ pid₂ →
    st.pairs[pid₁]? = some (some (a₁, b₁, p₁, p₂)) →
    st.pairs[pid₂]? = some (some (a₂, b₂, q₁, q₂)) →
    a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem AdaptiveIdealState.WellPaired.updateClient {st : AdaptiveIdealState w T k}
    (hst : st.WellPaired) (i : Fin k) (v : IdealClient w T)
    (hi : ∀ pk ctx bal, st.clients i ≠ .paired pk ctx bal) :
    AdaptiveIdealState.WellPaired { st with clients := Function.update st.clients i v } where
  paired pid a b p₁ p₂ hp := by
    obtain ⟨hab, pk, ctx, bal, bal', ha, hb⟩ := hst.paired pid a b p₁ p₂ hp
    have hai : a ≠ i := fun h => hi pk ctx bal (h ▸ ha)
    have hbi : b ≠ i := fun h => hi pk ctx bal' (h ▸ hb)
    exact ⟨hab, pk, ctx, bal, bal', (Function.update_of_ne hai _ _).trans ha,
      (Function.update_of_ne hbi _ _).trans hb⟩
  disjoint := hst.disjoint

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem AdaptiveIdealState.WellPaired.appendNone {st : AdaptiveIdealState w T k}
    (hst : st.WellPaired) (i j : Fin k) (vi vj : IdealClient w T)
    (hi : ∀ pk ctx bal, st.clients i ≠ .paired pk ctx bal)
    (hj : ∀ pk ctx bal, st.clients j ≠ .paired pk ctx bal) :
    AdaptiveIdealState.WellPaired
      ⟨Function.update (Function.update st.clients i vi) j vj, st.pairs ++ [none]⟩ := by
  have hmem : ∀ (pid : ℕ) x, (st.pairs ++ [none])[pid]? = some (some x) →
      st.pairs[pid]? = some (some x) := by
    intro pid x hp
    by_cases hlt : pid < st.pairs.length
    · rwa [List.getElem?_append_left hlt] at hp
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hp
      cases hsub : pid - st.pairs.length with
      | zero => simp [hsub] at hp
      | succ m => simp [hsub] at hp
  refine ⟨fun pid a b p₁ p₂ hp => ?_, fun pid₁ pid₂ a₁ b₁ p₁ p₂ a₂ b₂ q₁ q₂ hne h1 h2 =>
      hst.disjoint pid₁ pid₂ a₁ b₁ p₁ p₂ a₂ b₂ q₁ q₂ hne (hmem _ _ h1) (hmem _ _ h2)⟩
  obtain ⟨hab, pk, ctx, bal, bal', ha, hb⟩ := hst.paired pid a b p₁ p₂ (hmem _ _ hp)
  have hai : a ≠ i := fun h => hi pk ctx bal (h ▸ ha)
  have haj : a ≠ j := fun h => hj pk ctx bal (h ▸ ha)
  have hbi : b ≠ i := fun h => hi pk ctx bal' (h ▸ hb)
  have hbj : b ≠ j := fun h => hj pk ctx bal' (h ▸ hb)
  exact ⟨hab, pk, ctx, bal, bal',
    (Function.update_of_ne haj _ _).trans ((Function.update_of_ne hai _ _).trans ha),
    (Function.update_of_ne hbj _ _).trans ((Function.update_of_ne hbi _ _).trans hb)⟩

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem AdaptiveIdealState.WellPaired.appendPair {st : AdaptiveIdealState w T k}
    (hst : st.WellPaired) {i j : Fin k} {pk : T.PK} {ctx : T.Ctx} {bal₁ bal₂ : ℕ}
    {p₁ p₂ : T.Pres} (hij : i ≠ j)
    (hi : ∀ pk' ctx' bal', st.clients i ≠ .paired pk' ctx' bal')
    (hj : ∀ pk' ctx' bal', st.clients j ≠ .paired pk' ctx' bal') :
    AdaptiveIdealState.WellPaired
      ⟨Function.update (Function.update st.clients i (.paired pk ctx bal₁)) j (.paired pk ctx bal₂),
        st.pairs ++ [some (i, j, p₁, p₂)]⟩ := by
  have hsplit : ∀ (pid : ℕ) x, (st.pairs ++ [some (i, j, p₁, p₂)])[pid]? = some (some x) →
      (pid < st.pairs.length ∧ st.pairs[pid]? = some (some x)) ∨
        (pid = st.pairs.length ∧ x = (i, j, p₁, p₂)) := by
    intro pid x hp
    by_cases hlt : pid < st.pairs.length
    · rw [List.getElem?_append_left hlt] at hp
      exact .inl ⟨hlt, hp⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hp
      cases hsub : pid - st.pairs.length with
      | zero =>
        simp only [hsub, List.getElem?_cons_zero, Option.some.injEq] at hp
        exact .inr ⟨by omega, hp.symm⟩
      | succ m => simp [hsub] at hp
  refine ⟨fun pid a b q₁ q₂ hp => ?_, fun pid₁ pid₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne h1 h2 => ?_⟩
  · rcases hsplit pid (a, b, q₁, q₂) hp with ⟨_, h0⟩ | ⟨_, hEq⟩
    · obtain ⟨hab, pk', ctx', b1, b2, ha, hb⟩ := hst.paired pid a b q₁ q₂ h0
      have hai : a ≠ i := fun h => hi pk' ctx' b1 (h ▸ ha)
      have haj : a ≠ j := fun h => hj pk' ctx' b1 (h ▸ ha)
      have hbi : b ≠ i := fun h => hi pk' ctx' b2 (h ▸ hb)
      have hbj : b ≠ j := fun h => hj pk' ctx' b2 (h ▸ hb)
      exact ⟨hab, pk', ctx', b1, b2,
        (Function.update_of_ne haj _ _).trans ((Function.update_of_ne hai _ _).trans ha),
        (Function.update_of_ne hbj _ _).trans ((Function.update_of_ne hbi _ _).trans hb)⟩
    · cases hEq
      exact ⟨hij, pk, ctx, bal₁, bal₂,
        (Function.update_of_ne hij _ _).trans (Function.update_self ..),
        Function.update_self ..⟩
  · rcases hsplit pid₁ _ h1 with ⟨_, h1'⟩ | ⟨rfl, h1'⟩ <;>
    rcases hsplit pid₂ _ h2 with ⟨_, h2'⟩ | ⟨rfl, h2'⟩
    · exact hst.disjoint pid₁ pid₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne h1' h2'
    · cases h2'
      obtain ⟨_, pk', ctx', b1, b2, ha, hb⟩ := hst.paired pid₁ a₁ b₁ q₁ q₂ h1'
      exact ⟨fun h => hi pk' ctx' b1 (h ▸ ha), fun h => hj pk' ctx' b1 (h ▸ ha),
        fun h => hi pk' ctx' b2 (h ▸ hb), fun h => hj pk' ctx' b2 (h ▸ hb)⟩
    · cases h1'
      obtain ⟨_, pk', ctx', b1, b2, ha, hb⟩ := hst.paired pid₂ a₂ b₂ r₁ r₂ h2'
      exact ⟨fun h => hi pk' ctx' b1 (h.symm ▸ ha), fun h => hi pk' ctx' b2 (h.symm ▸ hb),
        fun h => hj pk' ctx' b1 (h.symm ▸ ha), fun h => hj pk' ctx' b2 (h.symm ▸ hb)⟩
    · exact absurd rfl hne

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem AdaptiveIdealState.WellPaired.resolvePair {st : AdaptiveIdealState w T k}
    (hst : st.WellPaired) {pid : ℕ} {a b : Fin k} {p₁ p₂ : T.Pres}
    (hp : st.pairs[pid]? = some (some (a, b, p₁, p₂))) (ca cb : IdealClient w T) :
    AdaptiveIdealState.WellPaired
      ⟨Function.update (Function.update st.clients a ca) b cb, st.pairs.set pid none⟩ := by
  have hset : ∀ idx x, (st.pairs.set pid none)[idx]? = some (some x) →
      idx ≠ pid ∧ st.pairs[idx]? = some (some x) := by
    intro idx x hx
    by_cases heq : idx = pid
    · subst heq
      rw [List.getElem?_set_self (by
        by_contra hge
        have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [this] at hp; cases hp)] at hx
      cases hx
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hx
      exact ⟨heq, hx⟩
  refine ⟨fun idx c d q₁ q₂ hx => ?_, fun i₁ i₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne h1 h2 => ?_⟩
  · obtain ⟨hne, h0⟩ := hset idx _ hx
    obtain ⟨hcd, pk, ctx, bal, bal', hc, hd⟩ := hst.paired idx c d q₁ q₂ h0
    obtain ⟨hca, hcb, hda, hdb⟩ := hst.disjoint idx pid c d q₁ q₂ a b p₁ p₂ hne h0 hp
    exact ⟨hcd, pk, ctx, bal, bal',
      (Function.update_of_ne hcb _ _).trans ((Function.update_of_ne hca _ _).trans hc),
      (Function.update_of_ne hdb _ _).trans ((Function.update_of_ne hda _ _).trans hd)⟩
  · exact hst.disjoint i₁ i₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne (hset _ _ h1).2 (hset _ _ h2).2

private theorem wellPaired_adaptivePrivIdealOracle (P : ActPrivScheme w T) (rule : PairRule)
    (pp : T.PP) (td : T.SimTrap) (q : AdaptivePrivQuery w T k) (s : AdaptiveIdealState w T k)
    (hs : s.WellPaired) :
    ∀ z ∈ (ProbComp.eval (adaptivePrivIdealOracle P rule pp td q s)).support, z.2.WellPaired := by
  intro z hz
  cases q with
  | issue i pk ctx c =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next h => supp_cases hz; exact hs.updateClient i _ (by simp [h])
    next => supp_cases hz; exact hs
  | issueDone i resp =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next h => split at hz <;> supp_cases hz <;> exact hs.updateClient i _ (by simp [h])
    next => supp_cases hz; exact hs
  | present i chal s₀ =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next h =>
      split at hz <;> supp_cases hz
      · exact hs.updateClient i _ (by simp [h])
      · exact hs
    next => supp_cases hz; exact hs
  | update i u =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next h => supp_cases hz; exact hs.updateClient i _ (by simp [h])
    next => supp_cases hz; exact hs
  | presentPair i j chal₁ chal₂ s₀ =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next pk ctx bal pk' ctx' bal' hi hj =>
      split at hz
      next hg =>
        supp_cases hz with ⟨p₁, -, p₂, -, hz⟩
        split at hz <;> supp_cases hz
        · exact hs.appendNone i j .idle .idle (by simp [hi]) (by simp [hj])
        · exact hs.appendPair hg.1 (by simp [hi]) (by simp [hj])
      next => supp_cases hz; exact hs
    next => supp_cases hz; exact hs
  | updatePair pid u₁ u₂ =>
    simp only [adaptivePrivIdealOracle] at hz
    split at hz
    next a b p₁ p₂ hp =>
      split at hz
      next =>
        split at hz
        · supp_cases hz; exact hs.resolvePair hp _ _
        · split at hz <;> supp_cases hz <;> exact hs.resolvePair hp _ _
      next =>
        supp_cases hz
        exact ⟨fun idx c d q₁ q₂ hx => by
            by_cases heq : idx = pid
            · subst heq
              rw [List.getElem?_set_self (by
                by_contra hge
                have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                rw [this] at hp; cases hp)] at hx
              cases hx
            · rw [List.getElem?_set_ne (Ne.symm heq)] at hx
              exact hs.paired idx c d q₁ q₂ hx,
          fun i₁ i₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne h1 h2 => by
            have hget : ∀ idx x, (s.pairs.set pid none)[idx]? = some (some x) →
                s.pairs[idx]? = some (some x) := fun idx x hx => by
              by_cases heq : idx = pid
              · subst heq
                rw [List.getElem?_set_self (by
                  by_contra hge
                  have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [this] at hp; cases hp)] at hx
                cases hx
              · rwa [List.getElem?_set_ne (Ne.symm heq)] at hx
            exact hs.disjoint i₁ i₂ a₁ b₁ q₁ q₂ a₂ b₂ r₁ r₂ hne (hget _ _ h1) (hget _ _ h2)⟩
    next => supp_cases hz; exact hs

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem adaptiveIdealFinalize_exchange (P : ActPrivScheme w T) (pp : T.PP) (pk : T.PK)
    (ctx : T.Ctx) (bal bal' : ℕ) (p p' : T.Pres) {u₁ u₂ : Option T.Upd}
    (h : ((idealFinalize P pp pk ctx bal p u₁).isLive &&
      (idealFinalize P pp pk ctx bal' p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) = true) :
    idealFinalize P pp pk ctx bal' p u₁ = idealFinalize P pp pk ctx bal' p' u₂ ∧
      idealFinalize P pp pk ctx bal p' u₂ = idealFinalize P pp pk ctx bal p u₁ := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, hr⟩ := h
  cases u₁ with
  | none => simp [sameRefund] at hr
  | some v₁ =>
    cases u₂ with
    | none => simp [sameRefund] at hr
    | some v₂ =>
      have hr' : P.refundOf v₁ = P.refundOf v₂ := by simpa [sameRefund] using hr
      simp only [idealFinalize, hr'] at h₁ h₂ ⊢
      by_cases hv₁ : P.validUpdate pp pk ctx p v₁ = true ∧ bal + P.refundOf v₂ < 2 ^ w
      · by_cases hv₂ : P.validUpdate pp pk ctx p' v₂ = true ∧ bal' + P.refundOf v₂ < 2 ^ w
        · simp [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
        · simp [hv₂, IdealClient.isLive] at h₂
      · simp [hv₁, IdealClient.isLive] at h₁

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem adaptiveJointAccept_comm (P : ActPrivScheme w T) (pp : T.PP) (pk : T.PK)
    (ctx : T.Ctx) (bal bal' : ℕ) (p p' : T.Pres) (u₁ u₂ : Option T.Upd) :
    ((idealFinalize P pp pk ctx bal' p u₁).isLive &&
        (idealFinalize P pp pk ctx bal p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) =
      ((idealFinalize P pp pk ctx bal p u₁).isLive &&
        (idealFinalize P pp pk ctx bal' p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := adaptiveIdealFinalize_exchange P pp pk ctx bal' bal p p' h
    rw [h₁, h₂]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  · obtain ⟨h₁, h₂⟩ := adaptiveIdealFinalize_exchange P pp pk ctx bal bal' p p' h
    rw [h₁, h₂]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩

private theorem map_swap_adaptivePrivIdealOracle (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (pp : T.PP) (td : T.SimTrap) (q : AdaptivePrivQuery w T k)
    (s : AdaptiveIdealState w T k) (hs : s.WellPaired) :
    (ProbComp.eval (adaptivePrivIdealOracle P rule pp td q s)).map
        (Prod.map id AdaptiveIdealState.swap) =
      ProbComp.eval (((adaptiveLrHandler true q).runState
        (adaptivePrivIdealOracle P rule pp td)) s.swap) := by
  cases q with
  | issue i pk ctx c =>
    simp only [adaptiveLrHandler, ProbOracleComp.runState_query, adaptivePrivIdealOracle,
      AdaptiveIdealState.swap]
    cases s.clients i <;> dsimp only <;>
      simp [ProbComp.eval_pure, PMF.pure_map, PMF.map_comp, Function.comp_def,
        AdaptiveIdealState.swap]
  | issueDone i resp =>
    simp only [adaptiveLrHandler, ProbOracleComp.runState_query, adaptivePrivIdealOracle,
      AdaptiveIdealState.swap]
    cases s.clients i <;> dsimp only <;> (try split) <;>
      simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]
  | present i chal s₀ =>
    simp only [adaptiveLrHandler, ProbOracleComp.runState_query, adaptivePrivIdealOracle,
      AdaptiveIdealState.swap]
    cases s.clients i <;> dsimp only <;> (try split) <;>
      simp [ProbComp.eval_pure, PMF.pure_map, PMF.map_comp, Function.comp_def,
        AdaptiveIdealState.swap]
  | update i u =>
    simp only [adaptiveLrHandler, ProbOracleComp.runState_query, adaptivePrivIdealOracle,
      AdaptiveIdealState.swap]
    cases s.clients i <;> dsimp only <;>
      simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]
  | presentPair i j chal₁ chal₂ s₀ =>
    simp only [adaptiveLrHandler, ite_true, ProbOracleComp.runState_query,
      adaptivePrivIdealOracle, AdaptiveIdealState.swap, List.length_map]
    rcases hi : s.clients i with _ | _ | ⟨pk, ctx, bal⟩ | _ | _ <;>
    rcases hj : s.clients j with _ | _ | ⟨pk', ctx', bal'⟩ | _ | _ <;>
    try (simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]; done)
    dsimp only
    by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s₀ ≤ bal.val ∧ s₀ ≤ bal'.val
    · obtain ⟨hij, rfl, rfl, hb, hb'⟩ := hg
      rw [ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩, ite_eq_left ⟨hij.symm, rfl, rfl, hb', hb⟩]
      simp only [ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun pres₁ => congrArg _ (funext fun pres₂ => ?_))
      split <;> rw [Function.update_comm hij] <;>
        simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap, List.map_append]
    · rw [ite_eq_right hg, ite_eq_right fun h =>
        hg ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩]
      simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]
  | updatePair pid u₁ u₂ =>
    simp only [adaptiveLrHandler, ProbOracleComp.runState_query, adaptivePrivIdealOracle,
      AdaptiveIdealState.swap, List.getElem?_map]
    cases hp : s.pairs[pid]? with
    | none => simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]
    | some entry =>
      cases entry with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap]
      | some x =>
        obtain ⟨a, b, p₁, p₂⟩ := x
        obtain ⟨hab, pk, ctx, bal, bal', ha, hb⟩ := hs.paired pid a b p₁ p₂ hp
        simp only [Option.map_some, ha, hb, hrule, ite_false]
        rw [adaptiveJointAccept_comm P pp pk ctx bal bal' p₁ p₂ u₁ u₂]
        by_cases hL : ((idealFinalize P pp pk ctx bal p₁ u₁).isLive &&
            (idealFinalize P pp pk ctx bal' p₂ u₂).isLive &&
            sameRefund P.toActScheme u₁ u₂) = true
        · obtain ⟨h₁, h₂⟩ := adaptiveIdealFinalize_exchange P pp pk ctx bal bal' p₁ p₂ hL
          rw [ite_eq_left hL, ite_eq_left hL, h₁, h₂, Function.update_comm hab]
          simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap, List.map_set]
        · rw [ite_eq_right hL, ite_eq_right hL, Function.update_comm hab]
          simp [ProbComp.eval_pure, PMF.pure_map, AdaptiveIdealState.swap, List.map_set]

/-- **Ideal-world invariance under adaptive continuing chains.** Under `PairRule.joint` or
`PairRule.retire`, the ideal adaptive experiment produces the exact same distribution for both
values of the hidden bit `b`, even with distinct per-slot challenges `chal₁ ≠ chal₂` and
arbitrarily many concurrent pending pairs. -/
theorem eval_adaptivePrivIdealExperiment_lrAdv (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : AdaptivePrivAdversary w T k) :
    ProbComp.eval (adaptivePrivIdealExperiment P rule k (adaptiveLrAdv false A)) =
      ProbComp.eval (adaptivePrivIdealExperiment P rule k (adaptiveLrAdv true A)) := by
  simp only [adaptivePrivIdealExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun ppt => ?_)
  have hcomap (b : Bool) :
      ProbComp.eval ((adaptivePrivIdealGame P rule k ppt.1 ppt.2).run fun _ =>
          adaptiveLrAdv b A ppt.1) =
        ProbComp.eval (((adaptivePrivIdealGame P rule k ppt.1 ppt.2).comap
          (adaptiveLrHandler b)).run fun _ => A ppt.1) :=
    (OracleGame.eval_run_comap _ _ _).symm
  rw [hcomap false, hcomap true]
  have hfalse : (adaptivePrivIdealGame P rule k ppt.1 ppt.2).comap (adaptiveLrHandler false) =
      adaptivePrivIdealGame P rule k ppt.1 ppt.2 := by
    cases h : adaptivePrivIdealGame P rule k ppt.1 ppt.2 with
    | mk init oracle finish =>
      simp only [OracleGame.comap, OracleGame.mk.injEq, true_and, and_true]
      funext q
      exact runState_adaptiveLrHandler_false oracle q
  rw [hfalse, OracleGame.eval_run, OracleGame.eval_run]
  rw [← OracleGame.law_map_of_represent_of_invariant
    (adaptivePrivIdealGame P rule k ppt.1 ppt.2)
    ((adaptivePrivIdealGame P rule k ppt.1 ppt.2).comap (adaptiveLrHandler true))
    AdaptiveIdealState.swap AdaptiveIdealState.WellPaired ?_ ?_ ?_
    (fun _ => A ppt.1), PMF.map_comp]
  · rfl
  · simp [adaptivePrivIdealGame, OracleGame.comap, AdaptiveIdealState.swap, PMF.pure_map]
  · intro ps hps
    simp only [adaptivePrivIdealGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
    subst hps
    exact ⟨fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ _ _ _ _ h => by simp at h⟩
  · intro q s hs
    exact ⟨map_swap_adaptivePrivIdealOracle P rule hrule ppt.1 ppt.2 q s hs,
      wellPaired_adaptivePrivIdealOracle P rule ppt.1 ppt.2 q s hs⟩

/-- **Adaptive continuing-chain unlinkability (`P_CRED_ADAPT`) in terms of `actAdaptiveSimAdv`.**
Under `PairRule.joint` or `PairRule.retire`, `pCredAdaptiveAdv` is at most the sum of the two
simulation advantages for `adaptiveLrAdv false A` and `adaptiveLrAdv true A`. -/
theorem pCredAdaptiveAdv_le (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : AdaptivePrivAdversary w T k) :
    pCredAdaptiveAdv P rule k A ≤
      actAdaptiveSimAdv P rule k (adaptiveLrAdv false A) +
        actAdaptiveSimAdv P rule k (adaptiveLrAdv true A) := by
  have heq (b : Bool) : ProbComp.eval (pCredAdaptiveExperiment P rule k b A) =
      ProbComp.eval (adaptivePrivRealExperiment P rule k (adaptiveLrAdv b A)) := by
    simp only [pCredAdaptiveExperiment, adaptivePrivRealExperiment, ProbComp.eval_bind]
    refine congrArg _ (funext fun pp => ?_)
    exact OracleGame.eval_run_comap (adaptivePrivRealGame P.toActScheme rule k pp)
      (adaptiveLrHandler b) fun _ => A pp
  have htri := advantage_triangle
    (adaptivePrivRealExperiment P rule k (adaptiveLrAdv false A))
    (adaptivePrivIdealExperiment P rule k (adaptiveLrAdv false A))
    (adaptivePrivRealExperiment P rule k (adaptiveLrAdv true A))
  unfold pCredAdaptiveAdv actAdaptiveSimAdv
  rw [heq false, heq true]
  refine htri.trans (add_le_add le_rfl ?_)
  rw [eval_adaptivePrivIdealExperiment_lrAdv P rule hrule k A, Game.advantage_comm]

/-- Uniform `2 * ε` adaptive unlinkability bound over any adversary class closed under
`adaptiveLrAdv`. -/
theorem pCredAdaptiveAdv_le_two_mul_of_class (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (Adm : AdaptivePrivAdversary w T k → Prop)
    (hAdm : ∀ b A, Adm A → Adm (adaptiveLrAdv b A)) {ε : ℝ≥0}
    (hsim : ∀ B, Adm B → actAdaptiveSimAdv P rule k B ≤ ε)
    {A : AdaptivePrivAdversary w T k} (hA : Adm A) :
    pCredAdaptiveAdv P rule k A ≤ 2 * ε := by
  calc pCredAdaptiveAdv P rule k A
      ≤ actAdaptiveSimAdv P rule k (adaptiveLrAdv false A) +
          actAdaptiveSimAdv P rule k (adaptiveLrAdv true A) :=
        pCredAdaptiveAdv_le P rule hrule k A
    _ ≤ ε + ε := add_le_add (hsim _ (hAdm false A hA)) (hsim _ (hAdm true A hA))
    _ = 2 * ε := (two_mul ε).symm

/-- Information-theoretic `2 * ε` adaptive unlinkability bound over all `q`-query adversaries. -/
theorem pCredAdaptiveAdv_le_two_mul (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k q : ℕ) {ε : ℝ≥0}
    (hsim : ∀ B : AdaptivePrivAdversary w T k, (∀ pp, (B pp).IsQueryBounded q) →
      actAdaptiveSimAdv P rule k B ≤ ε)
    {A : AdaptivePrivAdversary w T k} (hA : ∀ pp, (A pp).IsQueryBounded q) :
    pCredAdaptiveAdv P rule k A ≤ 2 * ε :=
  pCredAdaptiveAdv_le_two_mul_of_class P rule hrule k
    (fun B => ∀ pp, (B pp).IsQueryBounded q)
    (fun b _ hB => isQueryBounded_adaptiveLrAdv b hB) hsim hA

end AbstractAdaptive

/-! ### VOLE-ACT primitive discharge via reduction to `PrivQuery` -/

section VoleActAdaptive

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-- Public lifecycle status tracked locally by `adaptiveToPrivRed` for each logical Client. -/
inductive LogicalStatus (w : ℕ) (V : VoleActTypes) where
  /-- Awaiting `issueDone` with public `(pk, ctx, c)`. -/
  | issuing (pk : V.SPK) (ctx : V.Ctx) (c : Balance w)
  /-- Holding a live Credential of known public `(pk, ctx, bal)`. -/
  | live (pk : V.SPK) (ctx : V.Ctx) (bal : Balance w)
  /-- Awaiting single-Client `update` with remaining change `bal`. -/
  | presenting (pk : V.SPK) (ctx : V.Ctx) (bal : ℕ)
  /-- Awaiting `updatePair` with remaining change `bal`. -/
  | paired (pk : V.SPK) (ctx : V.Ctx) (bal : ℕ)

/-- Local state of `adaptiveToPrivRed`: maps each logical Client to its allocated underlying
`PrivQuery` slot `uid : Fin cap` and public status, tracks active pair handles, and counts
allocated underlying slots. -/
structure AdaptiveRedState (w : ℕ) (V : VoleActTypes) (k cap : ℕ) where
  /-- Active underlying slot and public status for each logical Client (`none` when idle). -/
  slots : Fin k → Option (Fin cap × LogicalStatus w V)
  /-- Active pending pairs, in presentation order. -/
  pairs : List (Option (Fin k × Fin k))
  /-- Number of underlying `PrivQuery` slots allocated so far. -/
  nextUid : ℕ

/-- Initial local state of `adaptiveToPrivRed`. -/
def AdaptiveRedState.empty (w : ℕ) (V : VoleActTypes) (k cap : ℕ) : AdaptiveRedState w V k cap :=
  ⟨fun _ => none, [], 0⟩

/-- Next logical slot entry after a paired `update` reply `ok`. -/
def nextPairedSlot {cap : ℕ} (w : ℕ) (u : Fin cap) (pk : V.SPK) (ctx : V.Ctx) (bal : ℕ)
    (upd : Option (ℕ × V.Salt × V.Sg)) (ok : Bool) : Option (Fin cap × LogicalStatus w V) :=
  match upd with
  | some v =>
    if h : ok = true ∧ bal + v.1 < 2 ^ w then some (u, .live pk ctx ⟨bal + v.1, h.2⟩) else none
  | none => none

/-- Compare optional VOLE-ACT update refund amounts. -/
def sameVoleRefund (u₁ u₂ : Option (ℕ × V.Salt × V.Sg)) : Bool :=
  match u₁, u₂ with
  | some v₁, some v₂ => decide (v₁.1 = v₂.1)
  | _, _ => false

/-- Stateful oracle handler translating `AdaptivePrivQuery w (voleActTypes V) k` into single-Client
queries of `PrivQuery w (voleActTypes V) cap` (using only `.issue`, `.issueDone`, `.present`, and
`.update`, with a fresh underlying slot per logical `.issue` and at most `2` underlying queries
per adaptive query). -/
def adaptiveToPrivHandler (w : ℕ) (rule : PairRule) (k cap : ℕ) :
    (q : AdaptivePrivQuery w (voleActTypes V) k) →
      StateT (AdaptiveRedState w V k cap)
        (ProbOracleComp (PrivQuery.Reply (w := w) (T := voleActTypes V) (k := cap))) q.Reply
  | .issue i pk ctx c => fun ρ =>
    match ρ.slots i with
    | none =>
      if h : ρ.nextUid < cap then
        let u : Fin cap := ⟨ρ.nextUid, h⟩
        ProbOracleComp.query (PrivQuery.issue (w := w) (T := voleActTypes V) u pk ctx c) >>=
          fun oreq =>
          match oreq with
          | some req =>
            pure (some req, ⟨Function.update ρ.slots i (some (u, .issuing pk ctx c)),
              ρ.pairs, ρ.nextUid + 1⟩)
          | none => pure (none, { ρ with nextUid := ρ.nextUid + 1 })
      else pure (none, ρ)
    | some _ => pure (none, ρ)
  | .issueDone i resp => fun ρ =>
    match ρ.slots i with
    | some (u, .issuing pk ctx c) =>
      ProbOracleComp.query (PrivQuery.issueDone (w := w) (T := voleActTypes V) u resp) >>=
        fun ok =>
        if ok then
          pure (true, { ρ with slots := Function.update ρ.slots i (some (u, .live pk ctx c)) })
        else
          pure (false, { ρ with slots := Function.update ρ.slots i none })
    | _ => pure (false, ρ)
  | .present i chal s => fun ρ =>
    match ρ.slots i with
    | some (u, .live pk ctx bal) =>
      if s ≤ bal.val then
        ProbOracleComp.query (PrivQuery.present (w := w) (T := voleActTypes V) u chal s) >>=
          fun opres =>
          match opres with
          | some pres =>
            pure (some pres, { ρ with
              slots := Function.update ρ.slots i (some (u, .presenting pk ctx (bal.val - s))) })
          | none => pure (none, { ρ with slots := Function.update ρ.slots i none })
      else pure (none, ρ)
    | _ => pure (none, ρ)
  | .update i upd => fun ρ =>
    match ρ.slots i with
    | some (u, .presenting pk ctx bal) =>
      ProbOracleComp.query (PrivQuery.update (w := w) (T := voleActTypes V) u upd) >>= fun ok =>
      match upd with
      | some u₀ =>
        if h : ok = true ∧ bal + u₀.1 < 2 ^ w then
          pure (true, { ρ with
            slots := Function.update ρ.slots i (some (u, .live pk ctx ⟨bal + u₀.1, h.2⟩)) })
        else pure (false, { ρ with slots := Function.update ρ.slots i none })
      | none => pure (false, { ρ with slots := Function.update ρ.slots i none })
    | _ => pure (false, ρ)
  | .presentPair i j chal₁ chal₂ s => fun ρ =>
    match ρ.slots i, ρ.slots j with
    | some (u₁, .live pk ctx bal₁), some (u₂, .live pk' ctx' bal₂) =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal₁.val ∧ s ≤ bal₂.val then
        ProbOracleComp.query (PrivQuery.present (w := w) (T := voleActTypes V) u₁ chal₁ s) >>=
          fun o₁ =>
        ProbOracleComp.query (PrivQuery.present (w := w) (T := voleActTypes V) u₂ chal₂ s) >>=
          fun o₂ =>
        let pid := ρ.pairs.length
        match o₁, o₂ with
        | some pres₁, some pres₂ =>
          if rule = .retire then
            pure (some (pid, pres₁, pres₂),
              { ρ with
                slots := Function.update (Function.update ρ.slots i none) j none
                pairs := ρ.pairs ++ [none] })
          else
            pure (some (pid, pres₁, pres₂),
              { ρ with
                slots := Function.update
                  (Function.update ρ.slots i (some (u₁, .paired pk ctx (bal₁.val - s)))) j
                  (some (u₂, .paired pk ctx (bal₂.val - s)))
                pairs := ρ.pairs ++ [some (i, j)] })
        | _, _ =>
          pure (none, { ρ with
            slots := Function.update (Function.update ρ.slots i none) j none })
      else pure (none, ρ)
    | _, _ => pure (none, ρ)
  | .updatePair pid u₁ u₂ => fun ρ =>
    match ρ.pairs[pid]? with
    | some (some (a, b)) =>
      match ρ.slots a, ρ.slots b with
      | some (ua, .paired pk ctx bal₁), some (ub, .paired pk' ctx' bal₂) =>
        ProbOracleComp.query (PrivQuery.update (w := w) (T := voleActTypes V) ua u₁) >>= fun ok₁ =>
        ProbOracleComp.query (PrivQuery.update (w := w) (T := voleActTypes V) ub u₂) >>= fun ok₂ =>
        let pairs' := ρ.pairs.set pid none
        let nextA := nextPairedSlot w ua pk ctx bal₁ u₁ ok₁
        let nextB := nextPairedSlot w ub pk' ctx' bal₂ u₂ ok₂
        let sameR := sameVoleRefund u₁ u₂
        if rule = .individual then
          pure (ok₁ && ok₂,
            { ρ with slots := Function.update (Function.update ρ.slots a nextA) b nextB
                     pairs := pairs' })
        else if ok₁ && ok₂ && sameR then
          pure (true,
            { ρ with slots := Function.update (Function.update ρ.slots a nextA) b nextB
                     pairs := pairs' })
        else
          pure (false,
            { ρ with slots := Function.update (Function.update ρ.slots a none) b none
                     pairs := pairs' })
      | _, _ => pure (false, { ρ with pairs := ρ.pairs.set pid none })
    | _ => pure (false, ρ)

/-- Stateful reduction from `AdaptivePrivQuery` (`k` logical Clients) to `PrivQuery` (`cap`
underlying Clients, using only single-Client queries). -/
def adaptiveToPrivRed (w : ℕ) (rule : PairRule) (k cap : ℕ) :
    Reduction (AdaptivePrivQuery.Reply (w := w) (T := voleActTypes V) (k := k))
      (PrivQuery.Reply (w := w) (T := voleActTypes V) (k := cap))
      (AdaptiveRedState w V k cap) Unit Unit Bool Bool where
  init _ := pure ((), AdaptiveRedState.empty w V k cap)
  handler := adaptiveToPrivHandler w rule k cap
  out b _ := b

/-- `PrivAdversary` obtained by translating an adaptive continuing-chain adversary `A` through
`adaptiveToPrivRed`. -/
def adaptiveToPrivAdv (w : ℕ) (rule : PairRule) (k cap : ℕ)
    (A : AdaptivePrivAdversary w (voleActTypes V) k) :
    PrivAdversary w (voleActTypes V) cap :=
  fun pp => (adaptiveToPrivRed w rule k cap).adv (fun _ => A pp) ()

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] in
/-- `adaptiveToPrivAdv` makes at most `2 * q` queries to `PrivQuery` when `A` makes at most `q`
adaptive queries. -/
theorem isQueryBounded_adaptiveToPrivAdv (w : ℕ) (rule : PairRule) (k cap : ℕ)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (pp : V.CK × V.CRS) :
    (adaptiveToPrivAdv w rule k cap A pp).IsQueryBounded (2 * q) := by
  refine (adaptiveToPrivRed (V := V) w rule k cap).isQueryBounded_adv (k := 2) (fun qry ρ => ?_)
    (fun _ => hA pp) ()
  cases qry with
  | issue i pk ctx c =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.slots i with
    | some _ => exact .pure _ 2
    | none =>
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun o => by
          cases o <;> exact .pure _ 1
      · exact .pure _ 2
  | issueDone i resp =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.slots i with
    | none => exact .pure _ 2
    | some p =>
      rcases p with ⟨u, st⟩
      cases st with
      | issuing =>
        exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun ok => by
          split_ifs <;> exact .pure _ 1
      | _ => exact .pure _ 2
  | present i chal s =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.slots i with
    | none => exact .pure _ 2
    | some p =>
      rcases p with ⟨u, st⟩
      cases st with
      | live =>
        dsimp only; split_ifs
        · exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun o => by
            cases o <;> exact .pure _ 1
        · exact .pure _ 2
      | _ => exact .pure _ 2
  | update i upd =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.slots i with
    | none => exact .pure _ 2
    | some p =>
      rcases p with ⟨u, st⟩
      cases st with
      | presenting =>
        dsimp only
        exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun ok => by
          cases upd with
          | none => exact .pure _ 1
          | some _ => dsimp only; split_ifs <;> exact .pure _ 1
      | _ => exact .pure _ 2
  | presentPair i j chal₁ chal₂ s =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.slots i with
    | none => exact .pure _ 2
    | some p₁ =>
      rcases p₁ with ⟨u₁, st₁⟩
      cases st₁ with
      | live =>
        cases ρ.slots j with
        | none => exact .pure _ 2
        | some p₂ =>
          rcases p₂ with ⟨u₂, st₂⟩
          cases st₂ with
          | live =>
            dsimp only; split
            · exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun o₁ =>
                (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun o₂ => by
                  cases o₁ <;> cases o₂ <;> try exact .pure _ 0
                  dsimp only; split_ifs <;> exact .pure _ 0
            · exact .pure _ 2
          | _ => exact .pure _ 2
      | _ => exact .pure _ 2
  | updatePair pid u₁ u₂ =>
    simp only [adaptiveToPrivRed, adaptiveToPrivHandler]
    cases ρ.pairs[pid]? with
    | none => exact .pure _ 2
    | some e =>
      cases e with
      | none => exact .pure _ 2
      | some ab =>
        rcases ab with ⟨a, b⟩
        dsimp only
        cases ρ.slots a with
        | none => exact .pure _ 2
        | some p₁ =>
          rcases p₁ with ⟨ua, st₁⟩
          cases st₁ with
          | paired =>
            cases ρ.slots b with
            | none => exact .pure _ 2
            | some p₂ =>
              rcases p₂ with ⟨ub, st₂⟩
              cases st₂ with
              | paired =>
                dsimp only
                exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
                  (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => by
                    split_ifs <;> exact .pure _ 0
              | _ => exact .pure _ 2
          | _ => exact .pure _ 2

/-! #### Exact simulation of both real and ideal `voleAct` games for `q`-query adversaries -/

/-- Bounded-horizon simulation lemma: if a state relation `Inv` and projection `proj` commute with
every oracle step whenever `budget` remaining queries suffice (`ρ.nextUid + n ≤ cap`), then
running any `n`-query-bounded program yields the exact same output distribution. -/
private theorem eval_runWith_eq_of_bounded_represent {Q σ₁ σ₂ α : Type} {spec : Q → Type}
    (O₁ : (q : Q) → StateT σ₁ ProbComp (spec q))
    (O₂ : (q : Q) → StateT σ₂ ProbComp (spec q))
    (proj : σ₁ → σ₂) (Inv : ℕ → σ₁ → Prop)
    (hstep : ∀ n q s₁, Inv (n + 1) s₁ →
      (ProbComp.eval ((O₁ q).run s₁)).map (Prod.map id proj) =
        ProbComp.eval ((O₂ q).run (proj s₁)) ∧
      ∀ z ∈ (ProbComp.eval ((O₁ q).run s₁)).support, Inv n z.2)
    (hmono : ∀ {m n s₁}, m ≤ n → Inv n s₁ → Inv m s₁) :
    ∀ {n : ℕ} {p : ProbOracleComp spec α}, p.IsQueryBounded n →
      ∀ s₁, Inv n s₁ →
        (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₁ q).run s)) p s₁).map Prod.fst =
          (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₂ q).run s)) p (proj s₁)).map
            Prod.fst := by
  intro n p hp
  induction hp with
  | pure a n =>
    intro s₁ _
    simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont n _ ih =>
    intro s₁ hs
    rcases q with k' | qry
    · simp only [Sum.elim_inl] at hs
      change (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₁ q).run s))
          (ProbOracleComp.sample (ProbComp.unifFin k') >>= cont) s₁).map Prod.fst =
        (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₂ q).run s))
          (ProbOracleComp.sample (ProbComp.unifFin k') >>= cont) (proj s₁)).map Prod.fst
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
        PMF.bind_map]
      exact congrArg _ (funext fun x => ih x s₁ hs)
    · simp only [Sum.elim_inr] at hs
      have hs1 : Inv (n + 1) s₁ := hmono (by omega) hs
      obtain ⟨hcomm, hinv⟩ := hstep n qry s₁ hs1
      change (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₁ q).run s))
          (ProbOracleComp.query qry >>= cont) s₁).map Prod.fst =
        (ProbOracleComp.runWith (fun q s => ProbComp.eval ((O₂ q).run s))
          (ProbOracleComp.query qry >>= cont) (proj s₁)).map Prod.fst
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      rw [← hcomm, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun z hz => ?_
      exact ih z.1 z.2 (hinv z hz)


private theorem pairNe_append_none {k : ℕ} {ps : List (Option (Fin k × Fin k))}
    (h : ∀ (pid : ℕ) a b, ps[pid]? = some (some (a, b)) → a ≠ b) :
    ∀ (pid : ℕ) a b, (ps ++ [none])[pid]? = some (some (a, b)) → a ≠ b := by
  intro pid a b hp
  rw [List.getElem?_append] at hp
  split_ifs at hp with hlt
  · exact h pid a b hp
  · have : pid - ps.length = 0 ∨ 1 ≤ pid - ps.length := by omega
    rcases this with h0 | h1
    · rw [h0] at hp; cases hp
    · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp

private theorem pairNe_append_some {k : ℕ} {ps : List (Option (Fin k × Fin k))} {i j : Fin k}
    (h : ∀ (pid : ℕ) a b, ps[pid]? = some (some (a, b)) → a ≠ b) (hij : i ≠ j) :
    ∀ (pid : ℕ) a b, (ps ++ [some (i, j)])[pid]? = some (some (a, b)) → a ≠ b := by
  intro pid a b hp
  rw [List.getElem?_append] at hp
  split_ifs at hp with hlt
  · exact h pid a b hp
  · have : pid - ps.length = 0 ∨ 1 ≤ pid - ps.length := by omega
    rcases this with h0 | h1
    · rw [h0] at hp; cases hp; exact hij
    · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp

private theorem pairNe_set_none {k : ℕ} {ps : List (Option (Fin k × Fin k))} {idx : ℕ}
    (h : ∀ (pid : ℕ) a b, ps[pid]? = some (some (a, b)) → a ≠ b) :
    ∀ (pid : ℕ) a b, (ps.set idx none)[pid]? = some (some (a, b)) → a ≠ b := by
  intro pid a b hp
  by_cases h1 : pid = idx
  · subst h1
    simp [List.getElem?_set] at hp
  · rw [List.getElem?_set_ne (Ne.symm h1)] at hp
    exact h pid a b hp

private def RealMatch (w : ℕ) (b : Binding) (P : VoleActPrims w V) :
    LogicalStatus w V → RealClient w (voleActTypes V) → Prop
  | .issuing pk ctx c, .issuing pk' ctx' c' _ => pk = pk' ∧ ctx = ctx' ∧ c = c'
  | .live pk ctx bal, .live pk' ctx' cred =>
    pk = pk' ∧ ctx = ctx' ∧ cred.t + cred.x < 2 ^ w ∧ (voleAct w b P).balance cred = bal
  | .presenting pk ctx bal, .presenting pk' ctx' ps => pk = pk' ∧ ctx = ctx' ∧ ps.t' = bal
  | .paired pk ctx bal, .presenting pk' ctx' ps => pk = pk' ∧ ctx = ctx' ∧ ps.t' = bal
  | _, _ => False

/-- Alignment invariant for `adaptiveToPrivRed` against `privRealGame (voleAct w b P) .retire`. -/
private structure RealRedInv {k cap : ℕ} (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (n : ℕ) (st : AdaptiveRedState w V k cap × RealState w (voleActTypes V) cap) : Prop where
  budget : st.1.nextUid + n ≤ cap
  fresh : ∀ u : Fin cap, st.1.nextUid ≤ u.val → st.2.clients u = .idle
  bound : ∀ i u stL, st.1.slots i = some (u, stL) → u.val < st.1.nextUid
  inj : ∀ i j u st₁ st₂, st.1.slots i = some (u, st₁) → st.1.slots j = some (u, st₂) → i = j
  noPair : st.2.pair = none
  pairNe : ∀ (pid : ℕ) a b', st.1.pairs[pid]? = some (some (a, b')) → a ≠ b'
  matchClient : ∀ i u stL, st.1.slots i = some (u, stL) → RealMatch w b P stL (st.2.clients u)

private def realProj {k cap : ℕ} (w : ℕ)
    (st : AdaptiveRedState w V k cap × RealState w (voleActTypes V) cap) :
    AdaptiveRealState w (voleActTypes V) k where
  clients i :=
    match st.1.slots i with
    | none => .idle
    | some (u, .paired pk ctx _) =>
      match st.2.clients u with
      | .presenting _ _ ps => .paired pk ctx ps
      | _ => .idle
    | some (u, _) => st.2.clients u
  pairs := st.1.pairs

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_client_of_none {k cap : ℕ} {w : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap} {i : Fin k}
    (h : ρ.slots i = none) : (realProj w (ρ, st)).clients i = .idle := by
  simp [realProj, h]

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_client_of_live {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : Balance w}
    (hinv : RealRedInv w b P n (ρ, st)) (hs : ρ.slots i = some (u, .live pk ctx bal)) :
    ∃ cred, st.clients u = .live pk ctx cred ∧ cred.t + cred.x < 2 ^ w ∧
      (voleAct w b P).balance cred = bal ∧
      (realProj w (ρ, st)).clients i = .live pk ctx cred := by
  have hm := hinv.matchClient i u (.live pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | ⟨pk', ctx', cred⟩ | _ | _ <;>
    simp only [RealMatch, hu] at hm
  obtain ⟨rfl, rfl, hlt, hbal⟩ := hm
  exact ⟨cred, rfl, hlt, hbal, by simp [realProj, hs, hu]⟩

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_client_of_issuing {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {c : Balance w}
    (hinv : RealRedInv w b P n (ρ, st)) (hs : ρ.slots i = some (u, .issuing pk ctx c)) :
    ∃ ist, st.clients u = .issuing pk ctx c ist ∧
      (realProj w (ρ, st)).clients i = .issuing pk ctx c ist := by
  have hm := hinv.matchClient i u (.issuing pk ctx c) hs
  rcases hu : st.clients u with _ | ⟨pk', ctx', c', ist⟩ | _ | _ | _ <;>
    simp only [RealMatch, hu] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  exact ⟨ist, rfl, by simp [realProj, hs, hu]⟩

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_client_of_presenting {k cap : ℕ} {w : ℕ} {b : Binding}
    {P : VoleActPrims w V} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : ℕ}
    (hinv : RealRedInv w b P n (ρ, st)) (hs : ρ.slots i = some (u, .presenting pk ctx bal)) :
    ∃ ps, st.clients u = .presenting pk ctx ps ∧ ps.t' = bal ∧
      (realProj w (ρ, st)).clients i = .presenting pk ctx ps := by
  have hm := hinv.matchClient i u (.presenting pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | _ | ⟨pk', ctx', ps⟩ | _ <;>
    simp only [RealMatch, hu] at hm
  obtain ⟨rfl, rfl, hbal⟩ := hm
  exact ⟨ps, rfl, hbal, by simp [realProj, hs, hu]⟩

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_client_of_paired {k cap : ℕ} {w : ℕ} {b : Binding}
    {P : VoleActPrims w V} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : ℕ}
    (hinv : RealRedInv w b P n (ρ, st)) (hs : ρ.slots i = some (u, .paired pk ctx bal)) :
    ∃ ps, st.clients u = .presenting pk ctx ps ∧ ps.t' = bal ∧
      (realProj w (ρ, st)).clients i = .paired pk ctx ps := by
  have hm := hinv.matchClient i u (.paired pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | _ | ⟨pk', ctx', ps⟩ | _ <;>
    simp only [RealMatch, hu] at hm
  obtain ⟨rfl, rfl, hbal⟩ := hm
  exact ⟨ps, rfl, hbal, by simp [realProj, hs, hu]⟩

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem RealRedInv.dec {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {m n : ℕ} {st : AdaptiveRedState w V k cap × RealState w (voleActTypes V) cap}
    (hle : m ≤ n) (h : RealRedInv w b P n st) : RealRedInv w b P m st :=
  ⟨by have := h.budget; omega, h.fresh, h.bound, h.inj, h.noPair, h.pairNe, h.matchClient⟩

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem RealRedInv.updateOne {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap}
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) {i : Fin k} {u : Fin cap} {stL : LogicalStatus w V}
    (hsi : ρ.slots i = some (u, stL)) (ns : Option (LogicalStatus w V))
    (nc : RealClient w (voleActTypes V)) (hm : ∀ s', ns = some s' → RealMatch w b P s' nc) :
    RealRedInv w b P n
      (⟨Function.update ρ.slots i (ns.map (u, ·)), ρ.pairs, ρ.nextUid⟩,
       ⟨Function.update st.clients u nc, st.pair⟩) := by
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega, fun v hv => ?_, fun j v sL hj => ?_,
    fun j₁ j₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, hinv.pairNe, fun j v sL hj => ?_⟩
  · dsimp only at hv ⊢
    have hne : v ≠ u := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsi)
    rw [Function.update_of_ne hne]; exact hinv.fresh v hv
  · dsimp only at hj ⊢
    by_cases hji : j = i
    · subst j; rw [Function.update_self] at hj
      cases ns with
      | none => cases hj
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        rw [← hj.1]; exact hinv.bound i u _ hsi
    · rw [Function.update_of_ne hji] at hj; exact hinv.bound j v sL hj
  · dsimp only at h1 h2
    have hslot : ∀ m sL, Function.update ρ.slots i (ns.map (u, ·)) m = some (v, sL) →
        (m = i ∧ v = u) ∨ (m ≠ i ∧ ρ.slots m = some (v, sL)) := by
      intro m sL h
      by_cases hmi : m = i
      · subst hmi; rw [Function.update_self] at h
        cases ns with
        | none => cases h
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl ⟨rfl, h.1.symm⟩
      · rw [Function.update_of_ne hmi] at h; exact .inr ⟨hmi, h⟩
    rcases hslot j₁ s₁ h1 with ⟨rfl, hv⟩ | ⟨h1i, h1'⟩ <;>
    rcases hslot j₂ s₂ h2 with ⟨rfl, hv2⟩ | ⟨h2i, h2'⟩
    · rfl
    · exact absurd (hinv.inj j₂ j₁ u s₂ _ (hv ▸ h2') hsi) h2i
    · exact absurd (hinv.inj j₁ j₂ u s₁ _ (hv2 ▸ h1') hsi) h1i
    · exact hinv.inj j₁ j₂ v s₁ s₂ h1' h2'
  · dsimp only at hj ⊢
    by_cases hji : j = i
    · subst j; rw [Function.update_self] at hj
      cases ns with
      | none => cases hj
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        simpa using hm s' rfl
    · rw [Function.update_of_ne hji] at hj
      have hne : v ≠ u := fun h => hji (hinv.inj j i u sL _ (h ▸ hj) hsi)
      simpa [Function.update_of_ne hne] using hinv.matchClient j v sL hj

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_updateOne {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap}
    (hinv : RealRedInv w b P n (ρ, st)) {i : Fin k} {u : Fin cap} {stL : LogicalStatus w V}
    (hsi : ρ.slots i = some (u, stL)) (ns : Option (LogicalStatus w V))
    (nc np : RealClient w (voleActTypes V))
    (hnp : (match ns with
      | none => .idle
      | some (.paired pk ctx _) =>
        match nc with | .presenting _ _ ps => .paired pk ctx ps | _ => .idle
      | some _ => nc) = np) :
    realProj w (⟨Function.update ρ.slots i (ns.map (u, ·)), ρ.pairs, ρ.nextUid⟩,
        ⟨Function.update st.clients u nc, st.pair⟩) =
      ⟨Function.update (realProj w (ρ, st)).clients i np, ρ.pairs⟩ := by
  unfold realProj; congr 1; funext j
  by_cases hji : j = i
  · subst hji
    cases ns with
    | none => simpa using hnp
    | some s' => cases s' <;> simpa using hnp
  · simp only [Function.update_of_ne hji]
    rcases hsj : ρ.slots j with _ | ⟨u', s'⟩
    · rfl
    · have hne : u' ≠ u := fun h => hji (hinv.inj j i u s' _ (h ▸ hsj) hsi)
      cases s' <;> simp [Function.update_of_ne hne]

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem RealRedInv.updateTwo {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap}
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) {i j : Fin k} (hij : i ≠ j)
    {u₁ u₂ : Fin cap} {st₁ st₂ : LogicalStatus w V}
    (hsi : ρ.slots i = some (u₁, st₁)) (hsj : ρ.slots j = some (u₂, st₂))
    (ns₁ ns₂ : Option (LogicalStatus w V)) (nc₁ nc₂ : RealClient w (voleActTypes V))
    (ps' : List (Option (Fin k × Fin k)))
    (hps' : ∀ (pid : ℕ) a b', ps'[pid]? = some (some (a, b')) → a ≠ b')
    (hm₁ : ∀ s', ns₁ = some s' → RealMatch w b P s' nc₁)
    (hm₂ : ∀ s', ns₂ = some s' → RealMatch w b P s' nc₂) :
    RealRedInv w b P n
      (⟨Function.update (Function.update ρ.slots i (ns₁.map (u₁, ·))) j (ns₂.map (u₂, ·)),
          ps', ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients u₁ nc₁) u₂ nc₂, st.pair⟩) := by
  have hu12 : u₁ ≠ u₂ := fun h => hij (hinv.inj i j u₁ _ _ hsi (h ▸ hsj))
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega, fun v hv => ?_, fun m v sL hm => ?_,
    fun m₁ m₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, hps', fun m v sL hm => ?_⟩
  · dsimp only at hv ⊢
    have hv1 : v ≠ u₁ := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsi)
    have hv2 : v ≠ u₂ := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsj)
    rw [Function.update_of_ne hv2, Function.update_of_ne hv1]; exact hinv.fresh v hv
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m; rw [Function.update_self] at hm
      cases ns₂ with
      | none => cases hm
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.1]; exact hinv.bound j u₂ _ hsj
    · by_cases hmi : m = i
      · subst m; rw [Function.update_of_ne hij, Function.update_self] at hm
        cases ns₁ with
        | none => cases hm
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.1]; exact hinv.bound i u₁ _ hsi
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        exact hinv.bound m v sL hm
  · dsimp only at h1 h2
    have hslot : ∀ m sL,
        Function.update (Function.update ρ.slots i (ns₁.map (u₁, ·))) j (ns₂.map (u₂, ·)) m =
          some (v, sL) →
        (m = j ∧ v = u₂) ∨ (m = i ∧ v = u₁) ∨ (m ≠ i ∧ m ≠ j ∧ ρ.slots m = some (v, sL)) := by
      intro m sL h
      by_cases hmj : m = j
      · subst hmj; rw [Function.update_self] at h
        cases ns₂ with
        | none => cases h
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl ⟨rfl, h.1.symm⟩
      · by_cases hmi : m = i
        · subst hmi; rw [Function.update_of_ne hij, Function.update_self] at h
          cases ns₁ with
          | none => cases h
          | some s' =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            exact .inr (.inl ⟨rfl, h.1.symm⟩)
        · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at h
          exact .inr (.inr ⟨hmi, hmj, h⟩)
    rcases hslot m₁ s₁ h1 with ⟨hm1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨h1i, h1j, h1'⟩ <;>
    rcases hslot m₂ s₂ h2 with ⟨hm2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨h2i, h2j, h2'⟩
    · exact hm1.trans hm2.symm
    · exact absurd (hv2.symm.trans hv1) hu12
    · exact absurd (hinv.inj m₂ j u₂ s₂ _ (hv1 ▸ h2') hsj) h2j
    · exact absurd (hv1.symm.trans hv2) hu12
    · exact hm1.trans hm2.symm
    · exact absurd (hinv.inj m₂ i u₁ s₂ _ (hv1 ▸ h2') hsi) h2i
    · exact absurd (hinv.inj m₁ j u₂ s₁ _ (hv2 ▸ h1') hsj) h1j
    · exact absurd (hinv.inj m₁ i u₁ s₁ _ (hv2 ▸ h1') hsi) h1i
    · exact hinv.inj m₁ m₂ v s₁ s₂ h1' h2'
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m; rw [Function.update_self] at hm
      cases ns₂ with
      | none => cases hm
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm; simpa using hm₂ s' rfl
    · by_cases hmi : m = i
      · subst m; rw [Function.update_of_ne hij, Function.update_self] at hm
        cases ns₁ with
        | none => cases hm
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm; simpa [Function.update_of_ne hu12] using hm₁ s' rfl
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        have hv1 : v ≠ u₁ := fun h => hmi (hinv.inj m i u₁ sL _ (h ▸ hm) hsi)
        have hv2 : v ≠ u₂ := fun h => hmj (hinv.inj m j u₂ sL _ (h ▸ hm) hsj)
        simpa [Function.update_of_ne hv2, Function.update_of_ne hv1] using
          hinv.matchClient m v sL hm

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem realProj_updateTwo {k cap : ℕ} {w : ℕ} {b : Binding} {P : VoleActPrims w V}
    {n : ℕ} {ρ : AdaptiveRedState w V k cap} {st : RealState w (voleActTypes V) cap}
    (hinv : RealRedInv w b P n (ρ, st)) {i j : Fin k} (hij : i ≠ j)
    {u₁ u₂ : Fin cap} {st₁ st₂ : LogicalStatus w V}
    (hsi : ρ.slots i = some (u₁, st₁)) (hsj : ρ.slots j = some (u₂, st₂))
    (ns₁ ns₂ : Option (LogicalStatus w V)) (nc₁ nc₂ np₁ np₂ : RealClient w (voleActTypes V))
    (ps' : List (Option (Fin k × Fin k)))
    (hnp₁ : (match ns₁ with
      | none => .idle
      | some (.paired pk ctx _) =>
        match nc₁ with | .presenting _ _ ps => .paired pk ctx ps | _ => .idle
      | some _ => nc₁) = np₁)
    (hnp₂ : (match ns₂ with
      | none => .idle
      | some (.paired pk ctx _) =>
        match nc₂ with | .presenting _ _ ps => .paired pk ctx ps | _ => .idle
      | some _ => nc₂) = np₂) :
    realProj w
      (⟨Function.update (Function.update ρ.slots i (ns₁.map (u₁, ·))) j (ns₂.map (u₂, ·)),
          ps', ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients u₁ nc₁) u₂ nc₂, st.pair⟩) =
      ⟨Function.update (Function.update (realProj w (ρ, st)).clients i np₁) j np₂, ps'⟩ := by
  have hu12 : u₁ ≠ u₂ := fun h => hij (hinv.inj i j u₁ _ _ hsi (h ▸ hsj))
  unfold realProj; congr 1; funext m
  by_cases hmj : m = j
  · subst hmj
    cases ns₂ with
    | none => simpa using hnp₂
    | some s' => cases s' <;> simpa using hnp₂
  · by_cases hmi : m = i
    · subst hmi
      cases ns₁ with
      | none => simpa [hij] using hnp₁
      | some s' => cases s' <;> simpa [hij, Function.update_of_ne hu12] using hnp₁
    · simp only [Function.update_of_ne hmj, Function.update_of_ne hmi]
      rcases hsm : ρ.slots m with _ | ⟨u', s'⟩
      · rfl
      · have hv1 : u' ≠ u₁ := fun h => hmi (hinv.inj m i u₁ s' _ (h ▸ hsm) hsi)
        have hv2 : u' ≠ u₂ := fun h => hmj (hinv.inj m j u₂ s' _ (h ▸ hsm) hsj)
        cases s' <;> simp [Function.update_of_ne hv2, Function.update_of_ne hv1]

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem voleAct_finalizeUpdate_ok (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx) (ps : VPresState V)
    (u : Option ((voleActTypes V).Upd)) :
    match realFinalize (voleAct w b P).toActScheme pp pk ctx ps u, u with
    | .live pk' ctx' cred, some v =>
      pk' = pk ∧ ctx' = ctx ∧ cred.t + cred.x < 2 ^ w ∧
        ps.t' + v.1 < 2 ^ w ∧ ((voleAct w b P).balance cred).val = ps.t' + v.1
    | .idle, _ => True
    | _, _ => False := by
  cases u with
  | none => trivial
  | some v =>
    simp only [realFinalize, voleAct]
    by_cases hlt : ps.t' + v.1 < 2 ^ w
    · simp only [hlt, ↓reduceDIte]
      by_cases hv : P.sig.verify pk
          (tagMsg b ps.com' v.2.1 false ctx ⟨v.1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt⟩)
          v.2.2 = true
      · simp [hv, hlt]
      · simp [hv]
    · simp [hlt]


private theorem red_game_oracle_run {Q₁ Q₂ σ₁ σ₂ Pub₁ Pub₂ α β : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (R : Reduction spec₁ spec₂ σ₁ Pub₁ Pub₂ α β) (G : OracleGame spec₂ σ₂ Pub₂ β)
    (q : Q₁) (ρ : σ₁) (s : σ₂) :
    ((R.game G).oracle q).run (ρ, s) =
      (fun x => (x.1.1, (x.1.2, x.2))) <$> (((R.handler q ρ).runState G.oracle).run s) := rfl

private theorem oracleGame_oracle_run {Q σ Pub Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub Out) (q : Q) (s : σ) :
    (G.oracle q).run s = G.oracle q s := rfl

private theorem runState_query_bind_eq {Q σ β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.query q >>= f).runState O).run s) =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

private theorem runState_pure_eq {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    (((pure a : ProbOracleComp spec α).runState O).run s) = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

omit [Inhabited V.Opn] in
private theorem real_step_issue (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (i : Fin k) (pk : V.SPK) (ctx : V.Ctx) (c : Balance w)
    (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.issue i pk ctx c)).run (ρ, st))).map (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.issue i pk ctx c)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.issue i pk ctx c)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  have hbudget := hinv.budget; dsimp only at hbudget
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · have hlt : ρ.nextUid < q := by omega
    let uNew : Fin q := ⟨ρ.nextUid, hlt⟩
    have hfr : st.clients ⟨ρ.nextUid, hlt⟩ = .idle := hinv.fresh ⟨ρ.nextUid, hlt⟩ le_rfl
    have hpi : (realProj w (ρ, st)).clients i = .idle := realProj_client_of_none hsi
    simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      hlt, ↓reduceDIte, runState_query_bind_eq, runState_pure_eq, privRealOracle, hfr, hpi,
      adaptivePrivRealOracle, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map, id_eq, id_eq]
    refine ⟨congrArg (PMF.bind _) (funext fun p =>
      congrArg (fun s => PMF.pure (some p.2, s)) ?_), fun z hz => ?_⟩
    · unfold realProj; congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp []
      · simp only [Function.update_of_ne hji]
        rcases hsj : ρ.slots j with _ | ⟨u', s'⟩
        · rfl
        · have hne : u' ≠ uNew := fun heq => by
            have := hinv.bound j u' s' hsj; rw [heq] at this; exact Nat.lt_irrefl _ this
          cases s' <;> simp [uNew, Function.update_of_ne hne]
    · supp_cases hz with ⟨⟨ist, req⟩, -, rfl⟩
      refine ⟨by dsimp only; omega, fun v hv => ?_, fun j v sL hj => ?_,
        fun j₁ j₂ v s₁ s₂ h1 h2 => ?_,
        hinv.noPair, hinv.pairNe, fun j v sL hj => ?_⟩
      · dsimp only at hv ⊢
        have hne : v ≠ uNew := fun h => by subst h; simp [uNew] at hv
        rw [Function.update_of_ne hne]; exact hinv.fresh v (Nat.le_of_succ_le hv)
      · dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact Nat.lt_succ_self _
        · rw [Function.update_of_ne hji] at hj; exact Nat.lt_succ_of_lt (hinv.bound j v sL hj)
      · dsimp only at h1 h2
        by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
        · exact hj1.trans hj2.symm
        · subst hj1; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h1
          rw [Function.update_of_ne hj2] at h2
          have := hinv.bound j₂ v s₂ h2; rw [← h1.1] at this; exact absurd this (Nat.lt_irrefl _)
        · subst hj2; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h2
          rw [Function.update_of_ne hj1] at h1
          have := hinv.bound j₁ v s₁ h1; rw [← h2.1] at this; exact absurd this (Nat.lt_irrefl _)
        · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
          exact hinv.inj j₁ j₂ v s₁ s₂ h1 h2
      · dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; simp [RealMatch]
        · rw [Function.update_of_ne hji] at hj
          have hne : v ≠ uNew := fun heq => by
            have := hinv.bound j v sL hj; rw [heq] at this; exact Nat.lt_irrefl _ this
          dsimp only [uNew] at hne
          simpa [Function.update_of_ne hne] using hinv.matchClient j v sL hj
  · have hnotidle : (realProj w (ρ, st)).clients i ≠ .idle := by
      cases stL with
      | issuing => obtain ⟨_, _, hp⟩ := realProj_client_of_issuing hinv hsi; simp [hp]
      | live => obtain ⟨_, _, _, _, hp⟩ := realProj_client_of_live hinv hsi; simp [hp]
      | presenting => obtain ⟨_, _, _, hp⟩ := realProj_client_of_presenting hinv hsi; simp [hp]
      | paired => obtain ⟨_, _, _, hp⟩ := realProj_client_of_paired hinv hsi; simp [hp]
    simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map,
      adaptivePrivRealOracle, PMF.mem_support_pure_iff]
    refine ⟨?_, fun z hz => by subst hz; exact hinv.dec (Nat.le_succ n)⟩
    rcases hci : (realProj w (ρ, st)).clients i with _ | _ | _ | _ | _
    · exact absurd hci hnotidle
    all_goals simp []

omit [Inhabited V.Opn] in
private theorem real_step_issueDone (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (i : Fin k) (resp : V.Salt × V.Sg)
    (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.issueDone i resp)).run (ρ, st))).map (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.issueDone i resp)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.issueDone i resp)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      realProj_client_of_none hsi, adaptivePrivRealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | issuing pk ctx c =>
      obtain ⟨ist, hu, hpi⟩ := realProj_client_of_issuing hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
        runState_query_bind_eq,
        privRealOracle, hu, adaptivePrivRealOracle, hpi]
      cases hfin : (voleAct w b P).finalizeIssue pp pk ctx c ist resp with
      | none =>
        simp only [ProbComp.eval_pure, pure_bind, Bool.false_eq_true, ↓reduceIte,
          runState_pure_eq, map_pure, PMF.pure_map,
          PMF.mem_support_pure_iff]
        refine ⟨congrArg PMF.pure (Prod.ext rfl (realProj_updateOne hinv hsi none .idle .idle rfl)),
          fun z hz => ?_⟩
        subst hz
        exact hinv.updateOne hsi none .idle (fun _ h => by cases h)
      | some cred =>
        have hlt_cred : cred.t + cred.x < 2 ^ w := by
          simp only [voleAct] at hfin; split at hfin <;> cases hfin; simp
        by_cases hbal : (voleAct w b P).balance cred = c
        · simp only [hbal, ↓reduceIte, pure_bind, runState_pure_eq,
            map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl
              (realProj_updateOne hinv hsi (some (.live pk ctx c)) (.live pk ctx cred)
                (.live pk ctx cred) rfl)),
            fun z hz => ?_⟩
          subst hz
          exact hinv.updateOne hsi (some (.live pk ctx c)) (.live pk ctx cred) fun _ h => by
            cases h; exact ⟨rfl, rfl, hlt_cred, hbal⟩
        · simp only [hbal, ↓reduceIte, pure_bind, Bool.false_eq_true,
            runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl
              (realProj_updateOne hinv hsi none .idle .idle rfl)),
            fun z hz => ?_⟩
          subst hz
          exact hinv.updateOne hsi none .idle (fun _ h => by cases h)
    | live =>
      obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | presenting =>
      obtain ⟨_, _, _, hpi⟩ := realProj_client_of_presenting hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, _, hpi⟩ := realProj_client_of_paired hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem real_step_present (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (i : Fin k) (chal : V.Chal) (s : ℕ)
    (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.present i chal s)).run (ρ, st))).map (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.present i chal s)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.present i chal s)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      realProj_client_of_none hsi, adaptivePrivRealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | live pk ctx bal =>
      obtain ⟨cred, hu, hlt, hbal, hpi⟩ := realProj_client_of_live hinv hsi
      by_cases hsle : s ≤ bal.val
      · have hsle' : s ≤ ((voleAct w b P).balance cred).val := by rwa [hbal]
        have htx : cred.t + cred.x = bal.val := by
          have hb := congrArg Fin.val hbal; simpa [voleAct, hlt] using hb
        simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
          hsi, hsle, ↓reduceIte, runState_query_bind_eq, privRealOracle, hu, hsle',
          adaptivePrivRealOracle, hpi, bind_assoc, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine ⟨Probability.PMF.bind_congr_on_support _ _ _ fun o ho => ?_, fun z hz => ?_⟩
        · cases o with
          | none =>
            simp only [ProbComp.eval_pure, PMF.pure_bind, runState_pure_eq, map_pure, PMF.pure_map]
            exact congrArg PMF.pure (Prod.ext rfl
              (realProj_updateOne hinv hsi none .idle .idle rfl))
          | some psp =>
            simp only [ProbComp.eval_pure, PMF.pure_bind, runState_pure_eq, map_pure, PMF.pure_map]
            exact congrArg PMF.pure (Prod.ext rfl
              (realProj_updateOne hinv hsi (some (.presenting pk ctx (bal.val - s)))
                (.presenting pk ctx psp.1) (.presenting pk ctx psp.1) rfl))
        · supp_cases hz with ⟨o, ho, hz⟩
          cases o with
          | none =>
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left,
              runState_pure_eq] at hz
            subst hz; exact hinv.updateOne hsi none .idle (fun _ h => by cases h)
          | some psp =>
            have ht' : psp.1.t' = bal.val - s := by
              simp only [voleAct] at ho
              split at ho
              · supp_cases ho with ⟨_, _, -, _, -, hEq⟩; cases hEq; exact congrArg (· - s) htx
              · supp_cases ho
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left,
              runState_pure_eq] at hz
            subst hz
            exact hinv.updateOne hsi (some (.presenting pk ctx (bal.val - s)))
              (.presenting pk ctx psp.1) fun _ h => by cases h; exact ⟨rfl, rfl, ht'⟩
      · have hsle' : ¬ s ≤ ((voleAct w b P).balance cred).val := by rwa [hbal]
        simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsle,
          hsle', hpi, adaptivePrivRealOracle, ↓reduceIte, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          PMF.mem_support_pure_iff, forall_eq]
        exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | issuing =>
      obtain ⟨_, _, hpi⟩ := realProj_client_of_issuing hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | presenting =>
      obtain ⟨_, _, _, hpi⟩ := realProj_client_of_presenting hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, _, hpi⟩ := realProj_client_of_paired hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem real_step_update (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (i : Fin k) (upd : Option ((voleActTypes V).Upd))
    (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.update i upd)).run (ρ, st))).map (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.update i upd)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.update i upd)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      realProj_client_of_none hsi, adaptivePrivRealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | presenting pk ctx bal =>
      obtain ⟨ps, hu, ht', hpi⟩ := realProj_client_of_presenting hinv hsi
      have hfin := voleAct_finalizeUpdate_ok w b P pp pk ctx ps upd
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
        runState_query_bind_eq,
        privRealOracle, hu, adaptivePrivRealOracle, hpi, pure_bind]
      cases upd with
      | none =>
        simp only [realFinalize, RealClient.isLive, runState_pure_eq,
          map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
        refine ⟨congrArg PMF.pure (Prod.ext rfl (realProj_updateOne hinv hsi none .idle .idle rfl)),
          fun z hz => by subst hz; exact hinv.updateOne hsi none .idle (fun _ h => by cases h)⟩
      | some v₀ =>
        rcases hcl : realFinalize (voleAct w b P).toActScheme pp pk ctx ps (some v₀) with
          _ | _ | ⟨pk', ctx', cred'⟩ | _ | _ <;> simp only [hcl] at hfin
        · simp only [RealClient.isLive, Bool.false_eq_true, false_and, ↓reduceDIte,
            runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl
              (realProj_updateOne hinv hsi none .idle .idle rfl)),
            fun z hz => by subst hz; exact hinv.updateOne hsi none .idle (fun _ h => by cases h)⟩
        · obtain ⟨hpk', hctx', hlt', hblt, hbeq⟩ := hfin
          subst pk'; subst ctx'
          rw [ht'] at hblt hbeq
          simp only [RealClient.isLive, hblt, and_self, ↓reduceDIte, runState_pure_eq,
            map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl (realProj_updateOne hinv hsi
              (some (.live pk ctx ⟨bal + v₀.1, hblt⟩)) (.live pk ctx cred')
              (.live pk ctx cred') rfl)),
            fun z hz => ?_⟩
          subst hz
          exact hinv.updateOne hsi (some (.live pk ctx ⟨bal + v₀.1, hblt⟩)) (.live pk ctx cred')
            fun _ h => by cases h; exact ⟨rfl, rfl, hlt', Fin.ext hbeq⟩
    | issuing =>
      obtain ⟨_, _, hpi⟩ := realProj_client_of_issuing hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | live =>
      obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, _, hpi⟩ := realProj_client_of_paired hinv hsi
      simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivRealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem real_step_presentPair (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) {k q n : ℕ} (pp : V.CK × V.CRS) (i j : Fin k) (chal₁ chal₂ : V.Chal)
    (s : ℕ) (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.presentPair i j chal₁ chal₂ s)).run (ρ, st))).map
        (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.presentPair i j chal₁ chal₂ s)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.presentPair i j chal₁ chal₂ s)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u₁, st₁⟩
  · simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
   realProj_client_of_none hsi, adaptivePrivRealOracle, runState_pure_eq, map_pure,
   ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · rcases st₁ with ⟨pk, ctx, c⟩ | ⟨pk, ctx, bal₁⟩ | ⟨pk, ctx, bal₁⟩ | ⟨pk, ctx, bal₁⟩
    · obtain ⟨_, _, hpi⟩ := realProj_client_of_issuing hinv hsi
      simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
        hsi, hpi, adaptivePrivRealOracle, runState_pure_eq, map_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · rcases hsj : ρ.slots j with _ | ⟨u₂, st₂⟩
      · obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
        simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
          hsi, hsj, hpi, realProj_client_of_none hsj, adaptivePrivRealOracle, runState_pure_eq,
          map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
          forall_eq]
        exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
      · rcases st₂ with ⟨pk', ctx', c'⟩ | ⟨pk', ctx', bal₂⟩ | ⟨pk', ctx', bal₂⟩ |
            ⟨pk', ctx', bal₂⟩
        · obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
          obtain ⟨_, _, hpj⟩ := realProj_client_of_issuing hinv hsj
          simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
            hsi, hsj, hpi, hpj, adaptivePrivRealOracle, runState_pure_eq, map_pure,
            ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
            forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨cred₁, hu₁, hlt₁, hbal₁, hpi⟩ := realProj_client_of_live hinv hsi
          obtain ⟨cred₂, hu₂, hlt₂, hbal₂, hpj⟩ := realProj_client_of_live hinv hsj
          by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal₁.val ∧ s ≤ bal₂.val
          · obtain ⟨hij, rfl, rfl, hs1, hs2⟩ := hg
            have hu12 : u₁ ≠ u₂ := fun heq => hij (hinv.inj i j u₁ _ _ hsi (heq ▸ hsj))
            have htx₁ : cred₁.t + cred₁.x = bal₁.val := by
              have hb := congrArg Fin.val hbal₁; simpa [voleAct, hlt₁] using hb
            have htx₂ : cred₂.t + cred₂.x = bal₂.val := by
              have hb := congrArg Fin.val hbal₂; simpa [voleAct, hlt₂] using hb
            have hs1' : s ≤ ((voleAct w b P).balance cred₁).val := by rwa [hbal₁]
            have hs2' : s ≤ ((voleAct w b P).balance cred₂).val := by rwa [hbal₂]
            have hcl2 : ∀ v : RealClient w (voleActTypes V),
                Function.update st.clients u₁ v u₂ = .live pk ctx cred₂ := fun _ => by
              rw [Function.update_of_ne hu12.symm, hu₂]
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hsi, hsj, hij, hs1, hs2, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte, runState_query_bind_eq, privRealOracle, hu₁, hs1',
              adaptivePrivRealOracle, hpi, hpj, hs2', bind_assoc, map_bind, ProbComp.eval_bind,
              PMF.map_bind]
            refine ⟨Probability.PMF.bind_congr_on_support _ _ _ fun o₁ ho₁ => ?_, fun z hz => ?_⟩
            · cases o₁ with
              | none =>
                simp only [ProbComp.eval_pure, PMF.pure_bind, hcl2, hs2', ↓reduceIte,
                  ProbComp.eval_bind, PMF.bind_bind]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun o₂ _ => ?_
                cases o₂ <;>
                · simp only [ProbComp.eval_pure, PMF.pure_bind, runState_pure_eq, map_pure,
                    PMF.pure_map, Prod.map, id_eq]
                  refine congrArg (fun s => PMF.pure (none, s)) ?_
                  rw [show (realProj w (ρ, st)).pairs = ρ.pairs from rfl]
                  simpa [Option.map] using
                    realProj_updateTwo hinv hij hsi hsj none none _ _ .idle .idle ρ.pairs rfl rfl
              | some psp₁ =>
                simp only [ProbComp.eval_pure, PMF.pure_bind, hcl2, hs2', ↓reduceIte,
                  ProbComp.eval_bind, PMF.bind_bind]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun o₂ _ => ?_
                cases o₂ with
                | none =>
                  simp only [ProbComp.eval_pure, PMF.pure_bind, runState_pure_eq, map_pure,
                    PMF.pure_map, Prod.map, id_eq]
                  refine congrArg (fun s => PMF.pure (none, s)) ?_
                  rw [show (realProj w (ρ, st)).pairs = ρ.pairs from rfl]
                  simpa [Option.map] using
                    realProj_updateTwo hinv hij hsi hsj none none _ _ .idle .idle ρ.pairs rfl rfl
                | some psp₂ =>
                  by_cases hret : rule = .retire
                  · simp only [hret, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
                      runState_pure_eq, map_pure, PMF.pure_map, Prod.map, id_eq]
                    refine congrArg (fun s =>
                      PMF.pure (some (ρ.pairs.length, psp₁.2, psp₂.2), s)) ?_
                    rw [show (realProj w (ρ, st)).pairs = ρ.pairs from rfl]
                    simpa [Option.map] using
                      realProj_updateTwo hinv hij hsi hsj none none _ _ .idle .idle
                        (ρ.pairs ++ [none]) rfl rfl
                  · simp only [hret, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
                      runState_pure_eq, map_pure, PMF.pure_map, Prod.map, id_eq]
                    exact congrArg PMF.pure (Prod.ext rfl (realProj_updateTwo hinv hij hsi hsj
                      (some (.paired pk ctx (bal₁.val - s))) (some (.paired pk ctx (bal₂.val - s)))
                      (.presenting pk ctx psp₁.1) (.presenting pk ctx psp₂.1)
                      (.paired pk ctx psp₁.1) (.paired pk ctx psp₂.1) _ rfl rfl))
            · supp_cases hz with ⟨o₁, ho₁, hz⟩
              cases o₁ with
              | none =>
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left, hcl2,
                  hs2', ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
                rcases hz with ⟨_, ⟨o₂, -, ha⟩, hz⟩
                cases o₂ <;>
                · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha; subst ha
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left,
                    runState_pure_eq] at hz
                  subst hz
                  simpa [Option.map] using
                    hinv.updateTwo hij hsi hsj none none _ _ ρ.pairs hinv.pairNe
                      (fun _ h => by cases h) (fun _ h => by cases h)
              | some psp₁ =>
                have ht1' : psp₁.1.t' = bal₁.val - s := by
                  simp only [voleAct] at ho₁; split at ho₁
                  · supp_cases ho₁ with ⟨_, _, -, _, -, hEq⟩; cases hEq; exact congrArg (· - s) htx₁
                  · supp_cases ho₁
                simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left, hcl2,
                  hs2', ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
                rcases hz with ⟨_, ⟨o₂, ho₂, ha⟩, hz⟩
                cases o₂ with
                | none =>
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha; subst ha
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, exists_eq_left,
                    runState_pure_eq] at hz
                  subst hz
                  simpa [Option.map] using
                    hinv.updateTwo hij hsi hsj none none _ _ ρ.pairs hinv.pairNe
                      (fun _ h => by cases h) (fun _ h => by cases h)
                | some psp₂ =>
                  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha; subst ha
                  have ht2' : psp₂.1.t' = bal₂.val - s := by
                    simp only [voleAct] at ho₂; split at ho₂
                    · supp_cases ho₂ with ⟨_, _, -, _, -, hEq⟩
                      cases hEq; exact congrArg (· - s) htx₂
                    · supp_cases ho₂
                  by_cases hret : rule = .retire
                  · simp only [hret, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
                      exists_eq_left, runState_pure_eq] at hz
                    subst hz
                    simpa [Option.map] using
                      hinv.updateTwo hij hsi hsj none none _ _ _
                        (pairNe_append_none hinv.pairNe)
                        (fun _ h => by cases h) (fun _ h => by cases h)
                  · simp only [hret, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
                      exists_eq_left, runState_pure_eq] at hz
                    subst hz
                    exact hinv.updateTwo hij hsi hsj
                      (some (.paired pk ctx (bal₁.val - s))) (some (.paired pk ctx (bal₂.val - s)))
                      (.presenting pk ctx psp₁.1) (.presenting pk ctx psp₂.1) _
                      (pairNe_append_some hinv.pairNe hij)
                      (fun _ h => by cases h; exact ⟨rfl, rfl, ht1'⟩)
                      (fun _ h => by cases h; exact ⟨rfl, rfl, ht2'⟩)
          · have hg' : ¬ (i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧
                s ≤ ((voleAct w b P).balance cred₁).val ∧
                s ≤ ((voleAct w b P).balance cred₂).val) := by rwa [hbal₁, hbal₂]
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hsi, hsj, hg, hg', hpi, hpj, adaptivePrivRealOracle,
              ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map,
              id_eq, PMF.mem_support_pure_iff, forall_eq]
            exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
          obtain ⟨_, _, _, hpj⟩ := realProj_client_of_presenting hinv hsj
          simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
            hsi, hsj, hpi, hpj, adaptivePrivRealOracle, runState_pure_eq, map_pure,
            ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
            forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨_, _, _, _, hpi⟩ := realProj_client_of_live hinv hsi
          obtain ⟨_, _, _, hpj⟩ := realProj_client_of_paired hinv hsj
          simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
            hsi, hsj, hpi, hpj, adaptivePrivRealOracle, runState_pure_eq, map_pure,
            ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
            forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · obtain ⟨_, _, _, hpi⟩ := realProj_client_of_presenting hinv hsi
      simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
        hsi, hpi, adaptivePrivRealOracle, runState_pure_eq, map_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · obtain ⟨_, _, _, hpi⟩ := realProj_client_of_paired hinv hsi
      simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
        hsi, hpi, adaptivePrivRealOracle, runState_pure_eq, map_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem real_step_updatePair (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) {k q n : ℕ} (pp : V.CK × V.CRS) (pid : ℕ)
    (u₁ u₂ : Option ((voleActTypes V).Upd))
    (ρ : AdaptiveRedState w V k q) (st : RealState w (voleActTypes V) q)
    (hinv : RealRedInv w b P (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privRealGame (voleAct w b P).toActScheme .retire q pp)
    let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
    (ProbComp.eval ((G₁.oracle (.updatePair pid u₁ u₂)).run (ρ, st))).map
        (Prod.map id (realProj w)) =
      ProbComp.eval ((G₂.oracle (.updatePair pid u₁ u₂)).run (realProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.updatePair pid u₁ u₂)).run (ρ, st))).support,
      RealRedInv w b P n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  have hsetInv : RealRedInv w b P n ({ ρ with pairs := ρ.pairs.set pid none }, st) :=
    ⟨by have := hinv.budget; dsimp only at this ⊢; omega, hinv.fresh, hinv.bound, hinv.inj,
      hinv.noPair,
      pairNe_set_none hinv.pairNe, hinv.matchClient⟩
  rcases hpid : ρ.pairs[pid]? with _ | _ | ⟨a, b'⟩
  · simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hpid, realProj,
      adaptivePrivRealOracle, runState_pure_eq,
      PMF.pure_map, map_pure, ProbComp.eval_pure, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · simp only [adaptivePrivRealGame, privRealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hpid, realProj,
      adaptivePrivRealOracle, runState_pure_eq,
      PMF.pure_map, map_pure, ProbComp.eval_pure, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · rcases hsa : ρ.slots a with _ | ⟨ua, sta⟩
    · have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
      simp only [adaptivePrivRealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hpp, hpid, hsa,
        realProj_client_of_none hsa, adaptivePrivRealOracle, runState_pure_eq, map_pure,
        ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
      exact ⟨rfl, hsetInv⟩
    · cases sta with
      | paired pk ctx bal₁ =>
        rcases hsb : ρ.slots b' with _ | ⟨ub, stb⟩
        · obtain ⟨_, _, _, hpa⟩ := realProj_client_of_paired hinv hsa
          have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
          simp only [adaptivePrivRealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hpp, hpid,
            hsa, hsb, hpa, realProj_client_of_none hsb, adaptivePrivRealOracle, runState_pure_eq,
            map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
            forall_eq]
          exact ⟨rfl, hsetInv⟩
        · cases stb with
          | paired pk' ctx' bal₂ =>
            obtain ⟨ps₁, hua, ht1, hpa⟩ := realProj_client_of_paired hinv hsa
            obtain ⟨ps₂, hub, ht2, hpb⟩ := realProj_client_of_paired hinv hsb
            have hab : a ≠ b' := hinv.pairNe pid a b' hpid
            have huab : ua ≠ ub := fun heq => hab (hinv.inj a b' ua _ _ hsa (heq ▸ hsb))
            have hsame : sameVoleRefund u₁ u₂ = sameRefund (voleAct w b P).toActScheme u₁ u₂ := by
              cases u₁ <;> cases u₂ <;> rfl
            let mkNext (pk₀ : V.SPK) (ctx₀ : V.Ctx) (bal₀ : ℕ) (u₀ : Option ((voleActTypes V).Upd))
                (ok : Bool) : Option (LogicalStatus w V) :=
              match u₀ with
              | some v => if h : ok = true ∧ bal₀ + v.1 < 2 ^ w then
                  some (.live pk₀ ctx₀ ⟨bal₀ + v.1, h.2⟩) else none
              | none => none
            have hmk : ∀ pk₀ ctx₀ bal₀ ps₀ u₀ (ca : RealClient w (voleActTypes V)),
                ps₀.t' = bal₀ → ca = realFinalize (voleAct w b P).toActScheme pp pk₀ ctx₀ ps₀ u₀ →
                (∀ s', mkNext pk₀ ctx₀ bal₀ u₀ ca.isLive = some s' → RealMatch w b P s' ca) ∧
                (match mkNext pk₀ ctx₀ bal₀ u₀ ca.isLive with
                  | none => .idle
                  | some (.paired p c _) =>
                    match ca with | .presenting _ _ ps => .paired p c ps | _ => .idle
                  | some _ => ca) = ca := by
              intro pk₀ ctx₀ bal₀ ps₀ u₀ ca ht₀ hca
              have hf := voleAct_finalizeUpdate_ok w b P pp pk₀ ctx₀ ps₀ u₀
              rw [← hca] at hf
              cases u₀ with
              | none =>
                rw [realFinalize] at hca; subst hca; simp [mkNext, RealClient.isLive]
              | some v =>
                rcases ca with _ | _ | ⟨pk1, ctx1, cred1⟩ | _ | _ <;> simp only at hf
                · simp [mkNext, RealClient.isLive]
                · obtain ⟨rfl, rfl, hlt', hblt, hbeq⟩ := hf
                  rw [ht₀] at hblt hbeq
                  refine ⟨fun s' hs' => ?_, by simp [mkNext, RealClient.isLive, hblt]⟩
                  simp only [mkNext, RealClient.isLive, hblt, and_self, ↓reduceDIte,
                    Option.some.injEq] at hs'
                  subst hs'; exact ⟨rfl, rfl, hlt', Fin.ext hbeq⟩
            set ca := realFinalize (voleAct w b P).toActScheme pp pk ctx ps₁ u₁ with hca
            set cb := realFinalize (voleAct w b P).toActScheme pp pk' ctx' ps₂ u₂ with hcb
            obtain ⟨hma, hpa'⟩ := hmk pk ctx bal₁ ps₁ u₁ ca ht1 rfl
            obtain ⟨hmb, hpb'⟩ := hmk pk' ctx' bal₂ ps₂ u₂ cb ht2 rfl
            have hmapA : nextPairedSlot w ua pk ctx bal₁ u₁ ca.isLive =
                (mkNext pk ctx bal₁ u₁ ca.isLive).map (ua, ·) := by
              cases u₁ with
              | none => rfl
              | some v₁ => dsimp [nextPairedSlot, mkNext]; split_ifs <;> rfl
            have hmapB : nextPairedSlot w ub pk' ctx' bal₂ u₂ cb.isLive =
                (mkNext pk' ctx' bal₂ u₂ cb.isLive).map (ub, ·) := by
              cases u₂ with
              | none => rfl
              | some v₂ => dsimp [nextPairedSlot, mkNext]; split_ifs <;> rfl
            have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
              hpp, hpid, hsa, hsb, runState_query_bind_eq, privRealOracle, hua,
              Function.update_of_ne huab.symm, hub, hsame, adaptivePrivRealOracle, hpa, hpb,
              pure_bind]
            rw [← hca, ← hcb]
            by_cases hind : rule = .individual
            · simp only [hind, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
                PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, hmapA, hmapB]
              refine ⟨congrArg (fun s => PMF.pure (ca.isLive && cb.isLive, s))
                  (realProj_updateTwo hinv hab hsa hsb _ _ ca cb ca cb
                    (ρ.pairs.set pid none) hpa' hpb'),
                fun z hz => by
                  subst hz
                  exact hinv.updateTwo hab hsa hsb _ _ ca cb (ρ.pairs.set pid none)
                    (pairNe_set_none hinv.pairNe) hma hmb⟩
            · simp only [hind, ↓reduceIte]
              by_cases hacc :
                  (ca.isLive && cb.isLive && sameRefund (voleAct w b P).toActScheme u₁ u₂) = true
              · simp only [hacc, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
                  PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, hmapA, hmapB]
                refine ⟨congrArg (fun s => PMF.pure (true, s))
                    (realProj_updateTwo hinv hab hsa hsb _ _ ca cb ca cb
                      (ρ.pairs.set pid none) hpa' hpb'),
                  fun z hz => by
                    subst hz
                    exact hinv.updateTwo hab hsa hsb _ _ ca cb (ρ.pairs.set pid none)
                      (pairNe_set_none hinv.pairNe) hma hmb⟩
              · simp only [hacc, Bool.false_eq_true, ↓reduceIte, runState_pure_eq, map_pure,
                  ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff]
                refine ⟨congrArg (fun s => PMF.pure (false, s))
                    (by
                      simpa [Option.map] using
                        realProj_updateTwo hinv hab hsa hsb none none ca cb .idle .idle
                          (ρ.pairs.set pid none) rfl rfl),
                  fun z hz => by
                    subst hz
                    simpa [Option.map] using
                      hinv.updateTwo hab hsa hsb none none ca cb (ρ.pairs.set pid none)
                        (pairNe_set_none hinv.pairNe)
                        (fun _ h => by cases h) (fun _ h => by cases h)⟩
          | issuing _ _ _ =>
            obtain ⟨_, _, _, hpa⟩ := realProj_client_of_paired hinv hsa
            obtain ⟨_, _, hpb⟩ := realProj_client_of_issuing hinv hsb
            have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hpp, hpid, hsa, hsb, adaptivePrivRealOracle, hpa, hpb,
              runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
              PMF.mem_support_pure_iff, forall_eq]
            exact ⟨rfl, hsetInv⟩
          | live _ _ _ =>
            obtain ⟨_, _, _, hpa⟩ := realProj_client_of_paired hinv hsa
            obtain ⟨_, _, _, _, hpb⟩ := realProj_client_of_live hinv hsb
            have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hpp, hpid, hsa, hsb, adaptivePrivRealOracle, hpa, hpb,
              runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
              PMF.mem_support_pure_iff, forall_eq]
            exact ⟨rfl, hsetInv⟩
          | presenting _ _ _ =>
            obtain ⟨_, _, _, hpa⟩ := realProj_client_of_paired hinv hsa
            obtain ⟨_, _, _, hpb⟩ := realProj_client_of_presenting hinv hsb
            have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
            simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hpp, hpid, hsa, hsb, adaptivePrivRealOracle, hpa, hpb,
              runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
              PMF.mem_support_pure_iff, forall_eq]
            exact ⟨rfl, hsetInv⟩
      | issuing _ _ _ =>
        obtain ⟨_, _, hpa⟩ := realProj_client_of_issuing hinv hsa
        have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
        simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
          adaptiveToPrivHandler, hpp, hpid, hsa, adaptivePrivRealOracle, hpa,
          runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          PMF.mem_support_pure_iff, forall_eq]
        exact ⟨rfl, hsetInv⟩
      | live _ _ _ =>
        obtain ⟨_, _, _, _, hpa⟩ := realProj_client_of_live hinv hsa
        have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
        simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
          adaptiveToPrivHandler, hpp, hpid, hsa, adaptivePrivRealOracle, hpa,
          runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          PMF.mem_support_pure_iff, forall_eq]
        exact ⟨rfl, hsetInv⟩
      | presenting _ _ _ =>
        obtain ⟨_, _, _, hpa⟩ := realProj_client_of_presenting hinv hsa
        have hpp : (realProj w (ρ, st)).pairs = ρ.pairs := rfl
        simp only [adaptivePrivRealGame, privRealGame, adaptiveToPrivRed,
          adaptiveToPrivHandler, hpp, hpid, hsa, adaptivePrivRealOracle, hpa,
          runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          PMF.mem_support_pure_iff, forall_eq]
        exact ⟨rfl, hsetInv⟩

omit [Inhabited V.Opn] in
private theorem eval_adaptiveReal_eq_privReal (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k q : ℕ) (pp : V.CK × V.CRS)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} (hA : (A pp).IsQueryBounded q) :
    ProbComp.eval ((adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp).run fun _ =>
        A pp) =
      ProbComp.eval ((privRealGame (voleAct w b P).toActScheme .retire q pp).run fun _ =>
        adaptiveToPrivAdv w rule k q A pp) := by
  rw [adaptiveToPrivAdv, ← Reduction.run_game]
  let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
    (privRealGame (voleAct w b P).toActScheme .retire q pp)
  let G₂ := adaptivePrivRealGame (voleAct w b P).toActScheme rule k pp
  change ProbComp.eval (G₂.run fun _ => A pp) = ProbComp.eval (G₁.run fun _ => A pp)
  rw [OracleGame.eval_run, OracleGame.eval_run]
  symm
  have hinit₁ : G₁.init = pure ((), (AdaptiveRedState.empty w V k q, ⟨fun _ => .idle, none⟩)) := by
    simp [G₁, Reduction.game, adaptiveToPrivRed, privRealGame]
  have hinit₂ : G₂.init = pure ((), ⟨fun _ => .idle, []⟩) := rfl
  simp only [OracleGame.law, hinit₁, hinit₂, ProbComp.eval_pure, PMF.pure_bind]
  have hproj0 : realProj (V := V) w (AdaptiveRedState.empty w V k q,
      (⟨fun _ => .idle, none⟩ : RealState w (voleActTypes V) q)) = ⟨fun _ => .idle, []⟩ := by
    congr 1
  rw [← hproj0]
  have hmain := eval_runWith_eq_of_bounded_represent G₁.oracle G₂.oracle (realProj w)
    (RealRedInv w b P) (fun n qry ⟨ρ, st⟩ hinv => by
      cases qry with
      | issue i pk ctx c => exact real_step_issue w b P rule pp i pk ctx c ρ st hinv
      | issueDone i resp => exact real_step_issueDone w b P rule pp i resp ρ st hinv
      | present i chal s => exact real_step_present w b P rule pp i chal s ρ st hinv
      | update i upd => exact real_step_update w b P rule pp i upd ρ st hinv
      | presentPair i j chal₁ chal₂ s =>
        exact real_step_presentPair w b P rule pp i j chal₁ chal₂ s ρ st hinv
      | updatePair pid u₁ u₂ => exact real_step_updatePair w b P rule pp pid u₁ u₂ ρ st hinv)
    (fun hle h => h.dec hle) hA (AdaptiveRedState.empty w V k q, ⟨fun _ => .idle, none⟩)
    ⟨by simp [AdaptiveRedState.empty], fun _ _ => rfl,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h,
      fun _ _ _ _ _ h => by simp [AdaptiveRedState.empty] at h, rfl,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h⟩
  exact hmain

/-! #### Ideal-world simulation for `voleAct` -/

private def IdealMatch (w : ℕ) : LogicalStatus w V → IdealClient w (voleActTypes V) → Prop
  | .issuing pk ctx c, .issuing pk' ctx' c' _ => pk = pk' ∧ ctx = ctx' ∧ c = c'
  | .live pk ctx bal, .live pk' ctx' bal' => pk = pk' ∧ ctx = ctx' ∧ bal = bal'
  | .presenting pk ctx bal, .presenting pk' ctx' bal' _ => pk = pk' ∧ ctx = ctx' ∧ bal = bal'
  | .paired pk ctx bal, .presenting pk' ctx' bal' _ => pk = pk' ∧ ctx = ctx' ∧ bal = bal'
  | _, _ => False

/-- Alignment invariant for `adaptiveToPrivRed` against `privIdealGame (voleAct w b P) .retire`. -/
private structure IdealRedInv {k cap : ℕ} (w : ℕ) (n : ℕ)
    (st : AdaptiveRedState w V k cap × IdealState w (voleActTypes V) cap) : Prop where
  budget : st.1.nextUid + n ≤ cap
  fresh : ∀ u : Fin cap, st.1.nextUid ≤ u.val → st.2.clients u = .idle
  bound : ∀ i u stL, st.1.slots i = some (u, stL) → u.val < st.1.nextUid
  inj : ∀ i j u st₁ st₂, st.1.slots i = some (u, st₁) → st.1.slots j = some (u, st₂) → i = j
  noPair : st.2.pair = none
  pairOk : ∀ (pid : ℕ) a b', st.1.pairs[pid]? = some (some (a, b')) →
    a ≠ b' ∧ (∃ ua pk ctx bal₁, st.1.slots a = some (ua, .paired pk ctx bal₁)) ∧
    (∃ ub pk' ctx' bal₂, st.1.slots b' = some (ub, .paired pk' ctx' bal₂))
  pairDisj : ∀ (pid₁ pid₂ : ℕ) a₁ b₁ a₂ b₂,
    st.1.pairs[pid₁]? = some (some (a₁, b₁)) →
    st.1.pairs[pid₂]? = some (some (a₂, b₂)) →
    pid₁ ≠ pid₂ → a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂
  matchClient : ∀ i u stL, st.1.slots i = some (u, stL) → IdealMatch w stL (st.2.clients u)

private def idealPairEntry {k cap : ℕ} (w : ℕ)
    (slots : Fin k → Option (Fin cap × LogicalStatus w V))
    (clients : Fin cap → IdealClient w (voleActTypes V)) :
    Option (Fin k × Fin k) → Option (Fin k × Fin k × VPres V × VPres V)
  | none => none
  | some (a, b) =>
    match slots a, slots b with
    | some (ua, .paired _ _ _), some (ub, .paired _ _ _) =>
      match clients ua, clients ub with
      | .presenting _ _ _ pres₁, .presenting _ _ _ pres₂ => some (a, b, pres₁, pres₂)
      | _, _ => none
    | _, _ => none

private def idealProj {k cap : ℕ} (w : ℕ)
    (st : AdaptiveRedState w V k cap × IdealState w (voleActTypes V) cap) :
    AdaptiveIdealState w (voleActTypes V) k where
  clients i :=
    match st.1.slots i with
    | none => .idle
    | some (_, .paired pk ctx bal) => .paired pk ctx bal
    | some (u, _) => st.2.clients u
  pairs := st.1.pairs.map (idealPairEntry w st.1.slots st.2.clients)

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_client_of_none {k cap : ℕ} {w : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap} {i : Fin k}
    (h : ρ.slots i = none) : (idealProj w (ρ, st)).clients i = .idle := by
  simp [idealProj, h]

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_client_of_issuing {k cap : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {c : Balance w}
    (hinv : IdealRedInv w n (ρ, st)) (hs : ρ.slots i = some (u, .issuing pk ctx c)) :
    ∃ req, st.clients u = .issuing pk ctx c req ∧
      (idealProj w (ρ, st)).clients i = .issuing pk ctx c req := by
  have hm := hinv.matchClient i u (.issuing pk ctx c) hs
  rcases hu : st.clients u with _ | ⟨pk', ctx', c', req⟩ | _ | _ | _ <;>
    simp only [IdealMatch, hu] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨req, rfl, by simp [idealProj, hs, hu]⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_client_of_live {k cap : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : Balance w}
    (hinv : IdealRedInv w n (ρ, st)) (hs : ρ.slots i = some (u, .live pk ctx bal)) :
    st.clients u = .live pk ctx bal ∧ (idealProj w (ρ, st)).clients i = .live pk ctx bal := by
  have hm := hinv.matchClient i u (.live pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | ⟨pk', ctx', bal'⟩ | _ | _ <;>
    simp only [IdealMatch, hu] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, by simp [idealProj, hs, hu]⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_client_of_presenting {k cap : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : ℕ}
    (hinv : IdealRedInv w n (ρ, st)) (hs : ρ.slots i = some (u, .presenting pk ctx bal)) :
    ∃ pres, st.clients u = .presenting pk ctx bal pres ∧
      (idealProj w (ρ, st)).clients i = .presenting pk ctx bal pres := by
  have hm := hinv.matchClient i u (.presenting pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | _ | ⟨pk', ctx', bal', pres⟩ | _ <;>
    simp only [IdealMatch, hu] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨pres, rfl, by simp [idealProj, hs, hu]⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_client_of_paired {k cap : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap} {i : Fin k}
    {u : Fin cap} {pk : V.SPK} {ctx : V.Ctx} {bal : ℕ}
    (hinv : IdealRedInv w n (ρ, st)) (hs : ρ.slots i = some (u, .paired pk ctx bal)) :
    ∃ pres, st.clients u = .presenting pk ctx bal pres ∧
      (idealProj w (ρ, st)).clients i = .paired pk ctx bal := by
  have hm := hinv.matchClient i u (.paired pk ctx bal) hs
  rcases hu : st.clients u with _ | _ | _ | ⟨pk', ctx', bal', pres⟩ | _ <;>
    simp only [IdealMatch, hu] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨pres, rfl, by simp [idealProj, hs]⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.dec {k cap : ℕ} {w m n : ℕ}
    {st : AdaptiveRedState w V k cap × IdealState w (voleActTypes V) cap}
    (hle : m ≤ n) (h : IdealRedInv w n st) : IdealRedInv w m st :=
  ⟨by have := h.budget; omega, h.fresh, h.bound, h.inj, h.noPair, h.pairOk, h.pairDisj,
    h.matchClient⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.not_in_pairs {k cap : ℕ} {w n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap}
    (hinv : IdealRedInv w n (ρ, st)) {i : Fin k}
    (hnp : ∀ u pk ctx bal, ρ.slots i ≠ some (u, .paired pk ctx bal)) :
    ∀ (pid : ℕ) a b', ρ.pairs[pid]? = some (some (a, b')) → i ≠ a ∧ i ≠ b' := by
  intro pid a b' hp
  obtain ⟨_, ⟨ua, pk, ctx, bal₁, ha⟩, ⟨ub, pk', ctx', bal₂, hb⟩⟩ := hinv.pairOk pid a b' hp
  exact ⟨fun h => hnp ua pk ctx bal₁ (h ▸ ha), fun h => hnp ub pk' ctx' bal₂ (h ▸ hb)⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem map_idealPairEntry_congr {k cap : ℕ} {w : ℕ}
    {ps : List (Option (Fin k × Fin k))}
    {slots₁ slots₂ : Fin k → Option (Fin cap × LogicalStatus w V)}
    {cl₁ cl₂ : Fin cap → IdealClient w (voleActTypes V)}
    (h : ∀ (pid : ℕ) a b', ps[pid]? = some (some (a, b')) →
      idealPairEntry w slots₁ cl₁ (some (a, b')) = idealPairEntry w slots₂ cl₂ (some (a, b'))) :
    ps.map (idealPairEntry w slots₁ cl₁) = ps.map (idealPairEntry w slots₂ cl₂) := by
  refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
  simp only [List.getElem_map]
  have hidx : idx < ps.length := by simpa using h1
  cases he : ps[idx]'hidx with
  | none => rfl
  | some ab =>
    have hget : ps[idx]? = some (some ab) := by rw [List.getElem?_eq_getElem hidx, he]
    exact h idx ab.1 ab.2 hget

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.updateOne {k cap : ℕ} {w n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap}
    (hinv : IdealRedInv w (n + 1) (ρ, st)) {i : Fin k} {u : Fin cap} {stL : LogicalStatus w V}
    (hsi : ρ.slots i = some (u, stL))
    (hnp : ∀ pk ctx bal, stL ≠ .paired pk ctx bal)
    (ns : Option (LogicalStatus w V)) (nc : IdealClient w (voleActTypes V))
    (hm : ∀ s', ns = some s' → IdealMatch w s' nc) :
    IdealRedInv w n
      (⟨Function.update ρ.slots i (ns.map (u, ·)), ρ.pairs, ρ.nextUid⟩,
       ⟨Function.update st.clients u nc, st.pair⟩) := by
  have hnotin := hinv.not_in_pairs (i := i) fun u' pk ctx bal h => by
    rw [hsi] at h; cases h; exact hnp pk ctx bal rfl
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega, fun v hv => ?_, fun j v sL hj => ?_,
    fun j₁ j₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, fun pid a b' hp => ?_, hinv.pairDisj,
    fun j v sL hj => ?_⟩
  · dsimp only at hv ⊢
    have hne : v ≠ u := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsi)
    rw [Function.update_of_ne hne]; exact hinv.fresh v hv
  · dsimp only at hj ⊢
    by_cases hji : j = i
    · subst j; rw [Function.update_self] at hj
      cases ns with
      | none => cases hj
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        rw [← hj.1]; exact hinv.bound i u _ hsi
    · rw [Function.update_of_ne hji] at hj; exact hinv.bound j v sL hj
  · dsimp only at h1 h2
    have hslot : ∀ m sL, Function.update ρ.slots i (ns.map (u, ·)) m = some (v, sL) →
        (m = i ∧ v = u) ∨ (m ≠ i ∧ ρ.slots m = some (v, sL)) := by
      intro m sL h
      by_cases hmi : m = i
      · subst hmi; rw [Function.update_self] at h
        cases ns with
        | none => cases h
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl ⟨rfl, h.1.symm⟩
      · rw [Function.update_of_ne hmi] at h; exact .inr ⟨hmi, h⟩
    rcases hslot j₁ s₁ h1 with ⟨rfl, hv1⟩ | ⟨h1i, h1'⟩ <;>
    rcases hslot j₂ s₂ h2 with ⟨rfl, hv2⟩ | ⟨h2i, h2'⟩
    · rfl
    · exact absurd (hinv.inj j₂ j₁ u s₂ _ (hv1 ▸ h2') hsi) h2i
    · exact absurd (hinv.inj j₁ j₂ u s₁ _ (hv2 ▸ h1') hsi) h1i
    · exact hinv.inj j₁ j₂ v s₁ s₂ h1' h2'
  · dsimp only at hp ⊢
    obtain ⟨hab, ha, hb⟩ := hinv.pairOk pid a b' hp
    obtain ⟨hia, hib⟩ := hnotin pid a b' hp
    exact ⟨hab, by simpa [Function.update_of_ne hia.symm] using ha,
      by simpa [Function.update_of_ne hib.symm] using hb⟩
  · dsimp only at hj ⊢
    by_cases hji : j = i
    · subst j; rw [Function.update_self] at hj
      cases ns with
      | none => cases hj
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; simpa using hm s' rfl
    · rw [Function.update_of_ne hji] at hj
      have hne : v ≠ u := fun h => hji (hinv.inj j i u sL _ (h ▸ hj) hsi)
      simpa [Function.update_of_ne hne] using hinv.matchClient j v sL hj

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_updateOne {k cap : ℕ} {w n : ℕ}
    {ρ : AdaptiveRedState w V k cap} {st : IdealState w (voleActTypes V) cap}
    (hinv : IdealRedInv w n (ρ, st)) {i : Fin k} {u : Fin cap} {stL : LogicalStatus w V}
    (hsi : ρ.slots i = some (u, stL))
    (hnp : ∀ pk ctx bal, stL ≠ .paired pk ctx bal)
    (ns : Option (LogicalStatus w V)) (nc np : IdealClient w (voleActTypes V))
    (hnp' : (match ns with
      | none => .idle
      | some (.paired pk ctx bal) => .paired pk ctx bal
      | some _ => nc) = np) :
    idealProj w (⟨Function.update ρ.slots i (ns.map (u, ·)), ρ.pairs, ρ.nextUid⟩,
        ⟨Function.update st.clients u nc, st.pair⟩) =
      ⟨Function.update (idealProj w (ρ, st)).clients i np, (idealProj w (ρ, st)).pairs⟩ := by
  have hnotin := hinv.not_in_pairs (i := i) fun u' pk ctx bal h => by
    rw [hsi] at h; cases h; exact hnp pk ctx bal rfl
  unfold idealProj; congr 1
  · funext j
    by_cases hji : j = i
    · subst hji
      cases ns with
      | none => simpa using hnp'
      | some s' => cases s' <;> simpa using hnp'
    · simp only [Function.update_of_ne hji]
      rcases hsj : ρ.slots j with _ | ⟨u', s'⟩
      · rfl
      · have hne : u' ≠ u := fun h => hji (hinv.inj j i u s' _ (h ▸ hsj) hsi)
        cases s' <;> simp [Function.update_of_ne hne]
  · refine map_idealPairEntry_congr fun pid a b' hp => ?_
    dsimp only at hp
    obtain ⟨hia, hib⟩ := hnotin pid a b' hp
    obtain ⟨_, ⟨ua, pk, ctx, bal₁, ha⟩, ⟨ub, pk', ctx', bal₂, hb⟩⟩ := hinv.pairOk pid a b' hp
    dsimp only at ha hb
    have hua : ua ≠ u := fun h => hia.symm (hinv.inj a i u _ _ (h ▸ ha) hsi)
    have hub : ub ≠ u := fun h => hib.symm (hinv.inj b' i u _ _ (h ▸ hb) hsi)
    simp [idealPairEntry, Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, ha, hb,
      Function.update_of_ne hua, Function.update_of_ne hub]

omit [Inhabited V.Opn] in
private theorem ideal_step_issue (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (i : Fin k) (pk : V.SPK) (ctx : V.Ctx)
    (c : Balance w) (ρ : AdaptiveRedState w V k q) (st : IdealState w (voleActTypes V) q)
    (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.issue i pk ctx c)).run (ρ, st))).map (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.issue i pk ctx c)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.issue i pk ctx c)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  have hbudget := hinv.budget; dsimp only at hbudget
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · have hlt : ρ.nextUid < q := by omega
    let uNew : Fin q := ⟨ρ.nextUid, hlt⟩
    have hfr : st.clients ⟨ρ.nextUid, hlt⟩ = .idle := hinv.fresh ⟨ρ.nextUid, hlt⟩ le_rfl
    have hpi : (idealProj w (ρ, st)).clients i = .idle := idealProj_client_of_none hsi
    have hnotin := hinv.not_in_pairs (i := i) fun _ _ _ _ h => by rw [hsi] at h; cases h
    simp only [adaptivePrivIdealGame, privIdealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      hlt, ↓reduceDIte, runState_query_bind_eq, runState_pure_eq, privIdealOracle, hfr, hpi,
      adaptivePrivIdealOracle, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map, id_eq, id_eq]
    refine ⟨congrArg (PMF.bind _) (funext fun req =>
      congrArg (fun s => PMF.pure (some req, s)) ?_), fun z hz => ?_⟩
    · unfold idealProj; congr 1
      · funext j
        by_cases hji : j = i
        · subst hji; simp []
        · simp only [Function.update_of_ne hji]
          rcases hsj : ρ.slots j with _ | ⟨u', s'⟩
          · rfl
          · have hne : u' ≠ uNew := fun heq => by
              have := hinv.bound j u' s' hsj; rw [heq] at this; exact Nat.lt_irrefl _ this
            cases s' <;> simp [uNew, Function.update_of_ne hne]
      · refine map_idealPairEntry_congr fun pid a b' hp => ?_
        obtain ⟨hia, hib⟩ := hnotin pid a b' hp
        obtain ⟨_, ⟨ua, pk', ctx', bal₁, ha⟩, ⟨ub, pk'', ctx'', bal₂, hb⟩⟩ :=
          hinv.pairOk pid a b' hp
        dsimp only at ha hb
        have hua : ua ≠ uNew := fun heq => by
          have := hinv.bound a ua _ ha; rw [heq] at this; exact Nat.lt_irrefl _ this
        have hub : ub ≠ uNew := fun heq => by
          have := hinv.bound b' ub _ hb; rw [heq] at this; exact Nat.lt_irrefl _ this
        simp [idealPairEntry, uNew, Function.update_of_ne hia.symm, Function.update_of_ne hib.symm,
          ha, hb, Function.update_of_ne hua, Function.update_of_ne hub]
    · supp_cases hz with ⟨req, -, rfl⟩
      refine ⟨by dsimp only; omega, fun v hv => ?_, fun j v sL hj => ?_,
        fun j₁ j₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, fun pid a b' hp => ?_, hinv.pairDisj,
        fun j v sL hj => ?_⟩
      · dsimp only at hv ⊢
        have hne : v ≠ uNew := fun h => by subst h; simp [uNew] at hv
        rw [Function.update_of_ne hne]; exact hinv.fresh v (Nat.le_of_succ_le hv)
      · dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact Nat.lt_succ_self _
        · rw [Function.update_of_ne hji] at hj; exact Nat.lt_succ_of_lt (hinv.bound j v sL hj)
      · dsimp only at h1 h2
        by_cases hj1 : j₁ = i <;> by_cases hj2 : j₂ = i
        · exact hj1.trans hj2.symm
        · subst hj1; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h1
          rw [Function.update_of_ne hj2] at h2
          have := hinv.bound j₂ v s₂ h2; rw [← h1.1] at this; exact absurd this (Nat.lt_irrefl _)
        · subst hj2; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h2
          rw [Function.update_of_ne hj1] at h1
          have := hinv.bound j₁ v s₁ h1; rw [← h2.1] at this; exact absurd this (Nat.lt_irrefl _)
        · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
          exact hinv.inj j₁ j₂ v s₁ s₂ h1 h2
      · obtain ⟨hab, ha, hb⟩ := hinv.pairOk pid a b' hp
        obtain ⟨hia, hib⟩ := hnotin pid a b' hp
        exact ⟨hab, by simpa [Function.update_of_ne hia.symm] using ha,
          by simpa [Function.update_of_ne hib.symm] using hb⟩
      · dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; simp [IdealMatch]
        · rw [Function.update_of_ne hji] at hj
          have hne : v ≠ uNew := fun heq => by
            have := hinv.bound j v sL hj; rw [heq] at this; exact Nat.lt_irrefl _ this
          dsimp only [uNew] at hne
          simpa [Function.update_of_ne hne] using hinv.matchClient j v sL hj
  · have hnotidle : (idealProj w (ρ, st)).clients i ≠ .idle := by
      cases stL with
      | issuing => obtain ⟨_, _, hp⟩ := idealProj_client_of_issuing hinv hsi; simp [hp]
      | live => obtain ⟨_, hp⟩ := idealProj_client_of_live hinv hsi; simp [hp]
      | presenting => obtain ⟨_, _, hp⟩ := idealProj_client_of_presenting hinv hsi; simp [hp]
      | paired => obtain ⟨_, _, hp⟩ := idealProj_client_of_paired hinv hsi; simp [hp]
    simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map,
      adaptivePrivIdealOracle, PMF.mem_support_pure_iff]
    refine ⟨?_, fun z hz => by subst hz; exact hinv.dec (Nat.le_succ n)⟩
    rcases hci : (idealProj w (ρ, st)).clients i with _ | _ | _ | _ | _
    · exact absurd hci hnotidle
    all_goals simp []

omit [Inhabited V.Opn] in
private theorem ideal_step_issueDone (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (i : Fin k) (resp : V.Salt × V.Sg)
    (ρ : AdaptiveRedState w V k q) (st : IdealState w (voleActTypes V) q)
    (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.issueDone i resp)).run (ρ, st))).map (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.issueDone i resp)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.issueDone i resp)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      idealProj_client_of_none hsi, adaptivePrivIdealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | issuing pk ctx c =>
      obtain ⟨req, hu, hpi⟩ := idealProj_client_of_issuing hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
        runState_query_bind_eq,
        privIdealOracle, hu, adaptivePrivIdealOracle, hpi]
      by_cases hv : (voleAct w b P).validIssue pp pk ctx c req resp = true
      · simp only [hv, ↓reduceIte, pure_bind, runState_pure_eq,
          map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
        refine ⟨congrArg PMF.pure (Prod.ext rfl (idealProj_updateOne hinv hsi (by simp)
            (some (.live pk ctx c)) (.live pk ctx c) (.live pk ctx c) rfl)),
          fun z hz => by
            subst hz
            exact hinv.updateOne hsi (by simp) (some (.live pk ctx c)) (.live pk ctx c)
              fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      · simp only [hv, ↓reduceIte, Bool.false_eq_true, pure_bind, runState_pure_eq,
          map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
        refine ⟨congrArg PMF.pure (Prod.ext rfl
            (idealProj_updateOne hinv hsi (by simp) none .idle .idle rfl)),
          fun z hz => by
            subst hz; exact hinv.updateOne hsi (by simp) none .idle (fun _ h => by cases h)⟩
    | live =>
      obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | presenting =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_presenting hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_paired hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem ideal_step_present (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (i : Fin k) (chal : V.Chal) (s : ℕ)
    (ρ : AdaptiveRedState w V k q) (st : IdealState w (voleActTypes V) q)
    (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.present i chal s)).run (ρ, st))).map (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.present i chal s)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.present i chal s)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      idealProj_client_of_none hsi, adaptivePrivIdealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | live pk ctx bal =>
      obtain ⟨hu, hpi⟩ := idealProj_client_of_live hinv hsi
      by_cases hsle : s ≤ bal.val
      · simp only [adaptivePrivIdealGame, privIdealGame, adaptiveToPrivRed, adaptiveToPrivHandler,
          hsi, hsle, ↓reduceIte, runState_query_bind_eq, runState_pure_eq, privIdealOracle, hu,
          adaptivePrivIdealOracle, hpi, bind_assoc, pure_bind, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        refine ⟨congrArg _ (funext fun pres => congrArg PMF.pure (Prod.ext rfl
            (idealProj_updateOne hinv hsi (by simp)
              (some (.presenting pk ctx (bal.val - s)))
              (.presenting pk ctx (bal.val - s) pres)
              (.presenting pk ctx (bal.val - s) pres) rfl))),
          fun z hz => ?_⟩
        supp_cases hz with ⟨pres, -, rfl⟩
        exact hinv.updateOne hsi (by simp) (some (.presenting pk ctx (bal.val - s)))
          (.presenting pk ctx (bal.val - s) pres) fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩
      · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsle,
          hpi, adaptivePrivIdealOracle, ↓reduceIte, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
        exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | issuing =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_issuing hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | presenting =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_presenting hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_paired hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Opn] in
private theorem ideal_step_update (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (i : Fin k) (upd : Option ((voleActTypes V).Upd))
    (ρ : AdaptiveRedState w V k q) (st : IdealState w (voleActTypes V) q)
    (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.update i upd)).run (ρ, st))).map (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.update i upd)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.update i upd)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u, stL⟩
  · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      idealProj_client_of_none hsi, adaptivePrivIdealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · cases stL with
    | presenting pk ctx bal =>
      obtain ⟨pres, hu, hpi⟩ := idealProj_client_of_presenting hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
        runState_query_bind_eq,
        privIdealOracle, hu, adaptivePrivIdealOracle, hpi, pure_bind]
      cases upd with
      | none =>
        simp only [idealFinalize, IdealClient.isLive, runState_pure_eq,
          map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
        refine ⟨congrArg PMF.pure (Prod.ext rfl
            (idealProj_updateOne hinv hsi (by simp) none .idle .idle rfl)),
          fun z hz => by
            subst hz; exact hinv.updateOne hsi (by simp) none .idle (fun _ h => by cases h)⟩
      | some v₀ =>
        simp only [idealFinalize, voleAct]
        by_cases hok : (voleAct w b P).validUpdate pp pk ctx pres v₀ = true ∧ bal + v₀.1 < 2 ^ w
        · simp only [voleAct] at hok
          simp only [hok, ↓reduceDIte, IdealClient.isLive, and_self, runState_pure_eq,
            map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl (idealProj_updateOne hinv hsi (by simp)
              (some (.live pk ctx ⟨bal + v₀.1, hok.2⟩))
              (.live pk ctx ⟨bal + v₀.1, hok.2⟩) (.live pk ctx ⟨bal + v₀.1, hok.2⟩) rfl)),
            fun z hz => by
              subst hz
              exact hinv.updateOne hsi (by simp) (some (.live pk ctx ⟨bal + v₀.1, hok.2⟩))
                (.live pk ctx ⟨bal + v₀.1, hok.2⟩) fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
        · simp only [voleAct] at hok
          simp only [hok, ↓reduceDIte, IdealClient.isLive, Bool.false_eq_true, false_and,
            runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.pure_map, PMF.mem_support_pure_iff]
          refine ⟨congrArg PMF.pure (Prod.ext rfl
              (idealProj_updateOne hinv hsi (by simp) none .idle .idle rfl)),
            fun z hz => by
              subst hz; exact hinv.updateOne hsi (by simp) none .idle (fun _ h => by cases h)⟩
    | issuing =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_issuing hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | live =>
      obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    | paired =>
      obtain ⟨_, _, hpi⟩ := idealProj_client_of_paired hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.presentPair_retire {k q : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k q} {st : IdealState w (voleActTypes V) q}
    (hinv : IdealRedInv w (n + 1) (ρ, st)) {i j : Fin k} (hij : i ≠ j)
    {u₁ u₂ : Fin q} {pk : V.SPK} {ctx : V.Ctx} {bal₁ bal₂ : Balance w}
    (hsi : ρ.slots i = some (u₁, .live pk ctx bal₁))
    (hsj : ρ.slots j = some (u₂, .live pk ctx bal₂))
    (s : ℕ) (pres₁ pres₂ : VPres V) :
    IdealRedInv w n
      (⟨Function.update (Function.update ρ.slots i none) j none, ρ.pairs ++ [none], ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients u₁ (.presenting pk ctx (bal₁.val - s) pres₁))
          u₂ (.presenting pk ctx (bal₂.val - s) pres₂), st.pair⟩) := by
  have hnoti := hinv.not_in_pairs (i := i) fun _ _ _ _ h => by rw [hsi] at h; cases h
  have hnotj := hinv.not_in_pairs (i := j) fun _ _ _ _ h => by rw [hsj] at h; cases h
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega,
    fun v hv => ?_, fun m v sL hm => ?_,
    fun m₁ m₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, fun pid a b' hp => ?_,
    fun p1 p2 a1 b1 a2 b2 h1 h2 hne => ?_, fun m v sL hm => ?_⟩
  · dsimp only at hv ⊢
    have hv1 : v ≠ u₁ := fun h => by
      subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsi)
    have hv2 : v ≠ u₂ := fun h => by
      subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsj)
    rw [Function.update_of_ne hv2, Function.update_of_ne hv1]; exact hinv.fresh v hv
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m; simp at hm
    · by_cases hmi : m = i
      · subst m; simp [hij] at hm
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        exact hinv.bound m v sL hm
  · dsimp only at h1 h2
    by_cases h1j : m₁ = j
    · subst m₁; simp at h1
    · by_cases h1i : m₁ = i
      · subst m₁; simp [hij] at h1
      · by_cases h2j : m₂ = j
        · subst m₂; simp at h2
        · by_cases h2i : m₂ = i
          · subst m₂; simp [hij] at h2
          · rw [Function.update_of_ne h1j, Function.update_of_ne h1i] at h1
            rw [Function.update_of_ne h2j, Function.update_of_ne h2i] at h2
            exact hinv.inj m₁ m₂ v s₁ s₂ h1 h2
  · rw [List.getElem?_append] at hp
    split_ifs at hp with hlt
    · obtain ⟨hab, ha, hb⟩ := hinv.pairOk pid a b' hp
      obtain ⟨hia, hib⟩ := hnoti pid a b' hp
      obtain ⟨hja, hjb⟩ := hnotj pid a b' hp
      exact ⟨hab,
        by simpa [Function.update_of_ne hja.symm,
          Function.update_of_ne hia.symm] using ha,
        by simpa [Function.update_of_ne hjb.symm,
          Function.update_of_ne hib.symm] using hb⟩
    · have : pid - ρ.pairs.length = 0 ∨ 1 ≤ pid - ρ.pairs.length := by omega
      rcases this with h0 | h1
      · simp only [h0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hp
      · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp
  · have hget : ∀ (pid : ℕ) a b', (ρ.pairs ++ [none])[pid]? = some (some (a, b')) →
        ρ.pairs[pid]? = some (some (a, b')) := by
      intro pid a b' hp; rw [List.getElem?_append] at hp
      split_ifs at hp with hlt
      · exact hp
      · have : pid - ρ.pairs.length = 0 ∨ 1 ≤ pid - ρ.pairs.length := by omega
        rcases this with h0 | h1
        · simp only [h0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hp
        · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp
    exact hinv.pairDisj p1 p2 a1 b1 a2 b2 (hget _ _ _ h1) (hget _ _ _ h2) hne
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m; simp at hm
    · by_cases hmi : m = i
      · subst m; simp [hij] at hm
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        have hv1 : v ≠ u₁ := fun h => hmi (hinv.inj m i u₁ sL _ (h ▸ hm) hsi)
        have hv2 : v ≠ u₂ := fun h => hmj (hinv.inj m j u₂ sL _ (h ▸ hm) hsj)
        simpa [Function.update_of_ne hv2, Function.update_of_ne hv1] using
          hinv.matchClient m v sL hm

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.presentPair_keep {k q : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k q} {st : IdealState w (voleActTypes V) q}
    (hinv : IdealRedInv w (n + 1) (ρ, st)) {i j : Fin k} (hij : i ≠ j)
    {u₁ u₂ : Fin q} {pk : V.SPK} {ctx : V.Ctx} {bal₁ bal₂ : Balance w}
    (hsi : ρ.slots i = some (u₁, .live pk ctx bal₁))
    (hsj : ρ.slots j = some (u₂, .live pk ctx bal₂))
    (s : ℕ) (pres₁ pres₂ : VPres V) :
    IdealRedInv w n
      (⟨Function.update
          (Function.update ρ.slots i (some (u₁, .paired pk ctx (bal₁.val - s))))
          j (some (u₂, .paired pk ctx (bal₂.val - s))),
        ρ.pairs ++ [some (i, j)], ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients u₁ (.presenting pk ctx (bal₁.val - s) pres₁))
          u₂ (.presenting pk ctx (bal₂.val - s) pres₂), st.pair⟩) := by
  have hu12 : u₁ ≠ u₂ := fun heq => hij (hinv.inj i j u₁ _ _ hsi (heq ▸ hsj))
  have hnoti := hinv.not_in_pairs (i := i) fun _ _ _ _ h => by rw [hsi] at h; cases h
  have hnotj := hinv.not_in_pairs (i := j) fun _ _ _ _ h => by rw [hsj] at h; cases h
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega,
    fun v hv => ?_, fun m v sL hm => ?_,
    fun m₁ m₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, fun pid a b' hp => ?_,
    fun p1 p2 a1 b1 a2 b2 h1 h2 hne => ?_, fun m v sL hm => ?_⟩
  · dsimp only at hv ⊢
    have hv1 : v ≠ u₁ := fun h => by
      subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsi)
    have hv2 : v ≠ u₂ := fun h => by
      subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsj)
    rw [Function.update_of_ne hv2, Function.update_of_ne hv1]; exact hinv.fresh v hv
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hm
      rw [← hm.1]; exact hinv.bound j u₂ _ hsj
    · by_cases hmi : m = i
      · subst m; simp only [Function.update_of_ne hij, Function.update_self,
          Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.1]; exact hinv.bound i u₁ _ hsi
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        exact hinv.bound m v sL hm
  · dsimp only at h1 h2
    have hslot : ∀ m sL,
        Function.update
          (Function.update ρ.slots i (some (u₁, .paired pk ctx (bal₁.val - s))))
          j (some (u₂, .paired pk ctx (bal₂.val - s))) m = some (v, sL) →
        (m = j ∧ v = u₂) ∨ (m = i ∧ v = u₁) ∨
          (m ≠ i ∧ m ≠ j ∧ ρ.slots m = some (v, sL)) := by
      intro m sL h
      by_cases hmj : m = j
      · subst m
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
        exact .inl ⟨rfl, h.1.symm⟩
      · by_cases hmi : m = i
        · subst m; simp only [Function.update_of_ne hij, Function.update_self,
            Option.some.injEq, Prod.mk.injEq] at h
          exact .inr (.inl ⟨rfl, h.1.symm⟩)
        · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at h
          exact .inr (.inr ⟨hmi, hmj, h⟩)
    rcases hslot m₁ s₁ h1 with ⟨hm1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨h1i, h1j, h1'⟩ <;>
    rcases hslot m₂ s₂ h2 with ⟨hm2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨h2i, h2j, h2'⟩
    · exact hm1.trans hm2.symm
    · exact absurd (hv1.symm.trans hv2) hu12.symm
    · exact absurd (hinv.inj m₂ j u₂ s₂ _ (hv1 ▸ h2') hsj) h2j
    · exact absurd (hv1.symm.trans hv2) hu12
    · exact hm1.trans hm2.symm
    · exact absurd (hinv.inj m₂ i u₁ s₂ _ (hv1 ▸ h2') hsi) h2i
    · exact absurd (hinv.inj m₁ j u₂ s₁ _ (hv2 ▸ h1') hsj) h1j
    · exact absurd (hinv.inj m₁ i u₁ s₁ _ (hv2 ▸ h1') hsi) h1i
    · exact hinv.inj m₁ m₂ v s₁ s₂ h1' h2'
  · rw [List.getElem?_append] at hp
    split_ifs at hp with hlt
    · obtain ⟨hab, ha, hb⟩ := hinv.pairOk pid a b' hp
      obtain ⟨hia, hib⟩ := hnoti pid a b' hp
      obtain ⟨hja, hjb⟩ := hnotj pid a b' hp
      exact ⟨hab,
        by simpa [Function.update_of_ne hja.symm,
          Function.update_of_ne hia.symm] using ha,
        by simpa [Function.update_of_ne hjb.symm,
          Function.update_of_ne hib.symm] using hb⟩
    · have : pid - ρ.pairs.length = 0 ∨ 1 ≤ pid - ρ.pairs.length := by omega
      rcases this with h0 | h1
      · simp only [h0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨hij, ⟨u₁, pk, ctx, bal₁.val - s, by simp [hij]⟩,
          ⟨u₂, pk, ctx, bal₂.val - s, by simp⟩⟩
      · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp
  · have hcase : ∀ (pid : ℕ) a b',
        (ρ.pairs ++ [some (i, j)])[pid]? = some (some (a, b')) →
        (pid < ρ.pairs.length ∧ ρ.pairs[pid]? = some (some (a, b'))) ∨
        (pid = ρ.pairs.length ∧ a = i ∧ b' = j) := by
      intro pid a b' hp; rw [List.getElem?_append] at hp
      split_ifs at hp with hlt
      · exact .inl ⟨hlt, hp⟩
      · have : pid - ρ.pairs.length = 0 ∨ 1 ≤ pid - ρ.pairs.length := by omega
        rcases this with h0 | h1
        · simp only [h0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
          exact .inr ⟨by omega, hp.1.symm, hp.2.symm⟩
        · rw [List.getElem?_eq_none (by simpa using h1)] at hp; cases hp
    rcases hcase p1 a1 b1 h1 with ⟨_, h1'⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hcase p2 a2 b2 h2 with ⟨_, h2'⟩ | ⟨h2eq, rfl, rfl⟩
    · exact hinv.pairDisj p1 p2 a1 b1 a2 b2 h1' h2' hne
    · obtain ⟨hi1, hi2⟩ := hnoti p1 a1 b1 h1'
      obtain ⟨hj1, hj2⟩ := hnotj p1 a1 b1 h1'
      exact ⟨hi1.symm, hj1.symm, hi2.symm, hj2.symm⟩
    · obtain ⟨hi1, hi2⟩ := hnoti p2 a2 b2 h2'
      obtain ⟨hj1, hj2⟩ := hnotj p2 a2 b2 h2'
      exact ⟨hi1, hi2, hj1, hj2⟩
    · exact absurd h2eq.symm hne
  · dsimp only at hm ⊢
    by_cases hmj : m = j
    · subst m
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; simp [IdealMatch]
    · by_cases hmi : m = i
      · subst m; simp only [Function.update_of_ne hij, Function.update_self,
          Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm; simp [IdealMatch, Function.update_of_ne hu12]
      · rw [Function.update_of_ne hmj, Function.update_of_ne hmi] at hm
        have hv1 : v ≠ u₁ := fun h => hmi (hinv.inj m i u₁ sL _ (h ▸ hm) hsi)
        have hv2 : v ≠ u₂ := fun h => hmj (hinv.inj m j u₂ sL _ (h ▸ hm) hsj)
        simpa [Function.update_of_ne hv2, Function.update_of_ne hv1] using
          hinv.matchClient m v sL hm

omit [Inhabited V.Opn] in
private theorem ideal_step_presentPair (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (i j : Fin k)
    (chal₁ chal₂ : V.Chal) (s : ℕ) (ρ : AdaptiveRedState w V k q)
    (st : IdealState w (voleActTypes V) q) (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.presentPair i j chal₁ chal₂ s)).run (ρ, st))).map
        (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.presentPair i j chal₁ chal₂ s)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.presentPair i j chal₁ chal₂ s)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hsi : ρ.slots i with _ | ⟨u₁, st₁⟩
  · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi,
      idealProj_client_of_none hsi, adaptivePrivIdealOracle,
      runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · rcases st₁ with ⟨pk, ctx, c⟩ | ⟨pk, ctx, bal₁⟩ | ⟨pk, ctx, bal₁⟩ | ⟨pk, ctx, bal₁⟩
    · obtain ⟨_, _, hpi⟩ := idealProj_client_of_issuing hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · rcases hsj : ρ.slots j with _ | ⟨u₂, st₂⟩
      · obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
        simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsj,
          hpi, idealProj_client_of_none hsj, adaptivePrivIdealOracle,
          runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          PMF.mem_support_pure_iff, forall_eq]
        exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
      · rcases st₂ with ⟨pk', ctx', c'⟩ | ⟨pk', ctx', bal₂⟩ | ⟨pk', ctx', bal₂⟩ |
            ⟨pk', ctx', bal₂⟩
        · obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
          obtain ⟨_, _, hpj⟩ := idealProj_client_of_issuing hinv hsj
          simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsj,
            hpi, hpj, adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            PMF.mem_support_pure_iff, forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨hu₁, hpi⟩ := idealProj_client_of_live hinv hsi
          obtain ⟨hu₂, hpj⟩ := idealProj_client_of_live hinv hsj
          by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal₁.val ∧ s ≤ bal₂.val
          · obtain ⟨hij, rfl, rfl, hs1, hs2⟩ := hg
            have hu12 : u₁ ≠ u₂ := fun heq => hij (hinv.inj i j u₁ _ _ hsi (heq ▸ hsj))
            have hnoti := hinv.not_in_pairs (i := i) fun _ _ _ _ h => by rw [hsi] at h; cases h
            have hnotj := hinv.not_in_pairs (i := j) fun _ _ _ _ h => by rw [hsj] at h; cases h
            simp only [adaptivePrivIdealGame, privIdealGame, adaptiveToPrivRed,
              adaptiveToPrivHandler, hsi, hsj, hij, hs1, hs2, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte, runState_query_bind_eq, privIdealOracle, hu₁,
              Function.update_of_ne hu12.symm, hu₂, adaptivePrivIdealOracle, hpi, hpj, bind_assoc,
              pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine ⟨congrArg _ (funext fun pres₁ => congrArg _ (funext fun pres₂ => ?_)),
              fun z hz => ?_⟩
            · by_cases hret : rule = .retire
              · have hlen : (idealProj w (ρ, st)).pairs.length = ρ.pairs.length :=
                  List.length_map _
                simp only [hret, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
                  PMF.pure_map, Prod.map, id_eq, hlen]
                refine congrArg (fun s => PMF.pure (some (ρ.pairs.length, pres₁, pres₂), s)) ?_
                unfold idealProj; congr 1
                · funext m
                  by_cases hmj : m = j
                  · subst hmj; simp []
                  · by_cases hmi : m = i
                    · subst hmi; simp [hij]
                    · simp only [Function.update_of_ne hmj, Function.update_of_ne hmi]
                      rcases hsm : ρ.slots m with _ | ⟨u', s'⟩
                      · rfl
                      · have hv1 : u' ≠ u₁ := fun h => hmi (hinv.inj m i u₁ s' _ (h ▸ hsm) hsi)
                        have hv2 : u' ≠ u₂ := fun h => hmj (hinv.inj m j u₂ s' _ (h ▸ hsm) hsj)
                        cases s' <;> simp [Function.update_of_ne hv2, Function.update_of_ne hv1]
                · simp only [List.map_append, List.map_singleton, idealPairEntry]
                  congr 1
                  refine map_idealPairEntry_congr fun pid a b' hp => ?_
                  obtain ⟨hia, hib⟩ := hnoti pid a b' hp
                  obtain ⟨hja, hjb⟩ := hnotj pid a b' hp
                  obtain ⟨_, ⟨ua, _, _, _, ha⟩, ⟨ub, _, _, _, hb⟩⟩ := hinv.pairOk pid a b' hp
                  dsimp only at ha hb
                  have ha1 : ua ≠ u₁ := fun h => hia.symm (hinv.inj a i u₁ _ _ (h ▸ ha) hsi)
                  have ha2 : ua ≠ u₂ := fun h => hja.symm (hinv.inj a j u₂ _ _ (h ▸ ha) hsj)
                  have hb1 : ub ≠ u₁ := fun h => hib.symm (hinv.inj b' i u₁ _ _ (h ▸ hb) hsi)
                  have hb2 : ub ≠ u₂ := fun h => hjb.symm (hinv.inj b' j u₂ _ _ (h ▸ hb) hsj)
                  simp [idealPairEntry, Function.update_of_ne hja.symm,
                    Function.update_of_ne hia.symm,
                    Function.update_of_ne hjb.symm, Function.update_of_ne hib.symm, ha, hb,
                    Function.update_of_ne ha2, Function.update_of_ne ha1,
                    Function.update_of_ne hb2, Function.update_of_ne hb1]
              · have hlen : (idealProj w (ρ, st)).pairs.length = ρ.pairs.length :=
                  List.length_map _
                simp only [hret, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
                  PMF.pure_map, Prod.map, id_eq, hlen]
                refine congrArg (fun s => PMF.pure (some (ρ.pairs.length, pres₁, pres₂), s)) ?_
                unfold idealProj; congr 1
                · funext m
                  by_cases hmj : m = j
                  · subst hmj; simp []
                  · by_cases hmi : m = i
                    · subst hmi; simp [hij]
                    · simp only [Function.update_of_ne hmj, Function.update_of_ne hmi]
                      rcases hsm : ρ.slots m with _ | ⟨u', s'⟩
                      · rfl
                      · have hv1 : u' ≠ u₁ := fun h => hmi (hinv.inj m i u₁ s' _ (h ▸ hsm) hsi)
                        have hv2 : u' ≠ u₂ := fun h => hmj (hinv.inj m j u₂ s' _ (h ▸ hsm) hsj)
                        cases s' <;> simp [Function.update_of_ne hv2, Function.update_of_ne hv1]
                · simp only [List.map_append, List.map_singleton]
                  congr 1
                  · refine map_idealPairEntry_congr fun pid a b' hp => ?_
                    obtain ⟨hia, hib⟩ := hnoti pid a b' hp
                    obtain ⟨hja, hjb⟩ := hnotj pid a b' hp
                    obtain ⟨_, ⟨ua, _, _, _, ha⟩, ⟨ub, _, _, _, hb⟩⟩ := hinv.pairOk pid a b' hp
                    dsimp only at ha hb
                    have ha1 : ua ≠ u₁ := fun h => hia.symm (hinv.inj a i u₁ _ _ (h ▸ ha) hsi)
                    have ha2 : ua ≠ u₂ := fun h => hja.symm (hinv.inj a j u₂ _ _ (h ▸ ha) hsj)
                    have hb1 : ub ≠ u₁ := fun h => hib.symm (hinv.inj b' i u₁ _ _ (h ▸ hb) hsi)
                    have hb2 : ub ≠ u₂ := fun h => hjb.symm (hinv.inj b' j u₂ _ _ (h ▸ hb) hsj)
                    simp [idealPairEntry, Function.update_of_ne hja.symm,
                      Function.update_of_ne hia.symm,
                      Function.update_of_ne hjb.symm, Function.update_of_ne hib.symm, ha, hb,
                      Function.update_of_ne ha2, Function.update_of_ne ha1,
                      Function.update_of_ne hb2, Function.update_of_ne hb1]
                  · simp [idealPairEntry, hij, Function.update_of_ne hu12]
            · supp_cases hz with ⟨pres₁, -, pres₂, -, hz⟩
              by_cases hret : rule = .retire
              · simp only [hret, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
                  PMF.mem_support_pure_iff, exists_eq_left] at hz; subst hz
                exact hinv.presentPair_retire hij hsi hsj s pres₁ pres₂
              · simp only [hret, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
                  PMF.mem_support_pure_iff, exists_eq_left] at hz; subst hz
                exact hinv.presentPair_keep hij hsi hsj s pres₁ pres₂
          · simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsj,
              hg, hpi, hpj, adaptivePrivIdealOracle,
              ↓reduceIte, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
   PMF.mem_support_pure_iff, forall_eq]
            exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
          obtain ⟨_, _, hpj⟩ := idealProj_client_of_presenting hinv hsj
          simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsj,
            hpi, hpj, adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            PMF.mem_support_pure_iff, forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
        · obtain ⟨_, hpi⟩ := idealProj_client_of_live hinv hsi
          obtain ⟨_, _, hpj⟩ := idealProj_client_of_paired hinv hsj
          simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hsj,
            hpi, hpj, adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            PMF.mem_support_pure_iff, forall_eq]
          exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · obtain ⟨_, _, hpi⟩ := idealProj_client_of_presenting hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
    · obtain ⟨_, _, hpi⟩ := idealProj_client_of_paired hinv hsi
      simp only [adaptivePrivIdealGame, privIdealGame,
        adaptiveToPrivRed, adaptiveToPrivHandler, hsi, hpi,
        adaptivePrivIdealOracle, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
        PMF.mem_support_pure_iff, forall_eq]
      exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem idealProj_updatePair {k q : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k q} {st : IdealState w (voleActTypes V) q}
    (hinv : IdealRedInv w (n + 1) (ρ, st)) {pid : ℕ} {a b' : Fin k}
    (hpid : ρ.pairs[pid]? = some (some (a, b')))
    {ua ub : Fin q} {pk pk' : V.SPK} {ctx ctx' : V.Ctx} {bal₁ bal₂ : ℕ}
    (hsa : ρ.slots a = some (ua, .paired pk ctx bal₁))
    (hsb : ρ.slots b' = some (ub, .paired pk' ctx' bal₂))
    (ca cb : IdealClient w (voleActTypes V))
    (na nb : Option (LogicalStatus w V)) (pa pb : IdealClient w (voleActTypes V))
    (ha' : (match na with
      | none => .idle
      | some (.paired p c bl) => .paired p c bl
      | some _ => ca) = pa)
    (hb' : (match nb with
      | none => .idle
      | some (.paired p c bl) => .paired p c bl
      | some _ => cb) = pb) :
    idealProj w
      (⟨Function.update (Function.update ρ.slots a (na.map (ua, ·))) b' (nb.map (ub, ·)),
          ρ.pairs.set pid none, ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients ua ca) ub cb, st.pair⟩) =
      ⟨Function.update (Function.update (idealProj w (ρ, st)).clients a pa) b' pb,
        (idealProj w (ρ, st)).pairs.set pid none⟩ := by
  have hab : a ≠ b' := (hinv.pairOk pid a b' hpid).1
  have huab : ua ≠ ub := fun heq => hab (hinv.inj a b' ua _ _ hsa (heq ▸ hsb))
  unfold idealProj; congr 1
  · funext m
    by_cases hmb' : m = b'
    · subst hmb'
      cases nb with
      | none => simpa using hb'
      | some s' => cases s' <;> simpa using hb'
    · by_cases hma' : m = a
      · subst hma'
        cases na with
        | none => simpa [hab] using ha'
        | some s' => cases s' <;> simpa [hab, Function.update_of_ne huab] using ha'
      · simp only [Function.update_of_ne hmb', Function.update_of_ne hma']
        rcases hsm : ρ.slots m with _ | ⟨u', s'⟩
        · rfl
        · have hva : u' ≠ ua := fun h => hma' (hinv.inj m a ua s' _ (h ▸ hsm) hsa)
          have hvb : u' ≠ ub := fun h => hmb' (hinv.inj m b' ub s' _ (h ▸ hsm) hsb)
          cases s' <;> simp [Function.update_of_ne hvb, Function.update_of_ne hva]
  · rw [show (none : Option (Fin k × Fin k × VPres V × VPres V)) =
        idealPairEntry w ρ.slots st.clients none from rfl, ← List.map_set]
    refine map_idealPairEntry_congr fun p' x y hp' => ?_
    have hne : p' ≠ pid := by
      intro heq; subst heq; simp [List.getElem?_set] at hp'
    rw [List.getElem?_set_ne (Ne.symm hne)] at hp'
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hinv.pairDisj p' pid x y a b' hp' hpid hne
    obtain ⟨_, ⟨ux, _, _, _, hx⟩, ⟨uy, _, _, _, hy⟩⟩ := hinv.pairOk p' x y hp'
    dsimp only at hx hy
    have hxa : ux ≠ ua := fun h => hx1 (hinv.inj x a ua _ _ (h ▸ hx) hsa)
    have hxb : ux ≠ ub := fun h => hx2 (hinv.inj x b' ub _ _ (h ▸ hx) hsb)
    have hya : uy ≠ ua := fun h => hy1 (hinv.inj y a ua _ _ (h ▸ hy) hsa)
    have hyb : uy ≠ ub := fun h => hy2 (hinv.inj y b' ub _ _ (h ▸ hy) hsb)
    simp [idealPairEntry, Function.update_of_ne hx2, Function.update_of_ne hx1,
      Function.update_of_ne hy2, Function.update_of_ne hy1, hx, hy,
      Function.update_of_ne hxb, Function.update_of_ne hxa,
      Function.update_of_ne hyb, Function.update_of_ne hya]

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
private theorem IdealRedInv.updatePair {k q : ℕ} {w : ℕ} {n : ℕ}
    {ρ : AdaptiveRedState w V k q} {st : IdealState w (voleActTypes V) q}
    (hinv : IdealRedInv w (n + 1) (ρ, st)) {pid : ℕ} {a b' : Fin k}
    (hpid : ρ.pairs[pid]? = some (some (a, b')))
    {ua ub : Fin q} {pk pk' : V.SPK} {ctx ctx' : V.Ctx} {bal₁ bal₂ : ℕ}
    (hsa : ρ.slots a = some (ua, .paired pk ctx bal₁))
    (hsb : ρ.slots b' = some (ub, .paired pk' ctx' bal₂))
    (ca cb : IdealClient w (voleActTypes V))
    (na nb : Option (LogicalStatus w V))
    (ha' : ∀ s', na = some s' → IdealMatch w s' ca)
    (hb' : ∀ s', nb = some s' → IdealMatch w s' cb) :
    IdealRedInv w n
      (⟨Function.update (Function.update ρ.slots a (na.map (ua, ·))) b' (nb.map (ub, ·)),
          ρ.pairs.set pid none, ρ.nextUid⟩,
       ⟨Function.update (Function.update st.clients ua ca) ub cb, st.pair⟩) := by
  have hab : a ≠ b' := (hinv.pairOk pid a b' hpid).1
  have huab : ua ≠ ub := fun heq => hab (hinv.inj a b' ua _ _ hsa (heq ▸ hsb))
  have hget : ∀ (p' : ℕ) x y, (ρ.pairs.set pid none)[p']? = some (some (x, y)) →
      p' ≠ pid ∧ ρ.pairs[p']? = some (some (x, y)) := by
    intro p' x y hp'
    by_cases heq : p' = pid
    · subst heq; simp [List.getElem?_set] at hp'
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hp'; exact ⟨heq, hp'⟩
  refine ⟨by have := hinv.budget; dsimp only at this ⊢; omega,
    fun v hv => ?_, fun m v sL hm => ?_,
    fun m₁ m₂ v s₁ s₂ h1 h2 => ?_, hinv.noPair, fun p' x y hp' => ?_,
    fun p1 p2 a1 b1 a2 b2 h1 h2 hne =>
      hinv.pairDisj p1 p2 a1 b1 a2 b2 (hget _ _ _ h1).2 (hget _ _ _ h2).2 hne,
    fun m v sL hm => ?_⟩
  · dsimp only at hv ⊢
    have hva : v ≠ ua := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsa)
    have hvb : v ≠ ub := fun h => by subst h; exact Nat.not_lt.mpr hv (hinv.bound _ _ _ hsb)
    rw [Function.update_of_ne hvb, Function.update_of_ne hva]; exact hinv.fresh v hv
  · dsimp only at hm ⊢
    by_cases hmb' : m = b'
    · subst m; rw [Function.update_self] at hm
      cases nb with
      | none => cases hm
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.1]; exact hinv.bound b' ub _ hsb
    · by_cases hma' : m = a
      · subst m; rw [Function.update_of_ne hab, Function.update_self] at hm
        cases na with
        | none => cases hm
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.1]; exact hinv.bound a ua _ hsa
      · rw [Function.update_of_ne hmb', Function.update_of_ne hma'] at hm
        exact hinv.bound m v sL hm
  · have hslot : ∀ m sL,
        Function.update (Function.update ρ.slots a (na.map (ua, ·))) b' (nb.map (ub, ·)) m =
          some (v, sL) →
        (m = b' ∧ v = ub) ∨ (m = a ∧ v = ua) ∨ (m ≠ a ∧ m ≠ b' ∧ ρ.slots m = some (v, sL)) := by
      intro m sL h
      by_cases hmb : m = b'
      · subst hmb; rw [Function.update_self] at h
        cases nb with
        | none => cases h
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl ⟨rfl, h.1.symm⟩
      · by_cases hma : m = a
        · subst hma; rw [Function.update_of_ne hab, Function.update_self] at h
          cases na with
          | none => cases h
          | some s' =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            exact .inr (.inl ⟨rfl, h.1.symm⟩)
        · rw [Function.update_of_ne hmb, Function.update_of_ne hma] at h
          exact .inr (.inr ⟨hma, hmb, h⟩)
    rcases hslot m₁ s₁ h1 with ⟨hm1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨h1a, h1b, h1'⟩ <;>
    rcases hslot m₂ s₂ h2 with ⟨hm2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨h2a, h2b, h2'⟩
    · exact hm1.trans hm2.symm
    · exact absurd (hv2.symm.trans hv1) huab
    · exact absurd (hinv.inj m₂ b' ub s₂ _ (hv1 ▸ h2') hsb) h2b
    · exact absurd (hv1.symm.trans hv2) huab
    · exact hm1.trans hm2.symm
    · exact absurd (hinv.inj m₂ a ua s₂ _ (hv1 ▸ h2') hsa) h2a
    · exact absurd (hinv.inj m₁ b' ub s₁ _ (hv2 ▸ h1') hsb) h1b
    · exact absurd (hinv.inj m₁ a ua s₁ _ (hv2 ▸ h1') hsa) h1a
    · exact hinv.inj m₁ m₂ v s₁ s₂ h1' h2'
  · obtain ⟨hne, hp⟩ := hget p' x y hp'
    obtain ⟨hxy, hx, hy⟩ := hinv.pairOk p' x y hp
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hinv.pairDisj p' pid x y a b' hp hpid hne
    exact ⟨hxy,
      by simpa [Function.update_of_ne hx2, Function.update_of_ne hx1] using hx,
      by simpa [Function.update_of_ne hy2, Function.update_of_ne hy1] using hy⟩
  · dsimp only at hm ⊢
    by_cases hmb : m = b'
    · subst hmb; rw [Function.update_self] at hm
      cases nb with
      | none => cases hm
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm; simpa using hb' s' rfl
    · by_cases hma : m = a
      · subst hma; rw [Function.update_of_ne hab, Function.update_self] at hm
        cases na with
        | none => cases hm
        | some s' =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm; simpa [Function.update_of_ne huab] using ha' s' rfl
      · rw [Function.update_of_ne hmb, Function.update_of_ne hma] at hm
        have hva : v ≠ ua := fun h => hma (hinv.inj m a ua sL _ (h ▸ hm) hsa)
        have hvb : v ≠ ub := fun h => hmb (hinv.inj m b' ub sL _ (h ▸ hm) hsb)
        simpa [Function.update_of_ne hvb, Function.update_of_ne hva] using
          hinv.matchClient m v sL hm

omit [Inhabited V.Opn] in
private theorem ideal_step_updatePair (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) {k q n : ℕ} (pp : V.CK × V.CRS) (td : V.Trap) (pid : ℕ)
    (u₁ u₂ : Option ((voleActTypes V).Upd)) (ρ : AdaptiveRedState w V k q)
    (st : IdealState w (voleActTypes V) q) (hinv : IdealRedInv w (n + 1) (ρ, st)) :
    let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
      (privIdealGame (voleAct w b P) .retire q pp td)
    let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
    (ProbComp.eval ((G₁.oracle (.updatePair pid u₁ u₂)).run (ρ, st))).map
        (Prod.map id (idealProj w)) =
      ProbComp.eval ((G₂.oracle (.updatePair pid u₁ u₂)).run (idealProj w (ρ, st))) ∧
    ∀ z ∈ (ProbComp.eval ((G₁.oracle (.updatePair pid u₁ u₂)).run (ρ, st))).support,
      IdealRedInv w n z.2 := by
  dsimp only
  rw [red_game_oracle_run, oracleGame_oracle_run]
  rcases hpid : ρ.pairs[pid]? with _ | _ | ⟨a, b'⟩
  · simp only [adaptivePrivIdealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hpid, idealProj,
      List.getElem?_map, Option.map_none, adaptivePrivIdealOracle, runState_pure_eq, map_pure,
      ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff, forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · simp only [adaptivePrivIdealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hpid, idealProj,
      idealPairEntry, List.getElem?_map, Option.map_some, adaptivePrivIdealOracle, runState_pure_eq,
      map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff,
      forall_eq]
    exact ⟨trivial, hinv.dec (Nat.le_succ n)⟩
  · obtain ⟨hab, ⟨ua, pk, ctx, bal₁, hsa⟩, ⟨ub, pk', ctx', bal₂, hsb⟩⟩ := hinv.pairOk pid a b' hpid
    dsimp only at hsa hsb
    obtain ⟨pres₁, hua, hpa⟩ := idealProj_client_of_paired hinv hsa
    obtain ⟨pres₂, hub, hpb⟩ := idealProj_client_of_paired hinv hsb
    have huab : ua ≠ ub := fun heq => hab (hinv.inj a b' ua _ _ hsa (heq ▸ hsb))
    have hpidProj : (idealProj w (ρ, st)).pairs[pid]? = some (some (a, b', pres₁, pres₂)) := by
      simp [idealProj, List.getElem?_map, hpid, idealPairEntry, hsa, hsb, hua, hub]
    have hsame : sameVoleRefund u₁ u₂ = sameRefund (voleAct w b P).toActScheme u₁ u₂ := by
      cases u₁ <;> cases u₂ <;> rfl
    let mkNext (pk₀ : V.SPK) (ctx₀ : V.Ctx) (bal₀ : ℕ) (u₀ : Option ((voleActTypes V).Upd))
        (ok : Bool) : Option (LogicalStatus w V) :=
      match u₀ with
      | some v => if h : ok = true ∧ bal₀ + v.1 < 2 ^ w then
          some (.live pk₀ ctx₀ ⟨bal₀ + v.1, h.2⟩) else none
      | none => none
    have hmk : ∀ pk₀ ctx₀ bal₀ pres₀ u₀,
        let cl := idealFinalize (voleAct w b P) pp pk₀ ctx₀ bal₀ pres₀ u₀
        (∀ s', mkNext pk₀ ctx₀ bal₀ u₀ cl.isLive = some s' → IdealMatch w s' cl) ∧
        (match mkNext pk₀ ctx₀ bal₀ u₀ cl.isLive with
          | none => .idle
          | some (.paired p c bl) => .paired p c bl
          | some _ => cl) = cl := by
      intro pk₀ ctx₀ bal₀ pres₀ u₀
      cases u₀ with
      | none => simp [idealFinalize, IdealClient.isLive, mkNext]
      | some v =>
        simp only [idealFinalize]
        by_cases hv : (voleAct w b P).validUpdate pp pk₀ ctx₀ pres₀ v = true <;>
        by_cases hlt : bal₀ + v.1 < 2 ^ w
        · have hlt' : bal₀ + (voleAct w b P).refundOf v < 2 ^ w := hlt
          simp only [hv, hlt', and_self, ↓reduceDIte, IdealClient.isLive, mkNext, hlt]
          exact ⟨fun s' hs' => by
            simp only [Option.some.injEq] at hs'
            subst hs'; simp [IdealMatch]; rfl, trivial⟩
        · have hlt' : ¬(bal₀ + (voleAct w b P).refundOf v < 2 ^ w) := hlt
          simp [hv, hlt', hlt, IdealClient.isLive, mkNext]
        · simp [hv, hlt, IdealClient.isLive, mkNext]
        · simp [hv, hlt, IdealClient.isLive, mkNext]
    set ca := idealFinalize (voleAct w b P) pp pk ctx bal₁ pres₁ u₁ with hca
    set cb := idealFinalize (voleAct w b P) pp pk' ctx' bal₂ pres₂ u₂ with hcb
    obtain ⟨hma, hpa'⟩ := hmk pk ctx bal₁ pres₁ u₁
    obtain ⟨hmb, hpb'⟩ := hmk pk' ctx' bal₂ pres₂ u₂
    rw [← hca] at hma hpa'
    rw [← hcb] at hmb hpb'
    have hmapA : nextPairedSlot w ua pk ctx bal₁ u₁ ca.isLive =
        (mkNext pk ctx bal₁ u₁ ca.isLive).map (ua, ·) := by
      cases u₁ with
      | none => rfl
      | some v₁ => dsimp [nextPairedSlot, mkNext]; split_ifs <;> rfl
    have hmapB : nextPairedSlot w ub pk' ctx' bal₂ u₂ cb.isLive =
        (mkNext pk' ctx' bal₂ u₂ cb.isLive).map (ub, ·) := by
      cases u₂ with
      | none => rfl
      | some v₂ => dsimp [nextPairedSlot, mkNext]; split_ifs <;> rfl
    have hproj_upd := idealProj_updatePair hinv hpid hsa hsb ca cb
    have hinv_upd := hinv.updatePair hpid hsa hsb ca cb
    simp only [adaptivePrivIdealGame, privIdealGame, adaptiveToPrivRed, adaptiveToPrivHandler, hpid,
      hsa, hsb, runState_query_bind_eq, privIdealOracle, hua, Function.update_of_ne huab.symm, hub,
      hsame, adaptivePrivIdealOracle, hpidProj, hpa, hpb, pure_bind]
    rw [← hca, ← hcb]
    by_cases hind : rule = .individual
    · simp only [hind, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map,
        Prod.map, id_eq, PMF.mem_support_pure_iff, hmapA, hmapB]
      refine ⟨congrArg (fun s => PMF.pure (ca.isLive && cb.isLive, s))
          (hproj_upd _ _ ca cb hpa' hpb'), fun z hz => ?_⟩
      subst hz; exact hinv_upd _ _ hma hmb
    · simp only [hind, ↓reduceIte]
      by_cases hacc :
          (ca.isLive && cb.isLive && sameRefund (voleAct w b P).toActScheme u₁ u₂) = true
      · simp only [hacc, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map,
          Prod.map, id_eq, PMF.mem_support_pure_iff, hmapA, hmapB]
        refine ⟨congrArg (fun s => PMF.pure (true, s))
            (hproj_upd _ _ ca cb hpa' hpb'), fun z hz => ?_⟩
        subst hz; exact hinv_upd _ _ hma hmb
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte, runState_pure_eq, map_pure,
          ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, PMF.mem_support_pure_iff]
        refine ⟨congrArg (fun s => PMF.pure (false, s))
            (by simpa [Option.map] using hproj_upd none none .idle .idle rfl rfl),
          fun z hz => ?_⟩
        subst hz
        simpa [Option.map] using hinv_upd none none (fun _ h => by cases h) (fun _ h => by cases h)

omit [Inhabited V.Opn] in
private theorem eval_adaptiveIdeal_eq_privIdeal (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k q : ℕ) (pp : V.CK × V.CRS) (td : V.Trap)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} (hA : (A pp).IsQueryBounded q) :
    ProbComp.eval ((adaptivePrivIdealGame (voleAct w b P) rule k pp td).run fun _ => A pp) =
      ProbComp.eval ((privIdealGame (voleAct w b P) .retire q pp td).run fun _ =>
        adaptiveToPrivAdv w rule k q A pp) := by
  rw [adaptiveToPrivAdv, ← Reduction.run_game]
  let G₁ := (adaptiveToPrivRed (V := V) w rule k q).game
    (privIdealGame (voleAct w b P) .retire q pp td)
  let G₂ := adaptivePrivIdealGame (voleAct w b P) rule k pp td
  change ProbComp.eval (G₂.run fun _ => A pp) = ProbComp.eval (G₁.run fun _ => A pp)
  rw [OracleGame.eval_run, OracleGame.eval_run]
  symm
  have hinit₁ : G₁.init = pure ((), (AdaptiveRedState.empty w V k q, ⟨fun _ => .idle, none⟩)) := by
    simp [G₁, Reduction.game, adaptiveToPrivRed, privIdealGame]
  have hinit₂ : G₂.init = pure ((), ⟨fun _ => .idle, []⟩) := rfl
  simp only [OracleGame.law, hinit₁, hinit₂, ProbComp.eval_pure, PMF.pure_bind]
  have hproj0 : idealProj (V := V) w (AdaptiveRedState.empty w V k q,
      (⟨fun _ => .idle, none⟩ : IdealState w (voleActTypes V) q)) = ⟨fun _ => .idle, []⟩ := by
    congr 1
  rw [← hproj0]
  have hmain := eval_runWith_eq_of_bounded_represent G₁.oracle G₂.oracle (idealProj w)
    (IdealRedInv w) (fun n qry ⟨ρ, st⟩ hinv => by
      cases qry with
      | issue i pk ctx c => exact ideal_step_issue w b P rule pp td i pk ctx c ρ st hinv
      | issueDone i resp => exact ideal_step_issueDone w b P rule pp td i resp ρ st hinv
      | present i chal s => exact ideal_step_present w b P rule pp td i chal s ρ st hinv
      | update i upd => exact ideal_step_update w b P rule pp td i upd ρ st hinv
      | presentPair i j chal₁ chal₂ s =>
        exact ideal_step_presentPair w b P rule pp td i j chal₁ chal₂ s ρ st hinv
      | updatePair pid u₁ u₂ => exact ideal_step_updatePair w b P rule pp td pid u₁ u₂ ρ st hinv)
    (fun hle h => h.dec hle) hA (AdaptiveRedState.empty w V k q, ⟨fun _ => .idle, none⟩)
    ⟨by simp [AdaptiveRedState.empty], fun _ _ => rfl,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h,
      fun _ _ _ _ _ h => by simp [AdaptiveRedState.empty] at h, rfl,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h,
      fun _ _ _ _ _ _ h => by simp [AdaptiveRedState.empty] at h,
      fun _ _ _ h => by simp [AdaptiveRedState.empty] at h⟩
  exact hmain

/-! #### Headline VOLE-ACT adaptive unlinkability theorems -/

omit [Inhabited V.Opn] in
/-- **Exact simulation-advantage reduction from adaptive continuing chains to `PrivQuery`.**
For any `q`-query adaptive adversary `A`, `actAdaptiveSimAdv` against `voleAct w b P` equals
`actSimAdv` against `voleAct w b P` (`.retire`, `q` slots) for `adaptiveToPrivAdv w rule k q A`. -/
theorem actAdaptiveSimAdv_voleAct_eq (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    actAdaptiveSimAdv (voleAct w b P) rule k A =
      actSimAdv (voleAct w b P) .retire q (adaptiveToPrivAdv w rule k q A) := by
  unfold actAdaptiveSimAdv actSimAdv
  have hreal : ProbComp.eval (adaptivePrivRealExperiment (voleAct w b P) rule k A) =
      ProbComp.eval (privRealExperiment (voleAct w b P) .retire q
        (adaptiveToPrivAdv w rule k q A)) := by
    simp only [adaptivePrivRealExperiment, privRealExperiment, ProbComp.eval_bind]
    exact congrArg _ (funext fun pp => eval_adaptiveReal_eq_privReal w b P rule k q pp (hA pp))
  have hideal : ProbComp.eval (adaptivePrivIdealExperiment (voleAct w b P) rule k A) =
      ProbComp.eval (privIdealExperiment (voleAct w b P) .retire q
        (adaptiveToPrivAdv w rule k q A)) := by
    simp only [adaptivePrivIdealExperiment, privIdealExperiment, ProbComp.eval_bind]
    exact congrArg _ (funext fun ppt =>
      eval_adaptiveIdeal_eq_privIdeal w b P rule k q ppt.1 ppt.2 (hA ppt.1))
  simp only [Game.advantage, hreal, hideal]

/-- **Adaptive simulation advantage of VOLE-ACT in terms of `zkAdv` and `hideAdv`.** -/
theorem actAdaptiveSimAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    actAdaptiveSimAdv (voleAct w b P) rule k A ≤
      zkAdv P.nizk (spendRel w b P)
        (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q A)) +
      hideAdv P.com (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q A)) := by
  rw [actAdaptiveSimAdv_voleAct_eq w b P rule k hA]
  exact actSimAdv_voleAct_le w b P .retire q (adaptiveToPrivAdv w rule k q A)

/-- **Adaptive simulation advantage of VOLE-ACT against single-commitment hiding.** Expands
`hideAdv` into an explicit `4 * q` factor times `Commitment.Scheme.hidingExperiment`. -/
theorem actAdaptiveSimAdv_voleAct_le_hiding (w : ℕ) (hw : 1 < 2 ^ w) (b : Binding)
    (P : VoleActPrims w V) (rule : PairRule) (k : ℕ)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) (2 * (2 * q))
      (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q A))
    actAdaptiveSimAdv (voleAct w b P) rule k A ≤
      zkAdv P.nizk (spendRel w b P)
        (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q A)) +
      ((2 * (2 * q) : ℕ) : ℝ≥0) *
        Adv[(P.com.toScheme hM).hidingExperiment R false,
          (P.com.toScheme hM).hidingExperiment R true] := by
  dsimp only
  rw [actAdaptiveSimAdv_voleAct_eq w b P rule k hA]
  exact actSimAdv_voleAct_le_hiding w hw b P .retire q
    (isQueryBounded_adaptiveToPrivAdv w rule k q hA)

/-- **`P_CRED_ADAPT` for VOLE-ACT (multi-theorem ZK + multi-commitment hiding).** Under
`PairRule.joint` or `PairRule.retire`, with distinct per-slot challenges, arbitrarily many
concurrent pending pairs, and adaptive interleaving over continuing Credential chains. -/
theorem pCredAdaptiveAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    pCredAdaptiveAdv (voleAct w b P) rule k A ≤
      (zkAdv P.nizk (spendRel w b P)
          (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv false A))) +
        hideAdv P.com
          (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv false A)))) +
      (zkAdv P.nizk (spendRel w b P)
          (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv true A))) +
        hideAdv P.com
          (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv true A)))) :=
  (pCredAdaptiveAdv_le (voleAct w b P) rule hrule k A).trans
    (add_le_add
      (actAdaptiveSimAdv_voleAct_le w b P rule k (isQueryBounded_adaptiveLrAdv false hA))
      (actAdaptiveSimAdv_voleAct_le w b P rule k (isQueryBounded_adaptiveLrAdv true hA)))

/-- **`P_CRED_ADAPT` for VOLE-ACT against single-commitment hiding.** -/
theorem pCredAdaptiveAdv_voleAct_le_hiding (w : ℕ) (hw : 1 < 2 ^ w) (b : Binding)
    (P : VoleActPrims w V) (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    {A : AdaptivePrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R₀ := hideOneReduction P.com hM (dummyMsg w V) (2 * (2 * q))
      (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv false A)))
    let R₁ := hideOneReduction P.com hM (dummyMsg w V) (2 * (2 * q))
      (hideReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv true A)))
    pCredAdaptiveAdv (voleAct w b P) rule k A ≤
      (zkAdv P.nizk (spendRel w b P)
          (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv false A))) +
        ((2 * (2 * q) : ℕ) : ℝ≥0) *
          Adv[(P.com.toScheme hM).hidingExperiment R₀ false,
            (P.com.toScheme hM).hidingExperiment R₀ true]) +
      (zkAdv P.nizk (spendRel w b P)
          (zkReduction w b P .retire q (adaptiveToPrivAdv w rule k q (adaptiveLrAdv true A))) +
        ((2 * (2 * q) : ℕ) : ℝ≥0) *
          Adv[(P.com.toScheme hM).hidingExperiment R₁ false,
            (P.com.toScheme hM).hidingExperiment R₁ true]) := by
  dsimp only
  exact (pCredAdaptiveAdv_le (voleAct w b P) rule hrule k A).trans
    (add_le_add
      (actAdaptiveSimAdv_voleAct_le_hiding w hw b P rule k (isQueryBounded_adaptiveLrAdv false hA))
      (actAdaptiveSimAdv_voleAct_le_hiding w hw b P rule k (isQueryBounded_adaptiveLrAdv true hA)))

/-- **`P_CRED_ADAPT` for 16-bit (`U16`) VOLE-ACT with full bindings.** -/
theorem pCredAdaptiveAdv_voleAct_u16_le (P : VoleActPrims 16 V) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ)
    {A : AdaptivePrivAdversary 16 (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    pCredAdaptiveAdv (voleAct 16 .full P) rule k A ≤
      (zkAdv P.nizk (spendRel 16 .full P)
          (zkReduction 16 .full P .retire q
            (adaptiveToPrivAdv 16 rule k q (adaptiveLrAdv false A))) +
        hideAdv P.com
          (hideReduction 16 .full P .retire q
            (adaptiveToPrivAdv 16 rule k q (adaptiveLrAdv false A)))) +
      (zkAdv P.nizk (spendRel 16 .full P)
          (zkReduction 16 .full P .retire q
            (adaptiveToPrivAdv 16 rule k q (adaptiveLrAdv true A))) +
        hideAdv P.com
          (hideReduction 16 .full P .retire q
            (adaptiveToPrivAdv 16 rule k q (adaptiveLrAdv true A)))) :=
  pCredAdaptiveAdv_voleAct_le 16 .full P rule hrule k hA

end VoleActAdaptive

end MoleSpec.Credential
