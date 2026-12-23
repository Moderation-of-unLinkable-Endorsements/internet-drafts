module

public import MoleSpec.Endorsement.Binding
public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Privacy
public import CslibFrontier.Probability.PMF.Support
public import CslibFrontier.Tactic.SuppCases

/-!
# Necessity of the bound inputs

Each section removes one input from what a presentation binds and gives an explicit attack on
the corresponding game. The attacks use perfect completeness of the redemption proof and
nothing else about the primitives.

* **Challenge digest** (Moderator Protocol `#issuance`, Anchor Protocol
  `#presentation-verification`). Forwarding an honest presentation under another request or
  origin wins the binding game with probability one whenever the digest, the redemption
  context or the proof fails to bind it: `replay_breaks_binding`,
  `unboundDigest_S3a_prob_one`, `fixedCtxRed_S3b_prob_one`, `unboundChallengeDigest_breaks_S3`.
  The bound of `bindingGame_le` is attained: `bindingGame_le_sharp`.
* **Redemption context** (Anchor Protocol `#presentation-creation`). `Schedule` never repeats
  `(token, ctx_red, show_index)`. When `ctx_red` separates Moderator origins, this is the same
  as giving each origin its own allowance of show indices: `Plan.Fresh.reserved`,
  `Plan.Reserved.fresh`. `Plan` is `Schedule` without that rule; `planGame_eq` shows that the
  experiment is otherwise the same. If `ctx_red` does not separate two origins, a Client that
  uses its allowance at each origin independently reveals one nullifier twice:
  `crossModLink_prob_one`, `fixedCtxRed_breaks_P_CROSS`. The linking advantage is one minus
  the probability that two independent grants collide, and equals one when they cannot:
  `fixedCtxRed_advantage_eq_one`. The only other choice is one allowance shared by all
  Moderators: `CrossPlan.not_fresh_of_fixed`. If `ctx_red` separates the origins the plan is a
  `CrossChallenge` and `P_CROSS` applies: `separatedCtxRed_P_CROSS`.
* **Tag** (VOLE-IHAT `#security`). Without the issuance context a grant of one epoch is a
  grant of every epoch: `ctxFreeTag_grant_transfer`, `ctxFreeTag_collision_prob_one`. A salt
  that verification ignores can be replaced by anyone: `unboundSalt_response_malleable`. Both
  are collected in `unsaltedTag_collision_ablation`. The grant bounds `S1` and `S2` charge
  unforgeability of the salted signature as a whole, so the salt statement is about the
  signature alone and is not an attack on those games.
* **Consistency.** `Witness` is one model in which the hypotheses of these attacks hold
  together, and in which `P_CROSS` applies once `ctx_red` separates the origins.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### Certain outcomes -/

/-- If every reachable continuation returns `b` with certainty, so does the program. -/
theorem eval_bind_eq_pure {α β : Type} (p : ProbComp α) (f : α → ProbComp β) (b : β)
    (h : ∀ a ∈ p.eval.support, (f a).eval = PMF.pure b) : (p >>= f).eval = PMF.pure b := by
  rw [ProbComp.eval_bind]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support h

/-- A test that holds on every reachable outcome succeeds with probability one. -/
theorem test_eq_one {α : Type} (p : ProbComp α) (f : α → Bool)
    (h : ∀ a ∈ p.eval.support, f a = true) : Experiment.succProbability (f <$> p) = 1 := by
  have h1 : (f <$> p).eval = PMF.pure true := by
    rw [ProbComp.eval_map]
    exact Probability.PMF.map_eq_pure_iff.mpr h
  simp [Experiment.succProbability, Game.succProbability, h1]

/-- A test that fails on every reachable outcome succeeds with probability zero. -/
theorem test_eq_zero {α : Type} (p : ProbComp α) (f : α → Bool)
    (h : ∀ a ∈ p.eval.support, f a = false) : Experiment.succProbability (f <$> p) = 0 := by
  have h1 : (f <$> p).eval = PMF.pure false := by
    rw [ProbComp.eval_map]
    exact Probability.PMF.map_eq_pure_iff.mpr h
  simp [Experiment.succProbability, Game.succProbability, h1]

/-! ### Challenge digest: replaying a presentation -/

section Replay

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK]

/-- Forward the honest presentation unchanged, relabelled with another origin and request.
The issuance phase is that of `A`. -/
def Binder.replay {S : IhatScheme C} {T : Target S M R} (A : Binder S T σ) (x : M × R) :
    Binder S T σ :=
  ⟨A.issue, fun _ _ pf => pure ⟨x, T.policy, pf⟩⟩

variable (S : IhatScheme C) (H : Binding C M R) (T : Target S M R)

/-- Honest proofs for the target also verify once relabelled with `x`. -/
def Replayable (x : M × R) : Prop :=
  ∀ nf pf,
    S.cfg.redeemSys.verify (IhatRedeemStmt.ofParams (C := C) (H.params T.policy T.intent) nf) pf
      = true →
    S.cfg.redeemSys.verify (IhatRedeemStmt.ofParams (C := C) (H.params T.policy x) nf) pf = true

/-- A redemption proof whose verification ignores the challenge. -/
def ChallengeFree : Prop :=
  ∀ (st : Statement C) (ch : C.Challenge) (pf : C.RedeemProof),
    S.cfg.redeemSys.verify { st with chal := ch } pf = S.cfg.redeemSys.verify st pf

variable {S H T}

/-- An input with the same context and digest is a replay target. -/
theorem replayable_of_bind_eq {x : M × R} (hx : H.bind x = H.bind T.intent) :
    Replayable S H T x := by
  intro nf pf h
  have h1 : H.red x.1 = H.red T.intent.1 := congrArg Prod.fst hx
  have hp : H.params T.policy x = H.params T.policy T.intent := by
    simp only [Binding.params, hx, h1]
  rwa [hp]

/-- If the proof ignores the challenge, any input with the same context is a replay target. -/
theorem replayable_of_challengeFree (free : ChallengeFree S) {x : M × R}
    (hx : H.red x.1 = H.red T.intent.1) : Replayable S H T x := by
  intro nf pf h
  have e : ({ IhatRedeemStmt.ofParams (C := C) (H.params T.policy T.intent) nf with
      chal := (H.bind x).2 } : Statement C) =
      IhatRedeemStmt.ofParams (C := C) (H.params T.policy x) nf := by
    simp only [IhatRedeemStmt.ofParams, Binding.params, hx]
  rw [← e, free]
  exact h

variable (S H T)

/-- A replayed transcript is an honest proof for the target, relabelled with `x`. -/
theorem replay_support (A : Binder S T σ) (x : M × R) {t : BindTrace C M R}
    (ht : t ∈ (bindingTrace S H T (A.replay x) false).eval.support) :
    ∃ (q : ProofInput S) (pf : C.RedeemProof),
      q.val.1 = Target.stmt S H T q.val.1.nf ∧
      pf ∈ (S.cfg.redeemSys.prove q.val.1 q.val.2).eval.support ∧
      t = (q.val.1.nf, ⟨x, T.policy, pf⟩) := by
  simp only [bindingTrace, prepare, Binder.replay, Bool.false_eq_true, ↓reduceIte, bind_assoc,
    pure_bind] at ht
  supp_cases ht with ⟨k, -, r, -, z, -, pf, hpf, rfl⟩
  exact ⟨_, pf, rfl, hpf, rfl⟩

/-- With a complete proof system the Moderator accepts every replay at a replay target. -/
theorem replay_accepts (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ) {x : M × R}
    (hx : Replayable S H T x) {t : BindTrace C M R}
    (ht : t ∈ (bindingTrace S H T (A.replay x) false).eval.support) :
    accepts S H t = true ∧ t.2.intent = x := by
  obtain ⟨q, pf, hq, hpf, rfl⟩ := replay_support S H T A x ht
  refine ⟨?_, rfl⟩
  have hv := complete _ _ q.property pf hpf
  rw [hq] at hv
  have hv' := hx _ _ hv
  have hcap : S.cfg.withinCaps (H.params T.policy x) = true := by
    simp only [IhatConfig.withinCaps, Bool.and_eq_true]
    exact ⟨T.showCap, T.anchorCap⟩
  change (if IHAT.validAnchorSet (H.params T.policy x).anchors &&
      S.cfg.withinCaps (H.params T.policy x) && decide (1 ≤ (H.params T.policy x).maxShows) &&
      S.cfg.redeemSys.verify (IhatRedeemStmt.ofParams (H.params T.policy x) q.val.1.nf) pf
    then some q.val.1.nf else none).isSome = true
  rw [show IHAT.validAnchorSet (H.params T.policy x).anchors = true from T.valid, hcap,
    decide_eq_true (show 1 ≤ (H.params T.policy x).maxShows from T.index.pos), hv']
  rfl

/-- **Replay.** At a replay target that differs in `field`, forwarding the honest presentation
wins the binding game with probability one, for every issuance phase. -/
theorem replay_breaks_binding {X : Type} [DecidableEq X] (field : M × R → X)
    (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ) {x : M × R}
    (hx : Replayable S H T x) (hf : field T.intent ≠ field x) :
    Experiment.succProbability (bindingGame S H T (A.replay x) field) = 1 := by
  unfold bindingGame
  refine test_eq_one _ _ fun t ht => ?_
  obtain ⟨ha, he⟩ := replay_accepts S H T complete A hx ht
  simp [ha, he, hf]

/-- **S3a needs the request bytes in the digest.** A second request with the same digest at
the target origin is accepted in place of the first. This holds in particular for every other
request when `challenge_digest` omits the IssuanceRequest. -/
theorem unboundDigest_S3a_prob_one [DecidableEq R] (complete : S.cfg.redeemSys.Complete)
    (A : Binder S T σ) {r : R} (hr : T.intent.2 ≠ r)
    (collide : H.digest (H.red T.intent.1) r = H.digest (H.red T.intent.1) T.intent.2) :
    Experiment.succProbability (bindingGame S H T (A.replay (T.intent.1, r)) Prod.snd) = 1 :=
  replay_breaks_binding S H T Prod.snd complete A
    (replayable_of_bind_eq (by simp only [Binding.bind, collide])) hr

/-- **S3b needs the origin in the redemption context.** A second origin with the same
`ctx_red` accepts the presentation meant for the first. This holds for every other origin in
the fixed-context variant. -/
theorem fixedCtxRed_S3b_prob_one [DecidableEq M] (complete : S.cfg.redeemSys.Complete)
    (A : Binder S T σ) {m : M} (hm : T.intent.1 ≠ m) (fixed : H.red m = H.red T.intent.1) :
    Experiment.succProbability (bindingGame S H T (A.replay (m, T.intent.2)) Prod.fst) = 1 :=
  replay_breaks_binding S H T Prod.fst complete A
    (replayable_of_bind_eq (by simp only [Binding.bind, fixed])) hm

/-- **S3a needs the challenge in the proof.** If verification ignores `challenge_digest`,
every other request is accepted at the target origin, whatever the digest function. -/
theorem unboundChallengeDigest_breaks_S3 [DecidableEq R] (complete : S.cfg.redeemSys.Complete)
    (free : ChallengeFree S) (A : Binder S T σ) {r : R} (hr : T.intent.2 ≠ r) :
    Experiment.succProbability (bindingGame S H T (A.replay (T.intent.1, r)) Prod.snd) = 1 :=
  replay_breaks_binding S H T Prod.snd complete A (replayable_of_challengeFree free rfl) hr

section Sharp

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- A replay with unchanged context and digest is never a transcript change. -/
theorem replay_malleate_eq_zero (A : Binder S T σ) {x : M × R}
    (hx : H.bind x = H.bind T.intent) : ihatMalleateAdv S H T (A.replay x) = 0 := by
  unfold ihatMalleateAdv
  refine test_eq_zero _ _ fun t ht => ?_
  obtain ⟨q, pf, -, -, rfl⟩ := replay_support S H T A x ht
  simp [changed, hx]

/-- If the proof ignores the challenge, a replay with a new digest is a transcript change with
probability one: the malleability term of `bindingGame_le` is attained. -/
theorem challengeFree_malleate_eq_one (complete : S.cfg.redeemSys.Complete)
    (free : ChallengeFree S) (A : Binder S T σ) {x : M × R}
    (hred : H.red x.1 = H.red T.intent.1) (hne : H.bind T.intent ≠ H.bind x) :
    ihatMalleateAdv S H T (A.replay x) = 1 := by
  unfold ihatMalleateAdv
  refine test_eq_one _ _ fun t ht => ?_
  obtain ⟨ha, he⟩ := replay_accepts S H T complete A (replayable_of_challengeFree free hred) ht
  simp [changed, ha, he, hne]

variable [DecidableEq M] [DecidableEq R]

/-- A replay with unchanged context and digest is a collision of the binding function. -/
theorem replay_collision_eq_one (A : Binder S T σ) {x : M × R}
    (hx : H.bind x = H.bind T.intent) (hne : T.intent ≠ x) :
    crAdv H (collisionFinder S H T (A.replay x)) = 1 := by
  unfold crAdv collisionFinder
  rw [Functor.map_map]
  refine test_eq_one _ _ fun t ht => ?_
  obtain ⟨q, pf, -, -, rfl⟩ := replay_support S H T A x ht
  simp [hx, hne]

/-- **The bound of `bindingGame_le`, hence of `S3a` and `S3b`, is attained.** For a replay
with unchanged context and digest it reads `1 = 0 + 1`: the collision term cannot be dropped. -/
theorem bindingGame_le_sharp {X : Type} [DecidableEq X] (field : M × R → X)
    (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ) {x : M × R}
    (hx : H.bind x = H.bind T.intent) (hf : field T.intent ≠ field x) :
    Experiment.succProbability (bindingGame S H T (A.replay x) field) =
      ihatMalleateAdv S H T (A.replay x) + crAdv H (collisionFinder S H T (A.replay x)) := by
  rw [replay_breaks_binding S H T field complete A (replayable_of_bind_eq hx) hf,
    replay_malleate_eq_zero S H T A hx,
    replay_collision_eq_one S H T A hx fun e => hf (congrArg field e), zero_add]

end Sharp

end Replay

/-! ### Redemption context: one grant at two Moderators -/

section Plans

variable {C : IhatCarriers} [DecidableEq C.PK] {M R σ : Type} {u v : ℕ}

/-- `Schedule` without its reservation rule `fresh`. All other fields are the same. -/
structure Plan (S : IhatScheme C) (H : Binding C M R) (u v : ℕ) where
  pk : Fin u → C.PK
  epoch : Fin u → C.Context
  policy : Fin v → EndorsementPolicy C.PK C.Context
  intent : Fin v → M × R
  slot : Bool → Fin v → Fin u
  issuer : Bool → (i : Fin v) → Fin (policy i).anchorSet.length
  index : Bool → Fin v → Fin 65536
  valid : ∀ i, (policy i).WellFormed
  showCap : ∀ i, withinCap S.cfg.maxShowsCap (policy i).presentationLimit = true
  anchorCap : ∀ i, withinCap S.cfg.maxAnchorsCap (policy i).anchorSet.length = true
  member : ∀ b i, (policy i).anchorSet[issuer b i] = pk (slot b i)
  sameEpoch : ∀ b i, (policy i).issuanceContext = epoch (slot b i)
  inRange : ∀ b i, (index b i).val < (policy i).presentationLimit

variable {S : IhatScheme C} {H : Binding C M R}

/-- Forget that a schedule obeys the reservation rule. -/
abbrev Schedule.toPlan (P : Schedule S H u v) : Plan S H u v :=
  ⟨P.pk, P.epoch, P.policy, P.intent, P.slot, P.issuer, P.index, P.valid, P.showCap,
    P.anchorCap, P.member, P.sameEpoch, P.inRange⟩

namespace Plan

variable (P : Plan S H u v)

/-- The reservation rule of `Schedule`: no `(token, ctx_red, show_index)` is used twice. -/
def Fresh : Prop :=
  ∀ b, Function.Injective fun i => (P.slot b i, H.red (P.intent i).1, P.index b i)

/-- The per-Moderator rule: each origin has its own allowance of show indices, and no
`(token, origin, show_index)` is used twice. -/
def Reserved : Prop :=
  ∀ b, Function.Injective fun i => (P.slot b i, (P.intent i).1, P.index b i)

/-- A plan obeying the reservation rule is a schedule. -/
def toSchedule (h : P.Fresh) : Schedule S H u v :=
  ⟨P.pk, P.epoch, P.policy, P.intent, P.slot, P.issuer, P.index, P.valid, P.showCap,
    P.anchorCap, P.member, P.sameEpoch, P.inRange, h⟩

variable {P}

/-- The rule of `Schedule` implies the per-Moderator rule. -/
theorem Fresh.reserved (h : P.Fresh) : P.Reserved := fun b i j e => h b (by
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1, congrArg H.red e.2.1, e.2.2⟩)

/-- When `ctx_red` separates origins, the per-Moderator rule is the rule of `Schedule`. -/
theorem Reserved.fresh (h : P.Reserved) (inj : Function.Injective H.red) : P.Fresh :=
  fun b i j e => h b (by
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, inj e.2.1, e.2.2⟩)

variable (P)

/-- The public statement of presentation `i`, as `Schedule.stmt`. -/
def stmt (i : Fin v) (nf : C.Nullifier) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params (P.policy i) (P.intent i)) nf

/-- A checked signature on every commitment, as `Schedule.Responses`. -/
abbrev Responses (cs : Fin u → C.Com) :=
  {s : Fin u → C.Sig // ∀ j, S.cfg.mint.sig.verify (P.pk j)
    (S.cfg.mint.tag (cs j) (P.epoch j)) (s j) = true}

/-- The blinded requests, as `Schedule.blind`. -/
def blind (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening) (j : Fin u) : C.Com :=
  S.cfg.mint.com.eval ⟨keys j, P.epoch j⟩ (rs j)

/-- The nullifier revealed by presentation `i` on side `b`. -/
def nullifier (b : Bool) (keys : Fin u → C.NfKey) (i : Fin v) : C.Nullifier :=
  S.cfg.deriveNf (keys (P.slot b i)) (H.red (P.intent i).1) (P.index b i).val

/-- The honest statement and witness of presentation `i`, as `Schedule.proofInput`. -/
def proofInput (b : Bool) (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening)
    (s : P.Responses (P.blind keys rs)) (i : Fin v) : ProofInput S := by
  let j := P.slot b i
  refine ⟨(P.stmt i (P.nullifier b keys i),
    ⟨(P.issuer b i).val, keys j, rs j, (P.index b i).val, s.val j⟩),
    (S.cfg.redeemRel_iff _ _).mpr ?_⟩
  refine ⟨?_, P.showCap i, P.anchorCap i, (P.issuer b i).isLt, P.inRange b i, rfl, ?_⟩
  · change IHAT.validAnchorSet (P.policy i).anchorSet = true
    have hn := List.ne_nil_of_length_pos (P.valid i).length_anchorSet_pos
    simp [IHAT.validAnchorSet, hn, (P.valid i).nodup_anchorSet]
  · change S.cfg.mint.sig.verify (P.policy i).anchorSet[P.issuer b i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨keys j, (P.policy i).issuanceContext⟩ (rs j))
        (P.policy i).issuanceContext) (s.val j) = true
    rw [P.member, P.sameEpoch]
    exact s.property j

end Plan

/-- Joint malicious Anchors for a plan, as `Issuers`. -/
abbrev PlanIssuers (P : Plan S H u v) (σ : Type) :=
  (cs : Fin u → C.Com) → ProbComp (σ × Option (P.Responses cs))

section Game

variable [Fintype C.NfKey] [Nonempty C.NfKey] (P : Plan S H u v) (A : PlanIssuers P σ)

/-- The view of the colluding Anchors and Moderators: the program of `realView`, without the
proof oracle and without the reservation rule. -/
noncomputable def planView (b : Bool) : ProbComp (View C v σ) := do
  let k ← ProbComp.uniform (Fin u → C.NfKey)
  let r ← OracleComp.replicateFin u S.cfg.mint.com.openSample
  let z ← A (P.blind k r)
  match z.2 with
  | none => return (z.1, none)
  | some s =>
    let pf ← OracleComp.pi fun i =>
      S.cfg.redeemSys.prove (P.proofInput b k r s i).val.1 (P.proofInput b k r s i).val.2
    return (z.1, some fun i => ⟨P.nullifier b k i, pf i⟩)

/-- The left-or-right experiment of `unlinkGame` for a plan. -/
noncomputable def planGame (D : View C v σ → Experiment) (b : Bool) : Experiment :=
  planView P A b >>= D

/-- Distinguishing the two sides of a plan. -/
noncomputable def planAdv (D : View C v σ → Experiment) : ℝ≥0 :=
  Experiment.advantage (planGame P A D false) (planGame P A D true)

end Game

/-- **Same experiment.** On a schedule the plan game is the game of `unlinkability`. -/
theorem planGame_eq [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C)
    (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (D : View C v σ → Experiment)
    (b : Bool) : planGame P.toPlan A D b = unlinkGame S P A D b := by
  simp only [planGame, planView, unlinkGame, realView, viewProgram, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, bind_assoc]
  refine bind_congr fun k => bind_congr fun r => bind_congr fun z => ?_
  obtain ⟨st, o⟩ := z
  cases o with
  | none => simp
  | some s =>
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, bind_assoc, pure_bind]
    rfl

end Plans

section Cross

variable {C : IhatCarriers} [DecidableEq C.PK] {M R σ : Type} {u : ℕ}

/-- `CrossChallenge` without the reservation rule: one grant at two Moderator origins on the
`false` side, two grants on the `true` side. -/
structure CrossPlan (S : IhatScheme C) (H : Binding C M R) (u : ℕ) where
  plan : Plan S H u 2
  distinct : (plan.intent 0).1 ≠ (plan.intent 1).1
  same : plan.slot false 0 = plan.slot false 1
  different : plan.slot true 0 ≠ plan.slot true 1

variable {H : Binding C M R}

/-- A cross challenge is a cross plan. -/
abbrev CrossChallenge.toCrossPlan [Fintype C.NfKey] [Nonempty C.NfKey] {S : IhatPrivScheme C}
    (Q : CrossChallenge S H u) : CrossPlan S.toIhatScheme H u :=
  ⟨Q.plan.toPlan, Q.distinct, Q.same, Q.different⟩

namespace CrossPlan

variable {S : IhatScheme C} (Q : CrossPlan S H u)

/-- Every cross plan obeys the per-Moderator rule, whatever its show indices. -/
theorem reserved : Q.plan.Reserved := by
  intro b i j e
  simp only [Prod.mk.injEq] at e
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd e.2.1 Q.distinct
  · exact absurd e.2.1.symm Q.distinct
  · rfl

/-- When `ctx_red` separates the two origins, a cross plan obeys the rule of `Schedule`. -/
theorem fresh (sep : H.red (Q.plan.intent 0).1 ≠ H.red (Q.plan.intent 1).1) :
    Q.plan.Fresh := by
  intro b i j e
  simp only [Prod.mk.injEq] at e
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd e.2.1 sep
  · exact absurd e.2.1.symm sep
  · rfl

/-- **A fixed context leaves one allowance for all Moderators.** If the two origins share
`ctx_red`, a plan that shows one grant at both under the same show index is not a `Schedule`.
Under `fresh`, a show index used at one origin is then spent at the other, so `P_CROSS` only
covers Clients that share a single allowance across Moderators. -/
theorem not_fresh_of_fixed (fixed : H.red (Q.plan.intent 0).1 = H.red (Q.plan.intent 1).1)
    (sameIndex : Q.plan.index false 0 = Q.plan.index false 1) : ¬ Q.plan.Fresh := by
  intro h
  have e := @h false 0 1 (by simp only [Q.same, fixed, sameIndex])
  exact absurd e (by decide)

/-- The reuse side reveals one nullifier twice. -/
def Linked : Prop :=
  ∀ k : Fin u → C.NfKey, Q.plan.nullifier false k 0 = Q.plan.nullifier false k 1

/-- Fixed context: the origins share `ctx_red` and the Client uses one show index at both. -/
theorem linked_of_fixed (fixed : H.red (Q.plan.intent 0).1 = H.red (Q.plan.intent 1).1)
    (sameIndex : Q.plan.index false 0 = Q.plan.index false 1) : Q.Linked := by
  intro k
  simp only [Plan.nullifier, Q.same, fixed, sameIndex]

/-- A nullifier that ignores the redemption context, with one show index at both origins. -/
theorem linked_of_ctxFree (free : ∀ k c c' i, S.cfg.deriveNf k c i = S.cfg.deriveNf k c' i)
    (sameIndex : Q.plan.index false 0 = Q.plan.index false 1) : Q.Linked := by
  intro k
  simp only [Plan.nullifier, Q.same, sameIndex]
  exact free _ _ _ _

/-- The cross challenge of a plan whose two origins have distinct `ctx_red`. -/
def challenge [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C)
    (Q : CrossPlan S.toIhatScheme H u)
    (sep : H.red (Q.plan.intent 0).1 ≠ H.red (Q.plan.intent 1).1) : CrossChallenge S H u :=
  ⟨Q.plan.toSchedule (Q.fresh sep), Q.distinct, Q.same, Q.different⟩

end CrossPlan

/-- Anchors that complete issuance instead of aborting. -/
def Completes {S : IhatScheme C} {v : ℕ} {P : Plan S H u v} (A : PlanIssuers P σ) : Prop :=
  ∀ cs, ∀ z ∈ (A cs).eval.support, z.2.isSome = true

section Link

variable [DecidableEq C.Nullifier]

/-- Accept unless two distinct nullifiers arrive. -/
def linkTest (w : View C 2 σ) : Bool :=
  match w.2 with
  | none => true
  | some q => decide ((q 0).nf = (q 1).nf)

/-- The linking observer. It is deterministic and reads neither proofs nor Anchor state. -/
def linker (w : View C 2 σ) : Experiment := pure (linkTest w)

variable [Fintype C.NfKey] [Nonempty C.NfKey] {S : IhatScheme C} (Q : CrossPlan S H u)
  (A : PlanIssuers Q.plan σ)

/-- Two independent grants reveal equal nullifiers at their scheduled coordinates. -/
noncomputable def CrossPlan.collision : Experiment := do
  let k ← ProbComp.uniform (Fin u → C.NfKey)
  return decide (Q.plan.nullifier true k 0 = Q.plan.nullifier true k 1)

/-- On the reuse side the observer accepts on every run. -/
theorem linker_reuse_eval (link : Q.Linked) :
    (planGame Q.plan A linker false).eval = PMF.pure true := by
  unfold planGame planView
  simp only [bind_assoc]
  refine eval_bind_eq_pure _ _ _ fun k _ => ?_
  refine eval_bind_eq_pure _ _ _ fun r _ => ?_
  refine eval_bind_eq_pure _ _ _ fun z _ => ?_
  obtain ⟨st, o⟩ := z
  cases o with
  | none => simp [linker, linkTest]
  | some s =>
    simp only [bind_assoc, pure_bind]
    refine eval_bind_eq_pure _ _ _ fun pf _ => ?_
    simp [linker, linkTest, link k]

/-- On the two-grant side, if issuance completes, the observer accepts exactly on a collision
of the two grants. -/
theorem linker_distinct_eval (complete : Completes A) :
    (planGame Q.plan A linker true).eval = Q.collision.eval := by
  unfold planGame planView CrossPlan.collision
  simp only [bind_assoc, ProbComp.eval_bind (ProbComp.uniform (Fin u → C.NfKey))]
  congr 1
  funext k
  rw [ProbComp.eval_pure]
  refine eval_bind_eq_pure _ _ _ fun r _ => ?_
  refine eval_bind_eq_pure _ _ _ fun z hz => ?_
  have hc := complete _ z hz
  obtain ⟨st, o⟩ := z
  cases o with
  | none => simp at hc
  | some s =>
    simp only [bind_assoc, pure_bind]
    refine eval_bind_eq_pure _ _ _ fun pf _ => ?_
    simp [linker, linkTest]

/-- **Probability-one cross-Moderator linkability.** When the reuse side is linked, in
particular under a fixed `ctx_red` with one show index at both origins, the observer accepts
with probability one, for every behaviour of the issuing Anchors. -/
theorem crossModLink_prob_one (link : Q.Linked) :
    Experiment.succProbability (planGame Q.plan A linker false) = 1 := by
  simp [Experiment.succProbability, Game.succProbability, linker_reuse_eval Q A link]

/-- For every behaviour of the issuing Anchors, the observer's advantage is the probability
that it rejects on the two-grant side. -/
theorem linker_advantage (link : Q.Linked) : planAdv Q.plan A linker =
    1 - Experiment.succProbability (planGame Q.plan A linker true) := by
  unfold planAdv Experiment.advantage
  rw [linker_reuse_eval Q A link, Game.advantage_pure_true_left, Game.failProbability_eq]

/-- **A fixed `ctx_red` breaks `P_CROSS`.** Against Anchors that complete issuance, the
observer's advantage is one minus the probability that two independent grants collide. -/
theorem fixedCtxRed_breaks_P_CROSS (link : Q.Linked) (complete : Completes A) :
    planAdv Q.plan A linker = 1 - Experiment.succProbability Q.collision := by
  rw [linker_advantage Q A link, Experiment.succProbability, linker_distinct_eval Q A complete]

/-- **Advantage one.** If the nullifiers of the two grants never coincide at the scheduled
coordinates, the observer is always right. With one `ctx_red` and equal show indices on the
two-grant side this hypothesis fails: the grants draw equal keys with probability
`1 / |Key|`, and then reveal equal nullifiers. The general statement is the previous one. -/
theorem fixedCtxRed_advantage_eq_one (link : Q.Linked) (complete : Completes A)
    (sep : ∀ k, Q.plan.nullifier true k 0 ≠ Q.plan.nullifier true k 1) :
    planAdv Q.plan A linker = 1 := by
  have h : Q.collision.eval = PMF.pure false :=
    eval_bind_eq_pure _ _ _ fun k _ => by rw [ProbComp.eval_pure, decide_eq_false (sep k)]
  rw [fixedCtxRed_breaks_P_CROSS Q A link complete]
  simp [Experiment.succProbability, Game.succProbability, h]

end Link

section Strict

variable [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C)

/-- **Separated contexts restore `P_CROSS`.** When `ctx_red` separates the two origins, every
cross plan is a cross challenge, and the bound of `P_CROSS` holds for every observer. -/
theorem separatedCtxRed_P_CROSS [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (Q : CrossPlan S.toIhatScheme H u)
    (sep : H.red (Q.plan.intent 0).1 ≠ H.red (Q.plan.intent 1).1)
    (A : PlanIssuers Q.plan σ) (D : View C 2 σ → Experiment) :
    planAdv Q.plan A D ≤ 2 * ihatSimAdv S (Q.challenge S sep).plan A D := by
  have e : ∀ b, planGame Q.plan A D b = unlinkGame S (Q.challenge S sep).plan A D b :=
    fun b => planGame_eq S (Q.challenge S sep).plan A D b
  unfold planAdv
  rw [e, e]
  exact P_CROSS S (Q.challenge S sep) A D

variable [DecidableEq C.Nullifier]

/-- **The left side of `P_CROSS` itself.** For a genuine cross challenge whose reuse side is
linked, which `fresh` permits only when the nullifier fails to separate distinct coordinates,
the advantage bounded by `P_CROSS` is one minus the collision probability. -/
theorem linked_breaks_P_CROSS (Q : CrossChallenge S H u) (link : Q.toCrossPlan.Linked)
    (A : Issuers Q.plan σ) (complete : Completes (P := Q.plan.toPlan) A) :
    unlinkAdv S Q.plan A linker = 1 - Experiment.succProbability Q.toCrossPlan.collision := by
  rw [← fixedCtxRed_breaks_P_CROSS Q.toCrossPlan A link complete]
  unfold planAdv unlinkAdv
  rw [planGame_eq, planGame_eq]

/-- **`P_CROSS` cannot drop its simulation term.** In the situation of
`linked_breaks_P_CROSS` the simulation gap is at least half the linking advantage. -/
theorem P_CROSS_simAdv_ge [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (Q : CrossChallenge S H u) (link : Q.toCrossPlan.Linked)
    (A : Issuers Q.plan σ) (complete : Completes (P := Q.plan.toPlan) A) :
    1 - Experiment.succProbability Q.toCrossPlan.collision ≤
      2 * ihatSimAdv S Q.plan A linker := by
  rw [← linked_breaks_P_CROSS S Q link A complete]
  exact P_CROSS S Q A linker

end Strict

end Cross

/-! ### Tag: issuance context and salt -/

section Tag

variable {C : IhatCarriers} [DecidableEq C.PK] (S : IhatScheme C)

/-- A tag that omits the issuance context. -/
def ContextFreeTag : Prop := ∀ c x x', S.cfg.mint.tag c x = S.cfg.mint.tag c x'

/-- Signature verification that omits the salt. -/
def SaltFree : Prop := ∀ pk t s s' b, S.verifyBody pk t s b = S.verifyBody pk t s' b

variable {S}

/-- Without the issuance context, one commitment under two epochs is a tag collision with
probability one. The collision assumption behind the second term of `ihatOneMoreAdv_le` is
then false. -/
theorem ctxFreeTag_collision_prob_one [DecidableEq C.Com] [DecidableEq C.Context]
    [DecidableEq C.Target] (free : ContextFreeTag S) (c : C.Com) {x x' : C.Context}
    (hx : x ≠ x') :
    Experiment.succProbability
      (ihatTagCollisionExperiment S.cfg (pure (some (⟨c, x⟩, ⟨c, x'⟩)))) = 1 := by
  simp [ihatTagCollisionExperiment, ihatTagDistinct, S.proofFree, free c x x', hx,
    Experiment.succProbability, Game.succProbability]

/-- **A grant of one epoch is a grant of every epoch.** Without the issuance context in the
tag, a response issued in epoch `x` to a commitment that names epoch `st.ctxIss` is a
redemption witness in epoch `st.ctxIss`, while the grant is recorded under `x`. -/
theorem ctxFreeTag_grant_transfer (free : ContextFreeTag S) (st : Statement C)
    (i : Fin st.anchors.length) (k : C.NfKey) (r : C.Opening) (j : ℕ) (s : C.Sig)
    (x : C.Context) (valid : IHAT.validAnchorSet st.anchors = true)
    (showCap : withinCap S.cfg.maxShowsCap st.maxShows = true)
    (anchorCap : withinCap S.cfg.maxAnchorsCap st.anchors.length = true)
    (hj : j < st.maxShows) (hnf : S.cfg.deriveNf k st.ctxRed j = st.nf)
    (issued : S.cfg.mint.sig.verify st.anchors[i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k, st.ctxIss⟩ r) x) s = true) :
    S.cfg.redeemSys.rel st ⟨i, k, r, j, s⟩ := by
  refine (S.cfg.redeemRel_iff _ _).mpr ⟨valid, showCap, anchorCap, i.isLt, hj, hnf, ?_⟩
  rw [free _ st.ctxIss x]
  exact issued

/-- **A salt that is not verified is not bound.** From any valid response, replacing the salt
gives a different valid response on the same tag, without the signing key. -/
theorem unboundSalt_response_malleable (free : SaltFree S) (pk : C.PK) (t : C.Target)
    (sig : C.Sig) (h : S.cfg.mint.sig.verify pk t sig = true) :
    ∃ sig', sig' ≠ sig ∧ S.cfg.mint.sig.verify pk t sig' = true := by
  obtain ⟨fin, -, card, -⟩ := S.saltUniform
  obtain ⟨salt, hsalt⟩ := @Fintype.exists_ne_of_one_lt_card _ fin card (S.pack.symm sig).1
  refine ⟨S.pack (salt, (S.pack.symm sig).2), fun e => hsalt ?_, ?_⟩
  · have := congrArg (fun z => (S.pack.symm z).1) e
    simpa using this
  · rw [S.verify_eq, free pk t salt (S.pack.symm sig).1, ← S.verify_eq, Prod.mk.eta,
      Equiv.apply_symm_apply]
    exact h

/-- **Tag ablation.** Without the issuance context every response verifies in every epoch.
Without the salt every response has a second valid form. Both are explicit and certain. -/
theorem unsaltedTag_collision_ablation :
    (ContextFreeTag S → ∀ pk c x x' sig,
      S.cfg.mint.sig.verify pk (S.cfg.mint.tag c x) sig = true →
        S.cfg.mint.sig.verify pk (S.cfg.mint.tag c x') sig = true) ∧
    (SaltFree S → ∀ pk t sig, S.cfg.mint.sig.verify pk t sig = true →
      ∃ sig', sig' ≠ sig ∧ S.cfg.mint.sig.verify pk t sig' = true) :=
  ⟨fun free pk c x x' sig h => by rwa [free c x' x],
    fun free pk t sig h => unboundSalt_response_malleable free pk t sig h⟩

end Tag

/-! ### A model in which every attack applies

The hypotheses above are consistent. In the following scheme every signature and proof
verifies, so it has no security; it only shows that the structures are inhabited and that
advantage one is reached. -/

namespace Witness

/-- Two keys, two contexts, and a nullifier that reveals `ctx_red` and whether the show index
is zero. -/
abbrev carriers : IhatCarriers where
  PK := Unit
  SK := Unit
  Context := Bool
  Challenge := Unit
  NfKey := Bool
  Nullifier := Bool × Bool
  Com := Unit
  Opening := Unit
  Target := Unit
  Sig := Bool × Unit
  IssueProof := Unit
  RedeemProof := Unit

/-- The trivial commitment. -/
def com : BlindCom (IhatComMsg carriers.NfKey carriers.Context) carriers.Com carriers.Opening :=
  ⟨pure (), fun _ _ => ()⟩

/-- A signature is a uniform salt bit; every signature verifies. -/
noncomputable def sig : Signature.Scheme carriers.PK carriers.SK carriers.Target carriers.Sig :=
  ⟨pure ((), ()), fun _ _ => do
    let salt ← ProbComp.uniform Bool
    return (salt, ()), fun _ _ _ => true⟩

/-- Proof-free issuance, and a redemption proof system that accepts everything. -/
noncomputable def config : IhatConfig carriers where
  nfKeyGen := ProbComp.uniform Bool
  deriveNf := fun _ c i => (c, decide (i = 0))
  proofFreeIssue := true
  mint := ⟨com, fun _ _ => (), sig, ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true,
    fun _ => pure ()⟩⟩
  redeemSys := ⟨IhatRedeemRel (C := carriers) none none (fun _ c i => (c, decide (i = 0))) com
    (fun _ _ => ()) sig, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩
  issueRel_iff := fun _ _ => by simp [IhatIssueRel]
  redeemRel_iff := fun _ _ => Iff.rfl

/-- The salted proof-free scheme on these carriers. -/
noncomputable def scheme : IhatScheme carriers where
  cfg := config
  proofFree := rfl
  emptyProof := inferInstanceAs (Subsingleton Unit)
  acceptIssue := fun _ _ => rfl
  Salt := Bool
  Body := Unit
  pack := Equiv.refl _
  saltGen := ProbComp.uniform Bool
  saltUniform := ⟨inferInstance, inferInstance, by simp, rfl⟩
  signBody := fun _ _ _ => pure ()
  verifyBody := fun _ _ _ _ => true
  sign_eq := fun _ _ => by simp [config, sig]
  verify_eq := fun _ _ _ _ => rfl

/-- The same scheme with its uniform keys. -/
noncomputable def priv : IhatPrivScheme carriers where
  toIhatScheme := scheme
  uniformKeys := rfl
  dummy := ⟨false, false⟩

/-- Every ablated property holds in this model, and its proof system is complete. -/
theorem ablated : scheme.cfg.redeemSys.Complete ∧ ChallengeFree scheme ∧
    ContextFreeTag scheme ∧ SaltFree scheme :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Fixed context: both origins have the same `ctx_red`, and the digest omits the request. -/
def fixed : Binding carriers Bool Bool := ⟨fun _ => false, fun _ _ => ()⟩

/-- Separated context: `ctx_red` is the origin. -/
def separated : Binding carriers Bool Bool := ⟨id, fun _ _ => ()⟩

/-- One Anchor, show limit two. -/
def policy : EndorsementPolicy carriers.PK carriers.Context :=
  ⟨TokenType.voleIhat, false, 2, [⟨(), ""⟩]⟩

/-- The policy meets the Moderator Protocol's requirements. -/
theorem policy_wf : policy.WellFormed :=
  ⟨by decide, by decide, by simp [policy], by simp [policy, EndorsementPolicy.anchorSet]⟩

/-- Two grants and two presentations, one per origin. The reuse side shows grant `0` twice
at index `0`; the other side shows grants `0` and `1` at indices `0` and `1`. -/
def plan (H : Binding carriers Bool Bool) : Plan scheme H 2 2 where
  pk := fun _ => ()
  epoch := fun _ => false
  policy := fun _ => policy
  intent := fun i => (decide (i = 1), false)
  slot := fun b i => if b then i else 0
  issuer := fun _ _ => ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩
  index := fun b i => if b then Fin.castLE (by decide) i else 0
  valid := fun _ => policy_wf
  showCap := fun _ => rfl
  anchorCap := fun _ => rfl
  member := fun _ _ => rfl
  sameEpoch := fun _ _ => rfl
  inRange := fun b i => by
    cases b
    · exact Nat.zero_lt_two
    · exact i.isLt

/-- The cross-Moderator plan, for either binding. -/
def cross (H : Binding carriers Bool Bool) : CrossPlan scheme H 2 :=
  ⟨plan H, by simp [plan], rfl, by simp [plan]⟩

/-- Anchors that sign every request. -/
def issuers (H : Binding carriers Bool Bool) : PlanIssuers (cross H).plan Unit :=
  fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)

/-- **Fixed context, advantage exactly one.** All hypotheses of
`fixedCtxRed_advantage_eq_one` hold together. -/
theorem fixed_advantage_eq_one : planAdv (cross fixed).plan (issuers fixed) linker = 1 := by
  refine fixedCtxRed_advantage_eq_one _ _ ((cross fixed).linked_of_fixed rfl rfl) ?_ ?_
  · intro cs z hz
    supp_cases hz [issuers]
    rfl
  · intro k
    change ((false, true) : Bool × Bool) ≠ (false, false)
    decide

/-- **Separated context.** The same plan is a genuine `CrossChallenge`. -/
noncomputable def challenge : CrossChallenge priv separated 2 :=
  (cross separated).challenge priv (by decide)

/-- **Separated context, bounded advantage.** All hypotheses of `P_CROSS`, including those on
the carriers, hold in this model, and its bound applies to the plan game. -/
theorem separated_bound (D : View carriers 2 Unit → Experiment) :
    planAdv (cross separated).plan (issuers separated) D ≤
      2 * ihatSimAdv priv challenge.plan (issuers separated) D :=
  separatedCtxRed_P_CROSS priv (cross separated) (by decide) (issuers separated) D

/-- An honest presentation to origin `false` for request `false`. -/
def target : Target scheme Bool Bool where
  intent := (false, false)
  policy := policy
  issuer := ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩
  index := ⟨0, by decide⟩
  valid := by decide
  showCap := rfl
  anchorCap := rfl

/-- An Anchor that signs the target's request. The continuation is replaced by `replay`. -/
def binder : Binder scheme target Unit :=
  ⟨fun _ => pure (⟨(true, ()), rfl⟩, ()), fun _ _ pf => pure ⟨(false, false), policy, pf⟩⟩

/-- **Request replay with probability one.** All hypotheses of `unboundDigest_S3a_prob_one`
hold together. -/
theorem request_replay_eq_one : Experiment.succProbability
    (bindingGame scheme fixed target (binder.replay (target.intent.1, true)) Prod.snd) = 1 :=
  unboundDigest_S3a_prob_one scheme fixed target ablated.1 binder (by decide) rfl

/-- **Origin replay with probability one.** All hypotheses of `fixedCtxRed_S3b_prob_one` hold
together. -/
theorem origin_replay_eq_one : Experiment.succProbability
    (bindingGame scheme fixed target (binder.replay (true, target.intent.2)) Prod.fst) = 1 :=
  fixedCtxRed_S3b_prob_one scheme fixed target ablated.1 binder (by decide) rfl

end Witness

end MoleSpec.Endorsement
