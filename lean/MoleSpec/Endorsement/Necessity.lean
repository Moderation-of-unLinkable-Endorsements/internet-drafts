module

public import MoleSpec.Endorsement.Binding
public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Guess
public import MoleSpec.Endorsement.Privacy
public import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Necessity of the bound inputs

Each section removes one input from what a presentation binds and gives an explicit attack on
the corresponding game. The replay and grant-transfer attacks use completeness of the redemption
proof (and signature correctness for the `rateGame` transfer), and require non-aborting issuance
where an honest presentation must be produced.

* **Challenge digest** (Moderator Protocol "Issuance", Anchor Protocol
  `{#presentation-verification}`). When issuance completes (`Binder.Completes`), forwarding an
  honest presentation under another request or origin wins the binding game with probability one
  whenever the digest, the redemption context or the proof fails to bind it:
  `replay_breaks_binding`, `unboundDigest_S3a_prob_one`, `fixedCtxRed_S3b_prob_one`,
  `unboundChallengeDigest_breaks_S3`. The bound of `bindingGame_le` is attained:
  `bindingGame_le_sharp` (and `challengeFree_malleate_eq_one` for the malleability term).
* **Redemption context** (Anchor Protocol `{#presentation-creation}`). `Schedule` extends `Plan`
  with `fresh`, forbidding repeated `(token, ctx_red, show_index)` coordinates; `planGame_eq`
  shows that `planGame` agrees with `unlinkGame` on every `Schedule`. If `ctx_red` does not
  separate two origins, a Client using its allowance independently at each origin reveals one
  nullifier twice (`crossModLink_prob_one`, a one-sided reuse-world detection probability under
  `Completes`). The distinguishing advantage is `1 - Pr[Q.collision]`
  (`fixedCtxRed_breaks_P_CROSS`, `fixedCtxRed_breaks_P_CROSS_of_eq`). A 1-query PRF reduction
  (`CrossPlan.collisionPRF`, `CrossPlan.collision_le`) bounds `Pr[Q.collision]` by
  `1 / |Nullifier| + PRF.advantage`, yielding `1 - 1 / |Nullifier| - PRF.advantage ≤ planAdv`
  (`fixedCtxRed_planAdv_ge`, `fixedCtxRed_planAdv_ge_of_eq`) even for equal show indices `(0, 0)`
  and `presentationLimit = 1`. The only alternative is one allowance shared across Moderators
  (`CrossPlan.not_fresh_of_fixed`). When `ctx_red` separates the origins, `P_CROSS` applies
  (`separatedCtxRed_P_CROSS`).
* **Tag and salt** (VOLE-IHAT `{#security}`). Without the issuance context, a grant issued in one
  epoch transfers to a distinct epoch: `ctxFreeTag_grant_transfer` (relation level),
  `ctxFreeTag_breaks_S1` and `ctxFreeTag_breaks_S2` (1-query `rateGame` wins with probability
  one), and `ctxFreeTag_collision_prob_one`. A salt that verification ignores (`SaltFree`) can be
  replaced by anyone: `unboundSalt_response_malleable`. Both are collected in
  `tag_and_salt_ablation`. The salt conjunct captures signature-response malleability when
  `|Salt| > 1`, not an unsalted tag (`Salt = Unit`) or the one-more-UOV motivation for salting;
  because `S1` and `S2` charge unforgeability of the packaged salted signature as a whole, it is
  not an attack on `S1` or `S2`.
* **Consistency.** `Witness` uses a key-dependent full function table
  `Bool × Fin 65536 → Fin 4` (`PRF.advantage = 0` everywhere), `Challenge := Bool`,
  `presentationLimit = 1`, and equal show indices `(0, 0)` on both sides: `fixed` gives
  `planAdv = 3 / 4` strictly from the `ctx_red` collision, while `separated` gives
  `ihatSimAdv = 0` and `planAdv = 0`. It also instantiates the remaining necessity theorems.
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

/-- An Anchor issuance phase in `Binder` that always returns a verified signature instead of
aborting. Required only by replay attacks, never by `S3a`, `S3b`, or `malleability_discharge`. -/
def Binder.Completes {S : IhatScheme C} {T : Target S M R} (A : Binder S T σ) : Prop :=
  ∀ c, ∀ z ∈ (A.issue c).eval.support, z.2.isSome = true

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

/-- Every completed replayed transcript is an honest proof for the target, relabelled with `x`. -/
theorem replay_support_some (A : Binder S T σ) (x : M × R) {t : BindTrace C M R}
    (ht : some t ∈ (bindingTrace S H T (A.replay x) false).eval.support) :
    ∃ (q : ProofInput S) (pf : C.RedeemProof),
      q.val.1 = Target.stmt S H T q.val.1.nf ∧
      pf ∈ (S.cfg.redeemSys.prove q.val.1 q.val.2).eval.support ∧
      t = (q.val.1.nf, ⟨x, T.policy, pf⟩) := by
  simp only [bindingTrace, prepare, Binder.replay, Bool.false_eq_true, ↓reduceIte, bind_assoc,
    pure_bind] at ht
  supp_cases ht with ⟨k, -, r, -, ⟨st, resp?⟩, -, hrest⟩
  cases resp? with
  | none =>
    simp only [Option.map_none, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  | some s =>
    simp only [Option.map_some] at hrest
    supp_cases hrest with ⟨pf, hpf, heq⟩
    exact ⟨_, pf, rfl, hpf, Option.some.inj heq⟩

/-- When issuance completes, every reachable replayed transcript is `some` honest proof for the
target, relabelled with `x`. -/
theorem replay_support (A : Binder S T σ) (issues : A.Completes) (x : M × R)
    {t? : Option (BindTrace C M R)}
    (ht : t? ∈ (bindingTrace S H T (A.replay x) false).eval.support) :
    ∃ (q : ProofInput S) (pf : C.RedeemProof),
      q.val.1 = Target.stmt S H T q.val.1.nf ∧
      pf ∈ (S.cfg.redeemSys.prove q.val.1 q.val.2).eval.support ∧
      t? = some (q.val.1.nf, ⟨x, T.policy, pf⟩) := by
  cases t? with
  | some t =>
    obtain ⟨q, pf, hq, hpf, rfl⟩ := replay_support_some S H T A x ht
    exact ⟨q, pf, hq, hpf, rfl⟩
  | none =>
    simp only [bindingTrace, prepare, Binder.replay, Bool.false_eq_true, ↓reduceIte, bind_assoc,
      pure_bind] at ht
    supp_cases ht with ⟨k, -, r, -, ⟨st, resp?⟩, hz, hrest⟩
    have hc := issues _ _ hz
    cases resp? with
    | none => simp at hc
    | some s =>
      simp only [Option.map_some] at hrest
      supp_cases hrest with ⟨pf, -, heq⟩
      exact nomatch heq

/-- With a complete proof system and non-aborting issuance, the Moderator accepts every replay at
a replay target. -/
theorem replay_accepts (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ)
    (issues : A.Completes) {x : M × R} (hx : Replayable S H T x) {t? : Option (BindTrace C M R)}
    (ht : t? ∈ (bindingTrace S H T (A.replay x) false).eval.support) :
    ∃ t, t? = some t ∧ accepts S H t = true ∧ t.2.intent = x := by
  obtain ⟨q, pf, hq, hpf, rfl⟩ := replay_support S H T A issues x ht
  refine ⟨_, rfl, ?_, rfl⟩
  have hv := complete _ _ q.property pf hpf
  rw [hq] at hv
  have hv' := hx _ _ hv
  have hcap : S.cfg.withinCaps (H.params T.policy x) = true := by
    simp only [IhatConfig.withinCaps, Bool.and_eq_true]
    exact ⟨T.showCap, T.anchorCap⟩
  have hvr : (S.scheme.verifyRedeem (H.params T.policy x) ⟨q.val.1.nf, pf⟩).isSome = true := by
    simp only [IhatScheme.scheme, commitProveIHAT,
      show IHAT.validAnchorSet (H.params T.policy x).anchors = true from T.valid.validAnchorSet,
      hcap, decide_eq_true (show 1 ≤ (H.params T.policy x).maxShows from T.index.pos), hv',
      Bool.and_self, ↓reduceIte, Option.isSome_some]
  simp only [accepts, decide_eq_true T.valid, hvr, Bool.and_self]

/-- **Replay.** At a replay target that differs in `field`, forwarding the honest presentation
wins the binding game with probability one, for every non-aborting issuance phase. -/
theorem replay_breaks_binding {X : Type} [DecidableEq X] (field : M × R → X)
    (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ) (issues : A.Completes) {x : M × R}
    (hx : Replayable S H T x) (hf : field T.intent ≠ field x) :
    Experiment.succProbability (bindingGame S H T (A.replay x) field) = 1 := by
  unfold bindingGame
  refine test_eq_one _ _ fun t? ht => ?_
  obtain ⟨t, rfl, ha, he⟩ := replay_accepts S H T complete A issues hx ht
  simp [ha, he, hf]

/-- **S3a needs the request bytes in the digest.** Against a non-aborting Anchor, a second request
with the same digest at the target origin is accepted in place of the first. This holds in
particular for every other request when `challenge_digest` omits the `IssuanceRequest`. -/
theorem unboundDigest_S3a_prob_one [DecidableEq R] (complete : S.cfg.redeemSys.Complete)
    (A : Binder S T σ) (issues : A.Completes) {r : R} (hr : T.intent.2 ≠ r)
    (collide : H.digest (H.red T.intent.1) r = H.digest (H.red T.intent.1) T.intent.2) :
    Experiment.succProbability (bindingGame S H T (A.replay (T.intent.1, r)) Prod.snd) = 1 :=
  replay_breaks_binding S H T Prod.snd complete A issues
    (replayable_of_bind_eq (by simp only [Binding.bind, collide])) hr

/-- **S3b needs the origin in the redemption context.** Against a non-aborting Anchor, a second
origin with the same `ctx_red` accepts the presentation meant for the first. This holds for every
other origin in the fixed-context variant. -/
theorem fixedCtxRed_S3b_prob_one [DecidableEq M] (complete : S.cfg.redeemSys.Complete)
    (A : Binder S T σ) (issues : A.Completes) {m : M} (hm : T.intent.1 ≠ m)
    (fixed : H.red m = H.red T.intent.1) :
    Experiment.succProbability (bindingGame S H T (A.replay (m, T.intent.2)) Prod.fst) = 1 :=
  replay_breaks_binding S H T Prod.fst complete A issues
    (replayable_of_bind_eq (by simp only [Binding.bind, fixed])) hm

/-- **S3a needs the challenge in the proof.** Against a non-aborting Anchor, if verification
ignores `challenge_digest`, every other request is accepted at the target origin, whatever the
digest function. -/
theorem unboundChallengeDigest_breaks_S3 [DecidableEq R] (complete : S.cfg.redeemSys.Complete)
    (free : ChallengeFree S) (A : Binder S T σ) (issues : A.Completes) {r : R}
    (hr : T.intent.2 ≠ r) :
    Experiment.succProbability (bindingGame S H T (A.replay (T.intent.1, r)) Prod.snd) = 1 :=
  replay_breaks_binding S H T Prod.snd complete A issues
    (replayable_of_challengeFree free rfl) hr

section Sharp

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- A replay with unchanged context and digest is never a transcript change (even if issuance
aborts). -/
theorem replay_malleate_eq_zero (A : Binder S T σ) {x : M × R}
    (hx : H.bind x = H.bind T.intent) : ihatMalleateAdv S H T (A.replay x) = 0 := by
  unfold ihatMalleateAdv
  refine test_eq_zero _ _ fun t? ht => ?_
  cases t? with
  | none => rfl
  | some t =>
    obtain ⟨q, pf, -, -, rfl⟩ := replay_support_some S H T A x ht
    simp [changed, hx]

/-- If the proof ignores the challenge and issuance completes, a replay with a new digest is a
transcript change with probability one: the malleability term of `bindingGame_le` is attained. -/
theorem challengeFree_malleate_eq_one (complete : S.cfg.redeemSys.Complete)
    (free : ChallengeFree S) (A : Binder S T σ) (issues : A.Completes) {x : M × R}
    (hred : H.red x.1 = H.red T.intent.1) (hne : H.bind T.intent ≠ H.bind x) :
    ihatMalleateAdv S H T (A.replay x) = 1 := by
  unfold ihatMalleateAdv
  refine test_eq_one _ _ fun t? ht => ?_
  obtain ⟨t, rfl, ha, he⟩ :=
    replay_accepts S H T complete A issues (replayable_of_challengeFree free hred) ht
  simp [changed, ha, he, hne]

variable [DecidableEq M] [DecidableEq R]

/-- When issuance completes, a replay with unchanged context and digest yields a collision of the
binding function with probability one. -/
theorem replay_collision_eq_one (A : Binder S T σ) (issues : A.Completes) {x : M × R}
    (hx : H.bind x = H.bind T.intent) (hne : T.intent ≠ x) :
    crAdv H (collisionFinder S H T (A.replay x)) = 1 := by
  unfold crAdv collisionFinder
  rw [Functor.map_map]
  refine test_eq_one _ _ fun t? ht => ?_
  obtain ⟨q, pf, -, -, rfl⟩ := replay_support S H T A issues x ht
  simp [hx, hne]

/-- **The bound of `bindingGame_le`, hence of `S3a` and `S3b`, is attained.** For a replay with
unchanged context and digest and non-aborting issuance it reads `1 = 0 + 1`: the collision term
cannot be dropped. -/
theorem bindingGame_le_sharp {X : Type} [DecidableEq X] (field : M × R → X)
    (complete : S.cfg.redeemSys.Complete) (A : Binder S T σ) (issues : A.Completes) {x : M × R}
    (hx : H.bind x = H.bind T.intent) (hf : field T.intent ≠ field x) :
    Experiment.succProbability (bindingGame S H T (A.replay x) field) =
      ihatMalleateAdv S H T (A.replay x) + crAdv H (collisionFinder S H T (A.replay x)) := by
  rw [replay_breaks_binding S H T field complete A issues (replayable_of_bind_eq hx) hf,
    replay_malleate_eq_zero S H T A hx,
    replay_collision_eq_one S H T A issues hx fun e => hf (congrArg field e), zero_add]

end Sharp

end Replay

/-! ### Redemption context: one grant at two Moderators -/

section Plans

variable {C : IhatCarriers} [DecidableEq C.PK] {M R σ : Type} {u v : ℕ}
  {S : IhatScheme C} {H : Binding C M R}

/-- The view of the colluding Anchors and Moderators for a `Plan`, running `Plan.viewProgram`
against the honest prover and dropping the challenger's private key vector. -/
def planView (P : Plan S H u v) (A : PlanIssuers P σ) (b : Bool) : ProbComp (View C v σ) :=
  Prod.snd <$> (P.viewProgram A b).run fun q => S.cfg.redeemSys.prove q.val.1 q.val.2

/-- The left-or-right experiment of `unlinkGame` for a `Plan` (without requiring `fresh`). -/
def planGame (P : Plan S H u v) (A : PlanIssuers P σ) (D : View C v σ → Experiment)
    (b : Bool) : Experiment :=
  planView P A b >>= D

/-- Distinguishing the two sides of a `Plan`. -/
noncomputable def planAdv (P : Plan S H u v) (A : PlanIssuers P σ)
    (D : View C v σ → Experiment) : ℝ≥0 :=
  Experiment.advantage (planGame P A D false) (planGame P A D true)

/-- **Same experiment.** On a `Schedule`, `planGame` coincides with `unlinkGame`. -/
theorem planGame_eq [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C)
    (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (D : View C v σ → Experiment)
    (b : Bool) : planGame P.toPlan A D b = unlinkGame S P A D b := by
  simp only [planGame, planView, unlinkGame, realView, viewProgram, ← bind_pure_comp, bind_assoc,
    pure_bind]

end Plans

section Cross

variable {C : IhatCarriers} [DecidableEq C.PK] {M R σ : Type} {u : ℕ}

/-- `CrossChallenge` without the reservation rule `fresh`: one grant at two Moderator origins on
the `false` side, two distinct grants on the `true` side. -/
structure CrossPlan (S : IhatScheme C) (H : Binding C M R) (u : ℕ) where
  /-- Underlying two-presentation plan (not required to satisfy `Plan.Fresh`). -/
  plan : Plan S H u 2
  /-- The two presentations target distinct canonical Moderator origins. -/
  distinct : (plan.intent 0).1 ≠ (plan.intent 1).1
  /-- On the `false` side both presentations reuse the same issued grant. -/
  same : plan.slot false 0 = plan.slot false 1
  /-- On the `true` side the two presentations use distinct issued grants. -/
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
  simp only [Plan.nullifier, deriveAt, Q.same, sameIndex]
  exact free _ _ _ _

/-- The cross challenge of a plan whose two origins have distinct `ctx_red`. -/
def challenge [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C)
    (Q : CrossPlan S.toIhatScheme H u)
    (sep : H.red (Q.plan.intent 0).1 ≠ H.red (Q.plan.intent 1).1) : CrossChallenge S H u :=
  ⟨Q.plan.toSchedule (Q.fresh sep), Q.distinct, Q.same, Q.different⟩

end CrossPlan

/-- Anchors that complete issuance for every commitment batch instead of aborting. -/
def Completes {S : IhatScheme C} {v : ℕ} {P : Plan S H u v} (A : PlanIssuers P σ) : Prop :=
  ∀ cs, ∀ z ∈ (A cs).eval.support, z.2.isSome = true

section Link

variable [DecidableEq C.Nullifier]

/-- Accept when issuance completed and both presentations carry the same nullifier. An issuance
abort (`none`) returns `false`, so aborts are never counted as links. -/
def linkTest (w : View C 2 σ) : Bool :=
  match w.2 with
  | none => false
  | some q => decide ((q 0).nf = (q 1).nf)

/-- The linking observer. It is deterministic and reads neither proofs nor Anchor state. -/
def linker (w : View C 2 σ) : Experiment := pure (linkTest w)

variable {S : IhatScheme C} (Q : CrossPlan S H u) (A : PlanIssuers Q.plan σ)

/-- Two independent grants (sampled via `S.cfg.nfKeyGen`) reveal equal nullifiers at their
scheduled `true`-side coordinates. -/
def CrossPlan.collision : Experiment := do
  let k ← OracleComp.replicateFin u S.cfg.nfKeyGen
  return decide (Q.plan.nullifier true k 0 = Q.plan.nullifier true k 1)

/-- One-query PRF distinguisher for `CrossPlan.collision`: sample the second grant's key `k₁`
locally, query the single-key PRF oracle for the first grant at
`(H.red (intent 0).1, index true 0)`, and check equality with the second grant's nullifier. -/
def CrossPlan.collisionPRF : ProbOracleComp (fun _ : Domain C => C.Nullifier) Bool := do
  let k₁ ← ProbOracleComp.sample S.cfg.nfKeyGen
  let y₀ ← ProbOracleComp.query (H.red (Q.plan.intent 0).1, Q.plan.index true 0)
  return decide (deriveAt S k₁ (H.red (Q.plan.intent 1).1, Q.plan.index true 1) = y₀)

/-- `CrossPlan.collisionPRF` makes at most one PRF query. -/
theorem CrossPlan.collisionPRF_queries : Q.collisionPRF.IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- On the reuse side, when issuance completes, the observer accepts on every run. -/
theorem linker_reuse_eval (link : Q.Linked) (complete : Completes A) :
    (planGame Q.plan A linker false).eval = PMF.pure true := by
  simp only [planGame, planView, Plan.viewProgram, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ← bind_pure_comp, bind_assoc, pure_bind]
  refine eval_bind_eq_pure _ _ _ fun k _ => ?_
  refine eval_bind_eq_pure _ _ _ fun r _ => ?_
  refine eval_bind_eq_pure _ _ _ fun z hz => ?_
  have hc := complete _ z hz
  obtain ⟨st, o⟩ := z
  cases o with
  | none => simp at hc
  | some s =>
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, bind_assoc, pure_bind]
    refine eval_bind_eq_pure _ _ _ fun pf _ => ?_
    simp [linker, linkTest, Plan.proofInput, Plan.stmt, IhatRedeemStmt.ofParams, link k]

/-- On the two-grant side, when issuance completes, the observer accepts exactly on a collision
of the two grants. -/
theorem linker_distinct_eval (complete : Completes A) :
    (planGame Q.plan A linker true).eval = Q.collision.eval := by
  simp only [planGame, planView, Plan.viewProgram, CrossPlan.collision, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ← bind_pure_comp, bind_assoc, pure_bind,
    ProbComp.eval_bind (OracleComp.replicateFin u S.cfg.nfKeyGen)]
  refine congrArg _ (funext fun k => ?_)
  rw [ProbComp.eval_pure]
  refine eval_bind_eq_pure _ _ _ fun r _ => ?_
  refine eval_bind_eq_pure _ _ _ fun z hz => ?_
  have hc := complete _ z hz
  obtain ⟨st, o⟩ := z
  cases o with
  | none => simp at hc
  | some s =>
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, bind_assoc, pure_bind]
    refine eval_bind_eq_pure _ _ _ fun pf _ => ?_
    simp only [linker, linkTest, Plan.proofInput, Plan.stmt, IhatRedeemStmt.ofParams,
      ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

/-- **One-sided reuse-world detection probability.** When the reuse side is linked and the
issuing Anchors complete issuance (`Completes A`), `linker` accepts with probability one. By
itself this is only a one-sided acceptance rate in the reuse world; see
`fixedCtxRed_breaks_P_CROSS` and `fixedCtxRed_planAdv_ge` for the two-world distinguishing
advantage against independent grants. -/
theorem crossModLink_prob_one (link : Q.Linked) (complete : Completes A) :
    Experiment.succProbability (planGame Q.plan A linker false) = 1 := by
  simp [Experiment.succProbability, Game.succProbability, linker_reuse_eval Q A link complete]

/-- When the issuing Anchors complete issuance, the observer's advantage is the probability that
it rejects on the two-grant side. -/
theorem linker_advantage (link : Q.Linked) (complete : Completes A) :
    planAdv Q.plan A linker =
      1 - Experiment.succProbability (planGame Q.plan A linker true) := by
  unfold planAdv Experiment.advantage
  rw [linker_reuse_eval Q A link complete, Game.advantage_pure_true_left, Game.failProbability_eq]

/-- **A linked cross plan breaks `P_CROSS`.** Against Anchors that complete issuance, `linker`'s
distinguishing advantage is `1 - Pr[Q.collision]`. Pair with `CrossPlan.collision_le` (see
`fixedCtxRed_planAdv_ge`) for a concrete lower bound in terms of `1 / |Nullifier|` and a 1-query
PRF advantage. -/
theorem fixedCtxRed_breaks_P_CROSS (link : Q.Linked) (complete : Completes A) :
    planAdv Q.plan A linker = 1 - Experiment.succProbability Q.collision := by
  rw [linker_advantage Q A link complete, Experiment.succProbability,
    linker_distinct_eval Q A complete]

/-- Direct corollary of `fixedCtxRed_breaks_P_CROSS` when the two Moderator origins collide under
`H.red` and the reuse side shows one grant at the same show index at both origins. -/
theorem fixedCtxRed_breaks_P_CROSS_of_eq
    (fixed : H.red (Q.plan.intent 0).1 = H.red (Q.plan.intent 1).1)
    (sameIndex : Q.plan.index false 0 = Q.plan.index false 1) (complete : Completes A) :
    planAdv Q.plan A linker = 1 - Experiment.succProbability Q.collision :=
  fixedCtxRed_breaks_P_CROSS Q A (Q.linked_of_fixed fixed sameIndex) complete

/-- In the ideal PRF game, `CrossPlan.collisionPRF` accepts with probability exactly
`1 / |Nullifier|`, because the oracle output at `(c₀, i₀)` is uniform and independent of `k₁`. -/
theorem CrossPlan.collisionPRF_ideal [Fintype C.Context] [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier] :
    Experiment.succProbability (PRF.idealExperiment Q.collisionPRF) =
      1 / (Fintype.card C.Nullifier : ℝ≥0) := by
  have heval : (PRF.idealExperiment Q.collisionPRF).eval =
      S.cfg.nfKeyGen.eval.bind fun k₁ =>
        (PMF.uniformOfFintype C.Nullifier).bind fun y₀ =>
          PMF.pure (decide (deriveAt S k₁
            (H.red (Q.plan.intent 1).1, Q.plan.index true 1) = y₀)) := by
    simp only [PRF.idealExperiment, CrossPlan.collisionPRF, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun k₁ => ?_)
    simpa only [ProbComp.eval_pure] using PRF.eval_ideal_one
      (H.red (Q.plan.intent 0).1, Q.plan.index true 0)
      (fun y₀ => pure (decide (deriveAt S k₁
        (H.red (Q.plan.intent 1).1, Q.plan.index true 1) = y₀)))
  have hpt : ∀ g : C.Nullifier,
      ((PMF.uniformOfFintype C.Nullifier).bind fun y₀ =>
        PMF.pure (decide (g = y₀))) true =
        (((Fintype.card C.Nullifier : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    intro g
    have hm := congrArg (fun x : ℝ≥0 => (x : ENNReal)) (uniform_match g)
    simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hm
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.bind_apply, hpt,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_coe, one_div]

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

/-- In the real PRF game, `CrossPlan.collisionPRF` has the exact same law as `Q.collision`,
because `Q.different` gives two distinct, independently uniform key slots. -/
theorem CrossPlan.collisionPRF_real (Q : CrossPlan S.toIhatScheme H u) :
    (PRF.realExperiment (deriveAt S.toIhatScheme) Q.collisionPRF).eval = Q.collision.eval := by
  have htwo := PRF.eval_ideal_two (Q.plan.slot true 0) (Q.plan.slot true 1) Q.different
    (fun k₀ k₁ : C.NfKey => pure (decide (
      deriveAt S.toIhatScheme k₀ (H.red (Q.plan.intent 0).1, Q.plan.index true 0) =
      deriveAt S.toIhatScheme k₁ (H.red (Q.plan.intent 1).1, Q.plan.index true 1))))
  simp only [PRF.realExperiment, CrossPlan.collisionPRF, CrossPlan.collision,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind, ProbComp.eval_bind, S.eval_replicateFin_nfKeyGen,
    S.uniformKeys, ProbComp.eval_uniform, ProbComp.eval_pure] at htwo ⊢
  refine Eq.trans ?_ htwo.symm
  refine congrArg _ (funext fun k₀ => congrArg _ (funext fun k₁ => ?_))
  exact congrArg PMF.pure (decide_eq_decide.mpr eq_comm)

/-- **One-query PRF bound on two-grant collisions.** For any `IhatPrivScheme` and any `CrossPlan`
(including equal show indices `(0, 0)` and `presentationLimit = 1`), two independent grants
collide with probability at most `1 / |Nullifier|` plus a 1-query PRF advantage against
`deriveAt`. -/
theorem CrossPlan.collision_le [Fintype C.Context] [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier] (Q : CrossPlan S.toIhatScheme H u) :
    Experiment.succProbability Q.collision ≤
      1 / (Fintype.card C.Nullifier : ℝ≥0) +
        PRF.advantage (deriveAt S.toIhatScheme) Q.collisionPRF := by
  rw [Experiment.succProbability, ← Q.collisionPRF_real S]
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (PRF.idealExperiment Q.collisionPRF).eval) le_rfl).trans_eq ?_
  rw [← Experiment.succProbability, Q.collisionPRF_ideal]

/-- **Concrete lower bound on cross-Moderator linking.** Combining `fixedCtxRed_breaks_P_CROSS`
with `CrossPlan.collision_le` gives `1 - 1 / |Nullifier| - PRF.advantage ≤ planAdv` for any
linked cross plan and non-aborting Anchors, including equal show indices `(0, 0)` and
`presentationLimit = 1`. Subtraction in `ℝ≥0` truncates at `0` only when the two error terms
exceed `1`, so this is equivalent to the real-valued inequality. -/
theorem fixedCtxRed_planAdv_ge [Fintype C.Context] [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier] (Q : CrossPlan S.toIhatScheme H u)
    (A : PlanIssuers Q.plan σ) (link : Q.Linked) (complete : Completes A) :
    1 - 1 / (Fintype.card C.Nullifier : ℝ≥0) -
        PRF.advantage (deriveAt S.toIhatScheme) Q.collisionPRF ≤
      planAdv Q.plan A linker := by
  rw [fixedCtxRed_breaks_P_CROSS Q A link complete, tsub_tsub]
  exact tsub_le_tsub_left (Q.collision_le S) 1

/-- Direct corollary of `fixedCtxRed_planAdv_ge` when the two Moderator origins share `ctx_red`
(`H.red m₀ = H.red m₁`) and the reuse side uses the same show index at both origins. -/
theorem fixedCtxRed_planAdv_ge_of_eq [Fintype C.Context] [DecidableEq C.Context]
    [Fintype C.Nullifier] [Nonempty C.Nullifier] (Q : CrossPlan S.toIhatScheme H u)
    (A : PlanIssuers Q.plan σ)
    (fixed : H.red (Q.plan.intent 0).1 = H.red (Q.plan.intent 1).1)
    (sameIndex : Q.plan.index false 0 = Q.plan.index false 1) (complete : Completes A) :
    1 - 1 / (Fintype.card C.Nullifier : ℝ≥0) -
        PRF.advantage (deriveAt S.toIhatScheme) Q.collisionPRF ≤
      planAdv Q.plan A linker :=
  fixedCtxRed_planAdv_ge S Q A (Q.linked_of_fixed fixed sameIndex) complete

/-- **The left side of `P_CROSS` itself.** For a genuine cross challenge whose reuse side is
linked, which `fresh` permits only when the nullifier fails to separate distinct coordinates,
the advantage bounded by `P_CROSS` is one minus the collision probability. -/
theorem linked_breaks_P_CROSS (Q : CrossChallenge S H u) (link : Q.toCrossPlan.Linked)
    (A : Issuers Q.plan σ) (complete : Completes A) :
    unlinkAdv S Q.plan A linker = 1 - Experiment.succProbability Q.toCrossPlan.collision := by
  rw [← fixedCtxRed_breaks_P_CROSS Q.toCrossPlan A link complete]
  unfold planAdv unlinkAdv
  rw [planGame_eq, planGame_eq]

/-- **`P_CROSS` cannot drop its simulation term.** In the situation of
`linked_breaks_P_CROSS` the simulation gap is at least half the linking advantage. -/
theorem P_CROSS_simAdv_ge [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (Q : CrossChallenge S H u) (link : Q.toCrossPlan.Linked)
    (A : Issuers Q.plan σ) (complete : Completes A) :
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

/-- Signature verification that ignores the packed salt. -/
def SaltFree : Prop := ∀ pk t s s' b, S.verifyBody pk t s b = S.verifyBody pk t s' b

variable {S}

/-- Without the issuance context, one commitment under two distinct epochs is a tag collision
with probability one, refuting the tag-collision assumption behind the second term of
`ihatOneMoreAdv_le`. -/
theorem ctxFreeTag_collision_prob_one [DecidableEq C.Com] [DecidableEq C.Context]
    [DecidableEq C.Target] (free : ContextFreeTag S) (c : C.Com) {x x' : C.Context}
    (hx : x ≠ x') :
    Experiment.succProbability
      (ihatTagCollisionExperiment S.cfg (pure (some (⟨c, x⟩, ⟨c, x'⟩)))) = 1 := by
  simp [ihatTagCollisionExperiment, ihatTagDistinct, S.proofFree, free c x x', hx,
    Experiment.succProbability, Game.succProbability]

/-- **Relation-level cross-epoch grant transfer.** Without the issuance context in the tag, a
response issued in a distinct epoch `x ≠ st.ctxIss` to a commitment naming `st.ctxIss` satisfies
`redeemSys.rel` in epoch `st.ctxIss`. This lemma is at the relation level; see
`ctxFreeTag_breaks_S1` and `ctxFreeTag_breaks_S2` for the full `rateGame` attacks. -/
theorem ctxFreeTag_grant_transfer (free : ContextFreeTag S) (st : Statement C)
    (i : Fin st.anchors.length) (k : C.NfKey) (r : C.Opening) (j : ℕ) (s : C.Sig)
    (x : C.Context) (_hx : x ≠ st.ctxIss) (valid : IHAT.validAnchorSet st.anchors = true)
    (showCap : withinCap S.cfg.maxShowsCap st.maxShows = true)
    (anchorCap : withinCap S.cfg.maxAnchorsCap st.anchors.length = true)
    (hj : j < st.maxShows) (hnf : S.cfg.deriveNf k st.ctxRed j = st.nf)
    (issued : S.cfg.mint.sig.verify st.anchors[i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k, st.ctxIss⟩ r) x) s = true) :
    S.cfg.redeemSys.rel st ⟨i, k, r, j, s⟩ := by
  refine (S.cfg.redeemRel_iff _ _).mpr ⟨valid, showCap, anchorCap, i.isLt, hj, hnf, ?_⟩
  rw [free _ st.ctxIss x]
  exact issued

/-- One-query `GrantAdversary` for a context-free tag: prepare an issuance request for the target
policy's `issuanceContext`, ask honest Anchor `a` to sign it under a different epoch `x`, and
redeem once at show index `0` under the target policy. -/
def ctxFreeAdversary {M R : Type} {N : ℕ} (S : IhatScheme C) (H : Binding C M R) (m : M)
    (req : R) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (a : Fin N) (idx : ∀ pks, Fin (policy pks).anchorSet.length) (x : C.Context) :
    GrantAdversary C N R := fun pks => do
  let p := policy pks
  let (pend, ireq) ← ProbOracleComp.sample (S.scheme.issueReq p.issuanceContext)
  let resp? ← ProbOracleComp.query ⟨a, ireq, x⟩
  match resp? with
  | none => return []
  | some s =>
    let nf := S.cfg.deriveNf pend.nfKey (H.red m) 0
    let st := IhatRedeemStmt.ofParams (C := C) (H.params p (m, req)) nf
    let pf ← ProbOracleComp.sample
      (S.cfg.redeemSys.prove st ⟨(idx pks).val, pend.nfKey, pend.r, 0, s⟩)
    return [(req, ⟨nf, pf⟩)]

/-- `ctxFreeAdversary` makes at most one issuance-oracle query. -/
theorem ctxFreeAdversary_queries {M R : Type} {N : ℕ} (S : IhatScheme C) (H : Binding C M R)
    (m : M) (req : R) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (a : Fin N) (idx : ∀ pks, Fin (policy pks).anchorSet.length) (x : C.Context)
    (pks : Fin N → C.PK) :
    (ctxFreeAdversary S H m req policy a idx x pks).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun resp? => ?_
  cases resp? with
  | none => exact .pure _ _
  | some _ => exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure

/-- Without the issuance context in the tag, `ctxFreeAdversary` wins `rateGame` with probability
one for any counter predicate satisfied by `0` grants and `1` accepted presentation (such as `S1`
and `S2`), given signature correctness and redemption-proof completeness. Note that
`hwf : ∀ pks, (policy pks).WellFormed` holds for singleton or deduplicated multi-Anchor policies,
not for a naive `[pks 0, pks 1]` when `pks 0 = pks 1`. -/
theorem ctxFreeTag_rateGame_eq_one {M R : Type} {N : ℕ} [DecidableEq C.Nullifier]
    [DecidableEq C.Context] (H : Binding C M R) (m : M) (req : R)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (a : Fin N) (idx : ∀ pks, Fin (policy pks).anchorSet.length) (x : C.Context)
    (bad : ℕ → ℕ → ℕ → Prop) (hbad : ∀ l, bad l 0 1)
    (free : ContextFreeTag S) (sigCorrect : S.cfg.mint.sig.Correct)
    (redComplete : S.cfg.redeemSys.Complete)
    (hwf : ∀ pks, (policy pks).WellFormed)
    (hhonest : ∀ pks, IHAT.allHonestAnchors pks (policy pks).anchorSet = true)
    (hshow : ∀ pks, withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true)
    (hanchor : ∀ pks, withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    (hmem : ∀ pks, (policy pks).anchorSet[idx pks] = pks a)
    (hx : ∀ pks, x ≠ (policy pks).issuanceContext) :
    Experiment.succProbability
      (rateGame S H m policy (ctxFreeAdversary S H m req policy a idx x) bad) = 1 := by
  unfold rateGame
  refine test_eq_one _ _ fun t ht => ?_
  simp only [grantTrace, ctxFreeAdversary, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc] at ht
  supp_cases ht with ⟨keys, hkeys, ⟨pend, ireq⟩, hireq, hq⟩
  simp only [IhatScheme.scheme, commitProveIHAT] at hireq
  supp_cases hireq with ⟨k, -, r, -, ipf, -, rfl, rfl⟩
  have homuf : (IHAT.omufOracle S.scheme keys
      ⟨a, ⟨S.cfg.mint.com.eval ⟨k, (policy fun i => (keys i).pk).issuanceContext⟩ r, ipf⟩,
        x⟩).run ⟨[]⟩ =
      S.cfg.mint.sig.sign (keys a).sk
        (S.cfg.mint.tag (S.cfg.mint.com.eval
          ⟨k, (policy fun i => (keys i).pk).issuanceContext⟩ r) x) >>=
        fun s => pure (some s, ⟨[(a, x)]⟩) := by
    simp [StateT.run, IHAT.omufOracle, IhatScheme.scheme, commitProveIHAT, S.acceptIssue,
      ← bind_pure_comp]
  simp only [ProbOracleComp.runState_query, homuf] at hq
  rcases hq with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  supp_cases ha₁ with ⟨s, hs, rfl⟩
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure] at ha₂
  supp_cases ha₂ with ⟨_, ⟨pf, hpf, rfl⟩, rfl⟩
  set pks : Fin N → C.PK := fun i => (keys i).pk
  set p := policy pks
  have hka := (ProbComp.mem_support_replicateFin_iff _ _ _).mp hkeys a
  simp only [IhatScheme.scheme, commitProveIHAT] at hka
  supp_cases hka with ⟨kp, hkp, hka_eq⟩
  have hsig : S.cfg.mint.sig.verify (keys a).pk
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k, p.issuanceContext⟩ r) x) s = true := by
    rw [← hka_eq] at hs ⊢
    exact sigCorrect kp hkp _ s hs
  have hsig' : S.cfg.mint.sig.verify p.anchorSet[idx pks]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k, p.issuanceContext⟩ r) x) s = true := by
    rw [hmem pks]; exact hsig
  have hrel := ctxFreeTag_grant_transfer free
    (IhatRedeemStmt.ofParams (C := C) (H.params p (m, req)) (S.cfg.deriveNf k (H.red m) 0))
    (idx pks) k r 0 s x (hx pks) (hwf pks).validAnchorSet (hshow pks) (hanchor pks)
    (hwf pks).one_le_presentationLimit rfl hsig'
  have hv := redComplete _ _ hrel pf hpf
  have hcaps : S.cfg.withinCaps (H.params p (m, req)) = true := by
    simp only [IhatConfig.withinCaps, Binding.params, p, hshow pks, hanchor pks, Bool.and_self]
  have hvr : S.scheme.verifyRedeem (H.params p (m, req))
      ⟨S.cfg.deriveNf k (H.red m) 0, pf⟩ = some (S.cfg.deriveNf k (H.red m) 0) := by
    simp only [IhatScheme.scheme, commitProveIHAT,
      show IHAT.validAnchorSet (H.params p (m, req)).anchors = true from (hwf pks).validAnchorSet,
      hcaps, decide_eq_true (show 1 ≤ (H.params p (m, req)).maxShows from
        (hwf pks).one_le_presentationLimit), hv, Bool.and_self, ↓reduceIte]
  have hbudget : IHAT.OmufState.budgetOn (T := ihatTypes C) ⟨[(a, x)]⟩ pks p.anchorSet
      p.issuanceContext = 0 := by
    unfold IHAT.OmufState.budgetOn IHAT.OmufState.issuedCount
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hn
    apply List.count_eq_zero.mpr
    simp only [List.mem_singleton, Prod.mk.injEq]
    rintro ⟨-, he⟩
    exact hx pks he.symm
  have hlen : (evidence S.scheme p (H.red m)
      (candidates H m [(req, ⟨S.cfg.deriveNf k (H.red m) 0, pf⟩)])).redemptions.length = 1 := by
    change (record (fun r' => S.scheme.verifyRedeem
      ⟨p.anchorSet, p.issuanceContext, H.red m, r'.chal, p.presentationLimit⟩ r'.req)
      ⟨⟨S.cfg.deriveNf k (H.red m) 0, pf⟩, (H.bind (m, req)).2⟩ ⟨[], []⟩).accepted.length = 1
    have hvr' : S.scheme.verifyRedeem
        ⟨p.anchorSet, p.issuanceContext, H.red m, (H.bind (m, req)).2, p.presentationLimit⟩
        ⟨S.cfg.deriveNf k (H.red m) 0, pf⟩ = some (S.cfg.deriveNf k (H.red m) 0) := hvr
    simp [record, hvr']
  classical
  simp only [rateEvent, decide_eq_true_eq]
  exact ⟨hwf pks, hhonest pks, by
    change bad p.presentationLimit
      (IHAT.OmufState.budgetOn (T := ihatTypes C) ⟨[(a, x)]⟩ pks p.anchorSet p.issuanceContext)
      (evidence S.scheme p (H.red m)
        (candidates H m [(req, ⟨S.cfg.deriveNf k (H.red m) 0, pf⟩)])).redemptions.length
    rw [hbudget, hlen]
    exact hbad _⟩

/-- **A context-free tag breaks `S1` (zero-grant unforgeability).** One issuance query in a
distinct epoch `x` yields an accepted presentation with zero grants in the target epoch (for a
singleton or deduplicated `policy` satisfying `hwf` on all `pks`). -/
theorem ctxFreeTag_breaks_S1 {M R : Type} {N : ℕ} [DecidableEq C.Nullifier]
    [DecidableEq C.Context] (H : Binding C M R) (m : M) (req : R)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (a : Fin N) (idx : ∀ pks, Fin (policy pks).anchorSet.length) (x : C.Context)
    (free : ContextFreeTag S) (sigCorrect : S.cfg.mint.sig.Correct)
    (redComplete : S.cfg.redeemSys.Complete)
    (hwf : ∀ pks, (policy pks).WellFormed)
    (hhonest : ∀ pks, IHAT.allHonestAnchors pks (policy pks).anchorSet = true)
    (hshow : ∀ pks, withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true)
    (hanchor : ∀ pks, withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    (hmem : ∀ pks, (policy pks).anchorSet[idx pks] = pks a)
    (hx : ∀ pks, x ≠ (policy pks).issuanceContext) :
    Experiment.succProbability (rateGame S H m policy
      (ctxFreeAdversary S H m req policy a idx x) (fun _ g n => g = 0 ∧ 0 < n)) = 1 :=
  ctxFreeTag_rateGame_eq_one H m req policy a idx x _ (fun _ => ⟨rfl, Nat.zero_lt_one⟩)
    free sigCorrect redComplete hwf hhonest hshow hanchor hmem hx

/-- **A context-free tag breaks `S2` (bounded multishow).** The same 1-query cross-epoch attack
achieves `1 > presentation_limit * 0` with probability one (for a singleton or deduplicated
`policy` satisfying `hwf` on all `pks`). -/
theorem ctxFreeTag_breaks_S2 {M R : Type} {N : ℕ} [DecidableEq C.Nullifier]
    [DecidableEq C.Context] (H : Binding C M R) (m : M) (req : R)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (a : Fin N) (idx : ∀ pks, Fin (policy pks).anchorSet.length) (x : C.Context)
    (free : ContextFreeTag S) (sigCorrect : S.cfg.mint.sig.Correct)
    (redComplete : S.cfg.redeemSys.Complete)
    (hwf : ∀ pks, (policy pks).WellFormed)
    (hhonest : ∀ pks, IHAT.allHonestAnchors pks (policy pks).anchorSet = true)
    (hshow : ∀ pks, withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true)
    (hanchor : ∀ pks, withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    (hmem : ∀ pks, (policy pks).anchorSet[idx pks] = pks a)
    (hx : ∀ pks, x ≠ (policy pks).issuanceContext) :
    Experiment.succProbability (rateGame S H m policy
      (ctxFreeAdversary S H m req policy a idx x) (fun l g n => l * g < n)) = 1 :=
  ctxFreeTag_rateGame_eq_one H m req policy a idx x _ (fun l => by simp)
    free sigCorrect redComplete hwf hhonest hshow hanchor hmem hx

/-- **A salt that is not verified is not bound.** Under `SaltFree` (with `|Salt| > 1` from
`IhatScheme.saltUniform`), replacing the salt in any valid response gives a distinct valid
response on the same tag without the signing key. This is signature-response malleability, not an
attack on `S1` or `S2` (which charge unforgeability of the packaged salted signature as a whole)
and not an unsalted-tag (`Salt = Unit`) or one-more-UOV attack. -/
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

/-- **Tag and salt ablation.** Without the issuance context in the tag (`ContextFreeTag`), every
response verifies in every epoch (see `ctxFreeTag_breaks_S1` and `ctxFreeTag_breaks_S2` for the
resulting `rateGame` attacks). When verification ignores the salt (`SaltFree`, with `|Salt| > 1`),
every valid response has a second distinct valid form on the same tag. Note the scope of the
second conjunct: it models an ignored salt (signature malleability), **not** an unsalted tag
(`Salt = Unit`, which `IhatScheme.saltUniform` excludes) and **not** the one-more-UOV /
offline-collision motivation for salting in VOLE-IHAT `{#security}`. Because `S1` and `S2` charge
unforgeability of the packaged salted signature as a whole, the salt conjunct is about the
signature alone and is **not** an attack on `S1` or `S2`. -/
theorem tag_and_salt_ablation :
    (ContextFreeTag S → ∀ pk c x x' sig,
      S.cfg.mint.sig.verify pk (S.cfg.mint.tag c x) sig = true →
        S.cfg.mint.sig.verify pk (S.cfg.mint.tag c x') sig = true) ∧
    (SaltFree S → ∀ pk t sig, S.cfg.mint.sig.verify pk t sig = true →
      ∃ sig', sig' ≠ sig ∧ S.cfg.mint.sig.verify pk t sig' = true) :=
  ⟨fun free pk c x x' sig h => by rwa [free c x' x],
    fun free pk t sig h => unboundSalt_response_malleable free pk t sig h⟩

end Tag

/-! ### A consistency and privacy-separation model

`Witness` instantiates every necessity theorem above and demonstrates a genuine `ctx_red` privacy
separation. Its nullifier key is a full finite function table `Bool × Fin 65536 → Fin 4`, so
`deriveAt scheme` is an ideal random function (`PRF.advantage = 0` against every distinguisher,
including at `show_index = 0` and `65535`). With `presentationLimit = 1` and equal show indices
`(0, 0)` on both sides, `fixed` yields `planAdv = 3 / 4` strictly from the `ctx_red` collision,
while `separated` yields `ihatSimAdv = 0` and `planAdv = 0`. Commitments are constant `()` and
every signature and proof verifies, so the model has perfect hiding, zero knowledge, and
completeness, and *no* binding, unforgeability, or soundness (it is a consistency and
privacy-separation witness, not a secure deployment). `ctxFreePriv` additionally drops `ctx_red`
from `deriveNf` to instantiate `linked_breaks_P_CROSS` and `P_CROSS_simAdv_ge`. -/

namespace Witness

/-- Finite carriers with `Bool` contexts and challenges, `Fin 4` nullifiers, and full
function-table nullifier keys `Bool × Fin 65536 → Fin 4`. -/
abbrev carriers : IhatCarriers where
  PK := Unit
  SK := Unit
  Context := Bool
  Challenge := Bool
  NfKey := Bool × Fin 65536 → Fin 4
  Nullifier := Fin 4
  Com := Unit
  Opening := Unit
  Target := Unit
  Sig := Bool × Unit
  IssueProof := Unit
  RedeemProof := Unit

/-- The trivial, perfectly hiding (non-binding) commitment. -/
def com : BlindCom (IhatComMsg carriers.NfKey carriers.Context) carriers.Com carriers.Opening :=
  ⟨pure (), fun _ _ => ()⟩

/-- A signature is a uniform salt bit; every signature verifies (correct, not unforgeable). -/
noncomputable def sig : Signature.Scheme carriers.PK carriers.SK carriers.Target carriers.Sig :=
  ⟨pure ((), ()), fun _ _ => do
    let salt ← ProbComp.uniform Bool
    return (salt, ()), fun _ _ _ => true⟩

/-- Key-dependent function-table nullifier derivation. When `useCtx = true`, it looks up
`(c, i mod 65536)`; when `useCtx = false`, it drops `c` to model a context-free nullifier. -/
def derive (useCtx : Bool) (k : carriers.NfKey) (c : Bool) (i : ℕ) : Fin 4 :=
  k (if useCtx then c else false, ⟨i % 65536, Nat.mod_lt _ (by decide)⟩)

/-- Proof-free issuance configuration with `derive useCtx` and a trivially accepting (hence
complete and perfectly zero-knowledge, non-sound) redemption proof system. -/
noncomputable def mkConfig (useCtx : Bool) : IhatConfig carriers where
  nfKeyGen := ProbComp.uniform carriers.NfKey
  deriveNf := derive useCtx
  proofFreeIssue := true
  mint := ⟨com, fun _ _ => (), sig, ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true,
    fun _ => pure ()⟩⟩
  redeemSys := ⟨IhatRedeemRel (C := carriers) none none (derive useCtx) com
    (fun _ _ => ()) sig, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩
  issueRel_iff := fun _ _ => by simp [IhatIssueRel]
  redeemRel_iff := fun _ _ => Iff.rfl

/-- The salted proof-free scheme built from `mkConfig useCtx`. -/
noncomputable def mkScheme (useCtx : Bool) : IhatScheme carriers where
  cfg := mkConfig useCtx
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
  sign_eq := fun _ _ => by simp [mkConfig, sig]
  verify_eq := fun _ _ _ _ => rfl

/-- `mkScheme useCtx` equipped with its uniform function-table keys. -/
noncomputable def mkPriv (useCtx : Bool) : IhatPrivScheme carriers where
  toIhatScheme := mkScheme useCtx
  uniformKeys := rfl
  dummy := ⟨fun _ => 0, false⟩

/-- The main witness configuration (with `ctx_red` bound into `deriveNf`). -/
noncomputable abbrev config : IhatConfig carriers := mkConfig true

/-- The main witness scheme (with `ctx_red` bound into `deriveNf`). -/
noncomputable abbrev scheme : IhatScheme carriers := mkScheme true

/-- The main witness privacy scheme (with `ctx_red` bound into `deriveNf`). -/
noncomputable abbrev priv : IhatPrivScheme carriers := mkPriv true

/-- Variant whose `deriveNf` ignores `ctx_red`, used to instantiate `linked_breaks_P_CROSS`. -/
noncomputable abbrev ctxFreePriv : IhatPrivScheme carriers := mkPriv false

/-- On `Domain carriers`, `deriveAt scheme` is literally table lookup `k x`. -/
theorem deriveAt_scheme : deriveAt scheme = fun k x => k x := by
  funext k ⟨c, i⟩
  simp [deriveAt, scheme, mkScheme, mkConfig, derive, Nat.mod_eq_of_lt i.isLt]

private theorem eval_uniform_congr {α : Type} (i₁ i₂ : Fintype α) (n₁ n₂ : Nonempty α) :
    (@ProbComp.uniform α i₁ n₁).eval = (@ProbComp.uniform α i₂ n₂).eval := by
  rw [Subsingleton.elim i₁ i₂]

private theorem prf_real_eq_ideal_aux (D : PRF.Adversary (Domain carriers) carriers.Nullifier)
    (iK : Fintype carriers.NfKey) (nK : Nonempty carriers.NfKey)
    (iD : Fintype (Domain carriers)) (dD : DecidableEq (Domain carriers))
    (iR : Fintype carriers.Nullifier) (nR : Nonempty carriers.Nullifier) :
    (@PRF.realExperiment _ _ _ iK nK (deriveAt scheme) D).eval =
      (@PRF.idealExperiment _ _ iD dD iR nR D).eval := by
  simp only [PRF.realExperiment, PRF.idealExperiment, deriveAt_scheme, ProbComp.eval_bind]
  exact congrArg (fun p : PMF (Bool × Fin 65536 → Fin 4) =>
    p.bind fun a => (ProbOracleComp.run D fun x => pure (a x)).eval)
    (eval_uniform_congr _ _ _ _)

/-- The real and ideal PRF experiments for `deriveAt scheme` have the exact same distribution. -/
theorem prf_real_eq_ideal (D : PRF.Adversary (Domain carriers) (Fin 4)) :
    (PRF.realExperiment (deriveAt scheme) D).eval = (PRF.idealExperiment D).eval :=
  prf_real_eq_ideal_aux D _ _ _ _ _ _

/-- `deriveAt scheme` is an ideal random function: every distinguisher has PRF advantage zero
(including at `show_index = 0` and `show_index = 65535`). -/
theorem prf_advantage_eq_zero (D : PRF.Adversary (Domain carriers) (Fin 4)) :
    PRF.advantage (deriveAt scheme) D = 0 := by
  have hzero : ∀ g₁ g₂ : Game, g₁ = g₂ → Game.advantage g₁ g₂ = 0 :=
    fun _ _ e => e ▸ Game.advantage_self _
  exact hzero _ _ (prf_real_eq_ideal_aux D _ _ _ _ _ _)

/-- Every ablated property holds in `scheme`, and its proof system is complete. -/
theorem ablated : scheme.cfg.redeemSys.Complete ∧ ChallengeFree scheme ∧
    ContextFreeTag scheme ∧ SaltFree scheme :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Fixed context: both origins share `ctx_red = false`, and the digest omits the request. -/
def fixed : Binding carriers Bool Bool := ⟨fun _ => false, fun _ _ => false⟩

/-- Separated context and digest injective in the request (so `separated.bind = id`): `ctx_red` is
the origin and `digest` returns the request (ignoring `ctx_red`). -/
def separated : Binding carriers Bool Bool := ⟨id, fun _ r => r⟩

/-- One Anchor, single-show limit (`presentationLimit = 1`), issuance context `false`. -/
def policy : EndorsementPolicy carriers.PK carriers.Context :=
  ⟨TokenType.voleIhat, false, 1, [⟨(), ""⟩]⟩

/-- The policy meets the Moderator Protocol's requirements. -/
theorem policy_wf : policy.WellFormed :=
  ⟨by decide, by decide, by simp [policy], by simp [policy, EndorsementPolicy.anchorSet]⟩

/-- A singleton Anchor Set trivially satisfies `IhatScheme.UniqueVerifier` (note that universal
`UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys; for multi-Anchor sets
use `bindingTrace_scheme_advantage_le` / `realView_scheme_advantage_le` or `NoLaterVerifier`). -/
theorem policy_uniqueVerifier : scheme.UniqueVerifier policy.anchorSet := by
  intro i j _ _ _ _
  have hi := i.isLt
  have hj := j.isLt
  simp only [policy, EndorsementPolicy.anchorSet, List.map_cons, List.map_nil,
    List.length_singleton] at hi hj
  exact Fin.ext (by omega)

/-- Two grants and two presentations, one per origin, using equal show indices `(0, 0)` on *both*
sides. The `false` side reuses grant `0`; the `true` side uses grants `0` and `1`. -/
def planOf (useCtx : Bool) (H : Binding carriers Bool Bool) : Plan (mkScheme useCtx) H 2 2 where
  pk := fun _ => ()
  epoch := fun _ => false
  policy := fun _ => policy
  intent := fun i => (decide (i = 1), false)
  slot := fun b i => if b then i else 0
  issuer := fun _ _ => ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩
  index := fun _ _ => 0
  valid := fun _ => policy_wf
  showCap := fun _ => rfl
  anchorCap := fun _ => rfl
  member := fun _ _ => rfl
  sameEpoch := fun _ _ => rfl
  inRange := fun _ _ => Nat.zero_lt_one

/-- The cross-Moderator plan for `mkScheme useCtx` and binding `H`. -/
def crossOf (useCtx : Bool) (H : Binding carriers Bool Bool) : CrossPlan (mkScheme useCtx) H 2 :=
  ⟨planOf useCtx H, by simp [planOf], rfl, by simp [planOf]⟩

/-- The main witness plan (for `scheme`). -/
abbrev plan (H : Binding carriers Bool Bool) : Plan scheme H 2 2 := planOf true H

/-- The main witness cross-Moderator plan (for `scheme`). -/
abbrev cross (H : Binding carriers Bool Bool) : CrossPlan scheme H 2 := crossOf true H

/-- Anchors that sign every request in `crossOf useCtx H`. -/
def issuersOf (useCtx : Bool) (H : Binding carriers Bool Bool) :
    PlanIssuers (crossOf useCtx H).plan Unit :=
  fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)

/-- Anchors that sign every request in `cross H`. -/
abbrev issuers (H : Binding carriers Bool Bool) : PlanIssuers (cross H).plan Unit :=
  issuersOf true H

/-- `issuersOf` never aborts. -/
theorem issuersOf_completes (useCtx : Bool) (H : Binding carriers Bool Bool) :
    Completes (issuersOf useCtx H) := by
  intro cs z hz
  supp_cases hz [issuersOf]
  rfl

/-- Under `fixed`, the two-grant collision probability is exactly `1 / 4 = 1 / |Fin 4|`. -/
theorem fixed_collision_eq : Experiment.succProbability (cross fixed).collision = 1 / 4 := by
  have hreal : (PRF.realExperiment (deriveAt scheme) (cross fixed).collisionPRF).eval =
      (cross fixed).collision.eval := (cross fixed).collisionPRF_real priv
  have hideal : Game.succProbability
      (PRF.idealExperiment (cross fixed).collisionPRF).eval = 1 / 4 :=
    (cross fixed).collisionPRF_ideal.trans (by simp [carriers])
  rw [Experiment.succProbability, ← hreal]
  exact (congrArg Game.succProbability (prf_real_eq_ideal_aux _ _ _ _ _ _ _)).trans hideal

private theorem one_sub_quarter : (1 : ℝ≥0) - 1 / 4 = 3 / 4 := by
  apply NNReal.eq
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
  norm_num

/-- **Fixed context, one-sided reuse detection.** `crossModLink_prob_one` holds on `cross fixed`. -/
theorem fixed_crossModLink_eq_one :
    Experiment.succProbability (planGame (cross fixed).plan (issuers fixed) linker false) = 1 :=
  crossModLink_prob_one _ _ ((cross fixed).linked_of_fixed rfl rfl)
    (issuersOf_completes true fixed)

/-- Under `fixed`, reusing show index `0` at both origins violates `Plan.Fresh`. -/
theorem fixed_not_fresh : ¬ (cross fixed).plan.Fresh :=
  (cross fixed).not_fresh_of_fixed rfl rfl

/-- **Fixed context, exact advantage `3 / 4`.** With `presentationLimit = 1`, equal show indices
`(0, 0)` on both sides, and `PRF.advantage = 0`, `linker` achieves advantage `3 / 4` strictly from
the `ctx_red` collision (matching `fixedCtxRed_planAdv_ge_of_eq` tightly). -/
theorem fixed_advantage_eq : planAdv (cross fixed).plan (issuers fixed) linker = 3 / 4 := by
  rw [fixedCtxRed_breaks_P_CROSS_of_eq (cross fixed) (issuers fixed) rfl rfl
    (issuersOf_completes true fixed), fixed_collision_eq, one_sub_quarter]

/-- **Separated context.** The same plan is a genuine `CrossChallenge`. -/
noncomputable def challenge : CrossChallenge priv separated 2 :=
  (cross separated).challenge priv (by decide)

/-- **Separated context, bounded advantage.** All hypotheses of `P_CROSS` hold in this model, and
its bound applies to the plan game. -/
theorem separated_bound (D : View carriers 2 Unit → Experiment) :
    planAdv (cross separated).plan (issuers separated) D ≤
      2 * ihatSimAdv priv challenge.plan (issuers separated) D :=
  separatedCtxRed_P_CROSS priv (cross separated) (by decide) (issuers separated) D

/-- **Separated context, zero simulation gap.** Because `com` is perfectly hiding, `redeemSys` is
perfectly zero-knowledge, and `deriveAt scheme` has `PRF.advantage = 0`, `ihatSimAdv` is `0` for
every observer `D`. -/
theorem separated_simAdv_eq_zero (D : View carriers 2 Unit → Experiment) :
    ihatSimAdv priv challenge.plan (issuers separated) D = 0 := by
  have hcost : ∀ b, primitiveCost priv challenge.plan (issuers separated) b
      (challenge.plan.direct b) (fun _ => D) = 0 := by
    intro b
    have hzk : zkAdv scheme (privacyZK priv challenge.plan (issuers separated) b
        (challenge.plan.direct b) (fun _ => D)) = 0 := by
      have heq : proofGame scheme (privacyZK priv challenge.plan (issuers separated) b
          (challenge.plan.direct b) (fun _ => D)) false =
          proofGame scheme (privacyZK priv challenge.plan (issuers separated) b
          (challenge.plan.direct b) (fun _ => D)) true := by
        simp [proofGame, scheme, mkScheme, mkConfig]
      unfold zkAdv
      rw [heq]
      exact Game.advantage_self _
    have hhide : commitmentCost priv challenge.plan (issuers separated) b
        (challenge.plan.direct b) (fun _ => D) = 0 := by
      unfold commitmentCost hideCost
      dsimp only
      have heq : ∀ {τ : Type}
          (E : TwoStage Unit (MessagePair (IhatComMsg carriers.NfKey carriers.Context))
            carriers.Com Bool τ),
          com.toCommitmentScheme.hidingExperiment E false =
            com.toCommitmentScheme.hidingExperiment E true := fun E => by
        simp [Commitment.Scheme.hidingExperiment, lrExperiment, Commitment.Scheme.commitment,
          BlindCom.toCommitmentScheme, com]
      rw [show priv.cfg.mint.com = com from rfl, heq]
      simp [Experiment.advantage]
    have hrf : rfCost (deriveAt scheme) (challenge.plan.direct b).query
        (afterHiding priv challenge.plan (issuers separated) b (challenge.plan.direct b)
          (fun _ => D)) = 0 :=
      Finset.sum_eq_zero fun _ _ => prf_advantage_eq_zero _
    change zkAdv scheme _ + commitmentCost priv _ _ _ _ _ + rfCost (deriveAt scheme) _ _ = 0
    rw [hzk, hhide, hrf, add_zero, add_zero]
  refine le_antisymm ((ihatSimAdv_le priv challenge.plan (issuers separated) D).trans ?_) zero_le
  simp [hcost]

/-- **Separated context, zero distinguishing advantage.** Separating `ctx_red` restores full
unlinkability (`planAdv = 0`) against every observer `D` on the exact same `(0, 0)` plan. -/
theorem separated_planAdv_eq_zero (D : View carriers 2 Unit → Experiment) :
    planAdv (cross separated).plan (issuers separated) D = 0 :=
  le_antisymm ((separated_bound D).trans (by simp [separated_simAdv_eq_zero D])) zero_le

/-- A genuine `CrossChallenge` on `ctxFreePriv` (where `H.red` separates origins, so `fresh`
holds, while `deriveNf` ignores `ctx_red`). -/
noncomputable def ctxFreeChallenge : CrossChallenge ctxFreePriv separated 2 :=
  (crossOf false separated).challenge ctxFreePriv (by decide)

/-- `linked_breaks_P_CROSS` instantiated on `ctxFreePriv`: even with separated `ctx_red`, a
context-free `deriveNf` gives `unlinkAdv = 3 / 4`. -/
theorem linked_unlinkAdv_eq :
    unlinkAdv ctxFreePriv ctxFreeChallenge.plan (issuersOf false separated) linker = 3 / 4 := by
  have hlink : ctxFreeChallenge.toCrossPlan.Linked :=
    ctxFreeChallenge.toCrossPlan.linked_of_ctxFree (fun _ _ _ _ => rfl) rfl
  have hcol : ctxFreeChallenge.toCrossPlan.collision = (cross fixed).collision := rfl
  rw [linked_breaks_P_CROSS ctxFreePriv ctxFreeChallenge hlink (issuersOf false separated)
    (issuersOf_completes false separated), hcol, fixed_collision_eq, one_sub_quarter]

/-- `P_CROSS_simAdv_ge` instantiated on `ctxFreePriv`: the simulation gap must be at least
`3 / 8` (`3 / 4 ≤ 2 * ihatSimAdv`). -/
theorem linked_simAdv_ge :
    (3 / 4 : ℝ≥0) ≤
      2 * ihatSimAdv ctxFreePriv ctxFreeChallenge.plan (issuersOf false separated) linker := by
  have hlink : ctxFreeChallenge.toCrossPlan.Linked :=
    ctxFreeChallenge.toCrossPlan.linked_of_ctxFree (fun _ _ _ _ => rfl) rfl
  have hcol : ctxFreeChallenge.toCrossPlan.collision = (cross fixed).collision := rfl
  have h := P_CROSS_simAdv_ge ctxFreePriv ctxFreeChallenge hlink (issuersOf false separated)
    (issuersOf_completes false separated)
  rwa [hcol, fixed_collision_eq, one_sub_quarter] at h

/-- An honest presentation to origin `false` for request `false`. -/
def target : Target scheme Bool Bool where
  intent := (false, false)
  policy := policy
  issuer := ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩
  index := ⟨0, Nat.zero_lt_one⟩
  valid := policy_wf
  showCap := rfl
  anchorCap := rfl

/-- An Anchor that signs the target's request. The continuation is replaced by `replay`. -/
def binder : Binder scheme target Unit :=
  ⟨fun _ => pure ((), some ⟨(true, ()), rfl⟩), fun _ _ pf => pure ⟨(false, false), policy, pf⟩⟩

/-- `binder` never aborts issuance. -/
theorem binder_completes : binder.Completes := by
  intro c z hz
  supp_cases hz [binder]
  rfl

/-- **Request replay with probability one.** Instantiates `unboundDigest_S3a_prob_one`
(inhabitation witness on `Witness.scheme`). -/
theorem request_replay_eq_one : Experiment.succProbability
    (bindingGame scheme fixed target (binder.replay (target.intent.1, true)) Prod.snd) = 1 :=
  unboundDigest_S3a_prob_one scheme fixed target ablated.1 binder binder_completes
    (by decide) rfl

/-- **Origin replay with probability one.** Instantiates `fixedCtxRed_S3b_prob_one`
(inhabitation witness on `Witness.scheme`). -/
theorem origin_replay_eq_one : Experiment.succProbability
    (bindingGame scheme fixed target (binder.replay (true, target.intent.2)) Prod.fst) = 1 :=
  fixedCtxRed_S3b_prob_one scheme fixed target ablated.1 binder binder_completes
    (by decide) rfl

/-- **Challenge-free proof replay with probability one.** Instantiates
`unboundChallengeDigest_breaks_S3` under `separated` (where `separated.bind = id`; inhabitation
witness on `Witness.scheme`). -/
theorem unbound_challenge_eq_one : Experiment.succProbability
    (bindingGame scheme separated target (binder.replay (target.intent.1, true)) Prod.snd) = 1 :=
  unboundChallengeDigest_breaks_S3 scheme separated target ablated.1 ablated.2.1 binder
    binder_completes (by decide)

/-- **Malleability term reaches one.** Instantiates `challengeFree_malleate_eq_one` under
`separated`, where `separated.bind (false, false) ≠ separated.bind (false, true)` (inhabitation
witness on `Witness.scheme`). -/
theorem challengeFree_malleate_eq_one :
    ihatMalleateAdv scheme separated target (binder.replay (false, true)) = 1 :=
  MoleSpec.Endorsement.challengeFree_malleate_eq_one scheme separated target ablated.1
    ablated.2.1 binder binder_completes rfl (by decide)

/-- **Sharpness of `bindingGame_le`.** Instantiates `bindingGame_le_sharp` on `fixed` (inhabitation
witness on `Witness.scheme`). -/
theorem binding_sharp :
    Experiment.succProbability
        (bindingGame scheme fixed target (binder.replay (false, true)) Prod.snd) =
      ihatMalleateAdv scheme fixed target (binder.replay (false, true)) +
        crAdv fixed (collisionFinder scheme fixed target (binder.replay (false, true))) :=
  bindingGame_le_sharp scheme fixed target Prod.snd ablated.1 binder binder_completes rfl
    (by decide)

/-- **Tag collision with probability one.** Instantiates `ctxFreeTag_collision_prob_one`
(inhabitation witness on `Witness.scheme`). -/
theorem ctxFreeTag_collision_eq_one :
    Experiment.succProbability
      (ihatTagCollisionExperiment scheme.cfg (pure (some (⟨(), false⟩, ⟨(), true⟩)))) = 1 :=
  ctxFreeTag_collision_prob_one ablated.2.2.1 () (by decide)

/-- **Relation-level cross-epoch grant transfer.** Instantiates `ctxFreeTag_grant_transfer` from
epoch `true` to distinct epoch `false` (inhabitation witness on `Witness.scheme`). -/
theorem ctxFreeTag_transfer :
    scheme.cfg.redeemSys.rel (Target.stmt scheme separated target 0)
      ⟨0, fun _ => 0, (), 0, (true, ())⟩ :=
  ctxFreeTag_grant_transfer ablated.2.2.1 (Target.stmt scheme separated target 0)
    ⟨0, by simp [Target.stmt, IhatRedeemStmt.ofParams, Binding.params, target, policy,
      EndorsementPolicy.anchorSet]⟩
    (fun _ => 0) () 0 (true, ()) true (by decide) policy_wf.validAnchorSet rfl rfl
    Nat.zero_lt_one rfl rfl

/-- **Cross-epoch `S1` break with probability one.** Instantiates `ctxFreeTag_breaks_S1` (noting
`scheme` is an inhabitation witness; `ctxFreeTag_breaks_S1` itself holds for any correct signature
and complete proof system with a context-free tag). -/
theorem ctxFreeTag_S1_eq_one :
    Experiment.succProbability (rateGame scheme separated false (fun _ : Fin 1 → Unit => policy)
      (ctxFreeAdversary scheme separated false false (fun _ => policy) 0
        (fun _ => ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩) true)
      (fun _ g n => g = 0 ∧ 0 < n)) = 1 :=
  ctxFreeTag_breaks_S1 separated false false (fun _ => policy) 0 _ true ablated.2.2.1
    (fun _ _ _ _ _ => rfl) ablated.1 (fun _ => policy_wf)
    (fun _ => by simp [IHAT.allHonestAnchors, policy, EndorsementPolicy.anchorSet])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by decide)

/-- **Cross-epoch `S2` break with probability one.** Instantiates `ctxFreeTag_breaks_S2`
(inhabitation witness on `Witness.scheme`). -/
theorem ctxFreeTag_S2_eq_one :
    Experiment.succProbability (rateGame scheme separated false (fun _ : Fin 1 → Unit => policy)
      (ctxFreeAdversary scheme separated false false (fun _ => policy) 0
        (fun _ => ⟨0, by simp [policy, EndorsementPolicy.anchorSet]⟩) true)
      (fun l g n => l * g < n)) = 1 :=
  ctxFreeTag_breaks_S2 separated false false (fun _ => policy) 0 _ true ablated.2.2.1
    (fun _ _ _ _ _ => rfl) ablated.1 (fun _ => policy_wf)
    (fun _ => by simp [IHAT.allHonestAnchors, policy, EndorsementPolicy.anchorSet])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by decide)

/-- **Tag and salt ablation witness.** Instantiates both conjuncts of `tag_and_salt_ablation`
(inhabitation witness on `Witness.scheme`). -/
theorem tag_and_salt :
    scheme.cfg.mint.sig.verify () (scheme.cfg.mint.tag () true) (true, ()) = true ∧
    ∃ sig', sig' ≠ (true, ()) ∧ scheme.cfg.mint.sig.verify () () sig' = true :=
  ⟨(tag_and_salt_ablation (S := scheme)).1 ablated.2.2.1 () () false true (true, ()) rfl,
    (tag_and_salt_ablation (S := scheme)).2 ablated.2.2.2 () () (true, ()) rfl⟩

end Witness

end MoleSpec.Endorsement
