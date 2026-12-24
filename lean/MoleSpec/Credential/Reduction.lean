module

public import MoleSpec.Games
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Reductions that keep state

`MoleSpec.OracleGame.comap` wraps a game in handlers that keep no state. The reductions of the
Credential layer do keep state: a reduction to the unforgeability of a signature scheme plays a
whole Moderator around the signing oracle it is given, and remembers the Moderator's books. This
module gives such reductions a uniform shape and proves, once, that running an adversary against
the wrapped game is running the reduction against the game underneath.

## Main definitions

* `MoleSpec.Credential.Reduction`: a reduction, given by how it prepares the adversary's input
  and its own state, how it answers each of the adversary's queries with a program over the
  oracles of the game underneath, and how it turns the adversary's output into its own.
* `MoleSpec.Credential.Reduction.game`: the game the adversary sees.
* `MoleSpec.Credential.Reduction.adv`: the adversary the reduction makes of an adversary.
* `MoleSpec.OracleGame.exec`: a game's run as a program returning the adversary's output and the
  final state.

## Main results

* `MoleSpec.Credential.Reduction.run_game`: the wrapped game against `A` is the game underneath
  against `R.adv A`.
* `MoleSpec.Credential.Reduction.isQueryBounded_adv`: the reduction makes at most `k` queries per
  query of the adversary when each handler does.
* `MoleSpec.OracleGame.eval_run_true_le_sum`: the union bound over events of one game.
* `MoleSpec.OracleGame.run_of_readOnly`: a game whose oracle procedures never modify the state
  runs its adversary directly against the oracle for the initial state.
* `MoleSpec.OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad`,
  `MoleSpec.OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad`: games that are identical
  until a bad event agree on events excluding it and reach the bad event with the same
  probability.
* `MoleSpec.OracleGame.forall_mem_support_law`: invariants of the state hold on every run.
* `MoleSpec.OracleGame.law_map_of_represent_of_invariant`: a perfect hop under an invariant.
* `MoleSpec.OracleGame.law_eq_bind_of_kernel`, `MoleSpec.OracleGame.eval_run_eq_of_kernel`:
  values sampled ahead of time can be sampled when they are first used.
-/

@[expose] public section

namespace MoleSpec

open Cslib Cslib.Crypto Cslib.Probability

namespace OracleGame

variable {Query : Type} {spec : Query → Type} {σ Pub Out : Type}

/-- Run the adversary `A` against the game `G` and return its output with the final state. -/
def exec (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    ProbComp (Out × σ) :=
  G.init >>= fun ps => ((A ps.1).runState G.oracle).run ps.2

/-- A game's outcome is `Finalize` applied to the result of `exec`. -/
theorem run_eq_exec (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    G.run A = G.exec A >>= fun z => pure (G.finish z.1 z.2) := by
  simp only [run, exec, bind_assoc]

/-- The law of a game is the distribution of `exec`. -/
theorem eval_exec (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G.exec A) = G.law A := by
  simp only [exec, law, ProbComp.eval_bind, ProbOracleComp.eval_runState]
  rfl

/-- Against an oracle that answers from its state and never changes it, a stateful run is a run
against the answers for the initial state, and it ends in the initial state. -/
private theorem runState_run_of_readOnly {α : Type}
    (O : (q : Query) → StateT σ ProbComp (spec q))
    (impl : σ → (q : Query) → ProbComp (spec q))
    (hO : ∀ q s, (O q).run s = (fun a => (a, s)) <$> impl s q)
    (p : ProbOracleComp spec α) (s : σ) :
    (p.runState O).run s = (fun a => (a, s)) <$> p.run (impl s) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, ProbOracleComp.run_bind, ProbOracleComp.run_sample, bind_assoc, pure_bind,
      ih, map_bind]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind, hO,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, bind_map_left, ih, map_bind]

/-- A game whose oracle procedures answer from the state and never change it runs its adversary
against the answers for the initial state. -/
theorem run_of_readOnly (G : OracleGame spec σ Pub Out)
    (impl : σ → (q : Query) → ProbComp (spec q))
    (hO : ∀ q s, (G.oracle q).run s = (fun a => (a, s)) <$> impl s q)
    (B : Pub → ProbOracleComp spec Out) :
    G.run B = G.init >>= fun ps =>
      (B ps.1).run (impl ps.2) >>= fun out => pure (G.finish out ps.2) := by
  simp only [OracleGame.run, runState_run_of_readOnly G.oracle impl hO, bind_map_left]

end OracleGame

namespace Credential

variable {Query Query' : Type} {spec : Query → Type} {spec' : Query' → Type}
  {ρ σ Pub Pub' Out Out' : Type}

/-- A reduction from a game with oracle interface `spec`, adversary input `Pub` and adversary
output `Out` to a game with interface `spec'`, input `Pub'` and output `Out'`. The reduction
keeps a state of type `ρ`. -/
structure Reduction (spec : Query → Type) (spec' : Query' → Type) (ρ Pub Pub' Out Out' : Type)
    where
  /-- From its own input, prepare the adversary's input and the reduction's initial state. -/
  init : Pub' → ProbComp (Pub × ρ)
  /-- Answer a query of the adversary with a program over the oracles underneath. -/
  handler : (q : Query) → StateT ρ (ProbOracleComp spec') (spec q)
  /-- Turn the adversary's output and the reduction's final state into the reduction's output. -/
  out : Out → ρ → Out'

namespace Reduction

/-- The adversary that the reduction `R` makes of the adversary `A`. -/
def adv (R : Reduction spec spec' ρ Pub Pub' Out Out') (A : Pub → ProbOracleComp spec Out) :
    Pub' → ProbOracleComp spec' Out' := fun pub' =>
  ProbOracleComp.sample (R.init pub') >>= fun pr =>
    (ProbOracleComp.simulateState R.handler (A pr.1)).run pr.2 >>= fun z =>
      pure (R.out z.1 z.2)

/-- The game that an adversary sees when the reduction `R` runs it against the game `P`. Its
state is the reduction's state together with the state of `P`. -/
def game (R : Reduction spec spec' ρ Pub Pub' Out Out') (P : OracleGame spec' σ Pub' Out') :
    OracleGame spec (ρ × σ) Pub Out where
  init := P.init >>= fun ps => R.init ps.1 >>= fun pr => pure (pr.1, (pr.2, ps.2))
  oracle q := fun st =>
    (fun ⟨⟨a, r⟩, s⟩ => (a, r, s)) <$> (((R.handler q).run st.1).runState P.oracle).run st.2
  finish o st := P.finish (R.out o st.1) st.2

/-- **A reduction that keeps state.** Running `A` against the game wrapped by `R` is running the
adversary `R.adv A` against the game underneath. -/
theorem run_game (R : Reduction spec spec' ρ Pub Pub' Out Out')
    (P : OracleGame spec' σ Pub' Out') (A : Pub → ProbOracleComp spec Out) :
    (R.game P).run A = P.run (R.adv A) := by
  simp only [OracleGame.run, game, adv, bind_assoc, pure_bind, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, ProbOracleComp.runState_simulateState, bind_map_left]

/-- The reduction makes at most `k` queries for each query of the adversary, when each handler
makes at most `k`. -/
theorem isQueryBounded_adv (R : Reduction spec spec' ρ Pub Pub' Out Out') {k n : ℕ}
    (hh : ∀ q r, (R.handler q r).IsQueryBounded k) {A : Pub → ProbOracleComp spec Out}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pub' : Pub') :
    (R.adv A pub').IsQueryBounded (k * n) := by
  have h := (ProbOracleComp.IsQueryBounded.sample (spec := spec') (R.init pub')).bind fun pr =>
    (ProbOracleComp.simulateState_isQueryBounded R.handler hh (hA pr.1) pr.2).bind fun z =>
      OracleComp.IsCostBounded.pure (R.out z.1 z.2) 0
  rw [Nat.zero_add, Nat.add_zero] at h
  exact h

end Reduction

/-- A property holds for every outcome of a sequenced oracle program if, from every state the first
part can reach, it holds for every outcome of the continuation. -/
theorem forall_mem_support_runState_bind {α β : Type}
    {A : ProbOracleComp spec α} {next : α → ProbOracleComp spec β}
    {O : (q : Query) → StateT σ ProbComp (spec q)} {s : σ} {Q : β × σ → Prop}
    (h : ∀ a s', (a, s') ∈ (ProbComp.eval ((A.runState O).run s)).support →
      ∀ z ∈ (ProbComp.eval (((next a).runState O).run s')).support, Q z) :
    ∀ z ∈ (ProbComp.eval (((A >>= next).runState O).run s)).support, Q z := by
  intro z hz
  rw [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨a, s'⟩, ha, hz⟩ := hz
  exact h a s' ha z hz

/-- A private sample in a stateful oracle run returns a supported value and keeps the state. -/
theorem mem_support_runState_sample {α : Type} {p : ProbComp α}
    {O : (q : Query) → StateT σ ProbComp (spec q)} {s s' : σ} {a : α}
    (h : (a, s') ∈ (ProbComp.eval (((ProbOracleComp.sample (spec := spec) p).runState O).run
      s)).support) : a ∈ (ProbComp.eval p).support ∧ s' = s := by
  rw [ProbOracleComp.runState_sample, StateT.run_lift] at h
  supp_cases h with ⟨a', ha, rfl, rfl⟩
  exact ⟨ha, rfl⟩

/-- Returning a pure value in a stateful oracle run keeps the state unchanged. -/
theorem mem_support_runState_pure {α : Type} {a : α}
    {O : (q : Query) → StateT σ ProbComp (spec q)} {s : σ} {z : α × σ}
    (h : z ∈ (ProbComp.eval (((pure a : ProbOracleComp spec α).runState O).run s)).support) :
    z = (a, s) := by
  rwa [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at h

end Credential

/-! ### Probabilities of experiments -/

section Pr

open scoped ENNReal

/-- An experiment that succeeds no more often than another, as masses, does so as real
probabilities. -/
theorem pr_le_of_eval_le {e e' : Experiment}
    (h : ProbComp.eval e true ≤ ProbComp.eval e' true) : Pr[e] ≤ Pr[e'] :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

/-- A bound of a success mass by a finite sum of success masses is a bound of real
probabilities. -/
theorem pr_le_sum_of_eval_le {ι : Type} (s : Finset ι) {e : Experiment} {f : ι → Experiment}
    (h : ProbComp.eval e true ≤ ∑ i ∈ s, ProbComp.eval (f i) true) :
    Pr[e] ≤ ∑ i ∈ s, Pr[f i] := by
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => PMF.apply_ne_top _ _) h

/-- An experiment all of whose outcomes are `true` succeeds with probability one. -/
theorem pr_eq_one_of_forall_mem_support {e : Experiment}
    (h : ∀ b ∈ (ProbComp.eval e).support, b = true) : Pr[e] = 1 := by
  have hone : ProbComp.eval e true = 1 :=
    (PMF.apply_eq_one_iff _ _).mpr ((PMF.support_nonempty _).subset_singleton_iff.mp h)
  rw [hone, ENNReal.toReal_one]

/-- An experiment all of whose outcomes are `false` succeeds with probability zero. -/
theorem pr_eq_zero_of_forall_mem_support {e : Experiment}
    (h : ∀ b ∈ (ProbComp.eval e).support, b = false) : Pr[e] = 0 := by
  have hzero : ProbComp.eval e true = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun hb => Bool.noConfusion (h true hb)
  rw [hzero, ENNReal.toReal_zero]

/-- A bound that holds for every outcome of a setup holds after averaging over the setup. -/
theorem eval_bind_true_le_sum {α ι : Type} (s : Finset ι) (setup : ProbComp α)
    {X : α → Experiment} {Y : ι → α → Experiment}
    (h : ∀ a ∈ (ProbComp.eval setup).support,
      ProbComp.eval (X a) true ≤ ∑ i ∈ s, ProbComp.eval (Y i a) true) :
    ProbComp.eval (setup >>= X) true ≤ ∑ i ∈ s, ProbComp.eval (setup >>= Y i) true := by
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
  refine tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  by_cases ha : a ∈ (ProbComp.eval setup).support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [(PMF.apply_eq_zero_iff _ a).mpr ha, zero_mul, zero_mul]

/-- An equality of outcome distributions that holds for every outcome of a setup holds after
averaging over the setup. -/
theorem eval_bind_congr_of_support {α : Type} (setup : ProbComp α) {X Y : α → Experiment}
    (h : ∀ a ∈ (ProbComp.eval setup).support, ProbComp.eval (X a) = ProbComp.eval (Y a)) :
    ProbComp.eval (setup >>= X) = ProbComp.eval (setup >>= Y) := by
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ h

end Pr

/-! ### Events of a game -/

namespace OracleGame

open scoped ENNReal

variable {Query : Type} {spec : Query → Type} {σ σ₀ σ₁ Pub Out : Type}

/-- The game `G` with another `Finalize`. Its law is that of `G`, so this measures another event
of the same run. -/
def withFinish (G : OracleGame spec σ Pub Out) (f : Out → σ → Bool) : OracleGame spec σ Pub Out :=
  { G with finish := f }

/-- Replacing `finish` leaves a game's joint output-and-state law unchanged. -/
@[simp] theorem law_withFinish (G : OracleGame spec σ Pub Out) (f : Out → σ → Bool)
    (A : Pub → ProbOracleComp spec Out) : (G.withFinish f).law A = G.law A := rfl

/-- Replacing `finish` with the game's own `finish` returns the same game. -/
@[simp] theorem withFinish_finish (G : OracleGame spec σ Pub Out) :
    G.withFinish G.finish = G := rfl

/-- **The union bound over events.** If, on every run, the event `f` implies one of the events
`g i`, the probability of `f` is at most the sum of the probabilities of the `g i`. -/
theorem eval_run_true_le_sum {ι : Type} (s : Finset ι) (G : OracleGame spec σ Pub Out)
    (f : Out → σ → Bool) (g : ι → Out → σ → Bool) (A : Pub → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true → ∃ i ∈ s, g i z.1 z.2 = true) :
    ProbComp.eval ((G.withFinish f).run A) true ≤
      ∑ i ∈ s, ProbComp.eval ((G.withFinish (g i)).run A) true := by
  simp only [eval_run_true, law_withFinish]
  calc (G.law A).toOuterMeasure {z | f z.1 z.2 = true}
      ≤ (G.law A).toOuterMeasure (⋃ i ∈ s, {z | g i z.1 z.2 = true}) :=
        PMF.toOuterMeasure_mono _ fun z hz => by
          simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using h z hz.2 hz.1
    _ ≤ ∑ i ∈ s, (G.law A).toOuterMeasure {z | g i z.1 z.2 = true} :=
        MeasureTheory.measure_biUnion_finset_le _ _

/-- If, on every run, the event `f` implies the event `g`, then `f` is at most as likely. -/
theorem eval_run_true_le_of_imp (G : OracleGame spec σ Pub Out) (f g : Out → σ → Bool)
    (A : Pub → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true → g z.1 z.2 = true) :
    ProbComp.eval ((G.withFinish f).run A) true ≤ ProbComp.eval ((G.withFinish g).run A) true := by
  simp only [eval_run_true, law_withFinish]
  exact PMF.toOuterMeasure_mono _ fun z hz => h z hz.2 hz.1

/-- An event that holds on no run has probability zero. -/
theorem eval_run_true_eq_zero (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, G.finish z.1 z.2 = false) :
    ProbComp.eval (G.run A) true = 0 := by
  rw [eval_run_true, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro z hz hfinish
  exact Bool.false_ne_true ((h z hz).symm.trans hfinish)

/-- Two games that share their initialization and are identical until `bad` give the same
probability to every event that happens only on runs that end in a state that is not bad. -/
theorem toOuterMeasure_law_eq_of_identicalUntilBad (G₀ G₁ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (hinit : G₀.init = G₁.init)
    (h : ProbOracleComp.IdenticalUntilBad G₀.oracleLaw G₁.oracleLaw bad)
    (A : Pub → ProbOracleComp spec Out) (event : Set (Out × σ)) (hevent : ∀ z ∈ event, ¬bad z.2) :
    (G₀.law A).toOuterMeasure event = (G₁.law A).toOuterMeasure event := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ event
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, law, law, hinit, PMF.bind_apply,
      PMF.bind_apply]
    exact tsum_congr fun ps => congrArg _ (h.run_apply (A ps.1) ps.2 z.1 z.2 (hevent z hz))
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- Two games that share their initialization and are identical until `bad` reach a bad state with
the same probability. -/
theorem toOuterMeasure_bad_eq_of_identicalUntilBad (G₀ G₁ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (hinit : G₀.init = G₁.init)
    (h : ProbOracleComp.IdenticalUntilBad G₀.oracleLaw G₁.oracleLaw bad)
    (A : Pub → ProbOracleComp spec Out) :
    (G₀.law A).toOuterMeasure {z | bad z.2} = (G₁.law A).toOuterMeasure {z | bad z.2} := by
  simp only [law, hinit, PMF.toOuterMeasure_bind_apply]
  exact tsum_congr fun ps => congrArg _ (h.bad_eq (A ps.1) ps.2)

/-- **Invariants.** A property of the state that holds initially and that every oracle procedure
preserves holds at the end of every run. -/
theorem forall_mem_support_law (G : OracleGame spec σ Pub Out) (Inv : σ → Prop)
    (hinit : ∀ ps ∈ (ProbComp.eval G.init).support, Inv ps.2)
    (hstep : ∀ q s, Inv s → ∀ z ∈ (G.oracleLaw q s).support, Inv z.2)
    (A : Pub → ProbOracleComp spec Out) : ∀ z ∈ (G.law A).support, Inv z.2 := by
  intro z hz
  obtain ⟨ps, hps, hzs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  exact ProbOracleComp.runWith_invariant G.oracleLaw Inv
    (fun q s hs a s' hmem => hstep q s hs (a, s') hmem) (A ps.1) ps.2 (hinit ps hps) z.1 z.2 hzs

/-- **A perfect hop under an invariant.** As `law_map_of_represent`, but the oracle procedures
need only commute with `represent` from states that satisfy an invariant of the first game. -/
theorem law_map_of_represent_of_invariant (G₀ : OracleGame spec σ₀ Pub Out)
    (G₁ : OracleGame spec σ₁ Pub Out) (represent : σ₀ → σ₁) (Inv : σ₀ → Prop)
    (hinit : (ProbComp.eval G₀.init).map (Prod.map id represent) = ProbComp.eval G₁.init)
    (hinv : ∀ ps ∈ (ProbComp.eval G₀.init).support, Inv ps.2)
    (hstep : ∀ q s, Inv s →
      (G₀.oracleLaw q s).map (Prod.map id represent) = G₁.oracleLaw q (represent s) ∧
        ∀ z ∈ (G₀.oracleLaw q s).support, Inv z.2)
    (A : Pub → ProbOracleComp spec Out) :
    (G₀.law A).map (Prod.map id represent) = G₁.law A := by
  have hrun (ps : Pub × σ₀) (hps : ps ∈ (ProbComp.eval G₀.init).support) :
      (ProbOracleComp.runWith G₀.oracleLaw (A ps.1) ps.2).map (Prod.map id represent) =
        ProbOracleComp.runWith G₁.oracleLaw (A ps.1) (represent ps.2) :=
    ProbOracleComp.runWith_map_state_of_invariant G₀.oracleLaw G₁.oracleLaw represent Inv
      (fun q s hs a s' hmem => (hstep q s hs).2 (a, s') hmem) (fun q s hs => (hstep q s hs).1)
      (A ps.1) ps.2 (hinv ps hps)
  rw [law, law, PMF.map_bind, ← hinit, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ps hps => hrun ps hps

/-- Deferred sampling for one run: if every oracle procedure commutes with `fill`, running a
program from a state drawn from `fill t` is running it from `t` and filling in the final
state. -/
private theorem runWith_bind_of_kernel (O₀ : (q : Query) → StateT σ₀ PMF (spec q))
    (O₁ : (q : Query) → StateT σ₁ PMF (spec q)) (fill : σ₁ → PMF σ₀)
    (horacle : ∀ q t, (fill t).bind (O₀ q) =
      (O₁ q t).bind fun z => (fill z.2).map fun s => (z.1, s))
    {α : Type} (p : ProbOracleComp spec α) (t : σ₁) :
    ((fill t).bind fun s => ProbOracleComp.runWith O₀ p s) =
      (ProbOracleComp.runWith O₁ p t).bind fun z => (fill z.2).map fun s => (z.1, s) := by
  induction p using ProbOracleComp.induction generalizing t with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    rfl
  | sample_bind n cont ih =>
    -- A private coin does not touch the state, so it commutes with `fill`.
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg _ (funext fun i => ih i t)
  | query_bind q cont ih =>
    -- An oracle call commutes with `fill` by hypothesis; then the continuation does.
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rw [← PMF.bind_bind, horacle, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [PMF.bind_map]
    exact ih z.1 z.2

/-- **Deferred sampling.** Let the state of `G₀` be the state of `G₁` together with values that
`G₀` samples ahead of time, and let `fill t` be the distribution of the states of `G₀` that the
state `t` of `G₁` stands for. If initialization and every oracle procedure commute with `fill`,
the law of `G₀` is the law of `G₁` with the final state filled in. -/
theorem law_eq_bind_of_kernel (G₀ : OracleGame spec σ₀ Pub Out) (G₁ : OracleGame spec σ₁ Pub Out)
    (fill : σ₁ → PMF σ₀)
    (hinit : ProbComp.eval G₀.init =
      (ProbComp.eval G₁.init).bind fun ps => (fill ps.2).map fun s => (ps.1, s))
    (horacle : ∀ q t, (fill t).bind (G₀.oracleLaw q) =
      (G₁.oracleLaw q t).bind fun z => (fill z.2).map fun s => (z.1, s))
    (A : Pub → ProbOracleComp spec Out) :
    G₀.law A = (G₁.law A).bind fun z => (fill z.2).map fun s => (z.1, s) := by
  rw [law, law, hinit, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ps => ?_)
  rw [PMF.bind_map]
  exact runWith_bind_of_kernel G₀.oracleLaw G₁.oracleLaw fill horacle (A ps.1) ps.2

/-- Deferred sampling changes nothing an adversary can see: under the hypotheses of
`law_eq_bind_of_kernel`, if `Finalize` does not depend on the values sampled ahead of time, the
two games have the same outcome distribution. -/
theorem eval_run_eq_of_kernel (G₀ : OracleGame spec σ₀ Pub Out) (G₁ : OracleGame spec σ₁ Pub Out)
    (fill : σ₁ → PMF σ₀)
    (hinit : ProbComp.eval G₀.init =
      (ProbComp.eval G₁.init).bind fun ps => (fill ps.2).map fun s => (ps.1, s))
    (horacle : ∀ q t, (fill t).bind (G₀.oracleLaw q) =
      (G₁.oracleLaw q t).bind fun z => (fill z.2).map fun s => (z.1, s))
    (hfinish : ∀ out t, ∀ s ∈ (fill t).support, G₀.finish out s = G₁.finish out t)
    (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G₀.run A) = ProbComp.eval (G₁.run A) := by
  rw [eval_run, eval_run, law_eq_bind_of_kernel G₀ G₁ fill hinit horacle A, PMF.map_bind,
    ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.map_comp]
  exact (Probability.PMF.map_congr_on_support (fill z.2) _
    (Function.const σ₀ (G₁.finish z.1 z.2)) fun s hs => hfinish z.1 z.2 s hs).trans
      (PMF.map_const _ _)

end OracleGame

end MoleSpec
