module

public import MoleSpec.Endorsement.RandomFunction
public import CslibFrontier.Crypto.Game.Mixture

/-!
# A hidden verification coordinate

A uniform random function at one extra unused point is independent of the public answers.
An equality test against this point has the uniform guessing baseline, even for a randomized
observer of all other coordinates.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] {v : ℕ}

/-- One fixed guess for a fresh uniform output. -/
theorem uniform_match (guess : Y) :
    Game.succProbability ((PMF.uniformOfFintype Y).bind fun y => PMF.pure (decide (guess = y))) =
      (Fintype.card Y : ℝ≥0)⁻¹ := by
  simp [Game.succProbability, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply]

/-- A randomized guess based on the tail of a uniform vector has no information about its
head. Sample the tail and guess first, and only then reveal the reserved head to the test. -/
theorem uniform_head (guess : (Fin v → Y) → ProbComp Y) :
    Experiment.succProbability (do
      let ys ← ProbComp.uniform (Fin (v + 1) → Y)
      let g ← guess (fun i => ys i.succ)
      return decide (g = ys 0)) ≤ (Fintype.card Y : ℝ≥0)⁻¹ := by
  simp only [Experiment.succProbability, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_bind_bind_equiv (Fin.consEquiv (fun _ : Fin (v + 1) => Y))]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [PMF.bind_comm]
  refine Game.succProbability_bind_le_of_support _ _ fun ys _ => ?_
  rw [PMF.bind_comm]
  exact Game.succProbability_bind_le_of_support _ _ fun g _ => (uniform_match g).le

end MoleSpec.Endorsement
