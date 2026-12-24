module

public import MoleSpec.Endorsement.GameHelpers
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Fresh nullifiers on distinct show coordinates

Anchor Protocol `{#presentation-creation}`. A coordinate is a token handle and a pair
`(redemption_context, show_index)`. The embedding is the precise freshness condition. Uniform
outputs need not be distinct: this is a random function, not a random permutation.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {K D Y : Type} {u v : ℕ}

/-- A vector of queries to independent token slots, followed by a randomized test. -/
def rfReduction (e : Fin v ↪ Fin u × D) (test : (Fin v → Y) → Experiment) :
    ProbOracleComp (fun _ : Fin u × D => Y) Bool := do
  let ys ← OracleComp.pi fun i => ProbOracleComp.query (spec := fun _ : Fin u × D => Y) (e i)
  ProbOracleComp.sample (test ys)

/-- The reduction uses at most one PRF query per coordinate. -/
theorem rfReduction_queries (e : Fin v ↪ Fin u × D) (test : (Fin v → Y) → Experiment) :
    (rfReduction e test).IsQueryBounded v := by
  exact (ProbOracleComp.isQueryBounded_pi_query (spec := fun _ : Fin u × D => Y) e).bind
    fun y => ProbOracleComp.IsQueryBounded.sample (test y)

variable [Fintype K] [Nonempty K] [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
  (F : K → D → Y) (e : Fin v ↪ Fin u × D) (test : (Fin v → Y) → Experiment)

/-- Evaluating the chosen coordinates with the independently sampled token keys. -/
def outputs (ks : Fin u → K) (i : Fin v) : Y := F (ks (e i).1) (e i).2

omit [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] in
/-- Real oracle answers are precisely the deterministic vector of derived nullifiers. -/
theorem rf_real : PRF.multiKeyRealExperiment F (rfReduction e test) =
    (ProbComp.uniform (Fin u → K) >>= fun ks => test (outputs F e ks)) := by
  simp only [PRF.multiKeyRealExperiment, rfReduction, ProbOracleComp.run_bind,
    ProbOracleComp.run_pi_query, ProbOracleComp.run_sample, pure_bind]
  rfl

/-- A uniform table restricted along the fresh-coordinate embedding is a vector of independent
uniform samples. This equality is exact, with no birthday loss. -/
theorem rf_ideal : (PRF.multiKeyIdealExperiment (rfReduction e test)).eval =
    (ProbComp.uniform (Fin v → Y) >>= test).eval := by
  simp only [PRF.multiKeyIdealExperiment, rfReduction, ProbOracleComp.run_bind,
    ProbOracleComp.run_pi_query, ProbOracleComp.run_sample, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin u) D Y),
    ← PMF.uniformOfFintype_pi_map_comp_embedding e, PMF.bind_map, PMF.bind_map]
  rfl

/-- Cost of the per-token hybrid, expressed in single-key finite PRF games. -/
noncomputable def rfCost : ℝ≥0 :=
  ∑ j ∈ Finset.range u, PRF.advantage F (PRF.multiKeyReduction F j (rfReduction e test))

omit [Fintype D] in
/-- Every component of the hybrid retains the `v`-query budget. -/
theorem rfCost_queries (j : ℕ) :
    (PRF.multiKeyReduction F j (rfReduction e test)).IsQueryBounded v :=
  PRF.isQueryBounded_multiKeyReduction _ _ (rfReduction_queries _ _)

/-- The final privacy hop, including the transition from a table to fresh samples. -/
theorem rf_hop : Experiment.advantage
    (ProbComp.uniform (Fin u → K) >>= fun ks => test (outputs F e ks))
    (ProbComp.uniform (Fin v → Y) >>= test) ≤ rfCost F e test := by
  have h := PRF.multiKeyAdvantage_le_sum F (rfReduction e test)
  rw [rf_real, rf_ideal] at h
  exact h

end MoleSpec.Endorsement
