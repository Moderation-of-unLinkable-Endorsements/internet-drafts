module

public import MoleSpec.Endorsement.GameHelpers
public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Replacing the blinded issuance requests

Anchor Protocol `{#vole-ihat-request}`. After proof simulation the openings are no longer used.
This is the point at which each commitment can be replaced by a commitment to a dummy message.
The reduction may remember the entire key vector for computing the real nullifiers.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken.MintPresent
open scoped NNReal

variable {K Msg Com Opening : Type} {u : ℕ} (B : BlindCom Msg Com Opening)
  (gen : ProbComp K) (msg : K → Fin u → Msg) (dummy : Msg)
  (test : K → (Fin u → Com) → Experiment)

/-- The oracle program asks one left-or-right commitment query per issued Endorsement. -/
def hideReduction (_ : Unit) : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool := do
  let k ← ProbOracleComp.sample gen
  let cs ← OracleComp.pi fun i => ProbOracleComp.query (spec := fun _ : MessagePair Msg => Com)
    ⟨msg k i, dummy⟩
  ProbOracleComp.sample (test k cs)

/-- Exactly the original `u` issuance slots suffice; proof simulation makes no commitments. -/
theorem hideReduction_queries (x : Unit) :
    (hideReduction gen msg dummy test x).IsQueryBounded u := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k => ?_
  exact (ProbOracleComp.isQueryBounded_pi_query (spec := fun _ : MessagePair Msg => Com)
    (fun i => ⟨msg k i, dummy⟩)).bind fun cs => ProbOracleComp.IsQueryBounded.sample (test k cs)

/-- Sample all openings, compute commitments locally, then discard the openings. -/
def blindGame : Experiment := do
  let k ← gen
  let rs ← OracleComp.replicateFin u B.openSample
  test k fun i => B.eval (msg k i) (rs i)

variable [DecidableEq Com] [Nontrivial Msg]

/-- The multi-commitment experiment and the local opening sampler have the same law. -/
theorem hideReduction_eval (b : Bool) :
    (Commitment.multiCommitExperiment B.toCommitmentScheme
      (hideReduction gen msg dummy test) b).eval =
      (blindGame B gen (fun k i => (MessagePair.mk (msg k i) dummy).select b) test).eval := by
  simp only [Commitment.multiCommitExperiment, BlindCom.toCommitmentScheme, pure_bind,
    hideReduction, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pi,
    ProbOracleComp.run_query, Commitment.Scheme.commitment, Functor.map_map,
    blindGame, OracleComp.replicateFin_eq_pi, ProbComp.eval_bind]
  congr 1
  funext k
  rw [ProbComp.eval_pi_map (α := fun _ => Opening) (β := fun _ => Com)
    (fun _ : Fin u => B.openSample)
    (fun i r => B.eval ((MessagePair.mk (msg k i) dummy).select b) r), PMF.bind_map]
  rfl

/-- Cost in the library's single-commitment hiding game, with the exact slot loss. -/
noncomputable def hideCost : ℝ≥0 :=
  let D := Commitment.slotHidingReduction B.toCommitmentScheme dummy u
    (hideReduction gen msg dummy test)
  (u : ℝ≥0) * Experiment.advantage (B.toCommitmentScheme.hidingExperiment D false)
    (B.toCommitmentScheme.hidingExperiment D true)

/-- **Commitment hop.** This is an identity, not an assumption of perfect hiding. -/
theorem hiding_hop : Experiment.advantage (blindGame B gen msg test)
    (blindGame B gen (fun _ _ => dummy) test) = hideCost B gen msg dummy test := by
  have h := Commitment.adaptiveMultiCommit_hiding_eq B.toCommitmentScheme dummy
    (hideReduction gen msg dummy test) (fun x _ => hideReduction_queries _ _ _ _ x)
  unfold Experiment.advantage at h
  rw [hideReduction_eval, hideReduction_eval] at h
  exact h

end MoleSpec.Endorsement
