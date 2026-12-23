module

public import MoleSpec.Endorsement.Extraction
public import CslibFrontier.Crypto.Primitives.PRF.Finite

/-!
# Removing auxiliary information from the nullifier target

VOLE-IHAT `#security`. Hide the commitment to the target key first. The remaining target
can be replaced by a uniform nullifier with one PRF query at the fixed presentation point.
The residual assumption is target preimage resistance on a *uniform* value. This is separate
from PRF security: the extracted witness can name a key of its own choosing.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK] [DecidableEq C.Nullifier]
  [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C) (H : Binding C M R)
  (T : Target S.toIhatScheme M R) (B : C.Com → C.Nullifier → ProbComp (Option (Preimage C)))

/-- Hide the only commitment; keep the nullifier for the terminal preimage test. -/
noncomputable def targetHider : TwoStage Unit (MessagePair (IhatComMsg C.NfKey C.Context))
    C.Com Bool C.Nullifier where
  choose _ := do
    let k ← S.cfg.nfKeyGen
    return (⟨⟨k, T.policy.issuanceContext⟩, S.dummy⟩, Target.derive S.toIhatScheme H T k)
  guess nf c := hits S.toIhatScheme nf <$> B c nf

/-- The preimage algorithm after the hiding hop uses no auxiliary information about the key. -/
def uniformReduction (nf : C.Nullifier) : ProbComp (Option (Preimage C)) := do
  let r ← S.cfg.mint.com.openSample
  B (S.cfg.mint.com.eval S.dummy r) nf

/-- A PRF experiment at the single public point fixed by the target. -/
def targetPRF : ProbOracleComp (fun _ : Unit => C.Nullifier) Bool := do
  let nf ← ProbOracleComp.query ()
  ProbOracleComp.sample (hits S.toIhatScheme nf <$> uniformReduction S B nf)

/-- A target-preimage assumption on `deriveNf`, for an independent uniform target. -/
noncomputable def uniformTarget [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (I : C.Nullifier → ProbComp (Option (Preimage C))) : Experiment := do
  let nf ← ProbComp.uniform C.Nullifier
  hits S.toIhatScheme nf <$> I nf

/-- The target reduction asks once, without using the candidate's chosen key as a query. -/
theorem targetPRF_queries : (targetPRF S B).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query ()).bind_zero_right fun _ =>
    ProbOracleComp.IsQueryBounded.sample _

/-- Fixed-input evaluation of the honest PRF. -/
def targetFunction (k : C.NfKey) (_ : Unit) : C.Nullifier := Target.derive S.toIhatScheme H T k

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- The random function on a singleton domain supplies precisely one uniform target. -/
theorem targetPRF_ideal : (PRF.idealExperiment (targetPRF S B)).eval =
    (uniformTarget S (uniformReduction S B)).eval := by
  simp only [PRF.idealExperiment, targetPRF, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_sample, pure_bind, uniformTarget, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PRF.eval_ideal_one () fun nf => hits S.toIhatScheme nf <$> uniformReduction S B nf

variable [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]

/-- A concrete single-message hiding advantage. -/
noncomputable def targetHideCost : ℝ≥0 :=
  let hide := S.cfg.mint.com.toCommitmentScheme.hidingExperiment (targetHider S H T B)
  Experiment.advantage (hide false) (hide true)

/-- One commitment challenge and one PRF query remove the auxiliary commitment and randomize
the target. No hidden term depends on a guessed show index or Anchor. -/
theorem committedTarget_le :
    Experiment.succProbability (committedTarget S.toIhatScheme H T B) ≤
      Experiment.succProbability (uniformTarget S (uniformReduction S B)) +
        (targetHideCost S H T B + PRF.advantage (targetFunction S H T) (targetPRF S B)) := by
  let hide := S.cfg.mint.com.toCommitmentScheme.hidingExperiment (targetHider S H T B)
  have h₀ : hide false = committedTarget S.toIhatScheme H T B := by
    simp [hide, Commitment.Scheme.hidingExperiment, lrExperiment, targetHider,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, committedTarget,
      Target.commit, ← bind_pure_comp]
  have h₁ : hide true = PRF.realExperiment (targetFunction S H T) (targetPRF S B) := by
    simp [hide, Commitment.Scheme.hidingExperiment, lrExperiment, targetHider,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, PRF.realExperiment,
      targetFunction, targetPRF, uniformReduction, S.uniformKeys, ← bind_pure_comp]
  have h := advantage_triangle (hide false) (hide true) (PRF.idealExperiment (targetPRF S B))
  have hb := Game.succProbability_le_add_of_advantage_le h
  change Experiment.succProbability (hide false) ≤
    Experiment.succProbability (PRF.idealExperiment (targetPRF S B)) +
      (targetHideCost S H T B + Experiment.advantage (hide true)
        (PRF.idealExperiment (targetPRF S B))) at hb
  rw [h₀, h₁] at hb
  simpa only [Experiment.succProbability, Experiment.advantage, targetPRF_ideal,
    PRF.advantage] using hb

/-- Complete concrete accounting for the single-target binding game. -/
theorem malleability_discharge [DecidableEq C.Context] [DecidableEq C.Challenge]
    (A : Binder S.toIhatScheme T σ) (ext : Extractor C) :
    let I := preimageReduction S.toIhatScheme H T A ext
    ihatMalleateAdv S.toIhatScheme H T A ≤
      Experiment.succProbability (simExtractFailExperiment S.cfg.redeemSys ext
        (extractReduction S.toIhatScheme H T A)) +
      (Experiment.succProbability (uniformTarget S (uniformReduction S I)) +
        (targetHideCost S H T I + PRF.advantage (targetFunction S H T) (targetPRF S I))) +
      zkAdv S.toIhatScheme (bindingZK S.toIhatScheme H T A) :=
  (ihatMalleateAdv_le _ _ _ _ ext).trans
    (add_le_add (add_le_add le_rfl (committedTarget_le S H T _)) le_rfl)

end MoleSpec.Endorsement
