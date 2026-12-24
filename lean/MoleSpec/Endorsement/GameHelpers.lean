module

public import MoleSpec.Endorsement.Defs

/-!
# Terminal tests and proof-oracle experiments

The same concrete transcript is often tested in several ways. The first two lemmas lift
pointwise implications to probabilities without replacing an adversary by a supremum.

`proofGame` models multi-theorem zero knowledge in the plain model, with no common reference
string and no programmable random oracle. Because the distinguisher constructs each `ProofInput`,
it knows the witness — standard for adaptive non-interactive zero knowledge, and stronger than
`secretOpeningZKExperiment`. Identifying this interface with Fiat-Shamir VOLEitH requires a
separate programmable-random-oracle bridge; no such identification is made here.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken.MintPresent
open scoped NNReal

/-- Test implication on a single transcript distribution. -/
theorem test_mono {α : Type} (p : ProbComp α) {f g : α → Bool}
    (h : ∀ a, f a = true → g a = true) :
    Experiment.succProbability (f <$> p) ≤ Experiment.succProbability (g <$> p) := by
  apply Game.succProbability_mono
  rw [ProbComp.eval_map, ProbComp.eval_map]
  exact PMF.map_true_mono _ fun a _ => h a

/-- Union bound for two terminal tests on the same run. -/
theorem test_union {α : Type} (p : ProbComp α) {f g k : α → Bool}
    (h : ∀ a, f a = true → g a = true ∨ k a = true) :
    Experiment.succProbability (f <$> p) ≤
      Experiment.succProbability (g <$> p) + Experiment.succProbability (k <$> p) := by
  simp only [Experiment.succProbability, ProbComp.eval_map]
  exact Game.succProbability_bind_pure_le_add p.eval (f := f) (g₁ := g) (g₂ := k)
    fun a _ => h a

/-- An oracle for valid statement/witness pairs. Only the real oracle needs the witness.
The relation proof is erased; in particular it is not an issuance proof. -/
abbrev ProofInput {C : IhatCarriers} [DecidableEq C.PK] (S : IhatScheme C) :=
  {q : Statement C × Witness C // S.cfg.redeemSys.rel q.1 q.2}

/-- The plain-model multi-theorem zero-knowledge game for the library's `PresentationSystem`.
There is no common reference string or programmable random oracle, and the distinguisher supplies
(hence knows) the witness `q.val.2`, which is stronger than `secretOpeningZKExperiment`. Bridging
Fiat-Shamir VOLEitH to this game requires a separate programmable-random-oracle argument. -/
def proofGame {C : IhatCarriers} [DecidableEq C.PK] (S : IhatScheme C)
    (B : ProbOracleComp (fun _ : ProofInput S => C.RedeemProof) Bool) (sim : Bool) : Experiment :=
  B.run fun q => if sim then S.cfg.redeemSys.simProve q.val.1
    else S.cfg.redeemSys.prove q.val.1 q.val.2

/-- Distinguishing honest proofs from statement-only simulations in `proofGame`. -/
noncomputable def zkAdv {C : IhatCarriers} [DecidableEq C.PK] (S : IhatScheme C)
    (B : ProbOracleComp (fun _ : ProofInput S => C.RedeemProof) Bool) : ℝ≥0 :=
  Experiment.advantage (proofGame S B false) (proofGame S B true)

end MoleSpec.Endorsement
