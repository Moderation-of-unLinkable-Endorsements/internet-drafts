module

public import MoleSpec.Endorsement.Extraction
public import CslibFrontier.Crypto.Primitives.PRF.Finite

/-!
# Removing auxiliary information from the nullifier target

VOLE-IHAT `{#security}`. Hide the commitment to the target key first. The remaining target is
replaced by a uniform nullifier with one query to `deriveAt` (on `Domain C = C.Context × Fin 65536`)
at the target's fixed, valid coordinate `Target.coord`. The residual assumption is target preimage
resistance on a *uniform* value over valid wire show indices (`hits`). This is separate from PRF
security: the extracted witness can name a key of its own choosing.

## Hop order and extractor scope

`malleability_discharge` extracts via `ihatMalleateAdv_le` *before* the hiding and PRF hops. This
keeps `extractReduction` restricted to a valid statement, at the cost that `targetHider`,
`targetPRF`, and `uniformReduction` all run `preimageReduction` and therefore invoke both
`simProve` and `ext`. Any instantiation of `ext` must therefore be efficient and compatible
(including any trapdoor or random-oracle overhead) with commitment hiding and PRF security; as in
`Defs` and `Extraction`, no running-time bound is enforced and Fiat-Shamir VOLEitH requires a
separate random-oracle bridge. (Reordering the hiding and PRF hops before extraction would keep
`ext` out of `targetHider` and `targetPRF`, at the cost of querying `simExtractFailExperiment` on
a possibly false statement with a uniform nullifier.)
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK] [DecidableEq C.Nullifier]
  [Fintype C.NfKey] [Nonempty C.NfKey] (S : IhatPrivScheme C) (H : Binding C M R)
  (T : Target S.toIhatScheme M R) (B : C.Com → C.Nullifier → ProbComp (Option (Preimage C)))

/-- Hide the only commitment; keep the nullifier for the terminal preimage test. When instantiated
with `B = preimageReduction ... ext`, `guess` runs both `simProve` and `ext`, and in the `true`
world passes a commitment to `S.dummy` to `A.issue` (which may abort). -/
def targetHider : TwoStage Unit (MessagePair (IhatComMsg C.NfKey C.Context))
    C.Com Bool C.Nullifier where
  choose _ := do
    let k ← S.cfg.nfKeyGen
    return (⟨⟨k, T.policy.issuanceContext⟩, S.dummy⟩, Target.derive S.toIhatScheme H T k)
  guess nf c := hits S.toIhatScheme nf <$> B c nf

/-- The preimage algorithm after the hiding hop uses no auxiliary information about the key; it
feeds `B` a fresh commitment to `S.dummy`. -/
def uniformReduction (nf : C.Nullifier) : ProbComp (Option (Preimage C)) := do
  let r ← S.cfg.mint.com.openSample
  B (S.cfg.mint.com.eval S.dummy r) nf

/-- A single-query PRF distinguisher against `deriveAt` at the target's fixed coordinate
`Target.coord`. When instantiated with `B = preimageReduction ... ext`, it runs both `simProve`
and `ext` after receiving the oracle answer. -/
def targetPRF : ProbOracleComp (fun _ : Domain C => C.Nullifier) Bool := do
  let nf ← ProbOracleComp.query (Target.coord S.toIhatScheme H T)
  ProbOracleComp.sample (hits S.toIhatScheme nf <$> uniformReduction S B nf)

/-- A target-preimage assumption on `deriveNf`, for an independent uniform target and valid wire
show indices (`< 65535` and within `S.cfg.maxShowsCap`). -/
noncomputable def uniformTarget [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (I : C.Nullifier → ProbComp (Option (Preimage C))) : Experiment := do
  let nf ← ProbComp.uniform C.Nullifier
  hits S.toIhatScheme nf <$> I nf

/-- The target reduction queries `deriveAt` once, without using the candidate's chosen key as a
query. -/
theorem targetPRF_queries : (targetPRF S H T B).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ =>
    ProbOracleComp.IsQueryBounded.sample _

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- Evaluating the ideal random function on `Domain C` at the single target coordinate supplies
precisely one uniform target. -/
theorem targetPRF_ideal [Fintype C.Context] [DecidableEq C.Context] :
    (PRF.idealExperiment (targetPRF S H T B)).eval =
      (uniformTarget S (uniformReduction S B)).eval := by
  simp only [PRF.idealExperiment, targetPRF, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_sample, pure_bind, uniformTarget, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PRF.eval_ideal_one (Target.coord S.toIhatScheme H T)
    fun nf => hits S.toIhatScheme nf <$> uniformReduction S B nf

variable [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]

/-- A concrete single-message hiding advantage. -/
noncomputable def targetHideCost : ℝ≥0 :=
  let hide := S.cfg.mint.com.toCommitmentScheme.hidingExperiment (targetHider S H T B)
  Experiment.advantage (hide false) (hide true)

/-- One commitment challenge and one PRF query to `deriveAt` remove the auxiliary commitment and
randomize the target. No hidden term depends on a guessed show index or Anchor. -/
theorem committedTarget_le [Fintype C.Context] [DecidableEq C.Context] :
    Experiment.succProbability (committedTarget S.toIhatScheme H T B) ≤
      Experiment.succProbability (uniformTarget S (uniformReduction S B)) +
        (targetHideCost S H T B +
          PRF.advantage (deriveAt S.toIhatScheme) (targetPRF S H T B)) := by
  let hide := S.cfg.mint.com.toCommitmentScheme.hidingExperiment (targetHider S H T B)
  have h₀ : (hide false).eval = (committedTarget S.toIhatScheme H T B).eval := by
    simp [hide, Commitment.Scheme.hidingExperiment, lrExperiment, targetHider,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, committedTarget,
      Target.commit, ← bind_pure_comp]
  have h₁ : (hide true).eval =
      (PRF.realExperiment (deriveAt S.toIhatScheme) (targetPRF S H T B)).eval := by
    simp only [hide, Commitment.Scheme.hidingExperiment, lrExperiment, targetHider,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, MessagePair.select,
      PRF.realExperiment, targetPRF, uniformReduction, Target.derive, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_sample, ← bind_pure_comp, bind_assoc, pure_bind,
      ↓reduceIte, Bool.cond_true, ProbComp.eval_bind, S.uniformKeys]
  have h := advantage_triangle (hide false) (hide true) (PRF.idealExperiment (targetPRF S H T B))
  have hb := Game.succProbability_le_add_of_advantage_le h
  change Game.succProbability (hide false).eval ≤
    Game.succProbability (PRF.idealExperiment (targetPRF S H T B)).eval +
      (targetHideCost S H T B + Game.advantage (hide true).eval
        (PRF.idealExperiment (targetPRF S H T B)).eval) at hb
  rw [h₀, h₁] at hb
  simpa only [Experiment.succProbability, PRF.advantage, targetPRF_ideal] using hb

/-- Concrete primitive accounting for the single-target non-malleability term `ihatMalleateAdv`
(combine with `S3a` or `S3b` to add the `crAdv` hash-collision term). Covers aborting and
non-surjective Anchor keys. Because extraction precedes the hiding and PRF hops, `extractReduction`
queries only a valid statement and omits `ext`, whereas `targetHider`, `targetPRF`, and
`uniformReduction` run `preimageReduction` and therefore invoke both `simProve` and the
plain-model stateless `ext` (whose efficiency and any random-oracle or trapdoor overhead must be
compatible with commitment hiding and PRF security). -/
theorem malleability_discharge [Fintype C.Context] [DecidableEq C.Context]
    [DecidableEq C.Challenge] (A : Binder S.toIhatScheme T σ) (ext : Extractor C) :
    let I := preimageReduction S.toIhatScheme H T A ext
    ihatMalleateAdv S.toIhatScheme H T A ≤
      Experiment.succProbability (simExtractFailExperiment S.cfg.redeemSys ext
        (extractReduction S.toIhatScheme H T A)) +
      (Experiment.succProbability (uniformTarget S (uniformReduction S I)) +
        (targetHideCost S H T I +
          PRF.advantage (deriveAt S.toIhatScheme) (targetPRF S H T I))) +
      zkAdv S.toIhatScheme (bindingZK S.toIhatScheme H T A) :=
  (ihatMalleateAdv_le _ _ _ _ ext).trans
    (add_le_add (add_le_add le_rfl (committedTarget_le S H T _)) le_rfl)

end MoleSpec.Endorsement
