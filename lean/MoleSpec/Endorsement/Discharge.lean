module

public import MoleSpec.Endorsement.Security
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUF

/-!
# Primitive accounting for the grant game

VOLE-IHAT `{#security}`. The signature term is unforgeability under chosen-message queries for
**salted hash-and-sign** on the tagged commitment. Identifying that interface with raw UOV
preimage derivation would require a separate random-oracle bridge; no such identification is
made here.

Redemption knowledge soundness is charged explicitly even in proof-free issuance, using the
plain-model stateless straight-line `Extractor`. Identifying it with Fiat-Shamir VOLEitH likewise
requires a separate random-oracle-observing (or rewinding) bridge, which is not formalized here.
Moreover, `ihatOmufSingleKeyForger`, `ihatOmufTagCollider`, and `ihatOmufComBinder` all invoke
`ext` (while `ihatOmufRedeemExtractAdv` does not), and this query-counting model places no
running-time bound on `ext`; the bounds are computationally meaningful only when `ext` is
efficient.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} [DecidableEq C.PK] [DecidableEq C.Nullifier] [DecidableEq C.Target]
  [Inhabited C.Target] [Inhabited C.Sig] {N : ℕ} (S : IhatScheme C) (ext : Extractor C)

/-- The single-Anchor reduction forwards at most the original number of issuance queries. -/
theorem signing_queries {M R : Type} (H : Binding C M R) (m : M)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (A : GrantAdversary C N R)
    {q : ℕ} (h : ∀ pks, (A pks).IsQueryBounded q) (pk : C.PK) :
    (ihatOmufSingleKeyForger S.cfg N ext (oneMoreReduction S H m policy A) pk).IsQueryBounded q :=
  ihatOmufSingleKeyForger_queryBound _ _ _ _ (oneMoreReduction_queries _ _ _ _ _ h) pk

omit [DecidableEq C.Nullifier] [DecidableEq C.Target] [Inhabited C.Target] [Inhabited C.Sig] in
/-- Every proof batch passed by `ihatOmufRedeemExtractAdv` to `multiExtractFailExperiment` is no
longer than the `IHAT-OMUF` adversary's returned `redemptions` list (for `oneMoreReduction`, at
most the number of submitted `attempts`, by `evidence_length_le`). -/
theorem redeemExtract_length_le (A : IHAT.OmufAdversary (ihatTypes C) N) {r : ℕ}
    (h : ∀ tr ∈ (runIhatOmufTranscript S.cfg N A).eval.support, tr.2.1.redemptions.length ≤ r)
    {pairs : List (Statement C × C.RedeemProof)}
    (hp : pairs ∈ (ihatOmufRedeemExtractAdv S.cfg N A).eval.support) :
    pairs.length ≤ r := by
  simp only [ihatOmufRedeemExtractAdv, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  rcases hp with ⟨⟨pks, out, log⟩, htr, rfl⟩
  simpa only [List.length_map] using h (pks, out, log) htr

/-- **One-more discharge.** Guess one of `N` Anchors. The remaining terms are respectively
a collision of `(commitment, issuance context)` tags, commitment binding failure, and failure to
extract a redemption (over at most `out.redemptions.length` pairs; see `redeemExtract_length_le`
and `evidence_length_le`). There is no issuance extractor: the constant `none` suffices. The
first three reductions invoke the plain-model stateless `ext` with no running-time bound, while
`ihatOmufRedeemExtractAdv` does not; applying this to Fiat-Shamir VOLEitH requires a separate
random-oracle bridge and an efficient extractor. -/
theorem ihatOneMoreAdv_le [DecidableEq C.Context] [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] (A : IHAT.OmufAdversary (ihatTypes C) N) :
    ihatOneMoreAdv S A ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment (ihatOmufSingleKeyForger S.cfg N ext A)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg (ihatOmufTagCollider S.cfg N ext A)) +
      Experiment.succProbability (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder S.cfg N (fun _ _ => none) ext A)) +
      Experiment.succProbability (multiExtractFailExperiment S.cfg.redeemSys ext
        (ihatOmufRedeemExtractAdv S.cfg N A)) := by
  simpa only [ihatOneMoreAdv, IhatScheme.scheme, S.proofFree, ↓reduceIte, add_zero] using
    commitProveIHAT_omufExperiment_succProbability_le S.cfg N (fun _ _ => none) ext A

/-- Under perfect redemption extraction the only remaining terms are single-key signature
unforgeability (with the Anchor guessing loss), tag collision and commitment binding. Because
`ihatOmufSingleKeyForger`, `ihatOmufTagCollider`, and `ihatOmufComBinder` all call `ext` without
a running-time bound, this corollary is computationally vacuous if instantiated with an unbounded
or noncomputable extractor (such as `Classical.choice`); it is meaningful only when `ext` is
efficient (and for Fiat-Shamir VOLEitH still needs a separate random-oracle bridge). -/
theorem ihatOneMoreAdv_le_of_sound [DecidableEq C.Context] [DecidableEq C.NfKey]
    [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (A : IHAT.OmufAdversary (ihatTypes C) N)
    (sound : ∀ s p, S.cfg.redeemSys.verify s p = true →
      ∃ w, ext s p = some w ∧ S.cfg.redeemSys.rel s w) :
    ihatOneMoreAdv S A ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment (ihatOmufSingleKeyForger S.cfg N ext A)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg (ihatOmufTagCollider S.cfg N ext A)) +
      Experiment.succProbability (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder S.cfg N (fun _ _ => none) ext A)) := by
  simpa only [multiExtractFailExperiment_succProbability_eq_zero_of_sound _ _ sound,
    add_zero] using ihatOneMoreAdv_le S ext A

end MoleSpec.Endorsement
