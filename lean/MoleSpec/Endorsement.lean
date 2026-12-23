module

public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Target
public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Endorsement.KeySecrecy
public import MoleSpec.Endorsement.Necessity

/-!
# Endorsements

The salted, proof-free, late-binding variant of VOLE-IHAT. The implementation uses the
public commit-and-prove interfaces, and counts oracle queries rather than machine steps.

* `MoleSpec.Endorsement.S1`, `MoleSpec.Endorsement.S2`: grant traceability and bounded
  multishow at a fixed Moderator policy. `MoleSpec.Endorsement.ihatOneMoreAdv_le` accounts
  for signatures, tag collisions, commitment binding and knowledge extraction.
* `MoleSpec.Endorsement.S3a`, `MoleSpec.Endorsement.S3b`: exact request and origin binding
  for a target presentation, with a collision term. `MoleSpec.Endorsement.malleability_discharge`
  separates proof simulation and extraction from the nullifier assumptions.
* `MoleSpec.Endorsement.P_GRANT`, `MoleSpec.Endorsement.P_CROSS`, `MoleSpec.Endorsement.P_MULTI`:
  indistinguishability of admissible batch schedules via a common ideal world.
* `MoleSpec.Endorsement.H1`: key guessing with an explicit baseline and a fresh check.
  `MoleSpec.Endorsement.simGap_le` gives the three primitive costs for either privacy test.
* `MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS`,
  `MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3`,
  `MoleSpec.Endorsement.unsaltedTag_collision_ablation`: what fails, with certainty and by an
  explicit attack, when the redemption context, the challenge digest or the tag omits one of
  its inputs. `MoleSpec.Endorsement.Witness` is one model in which the hypotheses of these
  attacks hold together, and in which `P_CROSS` applies once `ctx_red` separates the origins.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Endorsement: security and privacy
`MoleSpec.Endorsement.S1,
`MoleSpec.Endorsement.S2,
`MoleSpec.Endorsement.ihatOneMoreAdv_le,
`MoleSpec.Endorsement.S3a,
`MoleSpec.Endorsement.S3b,
`MoleSpec.Endorsement.malleability_discharge,
`MoleSpec.Endorsement.P_GRANT,
`MoleSpec.Endorsement.P_CROSS,
`MoleSpec.Endorsement.P_MULTI,
`MoleSpec.Endorsement.ihatSimAdv_le,
`MoleSpec.Endorsement.H1,
`MoleSpec.Endorsement.H1_discharge,
-- MoleSpec.Endorsement: necessity of the bound inputs
`MoleSpec.Endorsement.crossModLink_prob_one,
`MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS,
`MoleSpec.Endorsement.fixedCtxRed_advantage_eq_one,
`MoleSpec.Endorsement.separatedCtxRed_P_CROSS,
`MoleSpec.Endorsement.unboundDigest_S3a_prob_one,
`MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one,
`MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3,
`MoleSpec.Endorsement.bindingGame_le_sharp,
`MoleSpec.Endorsement.ctxFreeTag_grant_transfer,
`MoleSpec.Endorsement.unsaltedTag_collision_ablation,
-- MoleSpec.Endorsement: consistency of the hypotheses
`MoleSpec.Endorsement.Witness.fixed_advantage_eq_one,
`MoleSpec.Endorsement.Witness.request_replay_eq_one,
`MoleSpec.Endorsement.Witness.origin_replay_eq_one,
`MoleSpec.Endorsement.Witness.separated_bound
```
-/
