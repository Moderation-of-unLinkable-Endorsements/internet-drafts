module

public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Target
public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Endorsement.KeySecrecy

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
-/
