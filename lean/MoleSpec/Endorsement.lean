module

public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Target
public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Endorsement.KeySecrecy
public import MoleSpec.Endorsement.Adaptive
public import MoleSpec.Endorsement.Necessity

/-!
# Endorsements

The salted, proof-free, late-binding variant of VOLE-IHAT (combining Anchor Protocol
`{#vole-ihat}` / `{#presentation-creation}` with the salted signature option of VOLE-IHAT
`{#security}`). Unlike the early-binding, proof-bearing, unsalted VOLE-IHAT draft (compare
`MoleSpec.IhatParams.draft_commitment_state`) and the proof-bearing `blinded_request` of Anchor
Protocol `{#vole-ihat-request}`, issuance here sends only a commitment and receives a salted
signature on `tag(c, ctx_iss)`. The specification uses the public commit-and-prove interfaces,
states sampler equations as `ProbComp.eval` equalities, and counts oracle queries rather than
machine steps.

* `MoleSpec.Endorsement.S1`, `MoleSpec.Endorsement.S2`: **zero-grant unforgeability**
  (`grants = 0 ∧ 0 < accepted`, a special case of `S2`, not per-presentation traceability when
  `grants ≥ 1`) and bounded multishow. `MoleSpec.Endorsement.ihatOneMoreAdv_le` accounts for
  signatures, tag collisions, commitment binding and knowledge extraction.
* `MoleSpec.Endorsement.S3a`, `MoleSpec.Endorsement.S3b`: exact request and origin binding for a
  target presentation, with a concrete unkeyed hash-collision term `crAdv` (split by `crAdv_le`)
  and an abortable `Binder.issue`. `MoleSpec.Endorsement.malleability_discharge` bounds
  `ihatMalleateAdv` via zero knowledge, simulation-extractability, commitment hiding, a 1-query
  PRF hop on `deriveAt`, and uniform-target preimage resistance over valid wire show indices.
* `MoleSpec.Endorsement.P_GRANT`, `MoleSpec.Endorsement.P_CROSS`, `MoleSpec.Endorsement.P_MULTI`:
  indistinguishability of admissible static batch schedules via a common ideal world.
* `MoleSpec.Endorsement.H1`, `MoleSpec.Endorsement.H1_discharge`: key guessing with the
  unconditional `1 / |Nullifier|` baseline and a reserved check coordinate (with optional
  `1 / |NfKey|` corollaries `H1_of_card_le` and `H1_discharge_of_card_le` when
  `|NfKey| ≤ |Nullifier|`). `MoleSpec.Endorsement.simGap_le` gives the three primitive costs for
  either privacy test.
* `MoleSpec.Endorsement.IhatScheme.issueReq_eval`,
  `MoleSpec.Endorsement.bindingTrace_eval_eq_scheme`,
  `MoleSpec.Endorsement.bindingTrace_scheme_advantage_le`,
  `MoleSpec.Endorsement.realView_eval_eq_scheme`,
  `MoleSpec.Endorsement.realView_scheme_advantage_le`: bridges from `bindingTrace` and `realView`
  (which follow the draft's stored-`pk` rule, `{#vole-ihat-finalization}`, directly) to
  full-request `IhatScheme.scheme` executions, using `IhatScheme.emptyProof` to show `req.proof`
  carries no information. Exact equality holds when no later Anchor verifies any supported issued
  signature (`NoLaterVerifier`), and the unconditional `*_advantage_le` bounds charge the
  probability of a later-Anchor match in `commitProveIHAT.redeemReq`'s `findLastMatchIdx?` scan.
  Universal `IhatScheme.UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys
  and is kept only for optional `*_of_unique` corollaries.
* `MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS`, `MoleSpec.Endorsement.fixedCtxRed_planAdv_ge`,
  `MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3`,
  `MoleSpec.Endorsement.ctxFreeTag_breaks_S1`, `MoleSpec.Endorsement.tag_and_salt_ablation`:
  what fails by an explicit attack when the redemption context, challenge digest, tag or salt
  check omits one of its inputs — with probability one for the replay, tag-collision and
  cross-epoch `S1`/`S2` attacks (under non-aborting issuance where applicable), and with
  distinguishing advantage `1 - Pr[collision]` (at least `1 - 1 / |Nullifier| - PRF.advantage`)
  for `P_CROSS`. `MoleSpec.Endorsement.Witness` uses a full function-table PRF (`PRF.advantage =
  0`) with `presentationLimit = 1` and equal show indices `(0, 0)` to give `planAdv = 3 / 4`
  under `fixed` and `ihatSimAdv = 0`, `planAdv = 0` under `separated`, and instantiates the
  remaining necessity theorems.
* `MoleSpec.Endorsement.Adaptive`: single-target joint `S3` (`S3_joint`, `S3_joint_ideal`,
  `S3_joint_of_digest_injective`), interactive multi-Moderator/multi-client/multi-show `S1`/`S2`
  (factor-1 reduction `adaptive_S1S2_le` to `ihatOneMoreAdv`, plus `adaptive_S1S2_discharge`),
  interactive `S3` (`adaptive_S3_le`, against the named undischarged `adaptiveMalleateAdv`), and
  adaptive interactive unlinkability (`adaptive_unlinkability`, per-client `finalize`,
  `n₀ < L ∧ n₁ < L`) and `H1` (`adaptive_H1`, against the named undischarged `adaptiveSimAdv` /
  `adaptiveSimKeyAdv`, plus `adaptive_H1_ideal_uniform_le`).

## Scope boundaries

* **Single policy, static honest Anchors (`S1`, `S2`):** fixed Moderator `m` and a single
  `pks`-determined policy; no adaptive Anchor corruption, no post-issuance choice of `m` or
  `policy`, and no shared nullifier store across multiple policies with distinct Anchor Sets.
* **Single show, fixed target, same nullifier (`S3a`, `S3b`):** fixed target chosen before
  sampling the Client's `nfKey`, no sibling presentations of the same multishow key, and
  same-nullifier submissions only (not replacing `(nf₁, pf₁)` by `(nf₂, pf₂)` with `nf₂ ≠ nf₁`).
* **Static batch, all-or-nothing abort (`P_GRANT`, `P_CROSS`, `P_MULTI`, `H1`):** `Schedule` is
  fixed before issuance (no adaptive `policy`/`intent` after seeing commitments or presentations),
  and `Issuers` either signs all `u` commitments or aborts the whole batch.
* **Plain-model proof interfaces and PRF domain:** `Extractor` is deterministic, stateless, and
  has no running-time bound, and `proofGame` has no CRS or programmable random oracle; bridging to
  Fiat-Shamir VOLEitH (and raw UOV) requires a separate random-oracle analysis and an efficient
  extractor (which also runs inside `targetHider` and `targetPRF` in `malleability_discharge`).
  `H1_discharge` reserves `(P.epoch j, 65535)` and therefore requires `deriveNf` to be a PRF on
  the full `C.Context × Fin 65536` domain including `65535`.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Endorsement: security, privacy and scheme bridges
`MoleSpec.Endorsement.IhatScheme.issueReq_eval,
`MoleSpec.Endorsement.IhatScheme.issueResp,
`MoleSpec.Endorsement.IhatScheme.redeemReq_eq,
`MoleSpec.Endorsement.bindingTrace_eval_eq_scheme,
`MoleSpec.Endorsement.bindingTrace_scheme_advantage_le,
`MoleSpec.Endorsement.realView_eval_eq_scheme,
`MoleSpec.Endorsement.realView_scheme_advantage_le,
`MoleSpec.Endorsement.S1,
`MoleSpec.Endorsement.S2,
`MoleSpec.Endorsement.ihatOneMoreAdv_le,
`MoleSpec.Endorsement.ihatOneMoreAdv_le_of_sound,
`MoleSpec.Endorsement.crAdv_le,
`MoleSpec.Endorsement.S3a,
`MoleSpec.Endorsement.S3b,
`MoleSpec.Endorsement.S3a_ideal,
`MoleSpec.Endorsement.S3b_ideal,
`MoleSpec.Endorsement.malleability_discharge,
`MoleSpec.Endorsement.P_GRANT,
`MoleSpec.Endorsement.P_CROSS,
`MoleSpec.Endorsement.P_MULTI,
`MoleSpec.Endorsement.ihatSimAdv_le,
`MoleSpec.Endorsement.H1_ideal,
`MoleSpec.Endorsement.H1,
`MoleSpec.Endorsement.H1_of_card_le,
`MoleSpec.Endorsement.H1_discharge,
`MoleSpec.Endorsement.H1_discharge_of_card_le,
-- MoleSpec.Endorsement: query and output-length bounds
`MoleSpec.Endorsement.oneMoreReduction_queries,
`MoleSpec.Endorsement.signing_queries,
`MoleSpec.Endorsement.evidence_length_le,
`MoleSpec.Endorsement.redeemExtract_length_le,
`MoleSpec.Endorsement.extractReduction_queries,
`MoleSpec.Endorsement.bindingZK_queries,
`MoleSpec.Endorsement.targetPRF_queries,
`MoleSpec.Endorsement.hideReduction_queries,
`MoleSpec.Endorsement.rfReduction_queries,
`MoleSpec.Endorsement.rfCost_queries,
`MoleSpec.Endorsement.viewProgram_queries,
`MoleSpec.Endorsement.privacyZK_queries,
`MoleSpec.Endorsement.CrossPlan.collisionPRF_queries,
`MoleSpec.Endorsement.ctxFreeAdversary_queries,
-- MoleSpec.Endorsement: necessity of the bound inputs
`MoleSpec.Endorsement.crossModLink_prob_one,
`MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS,
`MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS_of_eq,
`MoleSpec.Endorsement.CrossPlan.collision_le,
`MoleSpec.Endorsement.fixedCtxRed_planAdv_ge,
`MoleSpec.Endorsement.fixedCtxRed_planAdv_ge_of_eq,
`MoleSpec.Endorsement.separatedCtxRed_P_CROSS,
`MoleSpec.Endorsement.linked_breaks_P_CROSS,
`MoleSpec.Endorsement.P_CROSS_simAdv_ge,
`MoleSpec.Endorsement.unboundDigest_S3a_prob_one,
`MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one,
`MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3,
`MoleSpec.Endorsement.challengeFree_malleate_eq_one,
`MoleSpec.Endorsement.bindingGame_le_sharp,
`MoleSpec.Endorsement.ctxFreeTag_collision_prob_one,
`MoleSpec.Endorsement.ctxFreeTag_grant_transfer,
`MoleSpec.Endorsement.ctxFreeTag_breaks_S1,
`MoleSpec.Endorsement.ctxFreeTag_breaks_S2,
`MoleSpec.Endorsement.tag_and_salt_ablation,
-- MoleSpec.Endorsement: consistency and privacy-separation witnesses
`MoleSpec.Endorsement.Witness.prf_advantage_eq_zero,
`MoleSpec.Endorsement.Witness.fixed_crossModLink_eq_one,
`MoleSpec.Endorsement.Witness.fixed_advantage_eq,
`MoleSpec.Endorsement.Witness.separated_bound,
`MoleSpec.Endorsement.Witness.separated_simAdv_eq_zero,
`MoleSpec.Endorsement.Witness.separated_planAdv_eq_zero,
`MoleSpec.Endorsement.Witness.linked_unlinkAdv_eq,
`MoleSpec.Endorsement.Witness.linked_simAdv_ge,
`MoleSpec.Endorsement.Witness.request_replay_eq_one,
`MoleSpec.Endorsement.Witness.origin_replay_eq_one,
`MoleSpec.Endorsement.Witness.unbound_challenge_eq_one,
`MoleSpec.Endorsement.Witness.challengeFree_malleate_eq_one,
`MoleSpec.Endorsement.Witness.binding_sharp,
`MoleSpec.Endorsement.Witness.ctxFreeTag_collision_eq_one,
`MoleSpec.Endorsement.Witness.ctxFreeTag_transfer,
`MoleSpec.Endorsement.Witness.ctxFreeTag_S1_eq_one,
`MoleSpec.Endorsement.Witness.ctxFreeTag_S2_eq_one,
`MoleSpec.Endorsement.Witness.tag_and_salt,
-- MoleSpec.Endorsement: joint S3 and adaptive interactive games
`MoleSpec.Endorsement.S3_joint,
`MoleSpec.Endorsement.S3_joint_ideal,
`MoleSpec.Endorsement.S3_joint_of_digest_injective,
`MoleSpec.Endorsement.isQueryBounded_adaptiveOmufRed,
`MoleSpec.Endorsement.isQueryBounded_ihatSingleKeyForger_adaptiveOmufRed,
`MoleSpec.Endorsement.length_le_adaptiveOmufRed,
`MoleSpec.Endorsement.adaptiveInv_of_mem_support,
`MoleSpec.Endorsement.adaptive_S1S2_le,
`MoleSpec.Endorsement.adaptive_S1_le,
`MoleSpec.Endorsement.adaptive_S1S2_discharge,
`MoleSpec.Endorsement.adaptive_S3_le,
`MoleSpec.Endorsement.adaptive_S3_ideal,
`MoleSpec.Endorsement.adaptive_S3_of_digest_injective,
`MoleSpec.Endorsement.isQueryBounded_adaptivePrivRed,
`MoleSpec.Endorsement.eval_adaptiveIdeal_indep,
`MoleSpec.Endorsement.adaptive_unlinkability,
`MoleSpec.Endorsement.isQueryBounded_adaptiveH1Dist,
`MoleSpec.Endorsement.isCostBounded_checkKey_adaptiveH1Dist,
`MoleSpec.Endorsement.adaptive_H1_ideal_eq_zero,
`MoleSpec.Endorsement.adaptive_H1,
`MoleSpec.Endorsement.adaptive_H1_ideal_uniform_le
```
-/
