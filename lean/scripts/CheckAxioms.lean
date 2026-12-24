import Lean
import MoleSpec

/-!
# Axiom audit

Checks that every declaration of the `MoleSpec` library depends on no axiom other than
`propext`, `Classical.choice` and `Quot.sound`, the three axioms of Lean's standard logic. In
particular no declaration may depend on `sorryAx`, which an unfinished proof introduces, on the
axioms `native_decide` introduces, or on an axiom declared by this library.

Run it from the `lean/` directory, after building the library:

```
lake build MoleSpec
lake env lean scripts/CheckAxioms.lean
```

The command prints a one-line summary and exits with status 0 when the audit passes. Otherwise
it lists each offending declaration with the axioms it depends on and exits with status 1.

The audit covers every declaration stored in a `MoleSpec` module, including instances, private
helpers and generated declarations, except the modules of the book under `MoleSpec.Book`, which
hold prose and examples. In addition to axiom dependencies, it checks that:

* every non-book `.lean` file under `MoleSpec/` on disk is imported by `MoleSpec.lean`;
* no audited declaration is an `axiom`, `opaque`, `partial`, `unsafe`, `@[implemented_by]` or
  `@[extern]` constant, except the `T.ctorIdx` / `T.ctorIdx._impl` pair Lean generates for a safe
  multi-constructor inductive type `T` and the `f._unsafe_rec` companion Lean generates when
  compiling a safe recursive definition `f`; and
* the headline results listed below contain no duplicates, still exist, and are theorems, so that
  renaming or deleting one cannot pass unnoticed.

The audit reads compiled modules and trusts them: it is not a second kernel.
-/

open Lean Elab Command

namespace MoleSpec.CheckAxioms

/-- The axioms a declaration may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The results a reader is pointed to. Each must exist, be a theorem, and pass the audit. -/
def headlineTheorems : List Name := [
  -- MoleSpec.Architecture
  `MoleSpec.Message.client_is_endpoint,
  `MoleSpec.Corruption.le_corrupt,
  `MoleSpec.Balance.update_eq_some_iff,
  `MoleSpec.Balance.val_add_of_update_eq_some,
  `MoleSpec.Standing.map_toBalance_update,
  -- MoleSpec.Games
  `MoleSpec.advantage_triangle,
  `MoleSpec.OracleGame.eval_run_eq_of_represent,
  `MoleSpec.OracleGame.advantage_le_of_identicalUntilBad,
  `MoleSpec.OracleGame.toOuterMeasure_bad_le_of_queryBounded,
  `MoleSpec.OracleGame.advantage_le_mul_of_identicalUntilBad,
  `MoleSpec.OracleGame.eval_run_comap,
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
  -- MoleSpec.Credential: abstract layer (S4, H2, S5, S6, binary, P_CRED, selective failure)
  `MoleSpec.Credential.eval_run_binGame,
  `MoleSpec.Credential.isQueryBounded_toCons,
  `MoleSpec.Credential.Reduction.run_game,
  `MoleSpec.Credential.Reduction.isQueryBounded_adv,
  `MoleSpec.OracleGame.run_of_readOnly,
  `MoleSpec.OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad,
  `MoleSpec.OracleGame.eval_run_eq_of_kernel,
  `MoleSpec.Credential.eval_run_multiGame_le,
  `MoleSpec.Credential.isQueryBounded_multiReduction,
  `MoleSpec.Credential.wellFormed_consGame,
  `MoleSpec.Credential.s5_single_use,
  `MoleSpec.Credential.s5_single_use_prob,
  `MoleSpec.Credential.s5_single_use_pr,
  `MoleSpec.Credential.nodup_seen_honestGame,
  `MoleSpec.Credential.actHonestZeroForgeAdv_le,
  `MoleSpec.Credential.s4_credit_conservation,
  `MoleSpec.Credential.h2_unforgeability,
  `MoleSpec.Credential.isQueryBounded_multiConsReduction,
  `MoleSpec.Credential.s6_revocation_sticks,
  `MoleSpec.Credential.s6_honest_credentials_cover,
  `MoleSpec.Credential.isQueryBounded_multiHonestReduction,
  `MoleSpec.Credential.pr_binExperiment,
  `MoleSpec.Credential.s4_binary,
  `MoleSpec.Credential.isQueryBounded_multiBinReduction,
  `MoleSpec.Credential.okIssued_blocked,
  `MoleSpec.Credential.isQueryBounded_lrAdv,
  `MoleSpec.Credential.eval_privIdealExperiment_lrAdv,
  `MoleSpec.Credential.pCredAdv_le,
  `MoleSpec.Credential.pCredAdv_le_two_mul,
  `MoleSpec.Credential.pCredAdv_le_two_mul_of_class,
  `MoleSpec.Credential.selective_failure_links,
  `MoleSpec.Credential.isQueryBounded_selectiveFailureAdv,
  `MoleSpec.Credential.selective_failure_links_spend,
  `MoleSpec.Credential.isQueryBounded_selectiveFailureSpendAdv,
  -- MoleSpec.Credential: VOLE-ACT primitives, correctness, and discharges
  `MoleSpec.Credential.pr_run_sigGame,
  `MoleSpec.Credential.hashCommitment_toScheme_correct,
  `MoleSpec.Credential.eval_hideGame_eq_multiCommitExperiment,
  `MoleSpec.Credential.hideAdv_eq_mul_hidingExperiment,
  `MoleSpec.Credential.isQueryBounded_twoStageToZkAdv,
  `MoleSpec.Credential.zkAdv_twoStageToZkAdv,
  `MoleSpec.Credential.distAdvantage_simSetup_eq_crsAdvantage,
  `MoleSpec.Credential.ksAdv_le_mul_ksOneAdv,
  `MoleSpec.Credential.spendRel_bounds,
  `MoleSpec.Credential.spendRel_of_spendOk,
  `MoleSpec.Credential.voleAct_correct,
  `MoleSpec.Credential.advantage_real_hybrid_le,
  `MoleSpec.Credential.eval_hybrid_blind,
  `MoleSpec.Credential.advantage_hybrid_blind_dummy_le,
  `MoleSpec.Credential.eval_hybrid_dummy_eq_ideal,
  `MoleSpec.Credential.isQueryBounded_zkReduction,
  `MoleSpec.Credential.isQueryBounded_hideReduction,
  `MoleSpec.Credential.isQueryBounded_zkReduction_lrAdv,
  `MoleSpec.Credential.isQueryBounded_hideReduction_lrAdv,
  `MoleSpec.Credential.actSimAdv_voleAct_le,
  `MoleSpec.Credential.actSimAdv_voleAct_le_hiding,
  `MoleSpec.Credential.pCredAdv_voleAct_le,
  `MoleSpec.Credential.pCredAdv_voleAct_le_hiding,
  `MoleSpec.Credential.pCredAdv_voleAct_u16_le,
  `MoleSpec.Credential.sum_spent_le_of_wits,
  `MoleSpec.Credential.actConservationAdv_voleAct_le,
  `MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma,
  `MoleSpec.Credential.actConservationAdv_voleAct_le_ksOne,
  `MoleSpec.Credential.isQueryBounded_consSigReduction,
  `MoleSpec.Credential.length_le_of_mem_support_consKsReduction,
  `MoleSpec.Credential.actForgeAdv_voleAct_le,
  `MoleSpec.Credential.actForgeAdv_voleAct_le_eufCma,
  `MoleSpec.Credential.actForgeAdv_voleAct_le_ksOne,
  `MoleSpec.Credential.isQueryBounded_forgeSigReduction,
  `MoleSpec.Credential.zero_balance_no_witness,
  `MoleSpec.Credential.actHonestForgeAdv_voleAct_le,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_ksOne,
  `MoleSpec.Credential.isQueryBounded_revSigReduction,
  `MoleSpec.Credential.length_le_of_mem_support_revKsReduction,
  `MoleSpec.Credential.s4_voleAct,
  `MoleSpec.Credential.s4_voleAct_u16,
  `MoleSpec.Credential.h2_voleAct,
  `MoleSpec.Credential.s4_binary_voleAct,
  `MoleSpec.Credential.s5_voleAct_prob,
  `MoleSpec.Credential.s6_voleAct,
  `MoleSpec.Credential.s6_voleAct_u16,
  `MoleSpec.Credential.s6_cover_voleAct,
  `MoleSpec.Credential.isQueryBounded_s4_sigReduction,
  `MoleSpec.Credential.isQueryBounded_h2_sigReduction,
  `MoleSpec.Credential.isQueryBounded_s4_binary_sigReduction,
  `MoleSpec.Credential.isQueryBounded_s6_sigReduction,
  `MoleSpec.Credential.length_le_of_mem_support_s4_ksReduction,
  `MoleSpec.Credential.length_le_of_mem_support_s4_binary_ksReduction,
  `MoleSpec.Credential.length_le_of_mem_support_s6_ksReduction,
  -- MoleSpec.Credential: ablation counterexamples and 16-bit consistency witnesses
  `MoleSpec.Credential.noInit_breaks_conservation,
  `MoleSpec.Credential.noCtx_breaks_conservation,
  `MoleSpec.Credential.noCtx_double_spend,
  `MoleSpec.Credential.noRange_breaks_revocation,
  `MoleSpec.Credential.noRange_breaks_conservation,
  `MoleSpec.Credential.noInit_breaks_s4,
  `MoleSpec.Credential.noCtx_breaks_s4,
  `MoleSpec.Credential.noRange_breaks_s6,
  `MoleSpec.Credential.isQueryBounded_noInitAttack,
  `MoleSpec.Credential.isQueryBounded_noCtxAttack,
  `MoleSpec.Credential.isQueryBounded_noCtxReplayAttack,
  `MoleSpec.Credential.isQueryBounded_noRangeAttack,
  `MoleSpec.Credential.isQueryBounded_noRangeConsAttack,
  `MoleSpec.Credential.isQueryBounded_liftToMulti,
  `MoleSpec.Credential.selective_failure_links_voleAct,
  `MoleSpec.Credential.Witness.sound_verify_rejects_ge,
  `MoleSpec.Credential.Witness.sound_voleAct_correct,
  `MoleSpec.Credential.Witness.sound_conservation_le_sigUfAdv,
  `MoleSpec.Credential.Witness.sound_revocation_le_sigUfAdv,
  `MoleSpec.Credential.Witness.echo_voleAct_correct,
  `MoleSpec.Credential.Witness.echo_zero_query_cons_sigUfAdv_eq_zero,
  `MoleSpec.Credential.Witness.echo_zero_query_rev_sigUfAdv_eq_zero,
  `MoleSpec.Credential.Witness.noInit_eq_one,
  `MoleSpec.Credential.Witness.noInit_full_eq_zero,
  `MoleSpec.Credential.Witness.full_ne_noInit,
  `MoleSpec.Credential.Witness.noCtx_eq_one,
  `MoleSpec.Credential.Witness.noCtx_full_eq_zero,
  `MoleSpec.Credential.Witness.noCtx_double_spend_eq_one,
  `MoleSpec.Credential.Witness.noRange_eq_one,
  `MoleSpec.Credential.Witness.noRange_full_eq_zero,
  `MoleSpec.Credential.Witness.noRange_cons_eq_one,
  `MoleSpec.Credential.Witness.priv_rejects_invalid_sig,
  `MoleSpec.Credential.Witness.priv_actSimAdv_eq_zero,
  `MoleSpec.Credential.Witness.priv_pCredAdv_eq_zero,
  `MoleSpec.Credential.Witness.priv_selective_failure_eq_one,
  -- MoleSpec.Auth
  `MoleSpec.Auth.law_invariant,
  `MoleSpec.Auth.State.of_forged_verified_eq_false,
  `MoleSpec.Auth.State.of_eufForged_verified_eq_false,
  `MoleSpec.AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv,
  `MoleSpec.AuthScheme.ufRoleAdv_le_ufAdv,
  `MoleSpec.AuthScheme.roleSepAdv_le_ufAdv,
  `MoleSpec.AuthScheme.bindAdv_le_ufAdv,
  `MoleSpec.AuthScheme.eufAdv_le_ufAdv,
  -- MoleSpec.Deploy: encodings and pullback
  `MoleSpec.Auth.Adversary.isQueryBounded_comap,
  `MoleSpec.Auth.isQueryBounded_transplant,
  `MoleSpec.AuthScheme.ufAdv_comap,
  `MoleSpec.AuthScheme.eufAdv_comap,
  `MoleSpec.AuthScheme.roleSepAdv_comap_eq_one,
  `MoleSpec.AuthScheme.bindAdv_comap_eq_one,
  `MoleSpec.Deploy.draftEnc_collision,
  `MoleSpec.Deploy.draftEnc_not_injective,
  `MoleSpec.Deploy.draftEnc_spend_refund_collision,
  `MoleSpec.Deploy.draftEnc_realistic_collision,
  `MoleSpec.Deploy.draftEnc_empty_ctx_collision,
  `MoleSpec.Deploy.draftEnc4_u16_collision,
  `MoleSpec.Deploy.draftEnc_injective_of_role,
  `MoleSpec.Deploy.draftEnc_injective_of_u16,
  `MoleSpec.Deploy.taggedEnc_injective,
  `MoleSpec.Deploy.roleSepAdv_comap_draftEnc,
  `MoleSpec.Deploy.roleSepAdv_comap_draftEnc_realistic,
  -- MoleSpec.Deploy: MAC, signature and lookup deployments
  `MoleSpec.Deploy.Mac.complete_ofDet,
  `MoleSpec.Deploy.Mac.deterministic_ofDet,
  `MoleSpec.Deploy.Mac.ofDet_eufAdv_eq_sufAdv,
  `MoleSpec.Deploy.Mac.perRole_sufAdv,
  `MoleSpec.Deploy.Mac.isQueryBounded_uncurryAdversary,
  `MoleSpec.Deploy.macTagged_ufAdv,
  `MoleSpec.Deploy.macDraft_roleSepAdv,
  `MoleSpec.Deploy.macDraft_roleSepAdv_realistic,
  `MoleSpec.Deploy.macDraft_ufAdv,
  `MoleSpec.Deploy.macPerRole_ufAdv,
  `MoleSpec.Deploy.macPerRole_ufAdv_eq_sufAdv,
  `MoleSpec.Deploy.sig_suf_ufAdv,
  `MoleSpec.Deploy.sig_euf_eufAdv,
  `MoleSpec.Deploy.Sig.eufAdv_le_sufAdv,
  `MoleSpec.Deploy.Sig.pad_eufAdv,
  `MoleSpec.Deploy.Sig.isQueryBounded_unpadAdversary,
  `MoleSpec.Deploy.isQueryBounded_maul,
  `MoleSpec.Deploy.sig_malleable_ufAdv,
  `MoleSpec.Deploy.sigTagged_malleable_ufAdv,
  `MoleSpec.Deploy.Sig.isQueryBounded_uncurryIssuerAdversary,
  `MoleSpec.Deploy.Sig.perIssuerAuth_ufAdv,
  `MoleSpec.Deploy.sigAsym_complete,
  `MoleSpec.Deploy.sigAsym_ufAdv_eq_sufAdv,
  `MoleSpec.Deploy.lookup_ufAdv,
  `MoleSpec.Deploy.lookupBytes_roleSepAdv,
  `MoleSpec.Deploy.lookupBytes_ufRoleAdv,
  `MoleSpec.Deploy.lookupBytes_bindAdv,
  -- MoleSpec.Deploy: multi-key to single-key reductions
  `MoleSpec.Deploy.Mac.isQueryBounded_reindexAdversary,
  `MoleSpec.Deploy.Mac.sufAdv_reindex,
  `MoleSpec.Deploy.Mac.isQueryBounded_toVqForger,
  `MoleSpec.Deploy.Mac.sufAdv_le_vqForge,
  `MoleSpec.Deploy.Mac.sufAdv_le_forge,
  `MoleSpec.Deploy.Mac.ofDet_vqForge_eq_freshMessage,
  `MoleSpec.Deploy.Sig.isQueryBounded_reindexAdversary,
  `MoleSpec.Deploy.Sig.sufAdv_reindex,
  `MoleSpec.Deploy.Sig.isQueryBounded_toSufForger,
  `MoleSpec.Deploy.Sig.sufAdv_le_sufCma,
  `MoleSpec.Deploy.Sig.ofScheme_sufAdv_le_sufCma,
  `MoleSpec.Deploy.macTagged_ufAdv_le_vqForge,
  `MoleSpec.Deploy.isQueryBounded_macPerRoleVqForger,
  `MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge,
  `MoleSpec.Deploy.sigTagged_ufAdv_le_sufCma,
  `MoleSpec.Deploy.isQueryBounded_sigAsymSufForger,
  `MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma,
  -- MoleSpec.Moderation: reduction, invariant and security
  `MoleSpec.Moderation.Deployment.isQueryBounded_reduction,
  `MoleSpec.Moderation.Step.mono,
  `MoleSpec.Moderation.inv_of_mem_support,
  `MoleSpec.Moderation.corrupted_eq_map_of_mem_support,
  `MoleSpec.Moderation.Deployment.CapOk.exists_update_le,
  `MoleSpec.Moderation.Deployment.CapOk.exists_update_le_of_noTopUp,
  `MoleSpec.Moderation.State.maxCredited_le_credited,
  `MoleSpec.Moderation.Inv.maxCredited_eq_credited_of_oneUpdate,
  `MoleSpec.Moderation.Inv.maxCredited_le_cap,
  `MoleSpec.Moderation.Inv.credited_lt_of_oneUpdate,
  `MoleSpec.Moderation.Inv.credited_le_all_grants,
  `MoleSpec.Moderation.Inv.maxCredited_le_all_grants,
  `MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_add_topUp,
  `MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_of_noTopUp,
  `MoleSpec.Moderation.S5_game_eq_zero,
  `MoleSpec.Moderation.spend_context_game_le,
  `MoleSpec.Moderation.spend_context_exact_game_le,
  `MoleSpec.Moderation.S7_game_le,
  `MoleSpec.Moderation.S7_exact_game_le,
  `MoleSpec.Moderation.S7_payload_game_le,
  `MoleSpec.Moderation.S8_game_eq_zero,
  `MoleSpec.Moderation.S8_nullifier_game_le,
  `MoleSpec.Moderation.S9_game_le,
  `MoleSpec.Moderation.S9_game_eq_zero,
  `MoleSpec.Moderation.S10_game_le,
  `MoleSpec.Moderation.S10_game_nonce_le,
  `MoleSpec.Moderation.S10_exact_game_le,
  `MoleSpec.Moderation.strict_revocation_game_le,
  `MoleSpec.Moderation.max_revocation_game_le,
  `MoleSpec.Moderation.S10b_game_le,
  `MoleSpec.Moderation.S10b_exact_game_le,
  `MoleSpec.Moderation.multiple_updates_game_eq_zero,
  `MoleSpec.Moderation.refund_cap_game_eq_zero,
  `MoleSpec.Moderation.credited_cap_game_eq_zero,
  `MoleSpec.Moderation.credited_cap_nonce_game_le,
  `MoleSpec.Moderation.refund_conservation_game_eq_zero,
  `MoleSpec.Moderation.refund_conservation_noTopUp_game_eq_zero,
  `MoleSpec.Moderation.mod_refund_conservation_game_eq_zero,
  `MoleSpec.Moderation.mod_refund_conservation_noTopUp_game_eq_zero,
  -- MoleSpec.Moderation: necessity and sharpness
  `MoleSpec.Moderation.replay_game_eq_one,
  `MoleSpec.Moderation.crossRP_game_eq_one,
  `MoleSpec.Moderation.finalize_game_eq_one,
  `MoleSpec.Moderation.double_refund_game_eq_one,
  `MoleSpec.Moderation.double_refund_credited_cap_eq_one,
  `MoleSpec.Moderation.double_refund_conservation_eq_one,
  `MoleSpec.Moderation.double_refund_multiple_updates_eq_one,
  `MoleSpec.Moderation.upgrade_revocation_game_eq_one,
  `MoleSpec.Moderation.multiple_updates_necessity_game_eq_one,
  `MoleSpec.Moderation.corruptRP_double_refund_eq_one,
  `MoleSpec.Moderation.corruptRP_double_refund_conservation_eq_one,
  `MoleSpec.Moderation.corruptRP_double_refund_multiple_updates_eq_one,
  `MoleSpec.Moderation.crossRP_double_refund_game_eq_one,
  `MoleSpec.Moderation.role_confusion_game_eq_one,
  `MoleSpec.Moderation.role_confusion_S10_eq_one,
  `MoleSpec.Moderation.malleable_sig_game_eq_one,
  -- MoleSpec.Moderation: consistency witnesses
  `MoleSpec.Moderation.Witness.sharedDetLookup_ufAdv,
  `MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero,
  `MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero,
  `MoleSpec.Moderation.Witness.replay_eq_one,
  `MoleSpec.Moderation.Witness.crossRP_eq_one,
  `MoleSpec.Moderation.Witness.crossRP_no_nonce_eq_one,
  `MoleSpec.Moderation.Witness.finalize_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_conservation_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_multiple_updates_eq_one,
  `MoleSpec.Moderation.Witness.upgrade_revocation_eq_one,
  `MoleSpec.Moderation.Witness.multiple_updates_eq_one,
  `MoleSpec.Moderation.Witness.corruptRP_double_refund_eq_one,
  `MoleSpec.Moderation.Witness.corruptRP_double_refund_conservation_eq_one,
  `MoleSpec.Moderation.Witness.corruptRP_double_refund_multiple_updates_eq_one,
  `MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one,
  `MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv,
  `MoleSpec.Moderation.Witness.role_confusion_eq_one,
  `MoleSpec.Moderation.Witness.role_confusion_S10_eq_one,
  `MoleSpec.Moderation.Witness.malleable_sig_eq_one,
  -- MoleSpec.Moderation: wire-message bridge
  `MoleSpec.Moderation.encodeOptNonce_injective,
  `MoleSpec.Moderation.WireCodec.toWire_injective,
  `MoleSpec.Moderation.WireCodec.toWire_isU16Nonempty,
  `MoleSpec.Moderation.WireCodec.draftEnc_comp_toWire_injective,
  `MoleSpec.Moderation.WireCodec.macTaggedAuth_ufAdv,
  `MoleSpec.Moderation.WireCodec.macPerRoleAuth_ufAdv,
  `MoleSpec.Moderation.WireCodec.sigTaggedAuth_ufAdv,
  `MoleSpec.Moderation.WireCodec.sigTaggedAuth_eufAdv,
  `MoleSpec.Moderation.WireCodec.sigAsymAuth_ufAdv,
  `MoleSpec.Moderation.WireCodec.S7_macTagged_le,
  `MoleSpec.Moderation.WireCodec.S9_macTagged_le,
  `MoleSpec.Moderation.WireCodec.S10_macTagged_le,
  `MoleSpec.Moderation.WireCodec.S10b_macTagged_le,
  `MoleSpec.Moderation.WireCodec.S7_macPerRole_le,
  `MoleSpec.Moderation.WireCodec.S9_macPerRole_le,
  `MoleSpec.Moderation.WireCodec.S10_macPerRole_le,
  `MoleSpec.Moderation.WireCodec.S10b_macPerRole_le,
  `MoleSpec.Moderation.WireCodec.S7_sigTagged_le,
  `MoleSpec.Moderation.WireCodec.S7_payload_sigTagged_le,
  `MoleSpec.Moderation.WireCodec.S9_sigTagged_le,
  `MoleSpec.Moderation.WireCodec.S10_sigTagged_le,
  `MoleSpec.Moderation.WireCodec.S10b_sigTagged_le,
  `MoleSpec.Moderation.WireCodec.S7_sigAsym_le,
  `MoleSpec.Moderation.WireCodec.S9_sigAsym_le,
  `MoleSpec.Moderation.WireCodec.S10_sigAsym_le,
  `MoleSpec.Moderation.WireCodec.S10b_sigAsym_le,
  `MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one,
  `MoleSpec.Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge,
  `MoleSpec.Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge,
  `MoleSpec.Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma,
  `MoleSpec.Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma,
  `MoleSpec.Moderation.WireCodec.isQueryBounded_macTaggedVqForger,
  `MoleSpec.Moderation.WireCodec.isQueryBounded_macPerRoleVqForger,
  `MoleSpec.Moderation.WireCodec.isQueryBounded_sigTaggedSufForger,
  `MoleSpec.Moderation.WireCodec.isQueryBounded_sigAsymSufForger,
  `MoleSpec.Moderation.WireCodec.S10_macTagged_le_vqForge,
  `MoleSpec.Moderation.WireCodec.S10_sigAsym_le_sufCma,
  -- MoleSpec.Composed: invariants, corruption tracking, and helper query bounds
  `MoleSpec.Composed.isQueryBounded_corruptRPList,
  `MoleSpec.Composed.Config.corruptModerator_leaks_all,
  `MoleSpec.Composed.CorruptLink.key_corrupted_iff,
  `MoleSpec.Composed.CorruptLink.key_not_corrupted_of_honest,
  `MoleSpec.Composed.SpendLink.length_presentedAt_eq,
  `MoleSpec.Composed.jinv_of_mem_support_bindingPrep,
  `MoleSpec.Composed.jinv_of_mem_support,
  `MoleSpec.Composed.JInv.corruption_honest_of_key_not_corrupted,
  `MoleSpec.Composed.JInv.session_backed_by_verified_pres,
  `MoleSpec.Composed.JInv.corrupt_refund_le_spend_add_topUp,
  `MoleSpec.Composed.JInv.rp_spend_add_corrupt_le,
  `MoleSpec.Composed.JInv.honest_rp_spend_le,
  `MoleSpec.Composed.JInv.honest_rp_spend_le_of_noTopUp,
  `MoleSpec.Composed.JInv.rp_spend_le_of_all_rps_honest,
  `MoleSpec.Composed.JInv.honest_pos_sessions_le_binary,
  `MoleSpec.Composed.JInv.revoked_replacement_balance_zero,
  `MoleSpec.Composed.revInv_of_mem_support,
  `MoleSpec.Composed.honestSpend_revoke_zero,
  -- MoleSpec.Composed: explicit single-layer reductions, query bounds, and output-length bounds
  `MoleSpec.Composed.eval_run_multiGame_at_le,
  `MoleSpec.Composed.Config.eval_ihatRate_eq,
  `MoleSpec.Composed.Config.eval_ihatOmuf_eq,
  `MoleSpec.Composed.Config.pr_ihatOmuf_eq,
  `MoleSpec.Composed.Config.pr_ihatOverflow_le,
  `MoleSpec.Composed.Config.isQueryBounded_ihatGrantAdv,
  `MoleSpec.Composed.Config.isQueryBounded_ihatAdv,
  `MoleSpec.Composed.Config.length_le_of_mem_support_ihatGrantAdv,
  `MoleSpec.Composed.Config.length_le_of_mem_support_ihatAdv,
  `MoleSpec.Composed.Config.eval_bindingExpAt_eq,
  `MoleSpec.Composed.Config.eval_actBad_eq_multiCons,
  `MoleSpec.Composed.Config.pr_actBad_eq_multiCons,
  `MoleSpec.Composed.Config.isQueryBounded_actMultiAdv,
  `MoleSpec.Composed.Config.isQueryBounded_actAdv,
  `MoleSpec.Composed.Config.eval_auth_eq,
  `MoleSpec.Composed.Config.pr_authForged_eq_ufAdv,
  `MoleSpec.Composed.Config.pr_authEufForged_eq_eufAdv,
  `MoleSpec.Composed.Config.isQueryBounded_authAdv,
  `MoleSpec.Composed.Config.eval_revActBad_eq_multiHonest,
  `MoleSpec.Composed.Config.pr_revActBad_le_forge,
  `MoleSpec.Composed.Config.isQueryBounded_revActMultiAdv,
  `MoleSpec.Composed.Config.isQueryBounded_revActAdv,
  `MoleSpec.Composed.Config.eval_revAuth_eq,
  `MoleSpec.Composed.Config.pr_revAuthForged_eq_ufAdv,
  `MoleSpec.Composed.Config.isQueryBounded_revAuthAdv,
  -- MoleSpec.Composed: end-to-end security
  `MoleSpec.Composed.e2e_S1,
  `MoleSpec.Composed.e2e_S2,
  `MoleSpec.Composed.e2e_S4,
  `MoleSpec.Composed.e2e_rate_limit_u16,
  `MoleSpec.Composed.e2e_rate_limit_u16_noTopUp,
  `MoleSpec.Composed.e2e_rate_limit_u16_of_modNoTopUp,
  `MoleSpec.Composed.e2e_rate_limit_u16_of_policy,
  `MoleSpec.Composed.e2e_rate_limit_u16_of_policy_injective,
  `MoleSpec.Composed.e2e_rate_limit_u16_all_honest_rps,
  `MoleSpec.Composed.e2e_rate_limit_u16_any,
  `MoleSpec.Composed.e2e_rate_limit_u16_no_refunds,
  `MoleSpec.Composed.e2e_rate_limit_u16_no_refunds_noTopUp,
  `MoleSpec.Composed.e2e_rate_limit_binary,
  `MoleSpec.Composed.e2e_rate_limit_binary_noTopUp,
  `MoleSpec.Composed.e2e_rate_limit_u16_role_split,
  `MoleSpec.Composed.summable_binding_bound,
  `MoleSpec.Composed.summable_binding_ideal_bound,
  `MoleSpec.Composed.e2e_S3a,
  `MoleSpec.Composed.e2e_S3b,
  `MoleSpec.Composed.e2e_S3a_ideal,
  `MoleSpec.Composed.e2e_S3b_ideal,
  `MoleSpec.Composed.e2e_spend_context,
  `MoleSpec.Composed.e2e_S7,
  `MoleSpec.Composed.e2e_S7_payload,
  `MoleSpec.Composed.e2e_S7_cred,
  `MoleSpec.Composed.e2e_S7_origin,
  `MoleSpec.Composed.e2e_S9,
  `MoleSpec.Composed.e2e_S9_eq_zero,
  `MoleSpec.Composed.e2e_S5,
  `MoleSpec.Composed.e2e_S8,
  `MoleSpec.Composed.e2e_S8_nullifier,
  `MoleSpec.Composed.e2e_S10,
  `MoleSpec.Composed.e2e_S10_nonce,
  `MoleSpec.Composed.e2e_S10_revoke,
  `MoleSpec.Composed.e2e_S10_revoke_all_zero,
  `MoleSpec.Composed.e2e_S10b,
  `MoleSpec.Composed.e2e_S6_mod,
  `MoleSpec.Composed.e2e_S6,
  `MoleSpec.Composed.e2e_S6_any,
  `MoleSpec.Composed.e2e_S6_cover,
  -- MoleSpec.Composed: VOLE-IHAT and VOLE-ACT primitive discharge
  `MoleSpec.Composed.length_le_redeemExtract_ihatAdv,
  `MoleSpec.Composed.isQueryBounded_ihatSingleKeyForger_ihatAdv,
  `MoleSpec.Composed.isQueryBounded_consSigReduction_actAdv,
  `MoleSpec.Composed.isQueryBounded_revSigReduction_revActAdv,
  `MoleSpec.Composed.e2e_rate_limit_u16_vole,
  `MoleSpec.Composed.e2e_S6_voleAct,
  -- MoleSpec.Composed: end-to-end unlinkability
  `MoleSpec.Composed.isQueryBounded_issueBatch,
  `MoleSpec.Composed.isQueryBounded_e2eActAdv,
  `MoleSpec.Composed.isQueryBounded_e2eActLrAdv,
  `MoleSpec.Composed.isQueryBounded_seqActLrAdv,
  `MoleSpec.Composed.isQueryBounded_e2eSelectiveFailureSpendAdv,
  `MoleSpec.Composed.e2ePrivGame_eq_pCredExperiment,
  `MoleSpec.Composed.eval_e2ePrivGame_seq_eq_unlinkGame,
  `MoleSpec.Composed.e2eSnapIhatSimAdv_le_one,
  `MoleSpec.Composed.summable_e2eSnapIhatSimAdv,
  `MoleSpec.Composed.e2e_ihat_hop,
  `MoleSpec.Composed.e2e_ihat_hop_of_forall,
  `MoleSpec.Composed.e2e_act_hop,
  `MoleSpec.Composed.e2e_P_CRED,
  `MoleSpec.Composed.e2e_unlinkability_dynamic,
  `MoleSpec.Composed.e2e_unlinkability_dynamic_of_forall,
  `MoleSpec.Composed.e2e_unlinkability_bits,
  `MoleSpec.Composed.e2e_P_GRANT_dynamic,
  `MoleSpec.Composed.e2e_P_CROSS_dynamic,
  `MoleSpec.Composed.e2e_P_MULTI_dynamic,
  `MoleSpec.Composed.e2e_unlinkability_le_two_mul_of_class,
  `MoleSpec.Composed.e2e_unlinkability_le_two_mul,
  `MoleSpec.Composed.e2e_unlinkability_add,
  `MoleSpec.Composed.e2e_unlinkability,
  `MoleSpec.Composed.e2e_unlinkability_seq_bits,
  `MoleSpec.Composed.e2e_P_GRANT,
  `MoleSpec.Composed.e2e_P_CROSS,
  `MoleSpec.Composed.e2e_P_MULTI,
  `MoleSpec.Composed.e2e_selective_failure_links_spend,
  `MoleSpec.Composed.e2e_selective_failure_links,
  -- MoleSpec.Composed: consistency witnesses and non-degeneracy
  `MoleSpec.Composed.Witness.toyIhatPriv_simGap_eq_zero,
  `MoleSpec.Composed.Witness.toyIhatPriv_simAdv_eq_zero,
  `MoleSpec.Composed.Witness.soundBind_injective,
  `MoleSpec.Composed.Witness.sound_policyHonest,
  `MoleSpec.Composed.Witness.sound_isQueryBounded_authAdv,
  `MoleSpec.Composed.Witness.sound_rate_limit_u16_of,
  `MoleSpec.Composed.Witness.sound_rate_limit_u16,
  `MoleSpec.Composed.Witness.sound_rate_limit_u16_noTopUp,
  `MoleSpec.Composed.Witness.sound_rate_limit_binary,
  `MoleSpec.Composed.Witness.sound_zero_query_cons_sigUfAdv_eq_zero,
  `MoleSpec.Composed.Witness.sound_zero_query_rev_sigUfAdv_eq_zero,
  `MoleSpec.Composed.Witness.sound_S3a_ideal,
  `MoleSpec.Composed.Witness.sound_S3b_ideal,
  `MoleSpec.Composed.Witness.sound_S3a_ideal_binder,
  `MoleSpec.Composed.Witness.sound_moderation_games_eq_zero,
  `MoleSpec.Composed.Witness.sound_S9_injective_eq_zero,
  `MoleSpec.Composed.Witness.shared_S10_nonce_eq_zero,
  `MoleSpec.Composed.Witness.sound_S6_le_sigUfAdv_of,
  `MoleSpec.Composed.Witness.sound_S6_le_sigUfAdv,
  `MoleSpec.Composed.Witness.pkIhat_redeem_complete,
  `MoleSpec.Composed.Witness.pkCfg_policyHonest,
  `MoleSpec.Composed.Witness.constBind_replay_S3a_eq_one,
  `MoleSpec.Composed.Witness.constBind_replay_S3b_eq_one,
  `MoleSpec.Composed.Witness.isQueryBounded_honestRunAdv,
  `MoleSpec.Composed.Witness.honest_run_succeeds,
  `MoleSpec.Composed.Witness.isQueryBounded_honestRevokeAdv,
  `MoleSpec.Composed.Witness.honest_revoke_run_succeeds,
  `MoleSpec.Composed.Witness.priv_e2e_unlinkability_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_GRANT_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_CROSS_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_MULTI_eq_zero,
  `MoleSpec.Composed.Witness.priv_e2e_selective_failure_spend_eq_one,
  `MoleSpec.Composed.Witness.priv_e2e_selective_failure_eq_one,
  `MoleSpec.Composed.Witness.dynPriv_actSimAdv_eq_zero,
  `MoleSpec.Composed.Witness.dynPrivBind_injective,
  `MoleSpec.Composed.Witness.dynPriv_withReqs_nontrivial,
  `MoleSpec.Composed.Witness.dynPriv_e2e_unlinkability_eq_zero,
  `MoleSpec.Composed.Witness.isQueryBounded_dynIssueBatchAdv_prepare,
  `MoleSpec.Composed.Witness.isQueryBounded_dynIssueBatchAdv_spend,
  `MoleSpec.Composed.Witness.dynPriv_issueBatch_P_CROSS_eq_zero
]

/-- Whether a module is audited: every module of the library except those of the book. -/
def isAudited (module : Name) : Bool :=
  (`MoleSpec).isPrefixOf module && !(`MoleSpec.Book).isPrefixOf module

/-- The declarations stored in audited modules, in a fixed order. -/
def auditedDeclarations (env : Environment) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx => if isAudited env.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc
  names.qsort Name.lt

/-- The audited modules that are loaded. -/
def auditedModules (env : Environment) : Array Name :=
  env.header.moduleNames.filter isAudited

/-- Convert a `.lean` path relative to `lean/` into a module name. -/
def moduleNameOfRelPath (path : System.FilePath) : Name :=
  (path.withExtension "").components.foldl (init := Name.anonymous) fun acc part =>
    if part == "." || part.isEmpty then acc else .str acc part

/-- Every non-book `MoleSpec` module on disk under `lean/`. -/
def diskModules : IO (Array Name) := do
  let root : System.FilePath := "MoleSpec"
  let entry : System.FilePath := "MoleSpec.lean"
  unless (← root.isDir) && (← entry.pathExists) do
    throw <| IO.userError
      "axiom audit: expected MoleSpec.lean and MoleSpec/ in cwd; run from lean/"
  let bookDir := root / "Book"
  let entries ← root.walkDir fun dir => pure (dir != bookDir)
  let mut mods : Array Name := #[`MoleSpec]
  for path in entries do
    if path.extension == some "lean" && !(← path.isDir) then
      let mod := moduleNameOfRelPath path
      if isAudited mod then
        mods := mods.push mod
  return mods.qsort Name.lt

/-- Whether `name` is the compiler-generated `T.ctorIdx` of a safe inductive type `T` with
other than one constructor (the only case where Lean attaches a `._impl` via
`@[implemented_by]`). -/
def isGeneratedCtorIdx (env : Environment) (name : Name) : Bool :=
  match isCtorIdxCore? env name with
  | some info => !info.isUnsafe && info.numCtors != 1
  | none => false

/-- Whether `name` is the compiler-generated `T.ctorIdx._impl` for a safe inductive type `T`. -/
def isGeneratedCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "_impl" => isGeneratedCtorIdx env parent
  | _ => false

/-- Whether `name` is the compiler-generated `f._unsafe_rec` companion of a safe recursive
definition `f`. A user-written `partial def f` is itself `opaque` (or `partial`), so both `f` and
its companion remain rejected; only a `partial` `defnInfo` matching a safe `defnInfo` of the same
type is allowed. -/
def isGeneratedUnsafeRec (env : Environment) (name : Name) (val : DefinitionVal) : Bool :=
  match Compiler.isUnsafeRecName? name with
  | some base =>
    match env.find? base with
    | some (.defnInfo baseVal) =>
      baseVal.safety == .safe && baseVal.type == val.type && !isExtern env base
    | _ => false
  | none => false

/-- Check a single constant for disallowed kinds, safety levels or compiler attributes. -/
def checkConstantSafety (env : Environment) (name : Name) : Array MessageData := Id.run do
  let mut errs : Array MessageData := #[]
  match env.find? name with
  | some (.axiomInfo _) =>
    errs := errs.push m!"{name} is an axiom declaration"
  | some (.opaqueInfo _) =>
    errs := errs.push m!"{name} is an opaque (or partial) declaration"
  | some (.defnInfo val) =>
    match val.safety with
    | .safe => pure ()
    | .partial =>
      unless isGeneratedUnsafeRec env name val do
        errs := errs.push m!"{name} is a partial definition"
    | .unsafe =>
      unless isGeneratedCtorIdxImpl env name do
        errs := errs.push m!"{name} is an unsafe definition"
  | some (.inductInfo val) =>
    if val.isUnsafe then errs := errs.push m!"{name} is an unsafe inductive"
  | some (.ctorInfo val) =>
    if val.isUnsafe then errs := errs.push m!"{name} is an unsafe constructor"
  | some (.recInfo val) =>
    if val.isUnsafe then errs := errs.push m!"{name} is an unsafe recursor"
  | some (.quotInfo _) =>
    errs := errs.push m!"{name} is a quotient primitive"
  | some (.thmInfo _) | none => pure ()
  if let some impl := Compiler.getImplementedBy? env name then
    unless isGeneratedCtorIdx env name && impl == .str name "_impl" do
      errs := errs.push m!"{name} has @[implemented_by {impl}]"
  if isExtern env name then
    errs := errs.push m!"{name} has @[extern]"
  return errs

/-- Run the audit, failing with a report if it does not pass. -/
def audit : CommandElabM Unit := do
  let env ← getEnv
  let modules := auditedModules env
  let declarations := auditedDeclarations env
  if modules.isEmpty || declarations.isEmpty then
    throwError "axiom audit: found no declarations of `MoleSpec`; build the library first"
  -- Every non-book module on disk must be imported by `MoleSpec`.
  let loadedSet : NameSet := modules.foldl (init := {}) fun acc m => acc.insert m
  let onDisk ← liftIO diskModules
  let mut unimported : Array MessageData := #[]
  for mod in onDisk do
    unless loadedSet.contains mod do
      unimported := unimported.push m!"{mod} exists on disk but is not imported by MoleSpec"
  -- Headline results must be distinct, exist, and be theorems.
  let mut seen : NameSet := {}
  let mut duplicates : Array MessageData := #[]
  let mut missing : Array MessageData := #[]
  for name in headlineTheorems do
    if seen.contains name then
      duplicates := duplicates.push m!"{name} is duplicated in headlineTheorems"
    else
      seen := seen.insert name
      match env.find? name with
      | some (.thmInfo _) => pure ()
      | some _ => missing := missing.push m!"{name} is not a theorem"
      | none => missing := missing.push m!"{name} does not exist"
  -- Every declaration must be safe and depend on the allowed axioms only.
  let mut unsafeConsts : Array MessageData := #[]
  let mut offending : Array MessageData := #[]
  let mut used : NameSet := {}
  for name in declarations do
    unsafeConsts := unsafeConsts ++ checkConstantSafety env name
    let axioms ← liftCoreM <| collectAxioms name
    used := axioms.foldl (init := used) fun acc ax => acc.insert ax
    let disallowed := axioms.filter fun ax => !allowedAxioms.contains ax
    unless disallowed.isEmpty do
      offending := offending.push m!"{name} depends on {disallowed.qsort Name.lt |>.toList}"
  let allErrors := unimported ++ duplicates ++ missing ++ unsafeConsts ++ offending
  unless allErrors.isEmpty do
    let report := allErrors.foldl (init := m!"") fun acc line => acc ++ m!"\n  {line}"
    throwError "axiom audit failed ({unimported.size} unimported modules, \
      {duplicates.size} duplicate headlines, {missing.size} missing headlines, \
      {unsafeConsts.size} disallowed constants, \
      {offending.size} declarations with disallowed axioms):{report}"
  logInfo m!"axiom audit passed: {declarations.size} declarations in {modules.size} modules \
    ({onDisk.size} on disk), {headlineTheorems.length} unique headline theorems; axioms used: \
    {used.toArray.qsort Name.lt |>.toList}"

end MoleSpec.CheckAxioms

run_cmd MoleSpec.CheckAxioms.audit
