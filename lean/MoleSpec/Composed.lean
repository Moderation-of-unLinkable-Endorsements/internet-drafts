module

public import MoleSpec.Composed.Defs
public import MoleSpec.Composed.Invariant
public import MoleSpec.Composed.RevInvariant
public import MoleSpec.Composed.Reductions
public import MoleSpec.Composed.Security
public import MoleSpec.Composed.Discharge
public import MoleSpec.Composed.Privacy
public import MoleSpec.Composed.Witness
public import MoleSpec.Composed.WideBalance

/-!
# The composed three-layer MOLE protocol

Endorsements (`VOLE-IHAT`), 16-bit Credentials (`VOLE-ACT`), and HTTP Moderation (`AuthScheme`)
joined in one multi-Anchor, multi-Moderator, multi-Relying-Party, multi-Client model, with
explicit single-layer (scheme-level) reductions, explicit query-count and output-length upper
bounds, and polymorphic primitive-level discharge for `VOLE-IHAT` and `VOLE-ACT`.

* `MoleSpec.Composed.Defs`: `Carriers`, `Config` (including `rpsOf_nodup` and Moderator-side
  `maxAllowedTopUp`), `PublicNullifier`, the unified three-layer game `Config.jointGame` (with
  adaptive `corruptRP`, `forge` and `corruptModerator`), the live-key three-phase binding
  experiment `Config.bindingExp` (`bindingPrep` + `bindingExpAt`, abortable `choose` and `issue`,
  `WellFormed` policy guard), and the separate honest-Client revocation game `Config.revGame`
  (including `RevQuery.finalize` for Moderation-layer `.refund` verification and exposing `pres` on
  `some (pres, none)`).
* `MoleSpec.Composed.Invariant`: the joint invariant `JInv` (`EndInv`,
  `Credential.Ledger.WellFormed`, `Moderation.Inv`, `RedeemLink`, `SpendLink`, `CorruptLink`),
  the `MoleSpec.Corruption` bridge, and deterministic cross-layer spend-cap (including
  `corruptPresentedTopUp` and its no-top-up specialization) and revocation lemmas.
* `MoleSpec.Composed.RevInvariant`: the invariant `RevInv` for `Config.revGame` and
  `honestSpend_revoke_zero`.
* `MoleSpec.Composed.Reductions` (`Endorsement`, `Credential`, `Auth`, `Revocation`): explicit,
  computable single-layer reductions (`ihatGrantAdv`, `ihatAdv`, `bindingRedAt`, `actMultiAdv`,
  `actAdv`, `authAdv`, `revActMultiAdv`, `revActAdv`, `revAuthAdv`) simulating the remaining layers
  internally, with exact distribution equalities, lossless single-position planting
  (`eval_run_multiGame_at_le`), explicit query-count upper bounds for every oracle reduction
  (`bindingRedAt` is oracle-free `ProbComp`), and output-length upper bounds for `ihatGrantAdv` and
  `ihatAdv`.
* `MoleSpec.Composed.Security`: end-to-end 16-bit rate limiting (`e2e_rate_limit_u16`,
  `e2e_rate_limit_u16_noTopUp`, `e2e_rate_limit_u16_of_modNoTopUp`, `e2e_rate_limit_u16_of_policy`,
  `e2e_rate_limit_u16_of_policy_injective`, `e2e_rate_limit_u16_all_honest_rps`,
  `e2e_rate_limit_u16_any`, `e2e_rate_limit_u16_no_refunds`,
  `e2e_rate_limit_u16_no_refunds_noTopUp`, `e2e_rate_limit_binary`,
  `e2e_rate_limit_binary_noTopUp`, `e2e_rate_limit_u16_role_split`), `e2e_S1`, `e2e_S2`, `e2e_S4`,
  live-key expectation-form issuance and origin binding (`e2e_S3a`, `e2e_S3b`, `e2e_S3a_ideal`,
  `e2e_S3b_ideal`), receipt and context authenticity (`e2e_spend_context`, `e2e_S7`,
  `e2e_S7_payload`, `e2e_S7_cred`, `e2e_S7_origin`, `e2e_S9`, `e2e_S9_eq_zero`), single-use and
  replay (`e2e_S5`, `e2e_S8`, `e2e_S8_nullifier`), and revocation enforcement (`e2e_S10`,
  `e2e_S10_nonce`, `e2e_S10_revoke`, `e2e_S10_revoke_all_zero`, `e2e_S10b` in `jointGame`;
  `e2e_S6_mod`, `e2e_S6`, `e2e_S6_any`, `e2e_S6_cover` in `revGame`), plus simultaneous
  all-Moderator bounds (`e2e_S1_any`, `e2e_S2_any`, `e2e_S4_any`, `e2e_S4_presented`,
  `e2e_S4_presented_any`, `e2e_S4_zero_init`, `e2e_S6_mod_any`, `e2e_S6_cover_any`), global and
  `(ctx, nf)`-keyed `S8` (`e2e_S8_global`, `e2e_S8_ctx`, `e2e_S8_global_ctx`), exact-origin and
  three-way forgery-split variants (`e2e_spend_context_exact`, `e2e_S10_exact`, `e2e_S10b_exact`,
  `e2e_*_split`), and `revGame` moderation companions (`e2e_rev_S5` through `e2e_rev_S10b`).
* `MoleSpec.Composed.Discharge`: `voleAct_publicNullifier`, `voleCarriers`,
  `length_le_redeemExtract_ihatAdv`, primitive signing-query upper bounds, and polymorphic
  `VOLE-IHAT`/`VOLE-ACT` discharge corollaries (`e2e_rate_limit_u16_vole`, `e2e_S6_voleAct`),
  without importing attack or toy-witness modules.
* `MoleSpec.Composed.Privacy`: two-hop end-to-end unlinkability in expectation form for dynamic
  bound `IssueReq`s (`e2e_ihat_hop`, `e2e_unlinkability_dynamic`, `e2e_unlinkability_bits`,
  `e2e_P_GRANT_dynamic`, `e2e_P_CROSS_dynamic`, `e2e_P_MULTI_dynamic`, plus clearly labeled
  worst-case-over-support corollaries and `e2e_unlinkability_le_two_mul_of_class`) and for
  fixed-request `SeqPrivAdversary` (`e2e_unlinkability_add`, `e2e_unlinkability`,
  `e2e_unlinkability_seq_bits`, `e2e_P_GRANT`, `e2e_P_CROSS`, `e2e_P_MULTI`), `e2e_P_CRED`, and
  selective-failure sharpness under `PairRule.individual` (`e2e_selective_failure_links_spend`,
  `e2e_selective_failure_links`).
* `MoleSpec.Composed.Witness` (and `MoleSpec.Composed.Witness.Privacy`): concrete 16-bit
  consistency and hypothesis-inhabitation models (`soundCfgOf`, `soundCfg`, `sharedCfg`),
  probability-one honest execution and revocation traces, the live-key constant-binding replay
  sanity check (`pkCfg`, `constBind_replay_S3a_eq_one`, `constBind_replay_S3b_eq_one`), and
  zero-advantage privacy witnesses including nontrivial `IssueReq = Bool` dynamic binding
  (`dynPrivIhat`/`dynPrivAct`, `dynIssueBatchAdv`).
* `MoleSpec.Composed.WideBalance`: additive parameterized balance-width (`ValidBalanceWidth w`,
  `1 <= w <= 64`) composed model with `Deploy.U32` wire amounts (`ConfigW`, `jointGameW`, `JInvW`),
  capturing explicit `t' + r < 2 ^ w` refund/finalize overflow
  (`voleAct_finalizeUpdate_eq_some_iff`, `voleAct_finalizeUpdate_matches_finalizeBalanceW`),
  single-layer reductions (`ihatAdvW`,
  `actAdvW`, `authAdvW`), end-to-end wide rate limiting (`e2e_rate_limit_wide`,
  `e2e_rate_limit_wide_noTopUp`, `e2e_rate_limit_wide_16`), and wide `S5`, `S7`, `S10`, and refund
  cap bounds without changing existing `Config` signatures.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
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
`MoleSpec.Composed.challengeLogged_of_mem_support_joint,
`MoleSpec.Composed.challengeLogged_of_mem_support_rev,
`MoleSpec.Composed.Config.pr_authCollided_eq_collAdv,
`MoleSpec.Composed.Config.pr_revActBad_eq_multiHonest,
`MoleSpec.Composed.Config.pr_revAuthCollided_eq_collAdv,
`MoleSpec.Composed.e2e_S1_any,
`MoleSpec.Composed.e2e_S2_any,
`MoleSpec.Composed.e2e_S4_any,
`MoleSpec.Composed.e2e_S4_presented,
`MoleSpec.Composed.e2e_S4_presented_any,
`MoleSpec.Composed.e2e_S4_zero_init,
`MoleSpec.Composed.e2e_S8_global,
`MoleSpec.Composed.e2e_S8_ctx,
`MoleSpec.Composed.e2e_S8_global_ctx,
`MoleSpec.Composed.e2e_spend_context_exact,
`MoleSpec.Composed.e2e_S10_exact,
`MoleSpec.Composed.e2e_S10b_exact,
`MoleSpec.Composed.e2e_rate_limit_u16_split,
`MoleSpec.Composed.e2e_S7_split,
`MoleSpec.Composed.e2e_S7_origin_split,
`MoleSpec.Composed.e2e_S9_split,
`MoleSpec.Composed.e2e_S10_split,
`MoleSpec.Composed.e2e_S10_nonce_split,
`MoleSpec.Composed.e2e_S10b_split,
`MoleSpec.Composed.e2e_S6_mod_any,
`MoleSpec.Composed.e2e_S6_cover_any,
`MoleSpec.Composed.e2e_rev_S5,
`MoleSpec.Composed.e2e_rev_S7,
`MoleSpec.Composed.e2e_rev_S7_origin,
`MoleSpec.Composed.e2e_rev_S8,
`MoleSpec.Composed.e2e_rev_S8_global_ctx,
`MoleSpec.Composed.e2e_rev_S9,
`MoleSpec.Composed.e2e_rev_S10,
`MoleSpec.Composed.e2e_rev_S10_nonce,
`MoleSpec.Composed.e2e_rev_S10b,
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
`MoleSpec.Composed.Witness.dynPriv_issueBatch_P_CROSS_eq_zero,
-- MoleSpec.Composed: additive parameterized balance width (1..64 bits, U32 wire amounts)
`MoleSpec.Composed.voleAct_update_eq_none_of_ge_two_pow,
`MoleSpec.Composed.voleAct_finalizeUpdate_eq_some_iff,
`MoleSpec.Composed.voleAct_finalizeUpdate_eq_none_of_overflow,
`MoleSpec.Composed.voleAct_finalizeUpdate_balance_of_some,
`MoleSpec.Composed.voleAct_finalizeUpdate_matches_finalizeBalanceW,
`MoleSpec.Composed.jinvW_of_mem_support,
`MoleSpec.Composed.JInvW.corrupt_refund_le_spend_add_topUp,
`MoleSpec.Composed.JInvW.honest_rp_spend_le,
`MoleSpec.Composed.ConfigW.isQueryBounded_ihatAdvW,
`MoleSpec.Composed.ConfigW.pr_ihatOverflowW_le,
`MoleSpec.Composed.ConfigW.isQueryBounded_actAdvW,
`MoleSpec.Composed.ConfigW.pr_actBadW_le_consAdv,
`MoleSpec.Composed.ConfigW.isQueryBounded_authAdvW,
`MoleSpec.Composed.ConfigW.pr_authForgedW_eq_ufAdv,
`MoleSpec.Composed.ConfigW.pr_authEufForgedW_eq_eufAdv,
`MoleSpec.Composed.e2e_wide_S5,
`MoleSpec.Composed.e2e_wide_S7,
`MoleSpec.Composed.e2e_wide_S7_payload,
`MoleSpec.Composed.e2e_wide_S10,
`MoleSpec.Composed.e2e_wide_refund_cap,
`MoleSpec.Composed.e2e_rate_limit_wide,
`MoleSpec.Composed.e2e_rate_limit_wide_noTopUp,
`MoleSpec.Composed.e2e_rate_limit_wide_16
```
-/
