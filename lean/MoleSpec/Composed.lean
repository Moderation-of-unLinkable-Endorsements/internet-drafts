module

public import MoleSpec.Composed.Defs
public import MoleSpec.Composed.Invariant
public import MoleSpec.Composed.Reductions
public import MoleSpec.Composed.Security
public import MoleSpec.Composed.Privacy
public import MoleSpec.Composed.Witness

/-!
# The composed three-layer MOLE protocol

Endorsements (`VOLE-IHAT`), 16-bit Credentials (`VOLE-ACT`), and HTTP Moderation (`AuthScheme`)
joined in one multi-Anchor, multi-Moderator, multi-Relying-Party, multi-Client model, with
explicit single-primitive reductions and concrete query-count bounds.

* `MoleSpec.Composed.Defs`: `Carriers`, `Config`, `PublicNullifier`, the unified three-layer game
  `Config.jointGame` (with adaptive `corruptRP`, `forge` and `corruptModerator`), the
  target-redemption binding experiment `Config.bindingExp`, and the honest-Client revocation game
  `Config.revGame`.
* `MoleSpec.Composed.Invariant`: the joint invariant `JInv` (`EndInv`,
  `Credential.Ledger.WellFormed`, `Moderation.Inv`, `RedeemLink`, `SpendLink`, `CorruptLink`),
  deterministic cross-layer spend-cap and revocation lemmas, and `RevInv` for `revGame`.
* `MoleSpec.Composed.Reductions`: explicit stateful single-primitive reductions (`ihatAdv`,
  `actAdv`, `authAdv`, `bindingRed`, `revActAdv`, `revAuthAdv`) simulating the remaining layers
  internally, with exact distribution equalities, lossless single-position planting
  (`eval_run_multiGame_at_le`), and exact query-count bounds.
* `MoleSpec.Composed.Security`: end-to-end 16-bit rate limiting (`e2e_rate_limit_u16`,
  `e2e_rate_limit_u16_all_honest_rps`, `e2e_rate_limit_u16_any`, `e2e_rate_limit_u16_no_refunds`,
  `e2e_rate_limit_binary`), `e2e_S1`, `e2e_S2`, `e2e_S4`, issuance and origin binding (`e2e_S3a`,
  `e2e_S3b`, `e2e_S7`, `e2e_S7_cred`, `e2e_S7_origin`, `e2e_S9`), single-use and replay (`e2e_S5`,
  `e2e_S8`), and revocation enforcement (`e2e_S6`, `e2e_S6_mod`, `e2e_S6_any`, `e2e_S6_cover`,
  `e2e_S10`, `e2e_S10_nonce`, `e2e_S10_revoke`, `e2e_S10_revoke_all_zero`, `e2e_S10b`).
* `MoleSpec.Composed.Privacy`: two-hop end-to-end unlinkability (`e2e_unlinkability`,
  `e2e_unlinkability_dynamic`, `e2e_unlinkability_le_two_mul`, `e2e_P_GRANT`, `e2e_P_CROSS`,
  `e2e_P_MULTI`, `e2e_P_CRED`) under `PairRule` (`rule ≠ .individual`), plus
  `e2e_selective_failure_links = 1` under `PairRule.individual`.
* `MoleSpec.Composed.Witness`: `voleAct_publicNullifier`, concrete 2-Anchor, 2-Moderator, 4-RP
  16-bit consistency models (`soundCfg`, `sharedCfg`, `privIhat`/`privAct`), probability-one
  honest execution and revocation traces, and zero-advantage privacy instantiations.

## Headline theorems (for `scripts/CheckAxioms.lean`)

```lean
  -- MoleSpec.Composed: invariants and corruption tracking
  `MoleSpec.Composed.Config.corruptModerator_leaks_all,
  `MoleSpec.Composed.CorruptLink.key_corrupted_iff,
  `MoleSpec.Composed.CorruptLink.key_not_corrupted_of_honest,
  `MoleSpec.Composed.jinv_of_mem_support,
  `MoleSpec.Composed.JInv.honest_rp_spend_le,
  `MoleSpec.Composed.JInv.rp_spend_le_of_all_rps_honest,
  `MoleSpec.Composed.JInv.revoked_replacement_balance_zero,
  `MoleSpec.Composed.revInv_of_mem_support,
  `MoleSpec.Composed.honestSpend_revoke_zero,
  -- MoleSpec.Composed: explicit single-primitive reductions and query bounds
  `MoleSpec.Composed.eval_run_multiGame_at_le,
  `MoleSpec.Composed.Config.eval_ihatRate_eq,
  `MoleSpec.Composed.Config.eval_ihatOmuf_eq,
  `MoleSpec.Composed.Config.pr_ihatOmuf_eq,
  `MoleSpec.Composed.Config.isQueryBounded_ihatAdv,
  `MoleSpec.Composed.Config.eval_actBad_eq_multiCons,
  `MoleSpec.Composed.Config.pr_actBad_le_actConservationAdv,
  `MoleSpec.Composed.Config.isQueryBounded_actAdv,
  `MoleSpec.Composed.Config.eval_auth_eq,
  `MoleSpec.Composed.Config.pr_authForged_eq_ufAdv,
  `MoleSpec.Composed.Config.isQueryBounded_authAdv,
  `MoleSpec.Composed.Config.eval_bindingExp_eq,
  `MoleSpec.Composed.Config.eval_revActBad_eq_multiHonest,
  `MoleSpec.Composed.Config.pr_revActBad_le_zeroForge,
  `MoleSpec.Composed.Config.isQueryBounded_revActAdv,
  `MoleSpec.Composed.Config.eval_revAuth_eq,
  `MoleSpec.Composed.Config.pr_revAuthForged_eq_ufAdv,
  `MoleSpec.Composed.Config.isQueryBounded_revAuthAdv,
  -- MoleSpec.Composed: end-to-end security
  `MoleSpec.Composed.e2e_S1,
  `MoleSpec.Composed.e2e_S2,
  `MoleSpec.Composed.e2e_S4,
  `MoleSpec.Composed.e2e_rate_limit_u16,
  `MoleSpec.Composed.e2e_rate_limit_u16_of_policy,
  `MoleSpec.Composed.e2e_rate_limit_u16_all_honest_rps,
  `MoleSpec.Composed.e2e_rate_limit_u16_any,
  `MoleSpec.Composed.e2e_rate_limit_u16_no_refunds,
  `MoleSpec.Composed.e2e_rate_limit_binary,
  `MoleSpec.Composed.e2e_rate_limit_u16_role_split,
  `MoleSpec.Composed.e2e_S3a,
  `MoleSpec.Composed.e2e_S3b,
  `MoleSpec.Composed.e2e_S3a_ideal,
  `MoleSpec.Composed.e2e_S3b_ideal,
  `MoleSpec.Composed.e2e_spend_context,
  `MoleSpec.Composed.e2e_S7,
  `MoleSpec.Composed.e2e_S7_cred,
  `MoleSpec.Composed.e2e_S7_origin,
  `MoleSpec.Composed.e2e_S9,
  `MoleSpec.Composed.e2e_S9_eq_zero,
  `MoleSpec.Composed.e2e_S5,
  `MoleSpec.Composed.e2e_S8,
  `MoleSpec.Composed.e2e_S10,
  `MoleSpec.Composed.e2e_S10_nonce,
  `MoleSpec.Composed.e2e_S10_revoke,
  `MoleSpec.Composed.e2e_S10_revoke_all_zero,
  `MoleSpec.Composed.e2e_S10b,
  `MoleSpec.Composed.e2e_S6_mod,
  `MoleSpec.Composed.e2e_S6,
  `MoleSpec.Composed.e2e_S6_any,
  `MoleSpec.Composed.e2e_S6_cover,
  -- MoleSpec.Composed: end-to-end unlinkability
  `MoleSpec.Composed.isQueryBounded_issueBatch,
  `MoleSpec.Composed.isQueryBounded_e2eActLrAdv,
  `MoleSpec.Composed.isQueryBounded_seqActLrAdv,
  `MoleSpec.Composed.e2ePrivGame_eq_pCredExperiment,
  `MoleSpec.Composed.eval_e2ePrivGame_seq_eq_unlinkGame,
  `MoleSpec.Composed.e2e_ihat_hop,
  `MoleSpec.Composed.e2e_act_hop,
  `MoleSpec.Composed.e2e_P_CRED,
  `MoleSpec.Composed.e2e_unlinkability_dynamic,
  `MoleSpec.Composed.e2e_unlinkability_bits,
  `MoleSpec.Composed.e2e_unlinkability_le_two_mul,
  `MoleSpec.Composed.e2e_unlinkability_add,
  `MoleSpec.Composed.e2e_unlinkability,
  `MoleSpec.Composed.e2e_P_GRANT,
  `MoleSpec.Composed.e2e_P_CROSS,
  `MoleSpec.Composed.e2e_P_MULTI,
  `MoleSpec.Composed.e2e_selective_failure_links,
  -- MoleSpec.Composed: consistency witnesses and non-degeneracy
  `MoleSpec.Composed.Witness.toyIhatPriv_simAdv_eq_zero,
  `MoleSpec.Composed.Witness.soundBind_injective,
  `MoleSpec.Composed.Witness.sound_policyHonest,
  `MoleSpec.Composed.Witness.sound_rate_limit_u16,
  `MoleSpec.Composed.Witness.sound_rate_limit_binary,
  `MoleSpec.Composed.Witness.sound_S3a_ideal,
  `MoleSpec.Composed.Witness.sound_S3b_ideal,
  `MoleSpec.Composed.Witness.sound_moderation_games_eq_zero,
  `MoleSpec.Composed.Witness.sound_S9_injective_eq_zero,
  `MoleSpec.Composed.Witness.shared_S10_nonce_eq_zero,
  `MoleSpec.Composed.Witness.sound_S6_le_sigUfAdv,
  `MoleSpec.Composed.Witness.isQueryBounded_honestRunAdv,
  `MoleSpec.Composed.Witness.honest_run_succeeds,
  `MoleSpec.Composed.Witness.honest_revoke_run_succeeds,
  `MoleSpec.Composed.Witness.priv_e2e_unlinkability_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_GRANT_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_CROSS_eq_zero,
  `MoleSpec.Composed.Witness.priv_P_MULTI_eq_zero,
  `MoleSpec.Composed.Witness.priv_e2e_selective_failure_eq_one,
```
-/
