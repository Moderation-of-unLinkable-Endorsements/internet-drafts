module

public import MoleSpec.Credential.AdaptivePrivacy
public import MoleSpec.Credential.Attacks
public import MoleSpec.Credential.ChallengeBind
public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.Discharge
public import MoleSpec.Credential.Invariant
public import MoleSpec.Credential.MultiModerator
public import MoleSpec.Credential.Prims
public import MoleSpec.Credential.Privacy
public import MoleSpec.Credential.Reduction
public import MoleSpec.Credential.Security
public import MoleSpec.Credential.VoleAct

/-!
# Credentials

The Credential layer: what a Moderator issues to a Client, how the Client spends from it and
the Moderator updates it, and the security and privacy of the salted, proof-free VOLE-ACT scheme.
Balances are natural numbers below `2 ^ w` for a width `w` (`Balance w`), in particular the 16-bit
balances of `MoleSpec.U16`; the Credential that is only `ok` or `blocked` is the special case with
balances `1` and `0`. For the exact differences between this idealized, salted, proof-free model
and `draft-authors-mole-vole-act.md` (including `is_init` vs. issuance proofs, `T_init = 0`, and
CRS-model NIZK vs. VOLEitH in the random-oracle model), see `MoleSpec.Credential.VoleAct` and
`MoleSpec.Credential.Prims`.

The layer is in three parts.

**The abstract scheme and its games.**

* `MoleSpec.Credential.Defs`: the syntax of a Credential scheme (`ActScheme`, `ActPrivScheme`),
  the Moderator's books (`Ledger`, including `issuedCount` and `HasAccepted`), the conservation
  game (`consGame`), the revocation game (`honestGame`, which restricts issuance and updates to
  honest-Client chains and evaluates `SpendsRevoked` / `Covered` on the final `st.notes`, excluding
  nullifier collisions with positive-balance notes), and the two-valued specialization with the
  proof that it is an exact specialization (`eval_run_binGame`).
* `MoleSpec.Credential.Reduction`, `MoleSpec.Credential.MultiModerator`: reductions that keep
  state, identical-until-bad and deferred-sampling helpers, and the lift from one Moderator to many
  Moderators with adaptive corruption (where the adversary names the target `(m, out)` at the end).
* `MoleSpec.Credential.Invariant`: `S5`, the oracle-enforced `consGame` ledger invariant that each
  Moderator accepts a nullifier at most once per context, with probability zero of repetition (and
  likewise in `honestGame`).
* `MoleSpec.Credential.Security`: for the adversary-named uncorrupted Moderator (and context),
  `S4` (credit conservation, plus binary `ok`/`blocked` in the named context), `H2`
  (unissued-context unforgeability when `issuedCount = 0`, covering `s = 0` and `s = 0 → refund`
  bootstrapping), and `S6` (revocation via `SpendsRevoked` and honest-note coverage via `Covered`,
  both evaluated on the final `st.notes` of `honestGame`), each reduced to an advantage of the
  scheme at one Moderator.
* `MoleSpec.Credential.Privacy`: `P_CRED`, the unlinkability of update chains under the game-level
  `PairRule.joint` restriction (not a local Client rule; it also enforces `sameRefund` and masks
  differential overflow) or `PairRule.retire`, with honest `pp`, a single pending pair, shared
  `pk`/`ctx`/`s`/`chal`, and no post-pair `reveal`, reduced to the simulation advantage of the
  scheme; and the selective-failure attack, which links with probability one under
  `PairRule.individual` (for `s = 0` and for any `s ≤ c.val`, including explicit malformed
  `some badUpd` responses via `selective_failure_links_invalid`), plus the generic 5-query
  missing-issuer-key-check attack `noKeyCheck_links` (advantage `1` for every `PairRule`).

**VOLE-ACT.**

* `MoleSpec.Credential.Prims`: the signature scheme, the deterministic-opening commitment, and the
  CRS-model proof system, with their games (including a separate extraction setup `extSetup` for
  knowledge soundness), single-proof `ksOneAdv` guessing, and bridges to `cslib-frontier`'s
  `eufCmaExperiment`, single-challenge `hidingExperiment`, `crsAdvantage`, and single-query
  `zkAdvantage`.
* `MoleSpec.Credential.VoleAct`: the width-indexed (`Balance w`) salted, proof-free VOLE-ACT scheme
  and its five-point modeling-scope comparison against `draft-authors-mole-vole-act.md`.
* `MoleSpec.Credential.Discharge`: correctness and the four advantages of the abstract layer
  (`actSimAdv`, `actConservationAdv`, `actForgeAdv`, and `actHonestForgeAdv` /
  `actHonestZeroForgeAdv`), bounded for VOLE-ACT by the advantages of explicit reductions against
  the primitives, with query and proof-count bounds and single-challenge/single-proof corollaries.
* `MoleSpec.Credential.ChallengeBind`: S3-style challenge-binding / non-malleability for VOLE-ACT
  (`chalBindAdv_voleAct_le`, `_le_hiding`, `_u16_le`) under fresh-statement (weak)
  simulation-extractability (`weakSimExtractAdv`) while keeping `spendRel` faithful to the VOLE-ACT
  circuit (`spendRel_indep_chal`).
* `MoleSpec.Credential.AdaptivePrivacy`: additive adaptive unlinkability over continuing Credential
  chains (`pCredAdaptiveAdv_le`, `actAdaptiveSimAdv_voleAct_le`, `pCredAdaptiveAdv_voleAct_le`,
  `_le_hiding`, `_u16_le`), where the adversary adaptively chooses spend/refund/continue queries
  across continuing chains under `PairRule.joint` or `PairRule.retire`.

**Why each binding is there.**

* `MoleSpec.Credential.Attacks`: VOLE-ACT without the `is_init` flag, without the credential
  context, or without the integer-addition range check is broken with probability one (at one
  Moderator and lifted to `n + 1` Moderators, plus cross-context double-spending and selective
  failure), together with concrete consistency witnesses: `Witness.soundPrimsOf` (parametric in any
  signature scheme, rejecting amounts `≥ 2 ^ w`), its 16-bit `echoSig` instantiation
  `Witness.soundPrims` (with probability-zero separation under `Binding.full`, explicitly not
  EUF-CMA), and `Witness.privPrims` (perfectly hiding and zero-knowledge, rejecting invalid
  signatures), plus `voleActNoKeyCheck` and `Witness.twoKeyPrivPrims` (a privacy-separation witness
  only; `0`-vs-`1` `P_CRED` separation for omitting `P.sig.verify pk` when `rule ≠ .individual`,
  with advantage `1` for every `PairRule`).

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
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
-- MoleSpec.Credential: simultaneous multi-Moderator/context, stored-cred H2, invalid/no-key-check
`MoleSpec.Credential.eval_run_multiGameAny_le,
`MoleSpec.Credential.isQueryBounded_multiReductionAny,
`MoleSpec.Credential.isQueryBounded_multiHonestAnyReduction,
`MoleSpec.Credential.s6_revocation_sticks_any,
`MoleSpec.Credential.s6_honest_credentials_cover_any,
`MoleSpec.Credential.consAny_iff_exists_ctx,
`MoleSpec.Credential.forgeAny_iff_exists_ctx,
`MoleSpec.Credential.binAny_iff_exists_ctx,
`MoleSpec.Credential.isQueryBounded_trackConsAdv,
`MoleSpec.Credential.isQueryBounded_trackForgeAdv,
`MoleSpec.Credential.isQueryBounded_trackBinAdv,
`MoleSpec.Credential.isQueryBounded_s4AnyReduction,
`MoleSpec.Credential.isQueryBounded_h2AnyReduction,
`MoleSpec.Credential.isQueryBounded_s4BinAnyReduction,
`MoleSpec.Credential.s4_credit_conservation_any,
`MoleSpec.Credential.h2_unforgeability_any,
`MoleSpec.Credential.s4_binary_any,
`MoleSpec.Credential.s4_binary_blocked_only,
`MoleSpec.Credential.isQueryBounded_selectiveFailureInvalidAdv,
`MoleSpec.Credential.selective_failure_links_invalid,
`MoleSpec.Credential.isQueryBounded_noKeyCheckAdv,
`MoleSpec.Credential.noKeyCheck_links,
`MoleSpec.Credential.storedCredOracle_map_modOracle,
`MoleSpec.Credential.isQueryBounded_storedCredSigReduction,
`MoleSpec.Credential.voleAct_stored_cred_issued,
`MoleSpec.Credential.selective_failure_links_invalid_voleAct,
`MoleSpec.Credential.Witness.priv_selective_failure_invalid_eq_one,
`MoleSpec.Credential.Witness.twoKey_sig_correct,
`MoleSpec.Credential.Witness.twoKey_nizk_complete,
`MoleSpec.Credential.Witness.twoKey_pCredAdv_eq_zero,
`MoleSpec.Credential.Witness.twoKey_noKeyCheck_pCredAdv_eq_one,
-- MoleSpec.Credential: challenge binding and adaptive continuing-chain unlinkability
`MoleSpec.Credential.spendRel_indep_chal,
`MoleSpec.Credential.eval_weakSimExtractExperiment_eq_simExtractFail,
`MoleSpec.Credential.weakSimExtractAdv_eq_zero_of_sound,
`MoleSpec.Credential.isQueryBounded_chalBindZkReduction,
`MoleSpec.Credential.isQueryBounded_chalBindSeReduction,
`MoleSpec.Credential.isQueryBounded_chalBindSigReduction,
`MoleSpec.Credential.isQueryBounded_chalBindHideReduction,
`MoleSpec.Credential.chalBindAdv_voleAct_le,
`MoleSpec.Credential.chalBindAdv_voleAct_le_hiding,
`MoleSpec.Credential.chalBindAdv_voleAct_u16_le,
`MoleSpec.Credential.isQueryBounded_adaptiveLrAdv,
`MoleSpec.Credential.eval_adaptivePrivIdealExperiment_lrAdv,
`MoleSpec.Credential.pCredAdaptiveAdv_le,
`MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul_of_class,
`MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul,
`MoleSpec.Credential.isQueryBounded_adaptiveToPrivAdv,
`MoleSpec.Credential.actAdaptiveSimAdv_voleAct_eq,
`MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le,
`MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le_hiding,
`MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le,
`MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le_hiding,
`MoleSpec.Credential.pCredAdaptiveAdv_voleAct_u16_le
```
-/
