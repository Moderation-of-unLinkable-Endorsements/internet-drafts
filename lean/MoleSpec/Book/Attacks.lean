import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open MoleSpec
open MoleSpec.RequestBinding

#doc (Manual) "Counterexamples and Sharpness" =>
%%%
tag := "attacks"
shortTitle := "Counterexamples"
%%%

A positive theorem tells a specification author that a set of rules is _sufficient_. It does not
say whether a rule can be simplified away, or whether a subtle hypothesis is doing real work.
Every layer in `MoleSpec` therefore pairs its security theorems with explicit counterexamples:
drop one bound input, one encoding label, one `Fixes` flag, or strong unforgeability, and an
explicit adversary breaks the corresponding game with probability `1` (or exact advantage
`1 - Pr[collision]`).

# Before-and-after catalog
%%%
tag := "attacks-catalog"
%%%

## Endorsement layer
%%%
tag := "attacks-endorsement"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped input
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `challenge_digest` omits request bytes
  * `S3a`
  * {badge "attack"}[Pr = 1]
    {name Endorsement.unboundDigest_S3a_prob_one}`unboundDigest_S3a_prob_one`
  * Hash exact `IssuanceRequest` bytes → {name Endorsement.S3a}`S3a`
*
  * Proof verifier ignores `challenge_digest`
  * `S3a`
  * {badge "attack"}[Pr = 1]
    {name Endorsement.unboundChallengeDigest_breaks_S3}`unboundChallengeDigest_breaks_S3`
  * Bind `chal` in proof statement →
    {name Endorsement.malleability_discharge}`malleability_discharge`
*
  * Fixed `ctx_red` across origins (replay)
  * `S3b`
  * {badge "attack"}[Pr = 1] {name Endorsement.fixedCtxRed_S3b_prob_one}`fixedCtxRed_S3b_prob_one`
  * Derive `ctx_red` from origin → {name Endorsement.S3b}`S3b`
*
  * Fixed `ctx_red` (or `deriveNf` ignores it)
  * `P_CROSS`
  * {badge "sharp"}[1 − Pr(col)]
    {name Endorsement.fixedCtxRed_breaks_P_CROSS}`fixedCtxRed_breaks_P_CROSS`,
    {name Endorsement.fixedCtxRed_planAdv_ge}`fixedCtxRed_planAdv_ge`
    ({badge "attack"}[Pr = 1 (reuse world)]
    {name Endorsement.crossModLink_prob_one}`crossModLink_prob_one`)
  * Distinct `ctx_red` per origin →
    {name Endorsement.separatedCtxRed_P_CROSS}`separatedCtxRed_P_CROSS`
*
  * `tag` omits `ctx_iss`
  * `S1`, `S2`, Tag CR
  * {badge "attack"}[Pr = 1]
    {name Endorsement.ctxFreeTag_breaks_S1}`ctxFreeTag_breaks_S1`,
    {name Endorsement.ctxFreeTag_breaks_S2}`ctxFreeTag_breaks_S2`,
    {name Endorsement.ctxFreeTag_collision_prob_one}`ctxFreeTag_collision_prob_one`
    (1 query; {name Endorsement.ctxFreeTag_grant_transfer}`ctxFreeTag_grant_transfer`)
  * Include `ctx_iss` in `tag(c, ctx_iss)` → {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`
*
  * Signature verifier ignores `salt`
  * Sig integrity
  * {badge "sharp"}[∃ sig' ≠ sig]
    {name Endorsement.unboundSalt_response_malleable}`unboundSalt_response_malleable`
  * Verify `salt` inside `verifyBody` (see
    {name Endorsement.tag_and_salt_ablation}`tag_and_salt_ablation`)
:::
::::

## Credential layer
%%%
tag := "attacks-credential"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `PairRule.individual` (selective failure)
  * `P_CRED`
  * {badge "attack"}[Adv = 1]
    {name Credential.selective_failure_links}`selective_failure_links`,
    {name Credential.selective_failure_links_spend}`selective_failure_links_spend`,
    {name Credential.selective_failure_links_voleAct}`selective_failure_links_voleAct`
    (7 queries; any `s ≤ c` for `*_spend`, `s = 0` otherwise)
  * `.joint` (with `sameRefund`) or `.retire` →
    {name Credential.pCredAdv_voleAct_le}`pCredAdv_voleAct_le`
*
  * `PairRule.individual` (malformed `upd`)
  * `P_CRED`
  * {badge "attack"}[Adv = 1]
    {name Credential.selective_failure_links_invalid}`selective_failure_links_invalid`,
    {name Credential.selective_failure_links_invalid_voleAct}`…_invalid_voleAct`
    (7 queries; any `s ≤ c`, `finalizeUpdate = none`)
  * `.joint` (with `sameRefund`) or `.retire` →
    {name Credential.pCredAdv_voleAct_le}`pCredAdv_voleAct_le`
*
  * Dropped `sig.verify pk` (`voleActNoKeyCheck`)
  * `P_CRED`
  * {badge "attack"}[Adv = 1]
    {name Credential.noKeyCheck_links}`noKeyCheck_links`,
    {name Credential.Witness.twoKey_noKeyCheck_pCredAdv_eq_one}`twoKey_noKeyCheck_pCredAdv_eq_one`
    (5 queries; every `PairRule`, any `s ≤ c`)
  * Verify `pk` in `finalizeIssue` / `present` →
    {name Credential.Witness.twoKey_pCredAdv_eq_zero}`twoKey_pCredAdv_eq_zero`
    (`rule ≠ .individual`)
*
  * Tag omits `is_init` (`noInit`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noInit_breaks_conservation}`noInit_breaks_conservation`,
    {name Credential.noInit_breaks_s4}`noInit_breaks_s4` (2 queries)
  * Bind `is_init` in `TagMsg` → {name Credential.s4_voleAct}`s4_voleAct`
*
  * No `ctx_cred` in `Com` or `Tag` (`noCtx`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noCtx_breaks_conservation}`noCtx_breaks_conservation`,
    {name Credential.noCtx_breaks_s4}`noCtx_breaks_s4` (2 queries)
  * Bind `ctx_cred` (`Binding.full`) → {name Credential.s4_voleAct}`s4_voleAct`
*
  * Cross-context replay (`noCtx`)
  * Total `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noCtx_double_spend}`noCtx_double_spend` (3 queries, `2 > 1`)
  * Bind `ctx_cred` (`Binding.full`) →
    {name Credential.actConservationAdv_voleAct_le}`actConservationAdv_voleAct_le`
*
  * Modular balance check (`noRange`)
  * `S6`
  * {badge "attack"}[Pr = 1]
    {name Credential.noRange_breaks_revocation}`noRange_breaks_revocation`,
    {name Credential.noRange_breaks_s6}`noRange_breaks_s6` (3 queries; keeps `< 2^w`)
  * Integer `t + x = t' + s` (+ `< 2^w`) → {name Credential.s6_voleAct}`s6_voleAct`
*
  * Modular balance check (`noRange`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noRange_breaks_conservation}`noRange_breaks_conservation` (2 queries)
  * Integer `t + x = t' + s` (+ `< 2^w`) → {name Credential.s4_voleAct}`s4_voleAct`
:::
::::

## Encodings and authenticator deployments
%%%
tag := "attacks-deploy"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped requirement
  * Property
  * Before (counterexample)
  * After (repair & bound)
*
  * Cross-role encoding collision
  * `roleSepAdv`, `crossRoleAdv`
  * {badge "attack"}[Adv = 1] {name AuthScheme.roleSepAdv_comap_eq_one}`roleSepAdv_comap_eq_one`,
    {name AuthScheme.crossRoleAdv_comap_eq_one}`crossRoleAdv_comap_eq_one`
  * Injective encoding → {name AuthScheme.ufAdv_comap}`ufAdv_comap`
*
  * Same-role encoding collision
  * `bindAdv`, `rebindAdv`
  * {badge "attack"}[Adv = 1] {name AuthScheme.bindAdv_comap_eq_one}`bindAdv_comap_eq_one`,
    {name AuthScheme.rebindAdv_comap_eq_one}`rebindAdv_comap_eq_one`
  * Length-prefix fields → {name Deploy.draftEnc_injective_of_role}`draftEnc_injective_of_role`
*
  * Untagged `draftEnc` (`U32` clash)
  * Injectivity
  * {badge "attack"}[Collision] {name Deploy.draftEnc_collision}`draftEnc_collision`,
    {name Deploy.draftEnc_realistic_collision}`draftEnc_realistic_collision`,
    {name Deploy.roleSepAdv_comap_draftEnc}`roleSepAdv_comap_draftEnc`,
    {name Deploy.crossRoleAdv_comap_draftEnc}`crossRoleAdv_comap_draftEnc`,
    {name Deploy.crossRoleAdv_comap_draftEnc_realistic}`…_draftEnc_realistic`
  * Prepend label `‖ 0x00` → {name Deploy.taggedEnc_injective}`taggedEnc_injective`,
    {name Deploy.asciiTaggedEnc_injective}`asciiTaggedEnc_injective`
    (cf. {name Deploy.draftEnc_injective_of_u16}`draftEnc_injective_of_u16`)
*
  * Empty `spendContext` / 4-octet `len`
  * `U16` injectivity
  * {badge "attack"}[Collision]
    {name Deploy.draftEnc_empty_ctx_collision}`draftEnc_empty_ctx_collision`,
    {name Deploy.draftEnc4_u16_collision}`draftEnc4_u16_collision`
  * Prepend `roleOctet ‖ 0x00` → {name Deploy.taggedEnc_injective}`taggedEnc_injective`
*
  * Shared-key MAC over `draftEnc`
  * `roleSepAdv`, `crossRoleAdv`, `ufAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.macDraft_roleSepAdv}`macDraft_roleSepAdv`,
    {name Deploy.macDraft_roleSepAdv_realistic}`…_roleSepAdv_realistic`,
    {name Deploy.macDraft_crossRoleAdv}`macDraft_crossRoleAdv`,
    {name Deploy.macDraft_crossRoleAdv_realistic}`…_crossRoleAdv_realistic`,
    {name Deploy.macDraft_ufAdv}`macDraft_ufAdv`
  * {name Deploy.macTagged_ufAdv}`macTagged_ufAdv`,
    {name Deploy.macAsciiTagged_ufAdv}`macAsciiTagged_ufAdv`, or
    {name Deploy.macPerRole_ufAdv_eq_sufAdv}`macPerRole_ufAdv_eq_sufAdv`
*
  * EUF-CMA-only / malleable sig (`Sig.pad`, `maulWith`)
  * `ufAdv`, `freshAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.sig_malleable_ufAdv}`sig_malleable_ufAdv`,
    {name Deploy.sigTagged_malleable_ufAdv}`sigTagged_malleable_ufAdv`,
    {name Deploy.sig_maul_ufAdv}`sig_maul_ufAdv`,
    {name Deploy.sig_maul_freshAdv}`sig_maul_freshAdv`,
    {name Deploy.sigTagged_maul_ufAdv}`sigTagged_maul_ufAdv`,
    {name Deploy.sigAsciiTagged_maul_ufAdv}`sigAsciiTagged_maul_ufAdv`
  * SUF-CMA → {name Deploy.sig_suf_ufAdv}`sig_suf_ufAdv`,
    {name Deploy.sigAsciiTagged_ufAdv}`sigAsciiTagged_ufAdv`,
    {name Deploy.sigPerRole_ufAdv_eq_sufAdv}`sigPerRole_ufAdv_eq_sufAdv` (payload:
    {name Deploy.sig_euf_eufAdv}`sig_euf_eufAdv`)
*
  * Shared untagged lookup table
  * `roleSepAdv`, `crossRoleAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.lookupBytes_roleSepAdv}`lookupBytes_roleSepAdv`,
    {name Deploy.lookupBytes_roleSepAdv_realistic}`…_realistic`,
    {name Deploy.lookupBytes_crossRoleAdv}`lookupBytes_crossRoleAdv`,
    {name Deploy.lookupGenBytes_roleSepAdv}`lookupGenBytes_roleSepAdv`,
    {name Deploy.lookupGenBytes_roleSepAdv_realistic}`…_roleSepAdv_realistic`,
    {name Deploy.lookupGenBytes_crossRoleAdv}`lookupGenBytes_crossRoleAdv`,
    {name Deploy.lookupGenBytes_crossRoleAdv_realistic}`…_crossRoleAdv_realistic`
  * Per-role table → {name Deploy.lookup_ufAdv}`lookup_ufAdv`,
    {name Deploy.lookupGen_ufAdv}`lookupGen_ufAdv` (`= 0`)
:::
::::

## Moderation protocol
%%%
tag := "attacks-moderation"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `spendNonce = false`
  * `S8`
  * {badge "attack"}[Pr = 1] {name Moderation.replay_game_eq_one}`replay_game_eq_one`
  * `FIX_SPEND_NONCE` → {name Moderation.S8_game_eq_zero}`S8_game_eq_zero` (`= 0`)
*
  * `origin = false` + shared `keyOf` (+ det if nonce)
  * `S9`
  * {badge "attack"}[Pr = 1] {name Moderation.crossRP_game_eq_one}`crossRP_game_eq_one`,
    {name Moderation.WireCodec.crossRP_macTagged_eq_one}`crossRP_macTagged_eq_one`
  * `FIX_ORIGIN` ({name Moderation.S9_game_eq_zero}`S9_game_eq_zero`) or inj `keyOf`
    ({name Moderation.S9_game_le}`S9_game_le`)
*
  * `origin = false` + shared `keyOf` (no det, 1 chal)
  * `S7_exact`, spend-ctx
  * {badge "attack"}[Pr = 1]
    {name Moderation.crossRP_exact_game_eq_one}`crossRP_exact_game_eq_one`,
    {name Moderation.crossRP_spend_context_exact_game_eq_one}`…_spend_context_exact_…`
    (`≤ 3` queries)
  * `FIX_ORIGIN` or inj `keyOf` → {name Moderation.S7_exact_game_le}`S7_exact_game_le`,
    {name Moderation.spend_context_exact_game_le}`spend_context_exact_game_le`
*
  * `zeroDefault = false`
  * `S10`
  * {badge "attack"}[Pr = 1] {name Moderation.finalize_game_eq_one}`finalize_game_eq_one`
  * `FIX_ZERO_DEFAULT` + `oneUpdate` → {name Moderation.S10_game_le}`S10_game_le`
*
  * `zeroDefault = false` after `0` grant (incl. `Fixes.draft`)
  * Revoc., `S10`
  * {badge "attack"}[Pr = 1]
    {name Moderation.finalize_after_revoke_strict_eq_one}`finalize_after_revoke_strict_eq_one`,
    {name Moderation.finalize_after_revoke_max_eq_one}`…_max_eq_one`,
    {name Moderation.finalize_after_revoke_S10_eq_one}`…_S10_eq_one`,
    {name Moderation.finalize_after_revoke_draft_eq_one}`…_draft_eq_one` (`≤ 5` queries)
  * `FIX_ZERO_DEFAULT` + `spendNonce` + `orig` →
    {name Moderation.strict_revocation_game_le}`strict_revocation_game_le`,
    {name Moderation.max_revocation_game_le}`max_revocation_game_le`;
    `FIX_ZERO_DEFAULT` + `oneUpdate` → {name Moderation.S10_game_le}`S10_game_le`
*
  * `spendNonce = false`, `oneUpdate = false`
  * `S10`, caps, sum, 1-upd, revoc.
  * {badge "attack"}[Pr = 1] {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one`,
    {name Moderation.double_refund_credited_cap_eq_one}`…_credited_cap_eq_one`,
    {name Moderation.double_refund_conservation_eq_one}`…_conservation_eq_one`,
    {name Moderation.double_refund_multiple_updates_eq_one}`…_multiple_updates_eq_one`,
    {name Moderation.upgrade_revocation_game_eq_one}`upgrade_revocation_game_eq_one`
  * `FIX_ONE_UPDATE` → {name Moderation.credited_cap_game_eq_zero}`credited_cap_game_eq_zero`,
    {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`;
    `FIX_SPEND_NONCE` → {name Moderation.max_revocation_game_le}`max_revocation_game_le`
*
  * `oneUpdate = false` (`zeroDefault = true`, 0 corrupt)
  * 1-update
  * {badge "attack"}[Pr = 1]
    {name Moderation.multiple_updates_necessity_game_eq_one}`multiple_updates_necessity_game_eq_one`
  * `FIX_ONE_UPDATE` →
    {name Moderation.multiple_updates_game_eq_zero}`multiple_updates_game_eq_zero`
*
  * `oneUpdate = false` (1 corrupt RP)
  * Caps, sum, 1-upd
  * {badge "attack"}[Pr = 1]
    {name Moderation.corruptRP_double_refund_eq_one}`corruptRP_double_refund_eq_one`,
    {name Moderation.corruptRP_double_refund_conservation_eq_one}`…_conservation_eq_one`,
    {name Moderation.corruptRP_double_refund_multiple_updates_eq_one}`…_multiple_updates_eq_one`
  * `FIX_ONE_UPDATE` → {name Moderation.credited_cap_game_eq_zero}`credited_cap_game_eq_zero`,
    {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`
*
  * `origin = false`, `oneUpdate = false`, shared `keyOf`
  * `S10`
  * {badge "attack"}[Pr = 1]
    {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one`
  * Add `FIX_ORIGIN`, inj `keyOf` ({name Moderation.S10_game_nonce_le}`S10_game_nonce_le`), or
    `FIX_ONE_UPDATE`
*
  * Spend/refund role confusion
  * `S10b`, `S10`
  * {badge "attack"}[Pr = 1]
    {name Moderation.role_confusion_game_eq_one}`role_confusion_game_eq_one`,
    {name Moderation.role_confusion_S10_eq_one}`role_confusion_S10_eq_one`
  * Role-separated `AuthScheme` → {name Moderation.S10b_game_le}`S10b_game_le`
*
  * Malleable receipt signature
  * `S7` (tag-exact)
  * {badge "attack"}[Pr = 1] {name Moderation.malleable_sig_game_eq_one}`malleable_sig_game_eq_one`
  * SUF-CMA → {name Moderation.S7_game_le}`S7_game_le` (payload:
    {name Moderation.S7_payload_game_le}`S7_payload_game_le`)
:::
::::

## Three-layer composition
%%%
tag := "attacks-composed"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * Constant `bind` (`constBind`) + `ctxRed`/`chal`-ignoring `pkIhat` (live `PK = Fin (n + 1)`)
  * `S3a` (composed)
  * {badge "attack"}[Pr = 1]
    {name Composed.Witness.constBind_replay_S3a_eq_one}`constBind_replay_S3a_eq_one`
  * Bind `IssueReq` in `digest` + non-malleable `redeemSys` → {name Composed.e2e_S3a}`e2e_S3a`,
    {name Composed.e2e_S3a_ideal}`e2e_S3a_ideal`
*
  * Constant `bind` (`constBind`) + `ctxRed`/`chal`-ignoring `pkIhat` (live `PK = Fin (n + 1)`)
  * `S3b` (composed)
  * {badge "attack"}[Pr = 1]
    {name Composed.Witness.constBind_replay_S3b_eq_one}`constBind_replay_S3b_eq_one`
  * Bind Moderator in `red` + non-malleable `redeemSys` → {name Composed.e2e_S3b}`e2e_S3b`,
    {name Composed.e2e_S3b_ideal}`e2e_S3b_ideal`
*
  * `PairRule.individual` (selective failure)
  * `e2ePrivGame` (`bCred`)
  * {badge "attack"}[Adv = 1]
    {name Composed.e2e_selective_failure_links_spend}`e2e_selective_failure_links_spend`,
    {name Composed.e2e_selective_failure_links}`e2e_selective_failure_links`
    (7 queries; any `s ≤ c` for `*_spend`, `s = 0` otherwise)
  * `.joint` or `.retire` →
    {name Composed.e2e_unlinkability_dynamic}`e2e_unlinkability_dynamic`,
    {name Composed.e2e_unlinkability}`e2e_unlinkability`
:::
::::

## Request binding (Mode 1: MOLE-only)
%%%
tag := "attacks-request-binding-m1"
%%%

All eleven probability-`1` counterexamples and both probability-`0` nullifier-pollution controls
live in {module}`MoleSpec.RequestBinding.MoleOnly.Necessity` (see
{ref "reqbind-m1-necessity"}[Request Binding]); each holds without assuming weakness of the
remaining, non-ablated primitives.

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * Request-free `spendDigest`
  * Mode 1b `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.reqFree_spend_transplant_eq_one}`reqFree_spend_…_eq_one` (`≤ 3` q)
  * Bind `sb` → {name MoleOnly.moleOnly_act_reqBind}`moleOnly_act_reqBind`
*
  * Colliding `spendDigest`
  * Mode 1b `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.colliding_spend_digest_transplant_eq_one}`colliding_spend_…_eq_one` (`≤ 3` q)
  * CR `pairDigest` → {name MoleOnly.moleOnly_act_reqBind_voleAct}`…_reqBind_voleAct`
*
  * `chal`-ignoring `S.verify`
  * Mode 1b `actBindAdv`
  * {badge "attack"}[Adv = 1]
    {name MoleOnly.chalFree_spend_transplant_eq_one}`chalFree_spend_…_eq_one` (`≤ 3` q, `hsep`)
  * Sim-ext proof → {name MoleOnly.actBindAdv_voleAct_le_hiding}`actBindAdv_…_le_hiding`
*
  * Omitted `content-digest`
  * Mode 1b body bind
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.omitted_body_digest_swap_eq_one}`omitted_body_…_eq_one` (`≤ 3` q)
  * `requireContentDigest` / `StrictBodyBound` →
    {name MoleOnly.moleOnly_act_reqBind_body}`…_body`,
    {name MoleOnly.moleOnly_act_reqBind_body_strict}`…_body_strict`
*
  * Colliding `bodyHash`
  * Mode 1b body bind
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.colliding_body_digest_swap_eq_one}`colliding_body_…_eq_one` (`≤ 3` q, `hcd`)
  * CR `bodyHash` → {name MoleOnly.moleOnly_act_reqBind_body_voleAct}`…_body_voleAct`
*
  * `rawIssue` in `.full` (`voleAct`)
  * Mode 1b `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.rawIssue_shadows_spend_nf_eq_one}`rawIssue_shadows_…_eq_one`
    (`≤ 4` q; `Conserved` holds)
  * `SpendSignMode.honest` → {name MoleOnly.moleOnly_act_reqBind_voleAct_u16}`…_voleAct_u16`
*
  * Request-free `challengeDigest`
  * Mode 1a `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.reqFree_endorsement_transplant_eq_one}`reqFree_endorse_…_eq_one`
  * Bind `sb` → {name MoleOnly.moleOnly_ihat_reqBind}`moleOnly_ihat_reqBind`
*
  * Colliding `challengeDigest`
  * Mode 1a `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.colliding_digest_transplant_eq_one}`colliding_digest_…_eq_one`
  * CR `challengeDigest` → {name MoleOnly.moleOnly_ihat_reqBind_discharge}`…_reqBind_discharge`
*
  * `chal`-ignoring `redeemSys`
  * Mode 1a `reqBind`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.chalFree_endorsement_transplant_eq_one}`chalFree_endorse_…_eq_one`
  * Sim-ext proof → {name MoleOnly.moleOnly_ihat_reqBind_discharge}`…_reqBind_discharge`
*
  * Omitted `content-digest`
  * Mode 1a body bind
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.omitted_body_digest_swap_ihat_eq_one}`omitted_body_…_ihat_eq_one`
  * `requireContentDigest` / `StrictBodyBound` →
    {name MoleOnly.moleOnly_ihat_reqBind_body}`…_body`,
    {name MoleOnly.moleOnly_ihat_reqBind_body_strict}`…_body_strict`
*
  * `VerifyOrder.polluting`
  * Mode 1a DoS / `seen`
  * {badge "attack"}[Pr = 1]
    {name MoleOnly.polluting_nullifier_dos_eq_one}`polluting_nf_dos_eq_one` (`≤ 3` q)
  * `.fastPath` / `.verifyFirst` ({badge "zero"}[Pr = 0]) →
    {name MoleOnly.fastPath_no_polluting_dos_eq_zero}`fastPath_no_…_eq_zero`,
    {name MoleOnly.verifyFirst_no_polluting_dos_eq_zero}`verifyFirst_no_…_eq_zero`
*
  * `pb` mixed into `redemption_context`
  * Mode 1a rate limit
  * {badge "attack"}[Bypass]
    {name MoleOnly.pb_in_redemptionContext_bypasses_limit}`pb_in_redemptionContext_bypasses_limit`,
    {name MoleOnly.pb_in_redemptionContext_valid_witness}`…_valid_witness`
  * Keep `pb` in `challenge_digest` only →
    {name MoleOnly.ihatPres_nullifier_indep_pb}`ihatPres_nullifier_indep_pb`
*
  * Unblinded / reused-blind / RP-leaked `pb`
  * `pb` Moderator privacy
  * {badge "sharp"}[1 / 1 − coll]
    {name Presentation.unblinded_presBind_guess_eq_one}`unblinded_…_eq_one`,
    {name Presentation.reused_blind_presBind_link_eq_one}`reused_blind_…_eq_one`,
    {name Presentation.colluding_rp_presBind_guess_eq_one}`colluding_rp_…_eq_one` (`≤ 1`/`2`/`1` q)
  * Fresh secret `≥ 128`-bit blind (honest RP) →
    {name Presentation.presBind_hiding}`presBind_hiding`,
    {name Presentation.presBind_rom_hiding_le_128}`presBind_rom_hiding_le_128`
:::
::::

## Request binding (Mode 2: sender authentication)
%%%
tag := "attacks-request-binding"
%%%

All Mode 2 counterexamples (the ten original primary attacks, plus the sentinel,
`presentation_binding`, and malicious-Moderator attacks and companions) live in
`MoleSpec.RequestBinding.Sender` (and multi-RP `pb` transplants in
`MoleSpec.Moderation.PresentationBinding`; see {ref "reqbind-necessity"}[Request Binding] and
{ref "reqbind-moderator"}[Malicious-Moderator binding]); byte-level encoding collisions
({name RequestBinding.Sender.senderCommitInput_collision_varSalt}`senderCommitInput_…_varSalt`,
{name RequestBinding.Sender.senderCommitInput_collision_varSalt_labeled}`…_varSalt_labeled`,
{name RequestBinding.Sender.senderCommitInputNoLen_not_prefixFree}`…NoLen_not_prefixFree`,
{name RequestBinding.Sender.boundSpendContextInput_collision_varLen}`…_varLen`,
{name RequestBinding.Sender.boundSpendContextInput_draftEnc_collision_varNonce}`…_varNonce`,
{name RequestBinding.Sender.boundSpendContextInput_asciiTaggedEnc_collision_varNonce}`…_ascii_varNonce`,
{name RequestBinding.Sender.boundSpendContextInput_draftEnc_refund_collision}`…_refund_collision`,
{name RequestBinding.Sender.unlabeledSenderId_collision}`unlabeledSenderId_collision`, plus
{name Deploy.endorsePresentationInput_collision_varLen}`endorsePres…_varLen`,
{name Deploy.receiptWire_collision_varPb}`receiptWire_…_varPb`,
{name Deploy.presDraftEnc_empty_ctx_collision}`presDraftEnc_empty_ctx_…`, and
{name Presentation.platformInput_unprefixed_collision}`platformInput_unprefixed_…`) are in
{ref "reqbind-encoding"}[Byte-level encodings] and {ref "auth-pres-enc"}[Presentation-binding
encodings].

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `Mode.unbound`
  * Prop. 1 (`Bound`)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.unbound_resign}`unbound_resign` (`≤ 3` q)
  * `Mode.keep` ({name RequestBinding.Sender.binding_keep}`binding_keep`) or `Mode.commit`
    ({name RequestBinding.Sender.binding_std_euf}`binding_std_euf`)
*
  * Constant / colliding `com`
  * Prop. 1 (`commit`)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.const_commit_resign}`const_commit_resign`,
    {name RequestBinding.Sender.colliding_commit_resign}`colliding_commit_resign` (`≤ 3` q)
  * Binding `commit` → {name RequestBinding.Sender.binding_std_sameSalt}`binding_std_sameSalt`,
    {name RequestBinding.Sender.binding_std_euf}`binding_std_euf`
*
  * `Mode.unbound` + `allowUnauth`
  * `RejectsUnauth`
  * {badge "attack"}[Pr = 1]
    {name RequestBinding.Sender.unbound_strip_unauth}`unbound_strip_unauth` (`≤ 3` q)
  * `Mode.keep` ({name RequestBinding.Sender.unauth_rejected_keep}`unauth_rejected_keep`) or
    `commit` ({name RequestBinding.Sender.unauth_rejected_commit_euf}`…_commit_euf`)
*
  * Colliding `ident`
  * Prop. 1 (any mode)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.same_ident_resign}`same_ident_resign`
    (`≤ 3` q)
  * `DistinctIds` → {name RequestBinding.Sender.binding_keep}`binding_keep`,
    {name RequestBinding.Sender.binding_std}`binding_std`
*
  * Missing method label
  * Prop. 1 (any mode)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.cross_method_resign}`cross_method_resign`
    (`≤ 3` q)
  * `0x00`-delimited label →
    {name RequestBinding.Sender.MethodSeparated.injective_encodeMethodId}`injective_encodeMethodId`
*
  * Headers-only (`covers = hdr`)
  * Prop. 2 (`Vouched`)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.headers_only_swap}`headers_only_swap`,
    {name RequestBinding.Sender.headers_only_swap_body}`…_body` (`≤ 6` q)
  * Cover `Content-Digest` → {name RequestBinding.Sender.vouched_signature}`vouched_signature`
*
  * Cookie / bearer token
  * Prop. 2 (`Vouched`)
  * {badge "attack"}[Pr = 1] {name RequestBinding.Sender.bearer_swap}`bearer_swap`,
    {name RequestBinding.Sender.bearer_swap_body}`…_body`,
    {name RequestBinding.Sender.bearerScheme_swap_body}`bearerScheme_swap_body` (`≤ 6` q)
  * Request-bound auth → {name RequestBinding.Sender.vouched_connection}`vouched_connection`,
    {name RequestBinding.Sender.vouched_signature}`vouched_signature`
*
  * Unsalted commitment
  * Prop. 3 (hiding)
  * {badge "attack"}[Adv = 1]
    {name RequestBinding.Sender.unsalted_breaks_hiding}`unsalted_breaks_hiding`,
    {name RequestBinding.Sender.unsalted_breaks_hiding_guess}`…_guess` (`≤ 1` q, `hne`)
  * Secret per-nonce salt → {name RequestBinding.Sender.hiding_fresh_eq}`hiding_fresh_eq`,
    {name RequestBinding.Sender.hiding_prf}`hiding_prf`
*
  * Shared key `k_rp = k`
  * Prop. 3 (hiding)
  * {badge "sharp"}[1 / 1 − bind]
    {name RequestBinding.Sender.shared_key_breaks_hiding}`shared_key_breaks_hiding` (`hne`),
    {name RequestBinding.Sender.shared_key_breaks_hiding_guess}`…_guess`,
    {name RequestBinding.Sender.shared_key_breaks_hiding_eq}`…_eq`,
    {name RequestBinding.Sender.shared_key_breaks_hiding_ge}`…_ge` (`≤ 1` q)
  * Independent RP-only `k_rp` → {name RequestBinding.Sender.hiding_prf}`hiding_prf`
*
  * Reused salt (`SaltSource.fixed`)
  * Prop. 3 (hiding)
  * {badge "sharp"}[1 / 1 − bind]
    {name RequestBinding.Sender.repeated_salt_breaks_hiding}`repeated_salt_breaks_hiding` (`hne`),
    {name RequestBinding.Sender.repeated_salt_breaks_hiding_eq}`…_eq`,
    {name RequestBinding.Sender.repeated_salt_breaks_hiding_ge}`…_ge` (`≤ 2` q)
  * Fresh / PRF per-nonce salt → {name RequestBinding.Sender.hiding_prf_draft}`hiding_prf_draft`
*
  * `Mode.commitOmitUnauth` (omit `com` on `none`)
  * Hiding & bad-Mod `RejectsUnauth`
  * {badge "attack"}[1]
    {name RequestBinding.Sender.omission_leaks_computeCom}`omission_leaks_computeCom` (`≤ 1` q),
    {name RequestBinding.Sender.malMod_strip_omitUnauth}`malMod_strip_omitUnauth` (`≤ 4` q),
    {name RequestBinding.Sender.malMod_strip_omitUnauth_mac}`…_mac` (`≤ 2` q)
  * Mandatory `some c` in `Mode.commit` →
    {name RequestBinding.Sender.hiding_commit_computeCom_prf}`hiding_commit_…_prf`,
    {name RequestBinding.Sender.malMod_binding_commit_prf_vqForge}`malMod_…_prf_vqForge`
*
  * Unreserved `none` sentinel
  * Two-way auth status
  * {badge "attack"}[Pr = 1]
    {name RequestBinding.Sender.unreserved_sentinel_strip}`unreserved_sentinel_strip`,
    {name RequestBinding.Sender.unreserved_sentinel_upgrade}`…_upgrade` (`≤ 3` q)
  * Reserved `"none" || 0x00` →
    {name RequestBinding.Sender.encodeOptSenderId_injective}`encodeOptSenderId_injective`,
    {name RequestBinding.Sender.auth_mismatch_rejected_commit_euf}`auth_mismatch_…_euf`
*
  * `k_rp = k` or malleable `com` (bad Mod)
  * Bad-Mod `Bound`
  * {badge "attack"}[Pr = 1]
    {name RequestBinding.Sender.malMod_shared_key_breaks_binding}`malMod_shared_key_…`,
    {name RequestBinding.Sender.malMod_malleable_commit_breaks_binding}`malMod_malleable_…` (`≤ 4` q)
  * Indep. `k_rp` + salt-keyed MAC →
    {name RequestBinding.Sender.malMod_binding_commit_draft32}`malMod_…_draft32`,
    {name RequestBinding.Sender.malMod_binding_commit_hmac32}`malMod_…_hmac32`
*
  * Unchecked / unauth `pb` or omitted `Signature-Agent`
  * `PresBound` / `PresProjBound`
  * {badge "attack"}[Pr = 1]
    {name RequestBinding.Sender.unchecked_presBind_transplant}`unchecked_presBind_…`,
    {name RequestBinding.Sender.unauth_presBind_transplant}`unauth_presBind_…`,
    {name RequestBinding.Sender.omitted_sigAgent_transplant}`omitted_sigAgent_…`,
    {name Moderation.pres_unchecked_pb_transplant_eq_one}`pres_unchecked_pb_…`,
    {name Moderation.pres_unauth_pb_transplant_eq_one}`pres_unauth_pb_…` (`≤ 3` q)
  * Auth `pb` in receipt + `checkPresBind = true` + `platformSigProfile` →
    {name RequestBinding.Sender.pres_bound_le}`pres_bound_le`,
    {name RequestBinding.Sender.platform_sigAgent_bound_le}`platform_sigAgent_bound_le`,
    {name Moderation.pres_deliver_bound_le}`pres_deliver_bound_le`
*
  * Malicious Moderator holding `k` (scope boundary)
  * `PresBound` (any mode)
  * {badge "attack"}[Pr = 1]
    {name RequestBinding.Sender.malMod_forges_presBind}`malMod_forges_presBind` (`≤ 3` q)
  * Requires honest Moderator (receipt `pb` is signed by Moderator; sender binding still holds)
:::
::::

# Exact sharpness and the `S10` boundary
%%%
tag := "attacks-sharpness"
%%%

Five results go beyond exhibiting a broken variant: they show that individual terms in the
positive inequalities are attained, and that the `Binding`, `PairRule`, and `Fixes` boundaries have
no slack.

* *Both terms of `S3a`/`S3b` are needed:*
  {name Endorsement.bindingGame_le_sharp}`bindingGame_le_sharp`
  evaluates {name Endorsement.bindingGame_le}`bindingGame_le` to `1 = 0 + 1` on a colliding replay
  (so `crAdv` cannot be dropped), while
  {name Endorsement.challengeFree_malleate_eq_one}`challengeFree_malleate_eq_one` drives
  `ihatMalleateAdv` to `1` when verification ignores the challenge.
* *The simulation term of `P_CROSS` is needed:*
  {name Endorsement.P_CROSS_simAdv_ge}`P_CROSS_simAdv_ge` proves
  `1 - Pr[collision] ≤ 2 * ihatSimAdv` for any genuine `CrossChallenge` whose reuse side reveals
  one nullifier twice (for instance, when `deriveNf` ignores `ctx_red`). On the `Fin 4` witness,
  {name Endorsement.Witness.fixed_advantage_eq}`fixed_advantage_eq` attains `3 / 4` with fixed
  `ctx_red` while {name Endorsement.Witness.separated_planAdv_eq_zero}`separated_planAdv_eq_zero`
  gives `0` once `ctx_red` separates origins.
* *Exact `PairRule` boundary for `P_CRED`:* on the single 16-bit instance
  {name Credential.Witness.privPrims}`Credential.Witness.privPrims`,
  {name Credential.Witness.priv_pCredAdv_eq_zero}`priv_pCredAdv_eq_zero` gives `pCredAdv = 0` for
  both `.joint` and `.retire` against every adversary, while
  {name Credential.Witness.priv_selective_failure_eq_one}`priv_selective_failure_eq_one` gives
  `pCredAdv = 1` for `.individual` in 7 queries—even though `actSimAdv = 0` under all three rules.
* *Paired `1`-vs-`0` `Binding` checks on `echoSig`:* over the message-binding witness
  {name Credential.Witness.echoSig}`Credential.Witness.echoSig`, each of `noInitAttack`,
  `noCtxAttack`, and `noRangeAttack` wins with probability `1` on its ablated `Binding` and
  probability `0` on `Binding.full`
  ({name Credential.Witness.noInit_full_eq_zero}`noInit_full_eq_zero`,
  {name Credential.Witness.noCtx_full_eq_zero}`noCtx_full_eq_zero`,
  {name Credential.Witness.noRange_full_eq_zero}`noRange_full_eq_zero`).
* *Exact `S10` truth table:* every assignment to
  `(zeroDefault, oneUpdate, spendNonce, originBound)`—where `originBound` means
  `origin = true ∨ Function.Injective keyOf`—is completely
  classified as either `≤ ufAdv` or `Pr = 1` (the `Pr = 1` rows assume `auth.Complete`,
  `0 < spend.val` in row 1, `spend.val + maxTopUp.val ≥ 2` for two distinct positive amounts in
  the double-refund rows, and `auth.Deterministic` in the `spendNonce = true`,
  `originBound = false` row).

::::scroll
:::table +header (align := left)
*
  * `zeroDefault`
  * `oneUpdate`
  * `spendNonce`
  * `origin` ∨ inj `keyOf`
  * Verdict for `S10`
*
  * `false`
  * any
  * any
  * any
  * {badge "attack"}[Pr = 1] {name Moderation.finalize_game_eq_one}`finalize_game_eq_one`
*
  * `true`
  * `true`
  * any
  * any
  * {badge "proved"}[≤ ufAdv] {name Moderation.S10_game_le}`S10_game_le`
*
  * `true`
  * `false`
  * `false`
  * any
  * {badge "attack"}[Pr = 1] {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one`
*
  * `true`
  * `false`
  * `true`
  * `false`
  * {badge "attack"}[Pr = 1]
    {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one`
*
  * `true`
  * `false`
  * `true`
  * `true`
  * {badge "proved"}[≤ ufAdv] {name Moderation.S10_game_nonce_le}`S10_game_nonce_le`
:::
::::

Even in the last row (`oneUpdate = false`), `FIX_ONE_UPDATE` is still required to stop two
recorded updates with zero corruptions
({name Moderation.multiple_updates_necessity_game_eq_one}`multiple_updates_necessity_game_eq_one`)
and double-refunds by a corrupted Relying Party
({name Moderation.corruptRP_double_refund_eq_one}`corruptRP_double_refund_eq_one`). Conversely, in
the second row (`oneUpdate = true`), strict revocation against an explicit `0` grant
({name Moderation.strict_revocation_game_le}`strict_revocation_game_le`) also requires `spendNonce`
and `originBound`.

# Live zero-hypothesis witnesses
%%%
tag := "attacks-witnesses"
%%%

The snippets below are checked directly by Lean with *no* open cryptographic or structural
hypotheses. Most pair a concrete broken configuration (`= 1`, or `3 / 4` for `Fin 4`
cross-Moderator linking) with a repaired counterpart (`= 0`) on the exact same finite carrier
types (for `lookupBytes`, `roleSepAdv = 1` is paired with `ufRoleAdv = 0` and `bindAdv = 0` on the
same untagged scheme; the replay snippets show only `= 1`).

```lean
open Moderation in
example :
    Pr[replay_game
      (Witness.single
        { Fixes.all with spendNonce := false })
      Witness.singleLookup () 1 0 ()] = 1 ∧
    Pr[S8_game (Witness.single Fixes.all)
      Witness.singleLookup
      (replayAdversary () 1 0 ())] = 0 :=
  ⟨Witness.replay_eq_one,
   S8_game_eq_zero _ _ _ rfl⟩
```

```lean
open Moderation in
example :
    Pr[finalize_game
      (Witness.single
        { Fixes.all with zeroDefault := false })
      Witness.singleLookup () 1 0 ()] = 1 ∧
    Pr[S10_game (Witness.single Fixes.all)
      Witness.singleLookup
      (finalizeAdversary () 1 0 ())] = 0 :=
  ⟨Witness.finalize_eq_one,
   Witness.all_fixes_S10_eq_zero _⟩
```

```lean
open Deploy in
example :
    (lookupBytes Unit).roleSepAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      1 ∧
    (lookupBytes Unit).ufRoleAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      0 ∧
    (lookupBytes Unit).bindAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      0 :=
  ⟨lookupBytes_roleSepAdv (),
   lookupBytes_ufRoleAdv _,
   lookupBytes_bindAdv _⟩
```

```lean
open Endorsement in
example :
    Experiment.succProbability
      (bindingGame Witness.scheme Witness.fixed
        Witness.target
        (Witness.binder.replay
          (Witness.target.intent.1, true)) Prod.snd) = 1 ∧
    Experiment.succProbability
      (bindingGame Witness.scheme Witness.fixed
        Witness.target
        (Witness.binder.replay
          (true, Witness.target.intent.2)) Prod.fst) = 1 :=
  ⟨Witness.request_replay_eq_one,
   Witness.origin_replay_eq_one⟩
```

```lean
open Endorsement in
example :
    planAdv (Witness.cross Witness.fixed).plan
      (Witness.issuers Witness.fixed) linker = 3 / 4 ∧
    planAdv (Witness.cross Witness.separated).plan
      (Witness.issuers Witness.separated) linker = 0 :=
  ⟨Witness.fixed_advantage_eq,
   Witness.separated_planAdv_eq_zero linker⟩
```

```lean
open Credential in
example (c : U16) :
    let S := voleAct 16 .full (Witness.privPrims 16)
    let A := selectiveFailureAdv S.toActScheme false () c 0
    pCredAdv S .individual 2 A = 1 ∧
    pCredAdv S .joint 2 A = 0 ∧
    pCredAdv S .retire 2 A = 0 :=
  ⟨Witness.priv_selective_failure_eq_one c 0,
   Witness.priv_pCredAdv_eq_zero .joint (by decide) 2 _,
   Witness.priv_pCredAdv_eq_zero .retire (by decide) 2 _⟩
```

```lean
open Credential in
example :
    actConservationAdv
      (voleAct 16 noInit
        (Witness.soundPrims 16 noInit)).toActScheme
      (noInitAttack 16 (Witness.soundPrims 16 noInit)
        (by decide) false ()) = 1 ∧
    actConservationAdv
      (voleAct 16 .full
        (Witness.soundPrims 16 .full)).toActScheme
      (noInitAttack 16 (Witness.soundPrims 16 .full)
        (by decide) false ()) = 0 ∧
    actConservationAdv
      (voleAct 16 noCtx
        (Witness.soundPrims 16 noCtx)).toActScheme
      (noCtxAttack 16 (Witness.soundPrims 16 noCtx)
        (by decide) false true ()) = 1 ∧
    actConservationAdv
      (voleAct 16 .full
        (Witness.soundPrims 16 .full)).toActScheme
      (noCtxAttack 16 (Witness.soundPrims 16 .full)
        (by decide) false true ()) = 0 ∧
    actHonestZeroForgeAdv
      (voleAct 16 noRange
        (Witness.soundPrims 16 noRange)).toActScheme
      (noRangeAttack 16 (Witness.soundPrims 16 noRange)
        (by decide) false ()) = 1 ∧
    actHonestZeroForgeAdv
      (voleAct 16 .full
        (Witness.soundPrims 16 .full)).toActScheme
      (noRangeAttack 16 (Witness.soundPrims 16 .full)
        (by decide) false ()) = 0 :=
  ⟨Witness.noInit_eq_one, Witness.noInit_full_eq_zero,
   Witness.noCtx_eq_one,
   Witness.noCtx_full_eq_zero false true Bool.false_ne_true,
   Witness.noRange_eq_one, Witness.noRange_full_eq_zero⟩
```

```lean
open Composed Composed.Witness in
example (n : ℕ) (c : U16) (s : ℕ) (hs : s ≤ c.val) :
    let A := e2eSelectiveFailureSpendAdv dynPrivIhat
      dynPrivAct.toActScheme dynCrossChallenge.plan
      false () c s 0
    Pr[(pkCfg n).bindingExp
      (constBindReplayBinder n) Prod.snd] = 1 ∧
    Pr[(pkCfg n).bindingExp
      (constBindReplayBinder n) Prod.fst] = 1 ∧
    e2ePrivAdv dynPrivIhat dynPrivAct
      dynCrossChallenge.plan .individual A.toE2E = 1 ∧
    e2ePrivAdv dynPrivIhat dynPrivAct
      dynCrossChallenge.plan .joint A.toE2E = 0 ∧
    e2ePrivAdv dynPrivIhat dynPrivAct
      dynCrossChallenge.plan .retire A.toE2E = 0 :=
  have hcorr : dynPrivAct.toActScheme.Correct
      (Credential.VoleActValid 16 .full
        (dynPrivPrims 16)) :=
    Credential.voleAct_correct 16 .full
      (fun _ _ _ _ h => by simpa [dynPrivPrims] using h)
      (fun _ _ _ _ _ _ _ => rfl)
  ⟨constBind_replay_S3a_eq_one n,
   constBind_replay_S3b_eq_one n,
   e2e_selective_failure_links_spend dynPrivIhat dynPrivAct
     hcorr dynCrossChallenge.plan false () c s hs 0
     false true,
   dynPriv_e2e_unlinkability_eq_zero _ .joint (by decide) _,
   dynPriv_e2e_unlinkability_eq_zero _ .retire
     (by decide) _⟩
```

Likewise, the Credential key-check separation and the Mode 2 sender-binding and shared-key hiding
separations check to exact `0`-versus-`1` pairs:

```lean
open Credential Credential.Witness in
example (c : U16) (s : ℕ) (hs : s ≤ c.val) :
    let S := voleAct 16 .full (twoKeyPrivPrims 16)
    let S' := voleActNoKeyCheck 16 .full
      (twoKeyPrivPrims 16)
    let A := noKeyCheckAdv S'.toActScheme false () c s
      (fun _ _ _ _ => pure ((), false))
      (fun pp _ sk pres =>
        (S.verify pp sk false () pres).isSome) 0
    pCredAdv S .joint 2 A = 0 ∧
    pCredAdv S' .joint 2 A = 1 :=
  ⟨twoKey_pCredAdv_eq_zero .joint (by decide) 2 _,
   twoKey_noKeyCheck_pCredAdv_eq_one .joint c s hs 0⟩

open RequestBinding.Sender RequestBinding.Sender.Witness in
example :
    let F := tablePrf (Fin 4) (Fin 2)
    let A : HideAdversary Unit Unit (Fin 4 → Fin 2)
        (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
      sharedKeyAttacker xorCommit F id 0 0 1
    Pr[bindingExp (soundRp .unbound) soundConn
        (resignAttacker 0 0 false (soundPb false))] = 1 ∧
    Pr[bindingExp (soundRp .commit) soundConn
        (resignAttacker 0 0 false (soundPb false))] = 0 ∧
    sharedKeyHidingAdv xorCommit (tableMac (Fin 4))
        Prod.mk F id A = 1 ∧
    senderHidingAdv xorCommit (tableMac (Fin 4)) Prod.mk
        (SaltSource.prf (ProbComp.uniform (Fin 4 → Fin 2))
          F id) A = 0 :=
  ⟨unbound_resign_eq_one,
   binding_std_eq_zero _,
   shared_key_breaks_hiding_eq_one,
   hiding_prf_eq_zero _
     (isQueryBounded_sharedKeyAttacker
       xorCommit _ id 0 0 1)⟩
```

For Mode 1 (MOLE-only request signing), the request-free spend transplant, `rawIssue` nullifier
shadowing in `.full` (preserving `Ledger.Conserved`), and pre-verification nullifier-pollution DoS
(versus `.fastPath` and `.verifyFirst`) likewise evaluate to exact `0` and `1` with no extra
hypotheses:

```lean
open Credential MoleOnly MoleOnly.Witness in
example (mode : SpendSignMode) :
    let S := (voleAct 16 .full
      (reqSoundPrims 16)).toActScheme
    let A := spendTransplantAdv false
      (⟨100, by decide⟩ : U16) 25 "spend-v1" req0
      (fullParams .header) "spend-v1" req1
      (fullParams .header)
    let win : Unit → SpendSignState
        (voleActTypes (reqSoundTypes 16))
        String String (List Bool) → Bool :=
      fun _ st => decide (SignedTransplanted st fun e a =>
        decide (e.req ≠ a.req))
    Pr[spendSignExperiment S constSpendBinding strictPol
        mode win A] = 1 ∧
    Pr[spendSignExperiment S idSpendBinding strictPol
        mode win A] = 0 ∧
    Pr[spendSignExperiment S idSpendBinding strictPol .full
        (fun _ st => decide (SignedTransplanted st
          (fun e a => decide (e.req ≠ a.req)) ∧
          st.ledger.Conserved false))
        (rawIssueShadowAdv 16 (reqSoundPrims 16)
          idSpendBinding false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v1"
          req1 (fullParams .header)
          (postSb (idBodyHash.eval ()) body1 .header))]
      = 1 := by
  dsimp only
  exact ⟨reqSound_reqFree_spend_transplant_eq_one mode,
    reqSound_spendTransplant_eq_zero mode,
    reqSound_rawIssue_shadows_eq_one⟩

open MoleOnly MoleOnly.Witness in
example :
    let sb0 := postSb (idBodyHash.eval ()) body0 .header
    let A := pollutingDosAdv ihatScheme idIhatBinding
      origin0 (fun _ => ihatPolicy) (0 : Fin 1) req0
      (fullParams .header) sb0 none
    let g := fun ord fin =>
      (ihatReqGame ihatScheme idIhatBinding strictPol
        origin0 (fun _ => ihatPolicy) ord fin).run A
    Pr[g .polluting fun dos st => dos && decide
        (st.rp.accepted = [] ∧ st.rp.seen.length = 1)]
      = 1 ∧
    Pr[g .fastPath fun dos st => dos || decide
        (st.rp.accepted.length ≠ 1)] = 0 ∧
    Pr[g .verifyFirst fun dos st => dos || decide
        (st.rp.accepted.length ≠ 1)] = 0 :=
  ⟨ihat_polluting_dos_eq_one,
   ihat_fastPath_no_dos_eq_zero,
   ihat_verifyFirst_no_dos_eq_zero⟩
```

# How to read these counterexamples carefully
%%%
tag := "attacks-caveats"
%%%

Each negative result should be cited for exactly what it proves, and no more:

1. *Cross-Moderator advantage is `1 - Pr[collision]`, not unconditionally `1`.*
   {name Endorsement.fixedCtxRed_breaks_P_CROSS}`fixedCtxRed_breaks_P_CROSS` assumes completing
   issuers (`Completes`; `linkTest` returns `false` on `none`) and subtracts the probability that
   two independent grants emit equal nullifiers.
   {name Endorsement.fixedCtxRed_planAdv_ge}`fixedCtxRed_planAdv_ge` lower-bounds it by
   `1 - 1 / |Nullifier| - PRF.advantage`. On `Fin 4` with a zero-advantage PRF and show indices
   `(0, 0)` on both sides, {name Endorsement.Witness.fixed_advantage_eq}`Witness.fixed_advantage_eq`
   attains `3 / 4 = 1 - 1 / 4`.
2. *Context-free tags break `rateGame`; unbound salt stops at malleability.*
   {name Endorsement.ctxFreeTag_breaks_S1}`ctxFreeTag_breaks_S1` and
   {name Endorsement.ctxFreeTag_breaks_S2}`ctxFreeTag_breaks_S2` lift
   {name Endorsement.ctxFreeTag_grant_transfer}`ctxFreeTag_grant_transfer` to a 1-query
   `GrantAdversary` winning `rateGame` with probability `1` (requesting a grant in `x ≠ ctx_iss`
   and redeeming under `ctx_iss`). By contrast,
   {name Endorsement.unboundSalt_response_malleable}`unboundSalt_response_malleable` shows
   signature malleability alone, not a break of `S1` or `S2`.
3. *`U32`, 4-octet `len`, and abstract role confusion.*
   {name Deploy.draftEnc_collision}`draftEnc_collision` (`maxTopUp = 393216`) and
   {name Deploy.draftEnc_realistic_collision}`draftEnc_realistic_collision` (`maxTopUp = 7471104`)
   use `U32` amounts and crafted receipt bytes; under 2-octet `len`, `U16` amounts, and non-empty
   `spendContext`, {name Deploy.draftEnc_injective_of_u16}`draftEnc_injective_of_u16` holds, while
   4-octet `len` collides inside `U16` at `maxTopUp = 116`
   ({name Deploy.draftEnc4_u16_collision}`draftEnc4_u16_collision`).
   {name Moderation.ConfusesSpendWithRefund}`ConfusesSpendWithRefund` is strictly an abstract
   `AuthScheme` separation (not satisfiable by `draftEnc` over a key-dependent MAC);
   {name Moderation.Witness.role_confusion_eq_one}`Witness.role_confusion_eq_one` uses
   {name Moderation.Witness.confusingEnc}`confusingEnc` over `Deploy.lookup`.
4. *Per-RP counter nonces and determinism in cross-RP attacks.*
   Because `State.Issued` checks `c.ctx = ctx` as well as `c.params = p`,
   {name Moderation.crossRP_game_eq_one}`crossRP_game_eq_one` and
   {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one` assume
   `auth.Deterministic` when `spendNonce = true` (satisfied by `Mac.ofDet` and
   `Witness.sharedDetLookup`), exploiting per-RP counter nonces in `Nonce = Fin (2 ^ 256)` starting
   at `0`. Under `random(32)`, two Relying Parties collide with probability `2 ^ (-256)` for one
   challenge each (at most `q ^ 2 * 2 ^ (-256)` for `q` challenges each). By contrast,
   {name Moderation.crossRPOriginAdversary}`crossRPOriginAdversary` uses only a _single_ challenge
   and needs no `auth.Deterministic` assumption to break `S7_exact` and `spend_context_exact`.
5. *Distinct amounts and `credited` vs. `maxCredited`.*
   {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one` needs `amt₁ ≠ amt₂`
   (such as `1` and `2` against `spend = 2, maxTopUp = 0`) because `Deployment.applyUpdate`
   deduplicates repeated `(presentation, amount)` pairs, and sums them under additive
   `State.credited`. Single-nullifier ACT schemes yield `State.maxCredited`, where
   {name Moderation.upgrade_revocation_game_eq_one}`upgrade_revocation_game_eq_one` still upgrades
   a finalized `0` revocation to `amt > 0` (and discarding the `0` grant would not even need
   `oneUpdate = false`).
6. *Receipt tag versus body in signature malleability.*
   {name Moderation.malleable_sig_game_eq_one}`malleable_sig_game_eq_one` alters the receipt's
   `tag`, not its `spent` body, breaking tag-exact `S7_game` while payload-level
   {name Moderation.S7_payload_game_le}`S7_payload_game_le` holds under `eufAdv`.
   {name Moderation.Witness.trivialSig}`Witness.trivialSig` only witnesses completeness; the
   separation from EUF-CMA is {name Deploy.Sig.pad_eufAdv}`Sig.pad_eufAdv` on an arbitrary `sig`.
7. *`Credential.Witness.echoSig` is message-binding, not EUF-CMA-secure.*
   {name Credential.Witness.soundPrimsOf}`soundPrimsOf` wraps any signature scheme with a
   perfectly binding commitment and perfectly knowledge-sound proof system
   (`distAdvantage = ksAdv = bindAdv = 0`), collapsing
   {name Credential.Witness.sound_conservation_le_sigUfAdv}`sound_conservation_le_sigUfAdv` and
   {name Credential.Witness.sound_revocation_le_sigUfAdv}`sound_revocation_le_sigUfAdv` to
   `sigUfAdv`. Instantiating it with `echoSig` (`sign _ m := pure (some m)`) is not EUF-CMA-secure:
   its `sigUfAdv = 0` lemmas cover only the trivial zero-query protocol adversaries (whose
   reductions fall back to `dummyForgery` with `default = none`), not arbitrary zero-query forgers
   or a 1-`spend` adversary. Still, `echoSig` rejects mismatched tags for `noInit_full_eq_zero` and
   `noCtx_full_eq_zero` (while `noRange_full_eq_zero` is rejected by integer addition). The general
   ablation theorems hold for _every_ correct signature scheme and complete proof system, including
   EUF-CMA-secure ones.
8. *Exact scope of `noRange`, `noCtx`, and zero-balance issuance.*
   {name Credential.noRange}`noRange` keeps all four `< 2 ^ w` width bounds and replaces only
   integer `t + x = t' + s` with equality modulo `2 ^ w`; at `w = 16`, the attack sets `t' = 65535`
   and exploits `0 ≡ 65535 + 1 (mod 2 ^ 16)`. {name Credential.noCtx}`noCtx` removes `ctx_cred`
   from _both_ `comMsg` and `tagMsg` at once rather than from one alone. All three ablations
   require `1 < 2 ^ w`: `noCtx` starts from balance `1`, whereas `noInit` and `noRange` start from
   an initial issuance of balance `0`, which `voleAct` permits.
9. *Selective failure works for any spend `s ≤ c`.*
   {name Credential.selectiveFailureAdv}`selectiveFailureAdv` uses `s = 0` (so it applies to every
   `c : Balance w`), and
   {name Credential.selective_failure_links_spend}`selective_failure_links_spend` generalizes it
   to any `s ≤ c.val` (refunding `s` to the first slot and `none` to the second, then probing with
   `s`, still in 7 queries), so rejecting zero-credit spends does not stop the attack once
   `c ≥ 1`. {name Credential.selective_failure_links_invalid}`selective_failure_links_invalid` shows
   the same 7-query break when the Moderator returns a malformed update (`finalizeUpdate = none`)
   instead of `none`.
10. *Scope of the composed counterexamples.*
    {name Composed.Witness.constBind_replay_S3a_eq_one}`constBind_replay_S3a_eq_one` and
    {name Composed.Witness.constBind_replay_S3b_eq_one}`constBind_replay_S3b_eq_one` are live-key
    non-degeneracy checks on `Config.bindingExp`: `pkIhat n` samples a uniform Anchor key in
    `Fin (n + 1)`, sets `Challenge := Unit`, and checks only `pf = stmt.anchors` (ignoring both
    `ctxRed` and `chal`), while `constBind n` drops both origin and request. Hence the shared proof
    `constBind_replay_eq_one` never unfolds `constBind` and does not isolate `constBind` alone
    (stopping the replay also requires a `ctxRed`/`chal`-binding `redeemSys`), and
    `constBindReplayBinder` flips both Moderator (`0 → 1`) and `IssueReq` (`(!req.1, req.2)`)
    simultaneously. {name Composed.e2eSelectiveFailureSpendAdv}`e2eSelectiveFailureSpendAdv` aborts
    the
    Endorsement stage and distinguishes `bCred` alone in stage 3 (for any `(bEnd₀, bEnd₁)`), so it
    proves sharpness of `rule ≠ .individual` rather than an Endorsement-layer link.
11. *Scope of `voleActNoKeyCheck` and `twoKeyPrivPrims`.*
    {name Credential.voleActNoKeyCheck}`voleActNoKeyCheck` drops `P.sig.verify pk` in
    `finalizeIssue`, `present`, and `validIssue` (retaining it in `finalizeUpdate`; dropping
    `finalizeIssue` alone is caught by `credOk` in `present`) and tags under *one* claimed `pk`,
    not `pk₀ ≠ pk₁`. {name Credential.Witness.twoKeyPrivPrims}`twoKeyPrivPrims` is a
    privacy-separation witness only (not unforgeable, binding, or sound;
    `keyGen = pure (true, true)`, so `false` lies outside `keyGen`'s support); the `0`-versus-`1`
    separation against
    {name Credential.Witness.twoKey_pCredAdv_eq_zero}`twoKey_pCredAdv_eq_zero` holds for
    `rule ≠ .individual`, while `twoKey_noKeyCheck_pCredAdv_eq_one` holds for every `PairRule`.
12. *Scope of Mode 2 `Sender` counterexamples and witnesses.*
    The `= 1` hiding attacks assume support-wide non-collision `hne`, which is stronger than
    computational binding and not guaranteed for compressing SHA-256 over `2 ^ 256` keys or salts;
    cite {name RequestBinding.Sender.shared_key_breaks_hiding_eq}`shared_key_breaks_hiding_eq` /
    `_ge` and
    {name RequestBinding.Sender.repeated_salt_breaks_hiding_eq}`repeated_salt_breaks_hiding_eq` /
    `_ge` (in `ℝ`, giving `1 - sameSaltBindAdv` and `≥ 1 - Pr[bindingExperiment]`) for compressing
    hashes. `swapAttacker` submits the intercepted proof `σ` only _once_, so `jti` replay tracking
    does not stop first-use interception. {name RequestBinding.Sender.Witness.echoSig}`echoSig` is
    an inhabitation witness only (not EUF-CMA-secure), and
    {name RequestBinding.Sender.Witness.tableMac}`tableMac` is a 1-bit tag used solely in hiding
    witnesses where the Moderator holds `k`. Dropping `rp.msch` unforgeability (for a malicious
    Moderator holding `k`) is modeled in {module}`MoleSpec.RequestBinding.Sender.Moderator`
    (`malMod_strip_omitUnauth`, `malMod_malleable_commit_breaks_binding`,
    `malMod_shared_key_breaks_binding`, and `malMod_forges_presBind`); note
    {name RequestBinding.Sender.Witness.optAddCommit}`optAddCommit` is simultaneously perfectly
    hiding (`Adv = 0`), perfectly same-salt binding (`Pr = 0`), and broken with `Pr = 1` by a
    malicious Moderator via `c ↦ c + 1` in `Fin 3`. Dropping `enc` injectivity, `SaltSource.const`,
    or the `used` replay check is not separately modeled in `Sender.Necessity`.
13. *Scope of Mode 1 `MoleOnly` counterexamples and witnesses.*
    {name MoleOnly.chalFree_spend_transplant_eq_one}`chalFree_spend_transplant_eq_one` proves
    `actBindAdv = 1` assuming `B.spendDigest` separates the two pairs (`hsep`), whereas
    {name MoleOnly.chalFree_endorsement_transplant_eq_one}`chalFree_endorsement_transplant_eq_one`
    proves `ihatReqBindGame` `succProbability = 1` (not `ihatMalleateAdv = 1`).
    {name MoleOnly.omitted_body_digest_swap_eq_one}`omitted_body_digest_swap_eq_one` and
    {name MoleOnly.omitted_body_digest_swap_ihat_eq_one}`omitted_body_digest_swap_ihat_eq_one`
    require `requireContentDigest`, `requireStrictBodyBound`, and `requireFullCoverage` all
    `false`; {name MoleOnly.colliding_body_digest_swap_eq_one}`colliding_body_digest_swap_eq_one`
    assumes `content-digest` is covered (`hcd`). All four `ihatTransplantBinder` attacks are
    non-oracle `IhatReqBinder`s taking a total, non-aborting verified-signature `sign`.
    {name MoleOnly.rawIssue_shadows_spend_nf_eq_one}`rawIssue_shadows_spend_nf_eq_one` is specific
    to `voleAct w .full P` (with no `actBindAdv = 1` corollary; `c = 0, s = 0` also works in
    `voleAct`, unlike `{#issuance}` rejecting `T_init = 0`) and shows disabling `rawIssue` is
    necessary for `UnrevealedHonestNf`-based binding—it does not show disabling `refund` or
    `finalize` on unmodified honest `spendSign` outputs is necessary (`corruptClient` + `submit` +
    `refund` is a second, unmechanized shadowing vector via `nf' := nf` in `com'`).
    {name MoleOnly.polluting_nullifier_dos_eq_one}`polluting_nullifier_dos_eq_one` and its two
    `Pr = 0` controls (which check `dos || decide (st.rp.accepted.length ≠ 1)`) self-issue from a
    singleton `anchorSet = [pks anchor]` and assume a universally rejected `badPf` (`hbad`).
    {name MoleOnly.Witness.reqSound_spendTransplant_eq_zero}`reqSound_spendTransplant_eq_zero` and
    {name MoleOnly.Witness.ihat_transplant_bound_eq_zero}`ihat_transplant_bound_eq_zero` are
    verbatim-replay baselines only, and the `MoleOnly.Witness` discharge instantiations are
    hypothesis-inhabitation checks with surviving RHS terms (not `Pr = 0` or tightness claims; see
    {ref "reqbind-m1-witness"}[Mode 1 witnesses]). Checks not ablated in `MoleOnly.Necessity`
    include `requireAuthority`, `requireContentType`, `requireFullCoverage = false` with
    `requireContentDigest = true`, `expected*`/`now`, `sctx` omission, `B.red` collision,
    Endorsement `bodyHash` collision, `s' = s`, `carrier`/envelope checks, `PairRule.individual`,
    `SpendPrivDistinctQuery` guards, `CredentialSpendBind` pollution order, and
    `refund`/`finalize`.
