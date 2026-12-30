import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto
open MoleSpec
open MoleSpec.RequestBinding

#doc (Manual) "Assumptions and Axiom Ledger" =>
%%%
tag := "assumptions"
shortTitle := "Assumptions"
%%%

This chapter is a reference for specification authors and reviewers. It collects every security
and privacy goal in one place, links each to its Lean theorem (hover any name for its exact
signature, or click any documented name to jump to its documentation box), separates what is
_discharged_ from what
remains _assumed_, tabulates concrete query overhead, and states the axiom-audit contract.

# Security and privacy goal catalog
%%%
tag := "goal-catalog"
%%%

## Endorsement layer (`VOLE-IHAT`)
%%%
tag := "catalog-endorsement"
%%%

All Endorsement theorems live in `MoleSpec.Endorsement` (see {ref "endorsement"}[Endorsements]).
Here `N` is the number of honest Anchors, `q` is the issuance-query budget, `u` is the number of
scheduled issuances, and `v` is the number of scheduled presentations.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * `H1` (key secrecy)
  * {name Endorsement.H1}`H1`, {name Endorsement.H1_discharge}`H1_discharge`,
    {name Endorsement.H1_of_card_le}`H1_of_card_le`,
    {name Endorsement.H1_discharge_of_card_le}`H1_discharge_of_card_le`
  * {name Endorsement.IhatPrivScheme}`IhatPrivScheme`; valid batch
    {name Endorsement.Schedule}`Schedule` (`|NfKey| ≤ |Nullifier|` only for `*_of_card_le`)
  * {badge "proved"}[Discharged] `1/|Nullifier| + simGap` (`H1`) / `+ primitiveCost` (`_discharge`;
    or `1/|NfKey|`)
  * `v` ZK, `u` Com, `u` × `≤ v + 1` PRF
*
  * `S1` (zero-grant UF)
  * {name Endorsement.S1}`S1`
  * Fixed `m`, `policy`; `WellFormed`; all-honest Anchor Set; `g = 0`
  * {badge "proved"}[Discharged] `≤ ihatOneMoreAdv`
  * `q` issue; `N ×` sig loss on discharge
*
  * `S2` (multishow)
  * {name Endorsement.S2}`S2`
  * Fixed `m`, `policy`; `WellFormed`; all-honest Anchor Set; `L * g < a`
  * {badge "proved"}[Discharged] `≤ ihatOneMoreAdv`
  * `q` issue; `N ×` sig loss on discharge
*
  * `S3a` (request bind)
  * {name Endorsement.S3a}`S3a` ({name Endorsement.S3a_ideal}`S3a_ideal`)
  * Fixed {name Endorsement.Target}`Target`; same nullifier; `IhatPrivScheme` for discharge
  * {badge "proved"}[Discharged] `≤ ihatMalleateAdv + crAdv`
  * 1 ZK, 1 sim-ext, 1 Com, 1 PRF, 1 CR
*
  * `S3b` (origin bind)
  * {name Endorsement.S3b}`S3b` ({name Endorsement.S3b_ideal}`S3b_ideal`)
  * Fixed {name Endorsement.Target}`Target`; same nullifier; `IhatPrivScheme` for discharge
  * {badge "proved"}[Discharged] `≤ ihatMalleateAdv + crAdv`
  * 1 ZK, 1 sim-ext, 1 Com, 1 PRF, 1 CR
*
  * `S3` (joint)
  * {name Endorsement.S3_joint}`S3_joint`, {name Endorsement.S3_joint_ideal}`…_ideal`,
    {name Endorsement.S3_joint_of_digest_injective}`…_of_digest_injective`
  * Fixed `Target`; `bindingGame` with `id : M × R → M × R`
  * {badge "proved"}[Discharged] `≤ ihatMalleateAdv + crAdv`
  * Same as `S3a`/`S3b`
*
  * `P_GRANT` (grant & Anchor hiding)
  * {name Endorsement.P_GRANT}`P_GRANT`
  * `IhatPrivScheme`; batch `Schedule` (`v = 1`), shared public metadata
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (1 ZK, `u` Com, `u` × `≤ 1` PRF)
*
  * `P_CROSS` (cross-Moderator)
  * {name Endorsement.P_CROSS}`P_CROSS`
  * `IhatPrivScheme`; {name Endorsement.CrossChallenge}`CrossChallenge` (`v = 2`, `fresh`)
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (2 ZK, `u` Com, `u` × `≤ 2` PRF)
*
  * `P_MULTI` (multishow privacy)
  * {name Endorsement.P_MULTI}`P_MULTI`
  * `IhatPrivScheme`; {name Endorsement.MultiChallenge}`MultiChallenge` (`v ≥ 2`, `fresh`)
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (`v` ZK, `u` Com, `u` × `≤ v` PRF)
*
  * `S1`/`S2` (adaptive, `∃ m`)
  * {name Endorsement.adaptive_S1_le}`adaptive_S1_le`,
    {name Endorsement.adaptive_S1S2_le}`adaptive_S1S2_le`,
    {name Endorsement.adaptive_S1S2_discharge}`…_discharge`
  * All `m : M` (even infinite); `WellFormed`, `allHonestAnchors`; `[Inhabited C.Context]`
  * {badge "proved"}[Discharged] `≤ ihatOneMoreAdv` (4 prims)
  * `1 ×` in `M`, `N ×` sig; `≤ q` q, `≤ q` pfs
*
  * `S3` (adaptive)
  * {name Endorsement.adaptive_S3_le}`adaptive_S3_le`,
    {name Endorsement.adaptive_S3_ideal}`…_ideal`,
    {name Endorsement.adaptive_S3_of_digest_injective}`…_of_digest_injective`
  * Same-nf; honest-Anchor `.enroll`; `[Inhabited M] [Inhabited R]` (`_le`)
  * {badge "assumed"}[Undischarged] `≤ adaptiveMalleateAdv + crAdv`
  * Trace; unkeyed `H.bind`
*
  * `P_*` (adaptive)
  * {name Endorsement.adaptive_unlinkability}`adaptive_unlinkability`
  * `IhatPrivScheme`; per-client abort; `j₀ ≠ j₁`, `n₀, n₁ < L`
  * {badge "assumed"}[Undischarged] `≤ sim(F) + sim(T)`
  * `≤ 4 * q` each (`AdaptiveOQ`)
*
  * `H1` (adaptive)
  * {name Endorsement.adaptive_H1}`adaptive_H1` (cf.
    {name Endorsement.adaptive_H1_ideal_uniform_le}`…_ideal_uniform_le`)
  * `IhatPrivScheme`; adaptive `(j, g)`; uniform lemma is standalone (`1/|NfKey|`)
  * {badge "assumed"}[Undischarged] `≤ adaptiveSimKeyAdv` (stated `≤`; equal since ideal is `0`)
  * `≤ 4 * q + 1` total, `≤ 1` `checkKey`
:::
::::

## Credential layer (`VOLE-ACT`)
%%%
tag := "catalog-credential"
%%%

All Credential theorems live in `MoleSpec.Credential` (see {ref "credential"}[Credentials]). Here
`n` is the number of Moderators (with adaptive corruption), `w` is the balance bit width (`16` for
{name}`U16`), `k` is the number of honest Clients, and `q` is the adversary's query budget. For one
Moderator and an extraction setup `extSetup : ProbComp (V.CRS × ExtTrap)`, `prim₃` abbreviates
`distAdvantage + ksAdv + sigUfAdv` (comparing `P.nizk.setup` with `Prod.fst <$> extSetup`), and
`prim₄` abbreviates `prim₃ + bindAdv`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * `H2` (unforgeability)
  * {name Credential.h2_unforgeability}`h2_unforgeability`,
    {name Credential.h2_voleAct}`h2_voleAct`
  * `Binding.full`; uncorrupted `m`; `issuedCount = 0 ∧ HasAccepted` (any `w`, incl. `s = 0`)
  * {badge "proved"}[Discharged] `≤ ∑ m, prim₃`
  * `≤ q` sig, `≤ q` proofs; `n ×` sum
*
  * `S4` (conservation)
  * {name Credential.s4_credit_conservation}`s4_credit_conservation`,
    {name Credential.s4_voleAct}`s4_voleAct`,
    {name Credential.s4_voleAct_u16}`s4_voleAct_u16`
  * `Binding.full`; uncorrupted `m`; `1 < 2 ^ w` (or `w = 16`)
  * {badge "proved"}[Discharged] `≤ ∑ m, prim₄`
  * `≤ q` sig, `≤ q` proofs; `n ×` sum
*
  * `S4` (binary)
  * {name Credential.s4_binary}`s4_binary`,
    {name Credential.s4_binary_voleAct}`s4_binary_voleAct`
  * `w = 16`, `Binding.full`; `ok = 1`, `blocked = 0`, spend `1`
  * {badge "proved"}[Discharged] `≤ ∑ m, prim₄`
  * `≤ q` sig, `≤ q` proofs; `n ×` sum
*
  * `S5` (single-use nf)
  * {name Credential.s5_single_use_prob}`s5_single_use_prob`,
    {name Credential.s5_single_use_pr}`s5_single_use_pr`,
    {name Credential.s5_voleAct_prob}`s5_voleAct_prob`
  * None (atomic `modOracle` store; any corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S6` (revocation)
  * {name Credential.s6_revocation_sticks}`s6_revocation_sticks`,
    {name Credential.s6_voleAct}`s6_voleAct`,
    {name Credential.s6_voleAct_u16}`s6_voleAct_u16`
  * `Binding.full`; `1 < 2 ^ w`; `P.sig.Correct`; `honestGame` (no raw `issue`); `s ≥ 1`
  * {badge "proved"}[Discharged] `≤ ∑ m, prim₄`
  * `≤ q` sig, `≤ q` proofs; `n ×` sum
*
  * `S6` (coverage)
  * {name Credential.s6_honest_credentials_cover}`s6_honest_credentials_cover`,
    {name Credential.s6_cover_voleAct}`s6_cover_voleAct`
  * `Binding.full`; `1 < 2 ^ w`; `P.sig.Correct`; `honestGame` (`zero = false`)
  * {badge "proved"}[Discharged] `≤ ∑ m, prim₄`
  * `≤ q` sig, `≤ q` proofs; `n ×` sum
*
  * `P_CRED` (unlinkability)
  * {name Credential.pCredAdv_le}`pCredAdv_le`,
    {name Credential.pCredAdv_voleAct_le}`pCredAdv_voleAct_le`,
    {name Credential.pCredAdv_voleAct_le_hiding}`…_le_hiding`,
    {name Credential.pCredAdv_voleAct_u16_le}`…_u16_le`
  * `rule ≠ .individual` (`.joint` or `.retire`); any `Binding` (`1 < 2 ^ w` for `…_le_hiding`)
  * {badge "proved"}[Discharged] `≤ ∑ b, (zkAdv + hideAdv)`
  * `2 ×` (`≤ 2q` ZK, `2q ×` 1-msg Com)
*
  * `H2`/`S4`/bin (`∃ m, ctx`)
  * {name Credential.h2_unforgeability_any}`h2_unforgeability_any`,
    {name Credential.s4_credit_conservation_any}`s4_credit_conservation_any`,
    {name Credential.s4_binary_any}`s4_binary_any`,
    {name Credential.s4_binary_blocked_only}`s4_binary_blocked_only`
  * `[Inhabited T.Ctx]`; no target `(m, ctx)` output; `blocked_only` via `binAnyGame`
  * {badge "proved"}[Discharged] `≤ ∑ m, act*Adv`
  * `≤ q` / Mod; `n ×` sum
*
  * `S6` (`∃ m`)
  * {name Credential.s6_revocation_sticks_any}`s6_revocation_sticks_any`,
    {name Credential.s6_honest_credentials_cover_any}`…_credentials_cover_any`
  * `multiGameAny`; no target `m` output (`zero = true` / `false`)
  * {badge "proved"}[Discharged] `≤ ∑ m, actHonest*Adv`
  * `≤ q` / Mod; `n ×` sum
*
  * Stored-cred auth
  * {name Credential.voleAct_stored_cred_issued}`voleAct_stored_cred_issued`
  * Single Mod; `Binding.full`; `finalizeIssue` only; `(com, salt, ctx, c)`
  * {badge "proved"}[Discharged] `≤ sigUfAdv`
  * `≤ q` sig
*
  * Challenge bind (S3-style)
  * {name Credential.chalBindAdv_voleAct_le}`chalBindAdv_voleAct_le`,
    {name Credential.chalBindAdv_voleAct_le_hiding}`…_le_hiding`,
    {name Credential.chalBindAdv_voleAct_u16_le}`…_u16_le`
  * `Binding.full`; `spendRel` leaves `chal` free ({name Credential.spendRel_indep_chal}`spendRel_indep_chal`);
    `P.sig.Correct`; joint-CRS `hse`; fresh-statement {name Credential.weakSimExtractAdv}`weakSimExtractAdv`
  * {badge "proved"}[Discharged] `zk + weakSE + euf + hide + 2·bind`
  * `≤ 1` zk/se/sig/hide
*
  * `P_CRED` (adaptive chains)
  * {name Credential.pCredAdaptiveAdv_le}`pCredAdaptiveAdv_le`,
    {name Credential.pCredAdaptiveAdv_voleAct_le}`…_voleAct_le`,
    {name Credential.pCredAdaptiveAdv_voleAct_le_hiding}`…_le_hiding`,
    {name Credential.pCredAdaptiveAdv_voleAct_u16_le}`…_u16_le`
  * `rule ≠ .individual` (`.joint` or `.retire`); adaptive spend/refund/continue queries across
    continuing chains; any `Binding` (`1 < 2 ^ w` for `_le_hiding`)
  * {badge "proved"}[Discharged] `≤ ∑ b, (zkAdv + hideAdv)`
  * `2 ×` (`≤ 2q` ZK, `2q ×` 1-msg Com)
:::
::::

## Moderation and authenticator layers
%%%
tag := "catalog-moderation"
%%%

All Moderation theorems live in `MoleSpec.Moderation` (see
{ref "moderation"}[The Moderation Protocol]). Here `n` is the number of protocol requests made by
the adversary `A`, `ufAdv`, `eufAdv`, and `collAdv` abbreviate `auth.ufAdv`, `auth.eufAdv`, and
`auth.collAdv` applied to `D.reduction A`, and `orig` abbreviates
`origin = true ∨ Function.Injective D.keyOf`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Required `Fixes` / hypotheses
  * Bound & status
  * Auth queries
*
  * `S5` (single-use nf)
  * {name Moderation.S5_game_eq_zero}`S5_game_eq_zero`
  * None (honest Moderators; any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * Spend-ctx auth
  * {name Moderation.spend_context_game_le}`spend_context_game_le`,
    {name Moderation.spend_context_exact_game_le}`…_exact_game_le`
  * Uncorrupted `D.keyOf pr.origin` (+ `orig` for exact)
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S7` (tag-exact)
  * {name Moderation.S7_game_le}`S7_game_le`,
    {name Moderation.S7_exact_game_le}`S7_exact_game_le`
  * Uncorrupted `D.keyOf q.rp` (+ `orig` for exact)
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S7` (payload)
  * {name Moderation.S7_payload_game_le}`S7_payload_game_le`
  * Uncorrupted `D.keyOf q.rp` (`spent` body only)
  * {badge "proved"}[≤ eufAdv]
  * `≤ 2 * n`
*
  * `S8` (no RP replay)
  * {name Moderation.S8_game_eq_zero}`S8_game_eq_zero`,
    {name Moderation.S8_global_game_eq_zero}`S8_global_game_eq_zero`
  * `spendNonce = true` (+ `origin = true` for global; full `Spent`)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S8` (`(ctx, nf)`)
  * {name Moderation.S8_ctx_game_le}`S8_ctx_game_le`,
    {name Moderation.S8_global_ctx_game_le}`S8_global_ctx_game_le`
  * `spendNonce = true` (+ `orig` for global); any RP corruptions
  * {badge "proved"}[≤ collAdv] (known-key)
  * `≤ 2 * n`
*
  * `S8` (nullifier)
  * {name Moderation.S8_nullifier_game_le}`S8_nullifier_game_le`
  * `spendNonce = true`; uncorrupted `D.keyOf q.rp`
  * {badge "proved"}[≤ eufAdv]
  * `≤ 2 * n`
*
  * `S9` (origin, strict)
  * {name Moderation.S9_game_eq_zero}`S9_game_eq_zero`
  * `origin = true`
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S9` (origin, general)
  * {name Moderation.S9_game_le}`S9_game_le`
  * `orig`; uncorrupted keys
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10` (one-update)
  * {name Moderation.S10_game_le}`S10_game_le`
  * `zeroDefault = true`, `oneUpdate = true`; uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10` (nonce path)
  * {name Moderation.S10_game_nonce_le}`S10_game_nonce_le`
  * `zeroDefault`, `spendNonce`, `orig`; uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10` (exact origin)
  * {name Moderation.S10_exact_game_le}`S10_exact_game_le`
  * `zeroDefault`, `orig`, (`oneUpdate ∨ spendNonce`); uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * Strict revocation
  * {name Moderation.strict_revocation_game_le}`strict_revocation_game_le`,
    {name Moderation.strict_revocation_any_rp_game_le}`…_any_rp_game_le`,
    {name Moderation.max_revocation_game_le}`max_revocation_game_le`
  * `zeroDefault`, `spendNonce`, `orig`; explicit grant; uncorrupted key (`origin = true` or
    `D.keyOf g.rp ∉ a.corrupted` for `_any_rp`)
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10b` (refund auth)
  * {name Moderation.S10b_game_le}`S10b_game_le`,
    {name Moderation.S10b_exact_game_le}`S10b_exact_game_le`
  * Uncorrupted `D.keyOf u.presentation.origin` (+ `orig` for exact)
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * Single update
  * {name Moderation.multiple_updates_game_eq_zero}`multiple_updates_game_eq_zero`
  * `oneUpdate = true` (any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `u16` update cap
  * {name Moderation.refund_cap_game_eq_zero}`refund_cap_game_eq_zero`
  * None (`amount ≤ spend + maxTopUp`; plus
    {name Moderation.Deployment.CapOk.exists_update_le}`exists_update_le`,
    {name Moderation.Deployment.CapOk.exists_update_le_of_noTopUp}`…_of_noTopUp`)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `u16` credited cap
  * {name Moderation.credited_cap_game_eq_zero}`credited_cap_game_eq_zero`
  * `oneUpdate = true` (any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `u16` cap (nonce)
  * {name Moderation.credited_cap_nonce_game_le}`credited_cap_nonce_game_le`
  * `zeroDefault`, `spendNonce`, `orig`; uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * Refund conservation
  * {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`,
    {name Moderation.refund_conservation_noTopUp_game_eq_zero}`…_noTopUp_game_eq_zero`
  * `oneUpdate = true` (`∑ (spend + maxTopUp)`, or `∑ spend` with `NoTopUp` conjunct)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * Per-Mod conservation
  * {name Moderation.mod_refund_conservation_game_eq_zero}`mod_refund_conservation_…`,
    {name Moderation.mod_refund_conservation_noTopUp_game_eq_zero}`…_noTopUp_game_eq_zero`
  * `oneUpdate = true` (per Moderator `m`; `ModNoTopUp` conjunct for `≤ modSpent`)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S10` (single-key wire)
  * {name Moderation.WireCodec.S10_macTagged_le_vqForge}`S10_macTagged_le_vqForge`,
    {name Moderation.WireCodec.S10_sigAsym_le_sufCma}`S10_sigAsym_le_sufCma`
  * {name Moderation.WireCodec}`WireCodec`; i.i.d. `Fin N`; `zeroDefault`, `oneUpdate`
  * {badge "proved"}[Discharged] `N ×` / `2N ×`
  * `≤ 2n` / `≤ 2(2n)`
*
  * 3-way splits (13)
  * {name Moderation.S7_game_split}`S7_game_split`,
    {name Moderation.S10_game_split}`S10_game_split`,
    + 11 `*_game_split`
  * Same `Fixes` as each `ufAdv` bound
  * {badge "proved"}[3-way split]
  * `≤ 2 * n`
*
  * Temporal traces (10)
  * {name Moderation.S7_trace_le}`S7_trace_le`,
    {name Moderation.S7_payload_trace_le}`S7_payload_trace_le`,
    {name Moderation.S9_trace_le}`S9_trace_le`,
    {name Moderation.S10_trace_le}`S10_trace_le`,
    {name Moderation.strict_revocation_trace_le}`…_revocation_trace_le`, + 5
  * Strict `AllPrec`; earlier-only `KeyLeaked`; per-update `S10`/revoc.; matching `Fixes`
    (`zeroDefault` alone for `S10_trace_le`)
  * {badge "proved"}[≤ ufAdv] (`eufAdv` for payload)
  * `≤ 2 * n`
*
  * Generic `*_deployed` (13)
  * {name Moderation.S7_deployed}`S7_deployed`, {name Moderation.S8_deployed}`S8_deployed`,
    {name Moderation.S10_deployed}`S10_deployed`, + 10
  * `Injective enc` (except `S8_deployed`); same `Fixes` as base
  * {badge "proved"}[≤ base adv] (`0` for `S8`)
  * `≤ 2 * n`
*
  * Opaque receipts
  * {name Moderation.WireCodec.opaque_ufAdv_le}`opaque_ufAdv_le`,
    {name Moderation.WireCodec.S10_opaque_macAsciiTagged_le}`S10_opaque_macAsciiTagged_le`, + 7
  * `spendNonce = true`; same `Fixes` as base; `D.reduction A` only (drops `params`)
  * {badge "proved"}[≤ uf + coll]
  * `≤ 2 * n`
*
  * `lookupGenAuth`
  * {name Moderation.WireCodec.S7_lookupGen_eq_zero}`S7_lookupGen_eq_zero`,
    {name Moderation.WireCodec.S10_lookupGen_eq_zero}`S10_lookupGen_eq_zero`,
    {name Moderation.WireCodec.S8_global_ctx_lookupGen_eq_zero}`S8_global_ctx_…_eq_zero`,
    {name Moderation.exampleCodec_S8_global_ctx_lookupGen_eq_zero}`exampleCodec_…_eq_zero`
  * Fresh `< 2 * n` (for `S8_global_ctx`; `2 * n ≤ 2 ^ 256` on `Octets 32`);
    `zeroDefault` + `oneUpdate` (`S10`); `spendNonce` + `orig` (`S8_global_ctx`)
  * {badge "zero"}[Pr = 0]
  * any / `≤ 2 * n`
*
  * `presentation_binding` (additive)
  * {name Moderation.pres_nf_single_use_eq_zero}`pres_nf_single_use_eq_zero`,
    {name Moderation.pres_deliver_bound_le}`pres_deliver_bound_le`,
    {name Moderation.pres_deliver_bound_exact_le}`…_exact_le`,
    {name Moderation.pres_deliver_bound_macPresAsciiTagged_vqForge_le}`…_vqForge_le`,
    {name Moderation.WireCodec.S7_macPresAsciiTagged_le}`S7_macPresAsciiTagged_le`,
    {name Moderation.pres_honest_accept_eq_one}`pres_honest_accept_eq_one`
  * `checkPb = true` (`_deliver_bound*`); `origin ∨ Injective keyOf` (`_exact_le`);
    `presAsciiTaggedEnc` (`receiptMacInput`); `Complete` (honest trace)
  * {badge "zero"}[0] / {badge "proved"}[≤ euf / N·vq]
  * `≤ 2 * n` (`N ×` for `vqForge`; `≤ 3` honest)
*
  * Wide balance (`1..64` bits, `U32` wire)
  * {name Moderation.finalizeBalanceW_eq_some_iff}`finalizeBalanceW_eq_some_iff`,
    {name Moderation.S5_wide_eq_zero}`S5_wide_eq_zero`,
    {name Moderation.S7_wide_le}`S7_wide_le`,
    {name Moderation.S10_wide_le}`S10_wide_le`,
    {name Moderation.refund_conservation_wide_eq_zero}`refund_conservation_wide_eq_zero`,
    {name Moderation.WireCodec.toWireW_injective}`toWireW_injective`,
    {name Moderation.CapOk_iff_CapOkW_16}`CapOk_iff_CapOkW_16`
  * Additive `ValidBalanceWidth w` (`1 ≤ w ≤ 64`), `Deploy.U32` wire amounts, explicit
    `t' + r < 2 ^ w` overflow guard; existing `Msg` / `WireMsg` untouched
  * {badge "zero"}[0] / {badge "proved"}[≤ uf / euf]
  * `≤ 2 * n`
:::
::::

## Three-layer composition
%%%
tag := "catalog-composed"
%%%

All composed theorems live in `MoleSpec.Composed` (see {ref "composed"}[Three-Layer Composition]).
Here `N` is the number of honest Anchors, `M` is the number of Moderators, `q` is the adversary's
query budget (with `q₁`, `q₂` for `prepare` and `spend` in `e2ePrivGame`), `R_max` abbreviates
`max 2 cfg.maxRps`, `all₄` abbreviates `zeroDefault = true`, `oneUpdate = true`,
`spendNonce = true`, and `cfg.OriginBound`, and `ε₃` abbreviates
`ihatOneMoreAdv + actConservationAdv + auth.ufAdv` at a fixed Moderator `m`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * `S1`, `S2` (joint)
  * {name Composed.e2e_S1}`e2e_S1`, {name Composed.e2e_S2}`e2e_S2`,
    {name Composed.e2e_S1_any}`e2e_S1_any`, {name Composed.e2e_S2_any}`e2e_S2_any`
  * `jointGame`; `PolicyHonest` conjunct; `g = 0` / `L * g < #red`
  * {badge "proved"}[Discharged] `≤ (∑) ihatOneMoreAdv`
  * `q` IHAT (`M ×` for `_any`)
*
  * `S4` (joint)
  * {name Composed.e2e_S4}`e2e_S4`, {name Composed.e2e_S4_any}`…_any`,
    {name Composed.e2e_S4_presented}`…_presented`,
    {name Composed.e2e_S4_presented_any}`…_presented_any`,
    {name Composed.e2e_S4_zero_init}`…_zero_init`
  * `jointGame`; `oneUpdate = true` (`initBal m = 0` for `_zero_init`)
  * {badge "proved"}[Discharged] `≤ (∑) actConservationAdv`
  * `2 * q` ACT (`M ×` for `_any`)
*
  * `U16` rate limit
  * {name Composed.e2e_rate_limit_u16}`e2e_rate_limit_u16`,
    {name Composed.e2e_rate_limit_u16_of_policy}`…_of_policy`,
    {name Composed.e2e_rate_limit_u16_of_policy_injective}`…_of_policy_injective`,
    {name Composed.e2e_rate_limit_u16_role_split}`…_role_split`,
    {name Composed.e2e_rate_limit_u16_split}`…_split`
  * `jointGame`; `all₄`; cap includes `+ corruptPresentedTopUp`
  * {badge "proved"}[Discharged] `≤ ε₃` (or 2-/3-way split)
  * `q` IHAT, `2q` ACT, `R_max * q` Auth
*
  * `U16` limit (no top-up / variants)
  * {name Composed.e2e_rate_limit_u16_noTopUp}`…_noTopUp`,
    {name Composed.e2e_rate_limit_u16_of_modNoTopUp}`…_of_modNoTopUp`,
    {name Composed.e2e_rate_limit_u16_all_honest_rps}`…_all_honest_rps`,
    {name Composed.e2e_rate_limit_u16_no_refunds}`…_no_refunds`,
    {name Composed.e2e_rate_limit_u16_no_refunds_noTopUp}`…_no_refunds_noTopUp`
  * `jointGame`; `all₄` + `maxAllowedTopUp = 0`, `ModNoTopUp`, honest RPs, or zero honest grants
    (`…_no_refunds` keeps `+ corruptPresentedTopUp`; the other four drop it)
  * {badge "proved"}[Discharged] `≤ ε₃`
  * `q` IHAT, `2q` ACT, `R_max * q` Auth
*
  * `U16` limit (any Mod)
  * {name Composed.e2e_rate_limit_u16_any}`e2e_rate_limit_u16_any`
  * `jointGame`; `all₄`; any `m : Fin M`
  * {badge "proved"}[Discharged] `≤ ∑(ihat + act) + ufAdv`
  * `M ×` IHAT/ACT, `1 ×` Auth
*
  * Binary rate limit
  * {name Composed.e2e_rate_limit_binary}`e2e_rate_limit_binary`,
    {name Composed.e2e_rate_limit_binary_noTopUp}`…_noTopUp`
  * `jointGame`; `all₄`; `initBal = Standing.ok.toBalance`; honest grants `≤ 1` (keeps
    `+ corruptPresentedTopUp` unless `_noTopUp`, which sets `maxAllowedTopUp = 0`)
  * {badge "proved"}[Discharged] `≤ ε₃`
  * `q` IHAT, `2q` ACT, `R_max * q` Auth
*
  * `U16` limit (VOLE)
  * {name Composed.e2e_rate_limit_u16_vole}`e2e_rate_limit_u16_vole`
  * `jointGame`; `all₄`; `voleAct 16 .full P`; `q`-bounded `A`
  * {badge "proved"}[Discharged] 4 IHAT + 4 ACT + `ufAdv`
  * `N ×` sig (`q`), `≤ q` ext, `2q × ksOne`, `2q` sig, `R_max * q` Auth
*
  * `S3a`, `S3b` (live-key)
  * {name Composed.e2e_S3a}`e2e_S3a`, {name Composed.e2e_S3b}`e2e_S3b`,
    {name Composed.e2e_S3a_ideal}`…_S3a_ideal`, {name Composed.e2e_S3b_ideal}`…_S3b_ideal`
  * `bindingExp`; 3-phase `ComposedBinder` (`Injective bind` for `_ideal`)
  * {badge "proved"}[Discharged] `≤ E[malleate + cr]` (or `E[malleate]`)
  * Oracle-free `bindingRedAt`; `snap` advice
*
  * `S5` (3-layer nf)
  * {name Composed.e2e_S5}`e2e_S5`
  * `jointGame`; none (oracle-enforced ledgers)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * Spend ctx, `S7`
  * {name Composed.e2e_spend_context}`e2e_spend_context`,
    {name Composed.e2e_spend_context_exact}`…_exact`,
    {name Composed.e2e_S7}`e2e_S7`, {name Composed.e2e_S7_cred}`e2e_S7_cred`,
    {name Composed.e2e_S7_origin}`e2e_S7_origin`,
    {name Composed.e2e_S7_split}`…_S7_split`,
    {name Composed.e2e_S7_origin_split}`…_origin_split`
  * `jointGame`; `OriginBound` for `_exact`, `_origin*`
  * {badge "proved"}[Discharged] `≤ ufAdv` (or 3-way)
  * `R_max * q` Auth
*
  * `S7` (payload)
  * {name Composed.e2e_S7_payload}`e2e_S7_payload`
  * `jointGame`; `spent` body only
  * {badge "proved"}[Discharged] `≤ eufAdv`
  * `R_max * q` Auth
*
  * `S8` (body / global / nf)
  * {name Composed.e2e_S8}`e2e_S8`, {name Composed.e2e_S8_global}`e2e_S8_global`,
    {name Composed.e2e_S8_nullifier}`e2e_S8_nullifier`
  * `jointGame`; `spendNonce = true` (+ `origin` for `_global`)
  * {badge "zero"}[Pr = 0] / {badge "proved"}[≤ eufAdv]
  * Uncond. / `R_max * q` Auth
*
  * `S8` (`(ctx, nf)`)
  * {name Composed.e2e_S8_ctx}`e2e_S8_ctx`,
    {name Composed.e2e_S8_global_ctx}`e2e_S8_global_ctx`
  * `jointGame`; `spendNonce` (+ `OriginBound` for global)
  * {badge "proved"}[≤ collAdv] (known-key)
  * `R_max * q` Auth
*
  * `S9` (origin)
  * {name Composed.e2e_S9_eq_zero}`e2e_S9_eq_zero`, {name Composed.e2e_S9}`e2e_S9`,
    {name Composed.e2e_S9_split}`e2e_S9_split`
  * `jointGame`; `origin = true` / `OriginBound`
  * {badge "zero"}[Pr = 0] / {badge "proved"}[≤ ufAdv]
  * Uncond. / `R_max * q` Auth
*
  * `S10` (refund / revoke)
  * {name Composed.e2e_S10}`e2e_S10`, {name Composed.e2e_S10_nonce}`e2e_S10_nonce`,
    {name Composed.e2e_S10_exact}`…_exact`,
    {name Composed.e2e_S10_split}`…_split`, {name Composed.e2e_S10_nonce_split}`…_nonce_split`,
    {name Composed.e2e_S10_revoke}`e2e_S10_revoke`,
    {name Composed.e2e_S10_revoke_all_zero}`…_revoke_all_zero`
  * `jointGame`; `zeroDefault` plus: `oneUpdate` (`S10`, `_split`), `spendNonce` + `OriginBound`
    (`_nonce*`, `_revoke`), `OriginBound` + (`oneUpdate` ∨ `spendNonce`) (`_exact`), or nothing
    (`_all_zero`)
  * {badge "proved"}[Discharged] `≤ ufAdv` (or 3-way)
  * `R_max * q` Auth
*
  * `S10b` (ungranted)
  * {name Composed.e2e_S10b}`e2e_S10b`, {name Composed.e2e_S10b_exact}`…_exact`,
    {name Composed.e2e_S10b_split}`…_split`
  * `jointGame`; no `Fixes` for `S10b`/`_split`, `OriginBound` for `_exact` (uncorrupted key)
  * {badge "proved"}[Discharged] `≤ ufAdv` (or 3-way)
  * `R_max * q` Auth
*
  * `S6` (revocation)
  * {name Composed.e2e_S6_mod}`e2e_S6_mod`, {name Composed.e2e_S6_mod_any}`…_mod_any`,
    {name Composed.e2e_S6}`e2e_S6`, {name Composed.e2e_S6_any}`e2e_S6_any`,
    {name Composed.e2e_S6_cover}`e2e_S6_cover`, {name Composed.e2e_S6_cover_any}`…_cover_any`
  * `revGame`; `PublicNullifier`; `act.Correct` for RP variants (no `Fixes`)
  * {badge "proved"}[Discharged] `≤ (∑) zeroForge` / `forge` (`+ ufAdv`)
  * `q` ACT (`M ×` for `_any`), `R_max * q` Auth (`0` for `_mod*`)
*
  * `revGame` HTTP (9)
  * {name Composed.e2e_rev_S5}`e2e_rev_S5`, {name Composed.e2e_rev_S7}`…_S7`,
    {name Composed.e2e_rev_S7_origin}`…_S7_origin`, {name Composed.e2e_rev_S8}`…_S8`,
    {name Composed.e2e_rev_S8_global_ctx}`…_S8_global_ctx`, {name Composed.e2e_rev_S9}`…_S9`,
    {name Composed.e2e_rev_S10}`…_S10`, {name Composed.e2e_rev_S10_nonce}`…_S10_nonce`,
    {name Composed.e2e_rev_S10b}`…_S10b`
  * `revGame`; `act.Correct`, `PublicNullifier`, matching `Fixes` (`mod.updates` log)
  * {badge "zero"}[0] / {badge "proved"}[≤ uf / coll]
  * Uncond. / `R_max * q` Auth
*
  * `S6` (VOLE-ACT)
  * {name Composed.e2e_S6_voleAct}`e2e_S6_voleAct`
  * `revGame`; `voleAct 16 .full P`; `PublicNullifier`; `sig.Correct`; `nizk.Complete`;
    `q`-bounded `A`
  * {badge "proved"}[Discharged] 4 ACT + `ufAdv`
  * `q × ksOne`, `q` sig, `R_max * q` Auth
*
  * `P_CRED` (composed)
  * {name Composed.e2e_P_CRED}`e2e_P_CRED`
  * `e2ePrivGame`; `rule ≠ .individual`; fixed `bEnd`
  * {badge "proved"}[Discharged] `≤ actSimAdv(F) + actSimAdv(T)`
  * `q₁ + q₂` per `lrAdv` branch
*
  * `P_*` (dynamic)
  * {name Composed.e2e_unlinkability_dynamic}`e2e_unlinkability_dynamic`,
    {name Composed.e2e_unlinkability_dynamic_of_forall}`…_of_forall`,
    {name Composed.e2e_unlinkability_bits}`…_bits`,
    {name Composed.e2e_P_GRANT_dynamic}`e2e_P_GRANT_dynamic`,
    {name Composed.e2e_P_CROSS_dynamic}`e2e_P_CROSS_dynamic`,
    {name Composed.e2e_P_MULTI_dynamic}`e2e_P_MULTI_dynamic`,
    {name Composed.e2e_unlinkability_le_two_mul_of_class}`…_le_two_mul_of_class`,
    {name Composed.e2e_unlinkability_le_two_mul}`…_le_two_mul`
  * `e2ePrivGame`; `E2EPrivAdversary`; `rule ≠ .individual` (`Adm` closed under `lrAdv` for
    `_of_class`; unbounded `hCred` for `_le_two_mul`)
  * {badge "proved"}[Discharged] `≤ 2·E[ihatSimAdv] + 2·actSimAdvMax`
  * `snap` advice; `q₁ + q₂` ACT
*
  * `P_*` (static `Seq`)
  * {name Composed.e2e_unlinkability}`e2e_unlinkability`,
    {name Composed.e2e_unlinkability_add}`…_add`,
    {name Composed.e2e_unlinkability_seq_bits}`…_seq_bits`,
    {name Composed.e2e_P_GRANT}`e2e_P_GRANT`,
    {name Composed.e2e_P_CROSS}`e2e_P_CROSS`,
    {name Composed.e2e_P_MULTI}`e2e_P_MULTI`
  * `e2ePrivGame`; static `SeqPrivAdversary` (`IssueReq`s fixed before `Sc.setup`);
    `rule ≠ .individual`
  * {badge "proved"}[Discharged] `≤ 2·ihatSimAdv + 2·actSimAdvMax` (or sum)
  * Uniform; `q` ACT
*
  * Wide balance (`1..64` bits, `U32` wire)
  * {name Composed.voleAct_finalizeUpdate_matches_finalizeBalanceW}`voleAct_finalizeUpdate_matches_…`,
    {name Composed.e2e_wide_S5}`e2e_wide_S5`,
    {name Composed.e2e_wide_S7}`e2e_wide_S7`,
    {name Composed.e2e_wide_S10}`e2e_wide_S10`,
    {name Composed.e2e_wide_refund_cap}`e2e_wide_refund_cap`,
    {name Composed.e2e_rate_limit_wide}`e2e_rate_limit_wide`,
    {name Composed.e2e_rate_limit_wide_noTopUp}`…_noTopUp`,
    {name Composed.e2e_rate_limit_wide_16}`…_16`
  * Additive `ConfigW` / `jointGameW` (`ValidBalanceWidth w`, `1 ≤ w ≤ 64`, `Deploy.U32` wire
    amounts, `t' + r < 2 ^ w` overflow guard); existing `Config` untouched
  * {badge "proved"}[Discharged] `≤ ε₃` (wide) / {badge "zero"}[0]
  * `q` IHAT, `2q` ACT, `R_max * q` Auth
:::
::::

## Request binding (Mode 1: MOLE-only)
%%%
tag := "catalog-request-binding-m1"
%%%

All Mode 1 theorems live in `MoleSpec.RequestBinding.MoleOnly` (see
{ref "reqbind-m1-rfc9421"}[Request Binding]). Here `q` is the adversary's query budget, `N` is the
number of Anchors in `ihatReqGame`, and `n` is the number of Moderators in `*_multi` (or the
security parameter in `*_keyed` and `HashCR` bridges).

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * RFC 9421 & `;body`
  * {name MoleOnly.eq_or_body_coll_of_sigBase_eq}`eq_or_body_coll_…`,
    {name MoleOnly.wrapBody_zero_circularity}`wrapBody_zero_circ…`,
    {name MoleOnly.extractAny_wrapHeader}`extractAny_wrapHeader`,
    {name MoleOnly.extractAny_wrapBody}`extractAny_wrapBody`,
    {name MoleOnly.SignatureBase.encodeBits_injective}`encodeBits_injective`,
    {name MoleOnly.SignatureBase.formatRfc9421_inj_on_valid}`formatRfc9421_inj_on_valid`,
    {name MoleOnly.sigBase_validRfc9421}`sigBase_validRfc9421`
  * `FullyCovered` / `BodyWellFormed` / `hcap` (`maxBodyBytes = none` for `wrapBody_zero_…`);
    `ValidRfc9421` for `formatRfc9421` (LF-free values/params, `ComponentId.Valid`, `MatchesId`)
  * {badge "proved"}[exact / inj]
  * Deterministic
*
  * 1a fast path & replay
  * {name MoleOnly.fastPath_equiv}`fastPath_equiv`,
    {name MoleOnly.ihatWire_fastPath_equiv}`ihatWire_fastPath_equiv`,
    {name MoleOnly.failedVerify_preserves_nullifiers_pr}`failedVerify_…_pr`,
    {name MoleOnly.moleOnly_ihat_single_use_pr}`…_ihat_single_use_pr`
  * `order ≠ .polluting` (sequential/atomic, uniform `Option` reject)
  * {badge "zero"}[eq / Pr = 0]
  * Unconditional
*
  * 1a `S1` / `S2` (IHAT)
  * {name MoleOnly.moleOnly_ihat_S1}`moleOnly_ihat_S1`,
    {name MoleOnly.moleOnly_ihat_S2}`…_S2`,
    {name MoleOnly.moleOnly_ihat_wire_S1}`…_wire_S1`,
    {name MoleOnly.moleOnly_ihat_wire_S2}`…_wire_S2`,
    {name MoleOnly.moleOnly_ihat_S1_discharge}`…_S1_discharge`,
    {name MoleOnly.moleOnly_ihat_S2_discharge}`…_S2_discharge`
  * `order ≠ .polluting`; fixed `orig`, `WellFormed` policy, static honest Anchors
  * {badge "proved"}[Discharged] `N·euf + tag + bind + ext`
  * `≤ q` sig, `≤ q` proofs (`N ×`)
*
  * 1a `reqBind` (IHAT)
  * {name MoleOnly.moleOnly_ihat_reqBind}`moleOnly_ihat_reqBind`,
    {name MoleOnly.moleOnly_ihat_reqBind_body_strict}`…_body_strict`,
    {name MoleOnly.moleOnly_ihat_reqBind_origin_ctxRed}`…_origin_ctxRed`,
    {name MoleOnly.moleOnly_ihat_reqBind_wire}`…_wire`,
    {name MoleOnly.moleOnly_ihat_reqBind_discharge}`…_discharge`,
    {name MoleOnly.moleOnly_ihat_reqBind_keyed}`…_keyed`
  * `hfc` / `hsbb` / `hcd` / `hauth`; `hwrap` (`_wire`); `_keyed` is `sigBase`-only, unkeyed
    `bodyHash`
  * {badge "proved"}[Discharged] 7 terms (fixed `d`)
  * `1` q each (`ext`, `zk`, `prf`)
*
  * 1a unlink (IHAT)
  * {name MoleOnly.moleOnly_ihat_unlink}`moleOnly_ihat_unlink`,
    {name MoleOnly.moleOnly_ihat_unlink_grant}`…_grant`,
    {name MoleOnly.moleOnly_ihat_unlink_multishow}`…_multishow`,
    {name MoleOnly.moleOnly_ihat_unlink_cross}`…_cross`,
    {name MoleOnly.moleOnly_ihat_unlink_wire}`…_wire`,
    {name MoleOnly.moleOnly_ihat_unlink_discharge}`…_discharge`
  * Static `Schedule`; `2 ≤ v` & inj. index (`_multishow`); `B.red` sep. (`_cross`)
  * {badge "proved"}[Discharged] `2 · max primCost`
  * Upstream `Endorsement`
*
  * 1b `S5` (single-use)
  * {name MoleOnly.moleOnly_act_S5}`moleOnly_act_S5`,
    {name MoleOnly.moleOnly_act_S5_multi}`…_S5_multi`,
    {name MoleOnly.spend_failedVerify_preserves_nullifiers}`spend_failedVerify_…`
  * All `SpendSignMode`s
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * 1b `S4` / `H2` (ACT)
  * {name MoleOnly.moleOnly_act_S4}`moleOnly_act_S4`,
    {name MoleOnly.moleOnly_act_S4_u16}`…_u16`,
    {name MoleOnly.moleOnly_act_S4_binary}`…_binary`,
    {name MoleOnly.moleOnly_act_S4_multi}`…_multi`,
    {name MoleOnly.moleOnly_act_H2}`…_H2`,
    {name MoleOnly.moleOnly_act_S4_voleAct}`…_S4_voleAct`,
    {name MoleOnly.moleOnly_act_S4_voleAct_ksOne}`…_ksOne`,
    {name MoleOnly.moleOnly_act_H2_voleAct}`…_H2_voleAct`
  * All modes; `1 < 2 ^ w` (`S4` VOLE), `extSetup`, `q`-bounded `A` (`_ksOne`); `H2` needs no
    `bind`
  * {badge "proved"}[Discharged] `crs + ks + sig (+ bind)` (`2q·ksOne` for `_ksOne`)
  * `≤ 2q` (`2×` loose); `2q ×` `ksOne`; `∑` over `n`
*
  * 1b `S6` (revocation)
  * {name MoleOnly.moleOnly_act_S6}`moleOnly_act_S6`,
    {name MoleOnly.moleOnly_act_S6_cover}`…_cover`,
    {name MoleOnly.moleOnly_act_S6_all}`…_all`,
    {name MoleOnly.moleOnly_act_S6_multi}`…_multi`,
    {name MoleOnly.moleOnly_act_S6_voleAct_ksOne}`…_voleAct_ksOne`,
    {name MoleOnly.moleOnly_act_S6_voleAct_u16}`…_voleAct_u16`,
    {name MoleOnly.revoked_client_cannot_spendSign}`revoked_client_…`
  * `.honest`, `PublicNullifier`; `parseNf` agrees with `nullifier` (`_all`); `P.sig.Correct`
    (VOLE); `1 < 2 ^ w`, `q`-bounded `A` (`_ksOne`); `revoked_…`: all modes, `1 ≤ s`
  * {badge "proved"}[Discharged] `crs + ks + sig + bind` (`q·ksOne` for `_ksOne`;
    `= pure (none, st)` for `revoked_…`)
  * `≤ q` sig/proofs; `q ×` `ksOne`; `∑` over `n`
*
  * 1b `reqBind` (ACT)
  * {name MoleOnly.moleOnly_act_reqBind}`moleOnly_act_reqBind`,
    {name MoleOnly.moleOnly_act_reqBind_body_strict}`…_body_strict`,
    {name MoleOnly.moleOnly_act_reqBind_amount}`…_amount`,
    {name MoleOnly.moleOnly_act_reqBind_wire}`…_wire`,
    {name MoleOnly.moleOnly_act_reqBind_multi}`…_multi`,
    {name MoleOnly.moleOnly_act_reqBind_keyed}`…_keyed`
  * All modes (abstract); `hfc` / `hsbb` / `hcd` / `hauth`; `_keyed` in `ℝ≥0`, `sigBase`-only
  * {badge "proved"}[Reduced] `actBind + 2 coll` (`_amount`: 0 coll; `_keyed`: 1 coll)
  * `≤ q` (`_wire`, `_multi`); `∑` over `n` (`_multi`)
*
  * 1b `reqBind` (VOLE)
  * {name MoleOnly.actBindAdv_voleAct_le_hiding}`actBindAdv_…_hiding`,
    {name MoleOnly.moleOnly_act_reqBind_voleAct}`…_reqBind_voleAct`,
    {name MoleOnly.moleOnly_act_reqBind_voleAct_u16}`…_voleAct_u16`,
    {name MoleOnly.moleOnly_act_reqBind_body_voleAct}`…_body_voleAct`,
    {name MoleOnly.moleOnly_act_reqBind_amount_voleAct}`…_amount_voleAct`
  * `.honest`, `1 < 2 ^ w`, `P.sig.Correct`, joint-CRS `hse`, `q`-bounded `A`; `hfc` (`_voleAct`,
    `_u16`), `hcd` (`_body_voleAct`)
  * {badge "proved"}[Discharged] `zk + se + euf + bind₀ + q·(hide + bind₁)` (`+ 2 coll`; `0 coll`
    for `actBindAdv_…`, `_amount_voleAct`)
  * `≤ q` zk/se/sig; `≤ 1` hide
*
  * 1b `reqBind` (`com'`, weak SE)
  * {name MoleOnly.moleOnly_act_reqBind_com}`…_reqBind_com`,
    {name MoleOnly.actBindComAdv_voleAct_le_hiding_noteQueries}`actBindComAdv_…_noteQueries`,
    {name MoleOnly.moleOnly_act_reqBind_com_voleAct}`…_reqBind_com_voleAct`,
    {name MoleOnly.moleOnly_act_reqBind_com_voleAct_u16}`…_com_voleAct_u16`,
    {name MoleOnly.moleOnly_act_reqBind_comOnly_voleAct}`…_comOnly_voleAct`
  * `.honest`, `voleActPresCom` (`com'`), existing fresh-statement (weak) `crsSimExtractAdv`;
    tightened `qNote` factor in `_noteQueries`
  * {badge "proved"}[Discharged] `zk + weakSE + euf + bind₀ + qNote·(hide + bind₁) (+ 2 coll)`
  * `≤ q` zk/se/sig; `≤ 1` hide
*
  * 1b `reqBind` (full `pres`, strong SE)
  * {name MoleOnly.moleOnly_act_reqBind_pres}`…_reqBind_pres`,
    {name MoleOnly.actBindPresAdv_voleAct_le_hiding}`actBindPresAdv_…_hiding`,
    {name MoleOnly.moleOnly_act_reqBind_pres_voleAct}`…_reqBind_pres_voleAct`,
    {name MoleOnly.moleOnly_act_reqBind_pres_voleAct_u16}`…_pres_voleAct_u16`,
    {name MoleOnly.moleOnly_act_reqBind_presOnly_voleAct}`…_presOnly_voleAct`
  * `.honest`, covers `e.pres ≠ a.pres` (including `π`); explicit
    {name MoleOnly.strongCrsSimExtractAdv}`strongCrsSimExtractAdv` (Fiat-Shamir VOLEitH bridge open,
    item 5)
  * {badge "proved"}[Discharged] `zk + strongSE + euf + bind₀ + q·(hide + bind₁) (+ 2 coll)`
  * `≤ q` zk/se/sig; `≤ 1` hide
*
  * 1b interleaved `.honest`
  * {name MoleOnly.moleOnly_act_interleaved_S5}`…_interleaved_S5`,
    {name MoleOnly.moleOnly_act_interleaved_S4}`…_S4`,
    {name MoleOnly.moleOnly_act_interleaved_H2}`…_H2`,
    {name MoleOnly.moleOnly_act_interleaved_reqBind_com_voleAct}`…_reqBind_com_voleAct`,
    {name MoleOnly.moleOnly_act_interleaved_reqBind_pres_voleAct}`…_reqBind_pres_voleAct`
  * Arbitrary interleaving of `spendSign`, `submit`, honest-output `refund`, and `finalize`
    (lifts terminal-per-slot restriction); weak SE for `com'`, strong SE for full `pres`
  * {badge "proved"}[Discharged] `S5`/`S4`/`H2` + weak-SE `com'` / strong-SE `pres`
  * `≤ 2q` cons; `≤ q` zk/se/sig; `≤ 1` hide
*
  * 1b unlink (ACT)
  * {name MoleOnly.moleOnly_act_unlink}`moleOnly_act_unlink`,
    {name MoleOnly.moleOnly_act_unlink_voleAct_hiding}`…_voleAct_hiding`,
    {name MoleOnly.moleOnly_act_unlink_voleAct_u16}`…_voleAct_u16`,
    {name MoleOnly.moleOnly_act_unlink_distinct}`…_distinct`,
    {name MoleOnly.moleOnly_act_unlink_distinct_voleAct}`…_distinct_voleAct`
  * `rule ≠ .individual` (shared req); `1 < 2 ^ w`, `q`-bounded `A` (`_hiding`); `.retire` &
    shared `(pk, ctx, s)` (`_distinct`)
  * {badge "proved"}[Discharged] `≤ ∑ b, (zk + hide)` (`2q·hide₁` for `_hiding`)
  * `2 ×` (`≤ 2q` ZK, `2q ×` 1-msg Com); `≤ 8q` (`_distinct`)
*
  * Honest traces
  * {name MoleOnly.Witness.honest_spend_100_to_75_eq_one}`honest_spend_100_to_75…`,
    {name MoleOnly.Witness.honest_spend_wire_eq_one}`honest_spend_wire…`,
    {name MoleOnly.Witness.honest_ihat_req_eq_one}`honest_ihat_req…`,
    {name MoleOnly.Witness.honest_ihat_wire_eq_one}`honest_ihat_wire…`
  * Both carriers; both modes (ACT); `order ≠ .polluting` (IHAT); `maxBodyBytes = none` (wire)
  * {badge "proved"}[Pr = 1]
  * `2` / `3` / `2` / `2`
*
  * Shared `AppProfile` & `pb` privacy
  * {name Presentation.AppProfile.encode_injective}`encode_injective`,
    {name Presentation.digestCollAdv_twoStage_sameHash_le}`…_twoStage_sameHash_le`,
    {name Presentation.presBind_hiding}`presBind_hiding`,
    {name Presentation.presBind_rom_hiding_le_128}`presBind_rom_hiding_le_128`,
    {name Presentation.rfc9421Profile_rom_hiding_le_128}`rfc9421Profile_…_128`,
    {name Presentation.rfc9421TextProfile_rom_hiding_le_128}`rfc9421TextProfile_…_128`
  * NUL-free label, `blindLen ≥ 16`, inj. `encodeInput`; single fixed `(x₀, x₁)` and `qH`
    post-challenge RO queries (ROM); honest Client & non-colluding RP
  * {badge "proved"}[≤ q·hide / 2qH/2¹²⁸]
  * `q ×` Com / `qH` RO
*
  * 1a/1b opaque `pb` (`PresentationBind`)
  * {name MoleOnly.moleOnly_act_presBind_draft}`…_act_presBind_draft`,
    {name MoleOnly.moleOnly_act_presBind_draft_voleAct}`…_voleAct`,
    {name MoleOnly.moleOnly_act_reqBind_rfc9421_draft}`…_act_reqBind_rfc9421_draft`,
    {name MoleOnly.moleOnly_ihat_presBind_draft16}`…_ihat_presBind_draft16`,
    {name MoleOnly.moleOnly_ihat_rfc9421_bind}`…_ihat_rfc9421_bind`,
    {name MoleOnly.moleOnly_ihat_rfc9421Text_bind}`…_ihat_rfc9421Text_bind`,
    {name MoleOnly.moleOnly_ihat_cross_purpose_bind}`…_cross_purpose_bind`,
    {name MoleOnly.ihatPres_nullifier_indep_pb}`ihatPres_nullifier_indep_pb`
  * `DerivePresentationDigest` / `"MOLE-Endorsement-Presentation-v1"`; tight `1×` `digestCollAdv`
    when sharing `hash`; no `red`-coll term in `_cross_purpose_bind`
  * {badge "proved"}[Discharged] / {badge "zero"}[eq]
  * Same as 1a / 1b
:::
::::

## Request binding (Mode 2: sender authentication)
%%%
tag := "catalog-request-binding"
%%%

All Mode 2 theorems live in `MoleSpec.RequestBinding.Sender` (see
{ref "request-binding"}[Request Binding]). Here `q` is the adversary's query budget and `N` is the
number of honest signers in `signatureAuth`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * Prop. 1 (`Mode.keep`)
  * {name RequestBinding.Sender.binding_keep_id}`binding_keep_id`,
    {name RequestBinding.Sender.binding_keep}`binding_keep`
  * `mode = .keep` (+ `DistinctIds` for `binding_keep`)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * Prop. 1 (`Mode.commit`)
  * {name RequestBinding.Sender.binding_std_sameSalt}`binding_std_sameSalt`,
    {name RequestBinding.Sender.binding_std_euf}`…_euf`,
    {name RequestBinding.Sender.binding_std}`binding_std`,
    {name RequestBinding.Sender.binding_std_id}`…_id`
  * `mode = .commit`; `Consistent` (`_sameSalt`); `DistinctIds` (except `_id`); `hId` on
    `Option SenderId` (except `_sameSalt`; `none` is fallback)
  * {badge "proved"}[Discharged] `≤ euf/uf + bind`
  * `≤ 2q` `msch`; 0-q `bindRed`
*
  * Unauth / two-way mismatch & missing `com`
  * {name RequestBinding.Sender.unauth_rejected_keep}`…_keep`,
    {name RequestBinding.Sender.auth_mismatch_rejected_keep}`auth_mismatch_…_keep`,
    {name RequestBinding.Sender.commit_rejects_missing_com}`commit_rejects_missing_com`,
    {name RequestBinding.Sender.unauth_rejected_of_not_allowUnauth}`…_not_allowUnauth`,
    {name RequestBinding.Sender.no_unauth_accepted_of_not_allowUnauth}`no_unauth_…`,
    {name RequestBinding.Sender.unauth_rejected_bound_context}`…_bound_context`,
    {name RequestBinding.Sender.unauth_rejected_commitOmitUnauth_euf}`…_commitOmitUnauth_euf`,
    {name RequestBinding.Sender.unauth_rejected_commit_euf}`…_commit_euf`,
    {name RequestBinding.Sender.auth_for_unauth_rejected_commit_euf}`auth_for_unauth_…_euf`,
    {name RequestBinding.Sender.auth_mismatch_rejected_commit_euf}`auth_mismatch_…_euf`
  * `keep` / `¬allowUnauth` / `mode ≠ .commit` (`_bound_context`) / `commitOmitUnauth` (`≤ euf`) /
    `commit` (no `DistinctIds`; includes `bind` or `sameSaltBindAdv` for `none` vs. `some id`)
  * {badge "zero"}[0] / {badge "proved"}[≤ euf (+ bind)]
  * Uncond. / `≤ 2q` `msch`
*
  * Malicious-Moderator Prop. 1
  * {name RequestBinding.Sender.malMod_binding_keep}`malMod_binding_keep`,
    {name RequestBinding.Sender.malMod_commit_rejects_missing_com}`…_rejects_missing_com`,
    {name RequestBinding.Sender.malMod_binding_commit}`malMod_binding_commit`,
    {name RequestBinding.Sender.malMod_auth_mismatch_commit}`…_auth_mismatch_commit`,
    {name RequestBinding.Sender.malMod_binding_commit_prf_vqForge}`…_prf_vqForge`,
    {name RequestBinding.Sender.malMod_binding_commit_draft32}`…_draft32`,
    {name RequestBinding.Sender.malMod_binding_commit_hmac32}`…_hmac32`,
    {name RequestBinding.Sender.malMod_binding_commit_hmac32_raw}`…_hmac32_raw`
  * Adversary holds `k` + `forge`; `k_rp` indep. of `k`; `DistinctIds` (except `_id`,
    `_auth_mismatch`); inj. `enc`; `CK = Unit` (`_prf_vqForge`, `_draft32`); `≤ 1` `issue`/nonce
  * {badge "zero"}[0] / {badge "proved"}[≤ PRF + q·vq]
  * `≤ q` PRF, `≤ q` `vqForge` (`q ×`)
*
  * Replay, receipt & `pb`
  * {name RequestBinding.Sender.onceEach_game}`onceEach_game`,
    {name RequestBinding.Sender.receipt_backed_le}`receipt_backed_le`,
    {name RequestBinding.Sender.presBind_matches_eq_zero}`presBind_matches_eq_zero`,
    {name RequestBinding.Sender.pres_bound_le}`pres_bound_le`,
    {name RequestBinding.Sender.bound_and_presBound_commit_euf}`bound_and_presBound_…_euf`,
    {name RequestBinding.Sender.presBound_proj_le}`presBound_proj_le`,
    {name RequestBinding.Sender.platform_sigAgent_bound_le}`platform_sigAgent_bound_le`
  * Any mode (`(nonce, com, sc, pb)`, not `rc`); `checkPresBind = true` for `pres*`; honest
    Moderator for `pres_bound*`
  * {badge "zero"}[0] / {badge "proved"}[≤ euf (+ bind/coll)]
  * Uncond. / `≤ 2q` `msch`
*
  * Prop. 2 (vouching)
  * {name RequestBinding.Sender.vouched_std}`vouched_std`,
    {name RequestBinding.Sender.vouched_std_uf}`…_uf`,
    {name RequestBinding.Sender.vouched_of_coversRequest}`…_coversRequest`,
    {name RequestBinding.Sender.vouched_of_coversRequestDigest}`…_Digest`,
    {name RequestBinding.Sender.vouchedBody_std}`vouchedBody_std`,
    {name RequestBinding.Sender.vouchedBody_of_coversBody}`…_coversBody`,
    {name RequestBinding.Sender.vouchedBody_of_coversBodyDigest}`…_BodyDigest`
  * Any mode; coverage predicate for specialized bounds
  * {badge "proved"}[Discharged] `≤ euf + cover/dg`
  * `≤ q` `sa.scheme`
*
  * Joint Prop. 1 + 2 (+ `pb`)
  * {name RequestBinding.Sender.vouched_keep}`vouched_keep`,
    {name RequestBinding.Sender.vouched_and_bound_std_euf}`…_std_euf`,
    {name RequestBinding.Sender.vouched_and_bound_std}`vouched_and_bound_std`,
    {name RequestBinding.Sender.bound_presBound_and_vouched_std_euf}`bound_presBound_…_euf`,
    {name RequestBinding.Sender.platform_bound_presBound_and_vouched_commit}`platform_…_commit`
  * `DistinctIds`; `keep` or `commit` (`hId` on `Option SenderId`); `checkPresBind = true` (`pb`)
  * {badge "proved"}[Discharged] Prop. 2 (+ Prop. 1)
  * `≤ q` `sa` (+ `≤ 2q` `msch`)
*
  * Prop. 3 (`Mode.keep`)
  * {name RequestBinding.Sender.hiding_keep}`hiding_keep`,
    {name RequestBinding.Sender.hiding_keep_computeCom}`…_computeCom`
  * `mode = .keep` (incl. `some _` vs. `none` in `_computeCom`)
  * {badge "zero"}[Adv = 0]
  * Unconditional
*
  * Prop. 3 (`fresh` / `prf`)
  * {name RequestBinding.Sender.hiding_fresh_eq}`hiding_fresh_eq`,
    {name RequestBinding.Sender.hiding_fresh}`hiding_fresh`,
    {name RequestBinding.Sender.hiding_prf}`hiding_prf`,
    {name RequestBinding.Sender.hiding_prf_finite}`…_finite`,
    {name RequestBinding.Sender.hiding_prf_draft}`…_draft`,
    {name RequestBinding.Sender.hiding_prf_draft_fixed}`…_draft_fixed`,
    {name RequestBinding.Sender.hiding_opt_fresh}`hiding_opt_fresh`,
    {name RequestBinding.Sender.hiding_opt_prf_draft_32}`…_opt_prf_draft_32`,
    {name RequestBinding.Sender.hiding_commit_computeCom_prf_draft}`…_computeCom_prf_draft`,
    {name RequestBinding.Sender.hmacCommitment_hiding_le_prf}`hmacCommitment_hiding_le_prf`,
    {name RequestBinding.Sender.hiding_opt_prf_hmac32}`…_opt_prf_hmac32`,
    {name RequestBinding.Sender.hiding_commit_computeCom_prf_hmac32}`…_computeCom_prf_hmac32`
  * Distinct nonces; `q`-bounded `A`; `hId`, `defaultId` (or `Option SenderId` for `_opt_*` /
    `_computeCom_*`, covering `some id` vs. `none`); `k_rp` indep. of `k`, inj. `enc`, uniform
    `openGen` (`prf*`); uniform finite `Krp` (`_finite`, `_draft_fixed`, `_draft_32`)
  * {badge "proved"}[Discharged] `q·hide` (`fresh`, `=`/`≤`) / `PRF₀ + q·hide + PRF₁`
  * `q ×` 1-msg Com (+ `2 × ≤ q` PRF for `prf*`)
*
  * Instances (4)
  * {name RequestBinding.Sender.vouched_signature}`vouched_signature`,
    {name RequestBinding.Sender.vouched_connection}`vouched_connection`,
    {name RequestBinding.Sender.binding_headersOnly_std}`binding_headersOnly_std`,
    {name RequestBinding.Sender.binding_bearer_std}`binding_bearer_std`
  * `Injective ident` for `binding_*` / `bound_and_vouched_*`
  * {badge "proved"}[Discharged] (Prop. 2: sig/conn only)
  * `N ×` `eufCma` (`≤ q`) / `≤ q`
*
  * Honest traces
  * {name RequestBinding.Sender.honest_spend_keep}`honest_spend_keep`,
    {name RequestBinding.Sender.honest_spend_commit}`…_commit`,
    {name RequestBinding.Sender.honest_unauth_succeeds}`honest_unauth_succeeds`
  * `Complete` (`Consistent` for `_commit` and unauth; `allowUnauth` for unauth; checks `PresBound`)
  * {badge "proved"}[Pr = 1]
  * `≤ 4` / `≤ 4` / `≤ 3`
*
  * Random 32-octet nonces (birthday)
  * {name RequestBinding.Sender.randNonceHidingAdv_le_senderHidingAdv_add_birthday_32}`randNonceHidingAdv_…_32`,
    {name RequestBinding.Sender.hiding_opt_prf_draft_rand32}`hiding_opt_prf_draft_rand32`,
    {name RequestBinding.Sender.hiding_opt_prf_hmac32_rand32}`hiding_opt_prf_hmac32_rand32`,
    {name RequestBinding.Sender.malMod_binding_commit_randNonce_le}`malMod_…_randNonce_le`,
    {name RequestBinding.Sender.malMod_binding_commit_draft32_randNonce}`…_draft32_randNonce`,
    {name RequestBinding.Sender.malMod_binding_commit_hmac32_randNonce}`…_hmac32_randNonce`,
    {name RequestBinding.Sender.malMod_binding_commit_hmac32_raw_randNonce}`…_hmac32_raw_randNonce`
  * Uniform 32-octet nonces (`SenderNonce`); counter-nonce theorems preserved intact
  * {badge "proved"}[Discharged] base bound `+ q(q-1)/2^257`
  * Same as counter-nonce + birthday
:::
::::

# Discharged versus assumed
%%%
tag := "primitive-ledger"
%%%

No theorem in this book assumes a cryptographic primitive is "secure" as a Lean axiom. Instead,
every concrete bound reduces a protocol goal to named primitive experiments. The first table lists
*intermediate* advantages that are already discharged inside `MoleSpec`; the second lists the
*leaf* assumptions where the formal reductions stop.

## Discharged intermediate notions
%%%
tag := "discharged-notions"
%%%

::::scroll
:::table +header (align := left)
*
  * Intermediate notion
  * Discharged by
  * Reduced to
*
  * {name Endorsement.ihatOneMoreAdv}`ihatOneMoreAdv` (+ adaptive `S1`/`S2`)
  * {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`,
    {name Endorsement.adaptive_S1S2_discharge}`adaptive_S1S2_discharge`
  * `N ×` sig EUF-CMA + tag collision + com binding + redeem extraction (factor `1` in `M`)
*
  * {name Endorsement.ihatMalleateAdv}`ihatMalleateAdv`
  * {name Endorsement.malleability_discharge}`malleability_discharge`
  * sim-extract + `uniformTarget` + com hiding + 1-query PRF (`deriveAt`) + 1-query ZK
*
  * {name Endorsement.crAdv}`crAdv`
  * {name Endorsement.crAdv_le}`crAdv_le`
  * Collision of `H.red` (16 B) + same-origin collision of `H.digest` (32 B)
*
  * {name Endorsement.simGap}`simGap`, {name Endorsement.ihatSimAdv}`ihatSimAdv`
  * {name Endorsement.simGap_le}`simGap_le`, {name Endorsement.ihatSimAdv_le}`ihatSimAdv_le`
  * ZK (`proof_hop`) + `u ×` com hiding (`commitment_hop`) + `u` single-key PRFs (`rf_hop`)
*
  * `S.scheme` wire-level bridge
  * {name Endorsement.bindingTrace_scheme_advantage_le}`bindingTrace_scheme_advantage_le`,
    {name Endorsement.realView_scheme_advantage_le}`realView_scheme_advantage_le`
  * `bindingLaterVerify` / `realViewLaterVerify` (`0` under `NoLaterVerifier`)
*
  * {name Credential.actForgeAdv}`actForgeAdv`
  * {name Credential.actForgeAdv_voleAct_le}`actForgeAdv_voleAct_le`,
    {name Credential.actForgeAdv_voleAct_le_eufCma}`…_eufCma`,
    {name Credential.actForgeAdv_voleAct_le_ksOne}`…_ksOne`
  * `distAdvantage` + `ksAdv` (or `q × ksOneAdv`) + `eufCmaExperiment` (no `bindAdv`)
*
  * {name Credential.actConservationAdv}`actConservationAdv`
  * {name Credential.actConservationAdv_voleAct_le}`actConservationAdv_voleAct_le`,
    {name Credential.actConservationAdv_voleAct_le_eufCma}`…_eufCma`,
    {name Credential.actConservationAdv_voleAct_le_ksOne}`…_ksOne`
  * `distAdvantage` + `ksAdv` (or `q × ksOneAdv`) + `eufCmaExperiment` + `bindingExperiment`
*
  * {name Credential.actHonestForgeAdv}`actHonestForgeAdv`,
    {name Credential.actHonestZeroForgeAdv}`actHonestZeroForgeAdv`
  * {name Credential.actHonestForgeAdv_voleAct_le}`actHonestForgeAdv_voleAct_le`,
    {name Credential.actHonestZeroForgeAdv_voleAct_le}`actHonestZeroForgeAdv_voleAct_le`,
    {name Credential.actHonestZeroForgeAdv_voleAct_le_eufCma}`…_eufCma`,
    {name Credential.actHonestZeroForgeAdv_voleAct_le_ksOne}`…_ksOne`
  * `distAdvantage` + `ksAdv` (or `q × ksOneAdv`) + `eufCmaExperiment` + `bindingExperiment`
    (needs `P.sig.Correct`)
*
  * {name Credential.ksAdv}`ksAdv` (list of `≤ q` proofs)
  * {name Credential.ksAdv_le_mul_ksOneAdv}`ksAdv_le_mul_ksOneAdv`
  * `q ×` single-proof {name Credential.ksOneAdv}`ksOneAdv`
*
  * {name Credential.hideAdv}`hideAdv` (`≤ q` queries)
  * {name Credential.hideAdv_eq_mul_hidingExperiment}`hideAdv_eq_mul_hidingExperiment`
  * `q ×` single-message `hidingExperiment` (exact equality)
*
  * {name Credential.actSimAdv}`actSimAdv`
  * {name Credential.actSimAdv_voleAct_le}`actSimAdv_voleAct_le`,
    {name Credential.actSimAdv_voleAct_le_hiding}`…_le_hiding`
  * Multi-query `zkAdv` + `hideAdv` (or `2q × hidingExperiment`)
*
  * {name Credential.pCredAdv}`pCredAdv`
  * {name Credential.pCredAdv_le}`pCredAdv_le`,
    {name Credential.pCredAdv_le_two_mul}`pCredAdv_le_two_mul`,
    {name Credential.pCredAdv_le_two_mul_of_class}`…_of_class`
  * `actSimAdv (lrAdv false A) + actSimAdv (lrAdv true A)` (`rule ≠ .individual`)
*
  * {name AuthScheme.ufAdv}`ufAdv` (2-/3-way splits), {name AuthScheme.eufAdv}`eufAdv`
  * {name AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv}`ufAdv_le_ufRoleAdv_add_roleSepAdv`,
    {name AuthScheme.ufAdv_le_split}`ufAdv_le_split`,
    {name AuthScheme.ufAdv_le_split_sameKey}`ufAdv_le_split_sameKey`,
    {name AuthScheme.eufAdv_le_ufAdv}`eufAdv_le_ufAdv`
  * `ufRoleAdv + roleSepAdv`; `fresh + crossRole + rebind`; `freshKey + roleSep + bind`;
    `eufAdv ≤ ufAdv`
*
  * `ufAdv` of {name Deploy.macTagged}`macTagged`, {name Deploy.macAsciiTagged}`macAsciiTagged`,
    {name Deploy.macPerRole}`macPerRole`
  * {name Deploy.macTagged_ufAdv}`macTagged_ufAdv`,
    {name Deploy.macAsciiTagged_ufAdv}`macAsciiTagged_ufAdv`,
    {name Deploy.macPerRole_ufAdv_eq_sufAdv}`macPerRole_ufAdv_eq_sufAdv`
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` over `I` or `I × AuthRole` (exact equality; `= eufAdv` for
    `Mac.ofDet`)
*
  * `ufAdv` / `eufAdv` of {name Deploy.sigTagged}`sigTagged`,
    {name Deploy.sigAsciiTagged}`sigAsciiTagged`, {name Deploy.sigAsym}`sigAsym`,
    {name Deploy.sigPerRole}`sigPerRole`
  * {name Deploy.sig_suf_ufAdv}`sig_suf_ufAdv`, {name Deploy.sig_euf_eufAdv}`sig_euf_eufAdv`,
    {name Deploy.sigAsciiTagged_ufAdv}`sigAsciiTagged_ufAdv`,
    {name Deploy.sigAsciiTagged_eufAdv}`sigAsciiTagged_eufAdv`,
    {name Deploy.sigAsym_ufAdv_eq_sufAdv}`sigAsym_ufAdv_eq_sufAdv`,
    {name Deploy.sigPerRole_ufAdv_eq_sufAdv}`sigPerRole_ufAdv_eq_sufAdv`
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` (`I`, `I × AuthIssuer`, or `I × AuthRole`),
    {name Deploy.Sig.eufAdv}`Sig.eufAdv` (`I`, `sigTagged` and `sigAsciiTagged`)
*
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` (i.i.d. `Fin N`)
  * {name Deploy.Mac.sufAdv_le_vqForge}`sufAdv_le_vqForge`,
    {name Deploy.Mac.sufAdv_le_forge}`sufAdv_le_forge`,
    {name Deploy.macAsciiTagged_ufAdv_le_vqForge}`macAsciiTagged_ufAdv_le_vqForge`
  * `N × vqForgeExperiment` (or `N * Q_v × forgeExperiment`, where `Q_v` bounds _total_
    `issue` + `verify` + `corrupt` queries); `3N ×` for `macPerRole`
*
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` (i.i.d. `Fin N`)
  * {name Deploy.Sig.sufAdv_le_sufCma}`sufAdv_le_sufCma`,
    {name Deploy.Sig.ofScheme_sufAdv_le_sufCma}`ofScheme_sufAdv_le_sufCma`,
    {name Deploy.sigAsciiTagged_ufAdv_le_sufCma}`sigAsciiTagged_ufAdv_le_sufCma`,
    {name Deploy.sigPerRole_ufAdv_le_sufCma}`sigPerRole_ufAdv_le_sufCma`
  * `N × sufCmaExperiment`; `2N ×` for `sigAsym`; `3N ×` for `sigPerRole`
*
  * {name Deploy.Sig.eufAdv}`Sig.eufAdv` (i.i.d. `Fin N`)
  * {name RequestBinding.Sender.sig_eufAdv_le_eufCma}`Sender.sig_eufAdv_le_eufCma`,
    {name RequestBinding.Sender.ofScheme_eufAdv_le_eufCma}`ofScheme_eufAdv_le_eufCma`
  * `N × eufCmaExperiment` (adaptive corrupt, no verify-query loss, `[Inhabited W] [Inhabited T]`)
*
  * {name Moderation.WireCodec}`WireCodec` pullbacks & opaque
  * {name Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge}`ufAdv_macTaggedAuth_le_vqForge`,
    {name Moderation.WireCodec.ufAdv_macAsciiTaggedAuth_le_vqForge}`…_macAsciiTaggedAuth_…`,
    {name Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge}`…_macPerRoleAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma}`…_sigTaggedAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigAsciiTaggedAuth_le_sufCma}`…_sigAsciiTaggedAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma}`…_sigAsymAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigPerRoleAuth_le_sufCma}`…_sigPerRoleAuth_…`,
    {name Moderation.WireCodec.opaque_ufAdv_le}`opaque_ufAdv_le`
  * Single-key `vqForgeExperiment` / `sufCmaExperiment` (opaque: `base.ufAdv + base.collAdv` for
    `D.reduction A`)
*
  * `ufAdv` / `collAdv` of {name Deploy.lookup}`lookup`, {name Deploy.lookupGen}`lookupGen`
  * {name Deploy.lookup_ufAdv}`lookup_ufAdv`, {name Deploy.lookup_collAdv}`lookup_collAdv`,
    {name Deploy.lookupGen_ufAdv}`lookupGen_ufAdv`,
    {name Deploy.lookupGen_collAdv}`lookupGen_collAdv`
  * `0` (`lookupGen_collAdv` requires freshness for `used.length < q` and `q`-bounded `A`)
*
  * `jointGame` layer events
  * {name Composed.Config.pr_ihatOverflow_le}`pr_ihatOverflow_le`,
    {name Composed.Config.pr_actBad_eq_multiCons}`pr_actBad_eq_multiCons`,
    {name Composed.Config.pr_authForged_eq_ufAdv}`pr_authForged_eq_ufAdv`,
    {name Composed.Config.pr_authEufForged_eq_eufAdv}`pr_authEufForged_eq_eufAdv`,
    {name Composed.Config.pr_authCollided_eq_collAdv}`pr_authCollided_eq_collAdv`
  * `ihatOneMoreAdv`, `actConservationAdv` (via
    {name Composed.eval_run_multiGame_at_le}`eval_run_multiGame_at_le`), `ufAdv`, `eufAdv`,
    `collAdv`
*
  * `Config.bindingExpAt`
  * {name Composed.Config.eval_bindingExpAt_eq}`eval_bindingExpAt_eq`
  * `Endorsement.bindingGame` (exact equality per post-stage-0 snapshot satisfying `JInv cfg st₀`)
*
  * `revGame` layer events
  * {name Composed.Config.pr_revActBad_eq_multiHonest}`pr_revActBad_eq_multiHonest`,
    {name Composed.Config.pr_revActBad_le_zeroForge}`pr_revActBad_le_zeroForge`,
    {name Composed.Config.pr_revActBad_le_forge}`pr_revActBad_le_forge`,
    {name Composed.Config.pr_revAuthForged_eq_ufAdv}`pr_revAuthForged_eq_ufAdv`,
    {name Composed.Config.pr_revAuthCollided_eq_collAdv}`pr_revAuthCollided_eq_collAdv`
  * `actHonestZeroForgeAdv` / `actHonestForgeAdv`, `ufAdv`, `collAdv`
*
  * {name Composed.rateLimitGame}`rateLimitGame`, {name Composed.S6_game}`S6_game` (VOLE)
  * {name Composed.e2e_rate_limit_u16_vole}`e2e_rate_limit_u16_vole`,
    {name Composed.e2e_S6_voleAct}`e2e_S6_voleAct`
  * 4 `VOLE-IHAT` + 4 `VOLE-ACT` primitives + `auth.ufAdv` (9 terms) / 4 `VOLE-ACT` +
    `auth.ufAdv` (5 terms)
*
  * {name Composed.e2ePrivAdv}`e2ePrivAdv`
  * {name Composed.e2e_unlinkability_dynamic}`e2e_unlinkability_dynamic`,
    {name Composed.e2e_unlinkability}`e2e_unlinkability`
  * `2 · E[ihatSimAdv] + 2 · actSimAdvMax` (dynamic) or `2 · ihatSimAdv + 2 · actSimAdvMax`
    (static)
*
  * {name MoleOnly.digestCollAdv}`MoleOnly.digestCollAdv` (`HashCR`)
  * {name MoleOnly.HashCR.digestCollAdv_eq_collisionExperiment}`…_eq_collisionExperiment`,
    {name MoleOnly.HashCR.keyedCollAdv_eq_collisionGameFor}`…_eq_collisionGameFor`,
    {name MoleOnly.HashCR.keyedCollAdv_eq_collisionGame}`…_eq_collisionGame`,
    {name MoleOnly.HashCR.digestCollAdv_toFixedBytes_eq}`…_toFixedBytes_eq`,
    {name MoleOnly.digestCollAdv_le_collisionExperiment_on}`…_collisionExperiment_on`
  * `cslib-frontier` `collisionExperiment`, `collisionGameFor`, `collisionGame` (underlying
    `CollisionResistantFor` / `CollisionResistant`; `_on` handles domain-restricted `enc` and
    custom `valid` at fixed `d`)
*
  * {name MoleOnly.crsSimExtractAdv}`MoleOnly.crsSimExtractAdv`
  * {name MoleOnly.eval_crsSimExtractExperiment_eq_simExtractFail}`eval_crsSimExtract…`,
    {name MoleOnly.eval_fst_simExtOfSimSetup}`eval_fst_simExtOfSimSetup`,
    {name MoleOnly.crsSimExtractAdv_eq_zero_of_sound}`…_eq_zero_of_sound`
  * `cslib-frontier` `MintPresent.simExtractFailExperiment` averaged over joint-CRS `seSetup`
*
  * Mode 1a (`EndorsementBind`)
  * {name MoleOnly.moleOnly_ihat_S1_discharge}`…_ihat_S1_discharge`,
    {name MoleOnly.moleOnly_ihat_S2_discharge}`…_ihat_S2_discharge`,
    {name MoleOnly.moleOnly_ihat_reqBind_discharge}`…_ihat_reqBind_discharge`,
    {name MoleOnly.moleOnly_ihat_unlink_discharge}`…_ihat_unlink_discharge`
  * `VOLE-IHAT` primitives (`N · eufCma`, `tag`, `bind`, `multiExtract`; `simExtractFail`,
    `uniformTarget`, `targetHideCost`, `PRF.advantage`, `Endorsement.zkAdv`; `2 · max primCost`)
    + two `collisionExperiment` terms (`reqBind`, fixed shared `d`)
*
  * {name MoleOnly.actBindAdv}`MoleOnly.actBindAdv` & Mode 1b
  * {name MoleOnly.actBindAdv_voleAct_le}`actBindAdv_voleAct_le`,
    {name MoleOnly.actBindAdv_voleAct_le_hiding}`…_le_hiding`,
    {name MoleOnly.moleOnly_act_reqBind_voleAct}`…_reqBind_voleAct`,
    {name MoleOnly.moleOnly_act_S4_voleAct}`…_S4_voleAct`,
    {name MoleOnly.moleOnly_act_H2_voleAct}`…_H2_voleAct`,
    {name MoleOnly.moleOnly_act_S6_voleAct}`…_S6_voleAct`,
    {name MoleOnly.moleOnly_act_unlink_voleAct_hiding}`…_unlink_voleAct_hiding`,
    {name MoleOnly.moleOnly_act_unlink_distinct_voleAct}`…_distinct_voleAct`
  * `Credential.zkAdv`, `crsSimExtractAdv`, `eufCmaExperiment`, `bindingExperiment`
    (`bind₀ + q · bind₁` across two distinct reductions), `q · hidingExperiment` (+ 2
    `collisionExperiment` in `reqBind_voleAct`, `_u16`, `_body_voleAct`); `S4`/`H2`/`S6`
    and `unlink*` discharge via `VOLE-ACT` (`_ksOne`/`_all_voleAct` and `actBindAdv_voleAct_le`
    keep `sigUfAdv`/`bindAdv`/`hideAdv`)
*
  * `Sender` binding & `draftHashCommitment`
  * {name RequestBinding.Sender.sameSaltBindAdv_le_bindingExperiment}`sameSaltBindAdv_le_…`,
    {name RequestBinding.Sender.draftHashCommitment_binding_le_hashColl}`draftHashCommitment_…`,
    {name RequestBinding.Sender.binding_std_euf}`binding_std_euf`,
    {name RequestBinding.Sender.vouched_std}`vouched_std`
  * `bindingExperiment` → `hashCollExp` (fixed-length salt, `Field` ID); `msch.eufAdv`;
    `sa.scheme.eufAdv + coverAdv`
*
  * {name RequestBinding.Sender.senderHidingAdv}`senderHidingAdv`
  * {name RequestBinding.Sender.hiding_fresh_eq}`hiding_fresh_eq`,
    {name RequestBinding.Sender.hiding_prf}`hiding_prf`,
    {name RequestBinding.Sender.hiding_prf_finite}`hiding_prf_finite`
  * Two `q`-query `PRF.prfAdvantage` / `PRF.advantage` terms + `q × hidingExperiment`
*
  * {name RequestBinding.Sender.saltMacGame}`saltMacGame` (malicious Moderator)
  * {name RequestBinding.Sender.malMod_bindingId_le_saltMac}`malMod_bindingId_le_saltMac`,
    {name RequestBinding.Sender.pr_saltMac_ofFn_le_commitMac}`pr_saltMac_ofFn_le_commitMac`,
    {name RequestBinding.Sender.pr_saltMac_prf_le_fresh}`pr_saltMac_prf_le_fresh`,
    {name RequestBinding.Sender.pr_saltMac_fresh_le_vqForge}`pr_saltMac_fresh_le_vqForge`
  * `commitMac.eufAdv` (`ofFn`), or one `q`-query `PRF.prfAdvantage` + `q × vqForgeExperiment` on
    `commitMacAt` (`≤ 1` `issue` per nonce)
:::
::::

## Leaf cryptographic assumptions
%%%
tag := "leaf-assumptions"
%%%

The `Used by` column lists base-layer and request-binding goals; the composed `e2e_*` and Mode 1
`moleOnly_*` theorems inherit the leaf assumptions of the layers they reduce to.

::::scroll
:::table +header (align := left)
*
  * Primitive
  * Experiment / advantage
  * Used by
  * Status
*
  * Salted Anchor signature
  * Single-key `eufCmaExperiment` on `tag(c, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Issuance tag function
  * `ihatTagCollisionExperiment` on `(c, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Blind commitment (binding)
  * `bindingExperiment` on `(nfKey, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Blind commitment (hiding)
  * Single-message `hidingExperiment`
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (extraction)
  * `multiExtractFailExperiment` (straight-line `ext`)
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (sim-ext)
  * `simExtractFailExperiment` (1 simulated proof)
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (ZK)
  * {name Endorsement.zkAdv}`zkAdv` (multi-theorem)
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Nullifier PRF (`deriveNf`)
  * Single-key finite `PRF.advantage` on `deriveAt`
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Nullifier preimage resistance
  * {name Endorsement.uniformTarget}`uniformTarget` (chosen key allowed)
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Origin & request hashes
  * Unkeyed `H.red` (16 B) and `H.digest` (32 B) collisions
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Anchor later-verifier avoidance
  * `bindingLaterVerify` / `realViewLaterVerify` (`S.scheme` bridge; can reach `1` under colluding
    malicious Anchors controlling `i` and some `j > i`)
  * Wire-level `S3*`, `P_*`, `H1`
  * {badge "assumed"}[Assumed]
*
  * Adaptive Endorsement malleability
  * {name Endorsement.adaptiveMalleateAdv}`adaptiveMalleateAdv` (interactive; absorbs `deriveNf`
    collisions incl. `grant` & external keys)
  * Adaptive `S3`
  * {badge "assumed"}[Assumed]
*
  * Adaptive Endorsement simulation
  * {name Endorsement.adaptiveSimAdv}`adaptiveSimAdv` (`AdaptiveOQ`, no `checkKey`)
  * Adaptive `P_*`
  * {badge "assumed"}[Assumed]
*
  * Adaptive Endorsement key-sim
  * {name Endorsement.adaptiveSimKeyAdv}`adaptiveSimKeyAdv` (absorbs up to `q_ck / |NfKey|`)
  * Adaptive `H1`
  * {badge "assumed"}[Assumed]
*
  * Moderator tag signature
  * {name Credential.sigUfAdv}`sigUfAdv` = `eufCmaExperiment` on `TagMsg` (incl. `Salt`)
  * `H2`, `S4`, `S6`, Mode 1b `reqBind`
  * {badge "assumed"}[Assumed]
*
  * Credential commitment (binding)
  * {name Credential.bindAdv}`bindAdv` = `bindingExperiment` on `ComMsg`
  * `S4`, `S6`, Mode 1b `reqBind` (`bind₀ + q · bind₁`)
  * {badge "assumed"}[Assumed]
*
  * Credential commitment (hiding)
  * Single-message `hidingExperiment` (via `hideAdv_eq_mul_hidingExperiment`)
  * `P_CRED`, Mode 1b `reqBind` (`q ×`)
  * {badge "assumed"}[Assumed]
*
  * Spend proof (CRS indist.)
  * `distAdvantage` (`setup` vs. `Prod.fst <$> extSetup`; equals `crsAdvantage` when
    `extSetup = simSetup`)
  * `H2`, `S4`, `S6`
  * {badge "assumed"}[Assumed]
*
  * Spend proof (extraction)
  * {name Credential.ksOneAdv}`ksOneAdv` (single-proof, deterministic `Extractor` with `ExtTrap`)
  * `H2`, `S4`, `S6`
  * {badge "assumed"}[Assumed]
*
  * Spend proof (ZK)
  * {name Credential.zkAdv}`zkAdv` (multi-theorem adaptive; embeds `zkAdvantage` via
    {name Credential.zkAdv_twoStageToZkAdv}`zkAdv_twoStageToZkAdv`)
  * `P_CRED`, Mode 1b `reqBind`
  * {badge "assumed"}[Assumed]
*
  * Spend proof (joint-CRS weak sim-ext)
  * {name MoleOnly.crsSimExtractAdv}`crsSimExtractAdv` /
    {name Credential.weakSimExtractAdv}`weakSimExtractAdv` = `simExtractFailExperiment` over
    `seSetup` (fresh-statement/weak SE, allows false `simProve`, deterministic stateless `E`;
    excludes dual-mode and statistically-ZK NIZKs)
  * Credential challenge bind, Mode 1b `reqBind` & `com'` bind (`.honest` and interleaved)
  * {badge "assumed"}[Assumed]
*
  * Spend proof (joint-CRS strong sim-ext)
  * {name MoleOnly.strongCrsSimExtractAdv}`strongCrsSimExtractAdv` (forged `(stmt, pi)` not in
    simulation log, strictly stronger than weak SE by
    {name MoleOnly.crsSimExtractAdv_le_strongCrsSimExtractAdv}`crsSimExtractAdv_le_strongCrsSimExtractAdv`;
    proving strong SE for Fiat-Shamir VOLEitH remains an open primitive-bridge obligation, item 5)
  * Mode 1b full-presentation non-malleability (`e.pres ≠ a.pres`, `.honest` and interleaved)
  * {badge "assumed"}[Assumed]
*
  * Mode 1 request, body & origin hashes
  * `collisionExperiment` / `collisionGameFor` / `collisionGame` (via `HashCR`, fixed shared `d` in
    discharges, `valid = true`, non-dependent `Digest`); `digestCollAdv` on `B.red` (16 B, ~64-bit
    birthday)
  * Mode 1a/1b `reqBind`
  * {badge "assumed"}[Assumed]
*
  * Deployment MAC (e.g. HMAC)
  * Single-key `vqForgeExperiment` / `forgeExperiment` (i.i.d. `Fin N`; else
    {name Deploy.Mac.sufAdv}`Mac.sufAdv`)
  * `S7`, `S9`, `S10`, `S10b`, spend-ctx
  * {badge "assumed"}[Assumed]
*
  * Deployment signature (strong)
  * Single-key `sufCmaExperiment` (i.i.d. `Fin N`; else {name Deploy.Sig.sufAdv}`Sig.sufAdv`)
  * `S7`, `S9`, `S10`, `S10b`, spend-ctx
  * {badge "assumed"}[Assumed]
*
  * Deployment / sender sig (existential)
  * Single-key `eufCmaExperiment` (i.i.d. `Fin N`, via `Sender.sig_eufAdv_le_eufCma`; else
    {name Deploy.Sig.eufAdv}`Sig.eufAdv`)
  * `S7_payload`, `S8_nullifier`, `Sender` Prop. 1/2
  * {badge "assumed"}[Assumed]
*
  * Known-key tag collision
  * {name AuthScheme.collAdv}`AuthScheme.collAdv` (scans all of `a.log` incl. corrupted keys; not
    implied by PRF or SUF-CMA)
  * `S8_*_ctx`, `opaque_ufAdv_le`, `e2e_*_ctx`
  * {badge "assumed"}[Assumed]
*
  * RP-only sender-salt PRF
  * `PRF.prfAdvantage` / `PRF.advantage` (independent `k_rp`; 2 terms for hiding, 1 for `malMod`)
  * `Sender` Prop. 3 (`hiding_prf*`), `malMod_binding_commit_prf*`
  * {badge "assumed"}[Assumed]
*
  * Sender commitment (hiding)
  * Single-message `Commitment.Scheme.hidingExperiment` (no SHA-256 ROM proof; discharged to
    `2 ×` 1-query `PRF.prfAdvantage` in the standard model for the additive HMAC-SHA-256 variant via
    {name RequestBinding.Sender.hmacCommitment_hiding_le_prf}`hmacCommitment_hiding_le_prf`)
  * `Sender` Prop. 3 (`Mode.commit`, incl. `Option SenderId`)
  * {badge "assumed"}[Assumed]
*
  * Sender commitment (binding)
  * {name RequestBinding.Sender.hashCollExp}`hashCollExp` / `bindingExperiment` /
    {name RequestBinding.Sender.sameSaltBindAdv}`sameSaltBindAdv` (when not lifted)
  * `Sender` Prop. 1 (`Mode.commit`, honest Moderator)
  * {badge "assumed"}[Assumed]
*
  * Sender commitment (secret-salt MAC)
  * `vqForgeExperiment` on {name RequestBinding.Sender.commitMacAt}`commitMacAt` /
    {name RequestBinding.Sender.commitMac}`commitMac.eufAdv` (explicit secret-prefix MAC
    assumption for plain SHA-256, not discharged in ROM or from CR; for the additive HMAC-SHA-256
    variant {name RequestBinding.Sender.draftOptHmacCommitment32}`draftOptHmacCommitment32`,
    standard HMAC-SHA-256 `vqForgeExperiment` on `Deploy.Mac.ofDet commitHmac` under uniform
    32-octet `salt`)
  * `Sender.Moderator` (`Mode.commit`, malicious Moderator)
  * {badge "assumed"}[Assumed]
*
  * Presentation-binding hash (CR & hiding)
  * `digestCollAdv` / {name Presentation.AppProfile.keyedCollExp}`keyedCollExp` /
    {name RequestBinding.Sender.collExp}`collExp`; `hidingExperiment` or random oracle
    ({name Presentation.presBindRomGame}`presBindRomGame`, `≤ 2qH / 2 ^ 128`)
  * `Presentation`, `MoleOnly.PresentationBind`, `Sender` `PresProjBound` / `platform_*`
  * {badge "assumed"}[Assumed]
*
  * Request body digest
  * {name RequestBinding.Sender.digestAdv}`digestAdv` (unkeyed, e.g. RFC 9530 `Content-Digest`)
  * `Sender` Prop. 2 (`signatureAuth`)
  * {badge "assumed"}[Assumed]
*
  * Connection authenticator (TLS)
  * `conn.eufAdv` / `conn.ufAdv` over full `Request` (TLS internals outside model)
  * `Sender` Prop. 2 (`connectionAuth`)
  * {badge "assumed"}[Assumed]
:::
::::

## Modeling boundaries (outside the proofs)
%%%
tag := "modeling-boundaries"
%%%

* *No UOV or VOLEitH random-oracle bridge:* both `VOLE-IHAT` and `VOLE-ACT` treat their signature,
  commitment, and proof system as abstract primitives. Reducing them to raw UOV,
  `Keccak-p[800,12]`, and VOLEitH in the random-oracle model is outside this repo.
* *No running-time model:* bounds are concrete and count oracle queries, without Turing-machine
  or polynomial-time wrappers. Every reduction is an explicit program, so its runtime overhead is
  inspected by reading its definition.
* *Draft-version alignment:* `Endorsement` models the salted, proof-free, late-binding variant,
  not the older fixed-context `IssueRelation` in `draft-authors-mole-vole-ihat` (see
  {name}`IhatParams.draft_commitment_state`). Likewise, `Credential` models the salted, proof-free
  `TagMsg` variant of `VOLE-ACT` (including `V.Salt`, allowing zero-balance issuance, and checking
  `t' + r < 2 ^ w` in `finalizeUpdate`), rather than the older unsalted `Tag(c, x)` and
  `IssueRelation` in `draft-authors-mole-vole-act` (whose parameter table sets `L = 8` bytes;
  `voleAct` is generic in bit width `w`, specialized at `w = 16`).
* *Endorsement-layer simplifications:* `P_GRANT`, `P_CROSS`, `P_MULTI`, and `H1` fix the schedule
  before issuance (no adaptive rescheduling) and assume all-or-nothing batch finalization.
  `S1`/`S2` are per fixed Moderator and policy (`S1` is zero-grant unforgeability, not
  issuer-identifying traceability); `S3a`/`S3b` are per fixed target presentation and nullifier,
  with unkeyed `H` in `crAdv`. `H1_discharge` (via `Schedule.reserve`) reserves show index `65535`
  and places `P.epoch j` in the `ctx_red` slot of `Domain C = C.Context × Fin 65536` (requiring
  `deriveAt` to be a PRF on the full 16-bit index space, with per-hybrid bound `v + 1`; `H1` itself
  takes any `Layout` with `L.visible = Fin.succ`). For `S.scheme`, universal
  {name Endorsement.IhatScheme.UniqueVerifier}`UniqueVerifier` fails on `uov-Ip` whenever
  `|anchors| ≥ 2`, so the wire-level bridge uses per-signature `NoLaterVerifier` /
  `bindingLaterVerify` / `realViewLaterVerify`; colluding malicious Anchors controlling `i` and some
  `j > i` can drive either probability to `1`, whereas core `S1`–`S3b`, `P_*`, and `H1*` follow a
  Client storing its issuer's `pk` directly and avoid scanning.
  {module}`MoleSpec.Endorsement.Adaptive`
  adds interactive, simultaneous `S1`/`S2` (discharged, factor `1` in `M`) plus adaptive `S3`,
  unlinkability, and `H1` reduced to the three undischarged assumptions `adaptiveMalleateAdv`,
  `adaptiveSimAdv`, and `adaptiveSimKeyAdv` (stored-`pk` rule via `idxOf`, no `S.scheme.redeemReq`
  bridge; `adaptive_H1_ideal_uniform_le` is standalone and not chained to `adaptiveH1Game`).
* *Credential-layer simplifications:* {name Credential.hideAdv}`hideAdv` and
  {name Credential.ksAdv}`ksAdv` reduce to single-message hiding and single-proof `ksOneAdv`,
  whereas {name Credential.zkAdv}`zkAdv` remains multi-query (`zkAdv_twoStageToZkAdv` is a
  one-way embedding from `CRSNIZK.zkAdvantage`). Extraction uses a separate `extSetup` and
  deterministic `Extractor` (with `ExtTrap`, decoupled from `simSetup`, and no `simProve` oracle);
  the computational efficiency of `extSetup` and `E` is outside the model.
  {name Credential.honestGame}`honestGame` (`S6`) omits a raw `issue` oracle on adversary-chosen
  commitments, and `S6` discharges require `P.sig.Correct`. Multi-Moderator bounds sum `prim₃`
  (`H2`, covering `issuedCount = 0 ∧ HasAccepted` including `s = 0`) or `prim₄` (`S4`, `S6`) over
  `Fin n`, including `distAdvantage` on the shared CRS. `P_CRED` allows one pending pair at a time
  with shared `chal` and `s`, and `PairRule.joint` is a game-level synchronization rule;
  {module}`MoleSpec.Credential.AdaptivePrivacy` adds an adaptive continuing-chain unlinkability
  game (`pCredAdaptiveAdv_voleAct_le*`) alongside `Privacy.lean`. `chal` sits in `SpendStmt`
  unconstrained by `spendRel` (faithful to the VOLE-ACT circuit,
  {name Credential.spendRel_indep_chal}`spendRel_indep_chal`), while
  {module}`MoleSpec.Credential.ChallengeBind` proves standalone S3-style challenge binding
  ({name Credential.chalBindAdv_voleAct_le}`chalBindAdv_voleAct_le`) under fresh-statement
  {name Credential.weakSimExtractAdv}`weakSimExtractAdv`. Simultaneous `*_any` theorems quantify over `∃ m` (and `∃ ctx` given
  `[Inhabited T.Ctx]`) with the same `Fin n` sum;
  {name Credential.voleAct_stored_cred_issued}`voleAct_stored_cred_issued`
  is single-Moderator, covers `finalizeIssue` only, checks `(com, salt, ctx, c)` (not `(nf, opn)` or
  `σ`), and lets `P.sig` absorb `Tag` collisions.
* *Transport, timing, and configuration consistency:* HTTPS, network-level anonymity, timing
  correlation between issuance and redemption, holdbacks, and globally consistent retrieval of
  {name}`ModeratorConfig` are assumed outside the games.
* *Moderation and deployment simplifications:* `Moderation` assumes honest Moderators, maps each
  Relying Party `r : R` to one Moderator, uses 256-bit per-RP counter nonces (`Nonce`), and
  restricts base `Moderation.Msg` and `Composed.Config` amounts to `U16` (whereas
  {name}`CredentialKey.WellFormed` allows `balanceWidth` in `1..64` and the draft's HMAC examples
  use `I2OSP(·, 4)`; the additive extensions {module}`MoleSpec.Moderation.WideBalance` and
  {module}`MoleSpec.Composed.WideBalance` parameterize balance width `w` over `1..64` bits with
  `Deploy.U32` wire amounts and explicit `t' + r < 2 ^ w` overflow checks while leaving existing
  `U16` signatures untouched). `CapOk` allows `amount ≤ spend + maxTopUp` (net-positive
  top-ups up to `maxTopUp`); `State.NoTopUp` and `State.ModNoTopUp` are conjuncts of the winning
  event, not `PresentOk` gates. {name Moderation.WireCodec}`WireCodec` packs `params` with `ctx`
  inside `WireMsg.receipt.spendContext`, unlike `{#receipts}`'s `spend_context`-only input. The
  opaque-receipt bridge (`WireCodec.toOpaqueWire`) drops `params` from `.receipt` and `.refund` at
  an added known-key `collAdv` cost, holds only for `D.reduction A` (under `spendNonce = true`),
  puts a 2-octet `lp` prefix on the trailing `tag` in `encOpaqueReceipt`, and has no
  `S8_*_ctx_opaque_le` wrapper yet. {name AuthScheme.collAdv}`collAdv` is known-key (broken for
  deterministic MACs without known-key collision resistance once any key is corrupted).
  {name Deploy.asciiRoleLabel}`asciiRoleLabel` and `asciiTaggedEnc` are proposed and non-normative.
  In {name Deploy.sigAsym}`sigAsym` and {name Deploy.sigPerRole}`sigPerRole`, each index `i` gets
  its own Moderator key pair and `corrupt i` reveals all key pairs for `i` (and `Query.forge`
  includes `.receipt`). {name Deploy.lookup}`lookup` issues a global sequential counter
  (`log.length`) and models unforgeability only, not privacy; {name Deploy.lookupGen}`lookupGen`
  accepts any generator and proves `collAdv = 0` only for `q`-bounded adversaries when fresh below
  `q`. In {module}`MoleSpec.Moderation.Trace`, `S9_trace_le` checks `KeyLeaked` before the second
  delivery `q` (excusing leaks of `q'.rp`'s key between `q'` and `q`), and `S10_trace_le` /
  `strict_revocation_trace_le` are per-update rather than cumulative `State.credited`.
* *Three-layer composition simplifications:* `jointGame` and `revGame` are separate, uncomposed
  games because upstream {name Credential.honestGame}`honestGame` settles `present` atomically.
  `e2e_S6*` need no `Moderation.Fixes` (the adversary supplies `refund` to `honestSpend`),
  `RevQuery.finalize` does not call `act.update`, `RevQuery.endorse` is decoupled from
  `honestIssue`, there is no raw `redeemIssue` or update on `submitSpend`, and `SpendsRevoked` is
  checked against *final* `notes` in `credCtx m` (excluding nullifier collisions with
  positive-balance honest notes). Both `e2e_S3a`/`e2e_S3b` and `e2e_unlinkability_dynamic` are
  expectation-form (`tsum` in `ℝ`) with `snap` embedded as non-uniform advice;
  {name Composed.e2e_unlinkability_le_two_mul}`e2e_unlinkability_le_two_mul` takes an
  information-theoretic `hCred` (use `…_of_class` for computational assumptions), and
  {name Composed.SeqPrivAdversary}`SeqPrivAdversary` fixes `IssueReq`s before `Sc.setup`. In
  `e2ePrivGame`, `PrivQuery.presentPair` forces a shared `chal` (so it cannot capture two
  distinct-nonce `FIX_SPEND_NONCE` or cross-origin spends when `spendChal` is injective), only one
  Endorsement batch runs, and `A.prepare` finishes before `Endorsement.realView`. All three layers
  use independent setups (no shared CRS or random oracle), static honest `Fin N` Anchors (no
  `corruptAnchor`), one policy and one `credCtx m` per Moderator, one Moderator per `K.RP`, an
  unconstrained `Config.spendChal`, and oracle-enforced ledgers even after `corruptModerator` or
  `corruptRP`. {module}`MoleSpec.Composed.Discharge` leaves `cfg.auth.ufAdv` abstract (chain via
  `Moderation.WireCodec.ufAdv_*` at the deployment site) and places no runtime bound on `ext`,
  `E`, or `extSetup`; `e2e_S1_any`/`e2e_S2_any` pay a factor-`M` sum over `Fin M` (unlike
  `Endorsement.adaptive_S1S2_le`), `e2e_S4_zero_init` bounds presented spend by recorded updates
  (zero only without positive updates), `e2e_rev_*` carry `act.Correct` to reuse
  `revInv_of_mem_support` and bound `mod.updates` rather than `honestSpend`'s `refund`, and
  `e2e_*_ctx` inherit known-key `collAdv`; see {ref "composed"}[Three-Layer Composition].
* *Request-binding (Mode 1) simplifications:* {module}`MoleSpec.RequestBinding.MoleOnly` assumes
  pre-normalized HTTP fields, canonicalized `host[:port]` `Origin` under a fixed `https` scheme (no
  `@scheme`, `origin`/`targetUri` consistency assumed), and exact case-sensitive `Content-Type`
  matching; it omits HTTP/1.1 vs. HTTP/2 framing, `@path`/`@query`/`@query-param`/`@request-target`,
  component parameters (`;key=`, `;sf`, `;bs`, `;req`, `;tr`), stripping of `content-length`/
  `transfer-encoding`/`content-encoding`/`repr-digest`, multi-algorithm RFC 9530 dictionaries,
  `requireMethod`/`requireTargetUri`/`maxValidity`/`nonce` checks, and `created ≤ expires` when
  `now = none` (with static `pol.now`, and `withOrigin` overwriting `expectedOrigin`).
  `SignatureParams.serialize` is fixed-order with mandatory fields and unbounded `ℕ` timestamps;
  `escapeSfString` does not reject non-printable ASCII; `formatRfc9421` does not itself reject
  CR/LF and erases `ComponentValue` tags, so it is not globally injective on
  `SignatureBase String String`, though `SignatureBase.formatRfc9421_inj_on_valid` proves it
  injective on the decidable `SignatureBase.ValidRfc9421` subset (`VerifyPolicy.checkReq` alone does
  not enforce LF-freeness; use fixed-parameter
  `digestCollAdv_formatRfc9421_le_collisionExperiment_on` or `Presentation.rfc9421TextProfile` over
  `ValidRfc9421Base`). `HashCR` fixes `valid = true` (no `< 2 ^ 64`-bit
  limit) and non-dependent `Digest` (concrete single-`n` only for fixed finite `Digest` such as
  `Octets 32`), with a fixed shared `d` in end-to-end discharges; `EndorsementBind` and
  `CredentialSpendBind` fix no concrete domain-separation tag or length-prefixed framing, whereas
  `MoleOnly.PresentationBind` instantiates the proposed `"MOLE-Credential-Presentation-v1"` and
  `"MOLE-Endorsement-Presentation-v1"` inputs (with illustrative `rfc9421ProfileLabel`). The `;body` /
  `application/http-signed-body+cbor` framing is a candidate/prototype (not standardized);
  `DeterministicEnvelopeCodec` omits `< 2 ^ 64` CBOR bounds, RFC 8941 `key` syntax, and unique
  `Proof` encoding, allows nested envelopes and `GET`/`HEAD`, and `extractBody` permits absent wire
  `Content-Digest`; standalone `extractHeader` is uncapped (while `extractSigned`/`extractAny`
  enforce `maxBodyBytes` on both carriers), and default `requireContentDigest = true` rejects
  bodyless `;body` requests (set `requireContentDigest = false` with
  `requireStrictBodyBound = true` or `requireFullCoverage = true`).
  In Mode 1a, `EndorsementBind` omits the `0x7014` `Token` wrapper and fallible wire-length parsing
  and inherits `Endorsement.Defs` divergences, `bindingTrace` (fixed-target, single-show,
  same-nullifier, stored-`pk`), and `Schedule` (static-batch, all-or-nothing abort, stored-`pk`);
  `fastPath_equiv` is sequential/atomic only (concurrent verifiers need atomic post-verify
  insert-if-absent) with uniform `Option` rejection (distinct error codes, timing, or
  `calledProofVerify` distinguish `.fastPath` from `.verifyFirst`), and `acceptsMeta` (plus
  `extractAny` in `ihatWireGame`) runs before the `seen` lookup. In Mode 1b, the five property
  families are separate theorems (not one joint bound: `S4`/`H2`/`S6` take `extSetup`,
  `reqBind_*voleAct*` take joint-CRS `seSetup`, and `unlink*` use a separate malicious-Moderator
  game), with co-located verification and `Ledger`, unauthenticated `sctx`, no `.full`-mode
  per-client quota-theft bound, permitted `s = 0` spends, final-state
  predicates (no `q ^ 2 / |Nf|` birthday term), one shared `pol`, and `SpendWireQuery.inner`
  forwarding unwrapped queries (conservative for upper bounds). The original
  `moleOnly_act_reqBind_voleAct` leaves `com'` and `π` unbound and makes `spendSign` terminal per
  slot in `SpendSignMode.honest`; two additive spend-binding theorems split `com'` binding under
  weak fresh-statement `crsSimExtractAdv` (`moleOnly_act_reqBind_com_voleAct`) from full
  presentation binding including `π` under explicit `strongCrsSimExtractAdv`
  (`moleOnly_act_reqBind_pres_voleAct`, where showing strong SE for Fiat-Shamir VOLEitH remains an
  open primitive-bridge item), and
  {module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Interleaved` lifts the
  terminal-per-slot restriction in an additive interleaved `.honest` game. In `SpendSignMode.honest`,
  `rawIssue` and `refund` return `none` while `finalize` returns `false`, making `spendSign`
  terminal per slot (trapping it in `.pending` and stranding change `bal - s`); `corruptClient` and
  `present` act only on `.live` slots (never leaking `ps`). `moleOnly_{ihat,act}_reqBind_keyed` are
  `sigBase`-only with unkeyed `bodyHash`, `collisionGameFor` only, and undischarged
  `Endorsement.changed`/`SpendChanged`. `moleOnly_act_unlink_distinct` requires `.retire` and
  shared `(pk, ctx, s)` and gates on `ShadowClient` (no direct `RealState` equivalence lemma);
  neither ACT unlinkability theorem covers distinct requests on continuing `PairRule.joint` chains.
  `voleAct` inherits the five divergences in {module}`MoleSpec.Credential.VoleAct` and the
  `CK = Unit` / CRS-vs.-ROM notes in {module}`MoleSpec.Credential.Prims`, and `SpendStmt` (in
  `MoleSpec.Credential.VoleAct`) carries `pk : V.SPK` directly rather than
  `draft-authors-mole-vole-act`'s 32-byte SHAKE256 `PKDigest(P)`. `bindSigReduction`,
  `bindCollReduction`, `bindHideReduction`, and `bindOpenCollReduction` invoke `seSetup`,
  `simProve`, and `E` internally, and `ext` runs inside `ihatOmufSingleKeyForger`,
  `ihatOmufTagCollider`, `ihatOmufComBinder`, `targetHider`, `targetPRF`, and `uniformReduction`
  (no running-time bounds); see
  {ref "request-binding"}[Request Binding].
* *Request-binding (Mode 2) simplifications:* {module}`MoleSpec.RequestBinding.Sender` models Mode 2
  separately from Mode 1 above. Mode 2 does not prove who paid, uses a static `J`/`E`
  sender partition and static key-independent `SenderAuth.ident` (no `keyGen`/thumbprint/hash
  collision term), models a single RP with abstract `Msg` (no `AuthScheme.comap` bridge to
  `Encoding.lean`), and in `Binding.lean` assumes an honest Moderator (uncorrupted `Unit`-indexed
  `rp.msch`) in `Mode.commit` and for `PresBound`. `Sender.Moderator` (`malModGame`) lifts the
  honest-Moderator assumption for sender binding by handing `k` and `MalModQuery.forge` to the
  adversary, reducing mandatory-commitment `Mode.commit` to an explicit secret-salt MAC assumption
  (`commitMac.eufAdv` or `PRF.prfAdvantage + q * vqForgeExperiment`: an explicit secret-prefix MAC
  assumption for plain SHA-256, or standard HMAC-SHA-256 `vqForgeExperiment` for the additive
  `draftOptHmacCommitment32` variant via `malMod_binding_commit_hmac32` / `_raw`;
  `malMod_forges_presBind` shows receipt-level `PresBound` still requires an honest
  Moderator). `Sender.game` returns `Ev` directly from `Query.authn`, permits whole-POST
  forwarding, checks `Vouched`/`VouchedBody` on final `s.sent`, and uses unbounded `ℕ` counter
  nonces (no session continuation or TLS internals). `senderHidingGame` and `malModGame` use
  distinct/counter nonces, while the additive uniform 32-octet random-nonce games
  (`randNonceHidingGame`, `randMalModGame`) explicitly pay the birthday collision term
  `q * (q - 1) / 2 ^ 257` (`hiding_opt_prf_draft_rand32`, `hiding_opt_prf_hmac32_rand32`,
  `malMod_binding_commit_*_randNonce`). `senderHidingGame` covers `some id` vs. `none` in
  `Mode.commit` via
  `hiding_opt_*` and `hiding_commit_computeCom_*` (while ablated `Mode.commitOmitUnauth` retains
  the 1-bit omission leak and stripping attack), assumes an honest RP, gives no `post` oracle or
  sender collusion (so active `none` probing on `allowUnauth = true` endpoints by *any* Moderator,
  whether shared-key MAC or asymmetric-signature, is outside the hiding game), and proves no ROM
  hiding for plain SHA-256 (whereas `hiding_opt_prf_hmac32` reduces the additive HMAC-SHA-256
  variant to standard-model `PRF.prfAdvantage`; `CK = Unit` carries the unkeyed-hash caveat for
  binding).
  `signatureCover` assumes the RP verifies `Content-Digest`, injective signature-base
  serialization, and covered-only `Hdr`; `AuthMethod`, `rfc9421ProfileLabel`, and
  `platformSigProfileLabel` are illustrative and non-standardized; `Moderation.PresentationBinding`
  and `Deploy.PresWireMsg` are additive (leaving `MoleSpec.Composed` on `Moderation.Msg`); and
  `presBindRomGame` is single-challenge with no pre-challenge RO phase; see
  {ref "request-binding"}[Request Binding].

# Extractor and simulator efficiency audit
%%%
tag := "extractor-efficiency-audit"
%%%

Every theorem in `MoleSpec` is proved in `ProbOracleComp`, which tracks exact probabilities and
explicit oracle-query counts but does *not* formalize Turing-machine running time or asymptotic
polynomial-time (PPT) complexity. In particular, whenever a reduction invokes an extractor (`ext`,
`E`), extraction setup (`extSetup`, `seSetup`), or NIZK simulator (`simSetup`, `simProve`)
internally, the reduction's computational efficiency depends on the efficiency of that external
algorithm, which is currently unformalized. The table below audits every reduction family across
all four layers honestly against the Lean definitions.

::::scroll
:::table +header (align := left)
*
  * Layer & theorem family
  * Reductions
  * Invokes extractor / simulator internally?
  * Formal runtime status
*
  * Endorsement: `S1`/`S2` discharge (`ihatOneMoreAdv_le`, `adaptive_S1S2_discharge`)
  * `ihatOmufSingleKeyForger`, `ihatOmufTagCollider`, `ihatOmufComBinder`
  * Yes: invokes deterministic straight-line extractor `ext` on accepted redemption proofs
  * Unformalized (query-bounded only; no formal PPT time bound; depends on `ext` runtime)
*
  * Endorsement: `S1`/`S2` extraction & adaptive lift
  * `ihatOmufRedeemExtractAdv`, `adaptiveOmufRed`
  * No: `ext` runs only in the outer `multiExtractFailExperiment`
  * Unformalized (query-bounded / proof-list length `≤ q` only; no formal PPT time bound)
*
  * Endorsement: `S3a`/`S3b`/`S3_joint` discharge (`malleability_discharge`)
  * `uniformReduction`, `targetHider`, `targetPRF`
  * Yes: invokes `ext`, `simSetup`, and `simProve` internally
  * Unformalized (query-bounded only; no formal PPT time bound; depends on `ext`/`sim` runtime)
*
  * Endorsement: `S3` ZK & sim-ext reductions
  * `bindingZK`, `extractReduction`
  * No: queries the ZK or sim-ext oracle directly
  * Unformalized (query-bounded `≤ 1` only; no formal PPT time bound)
*
  * Endorsement: `P_*` & `H1` privacy discharge (`ihatSimAdv_le`, `H1_discharge`)
  * `hideReduction`, `rfReduction` (vs. `privacyZK`, `H1_ideal`)
  * `hideReduction`/`rfReduction`: yes (`simSetup`, `simProve`, no extractor); `privacyZK`: no;
    `H1_ideal`: none
  * `H1_ideal` is information-theoretic (`1/|Nullifier|`); others unformalized (query-bounded only;
    no formal PPT time bound)
*
  * Credential: `S4`/`H2`/`S6` VOLE-ACT discharge (`actConservationAdv`, `actForgeAdv`, `actHonest*Adv`)
  * `consSigReduction`, `forgeSigReduction`, `revSigReduction`, `consBindReduction`, `revBindReduction`
  * Yes: invokes `extSetup` and deterministic extractor `E` internally on accepted proofs
  * Unformalized (query-bounded only; no formal PPT time bound; depends on `extSetup`/`E` runtime)
*
  * Credential: `S4`/`H2`/`S6` CRS, KS, stored-cred, & `S5`
  * `consCrsDist`, `forgeCrsDist`, `revCrsDist`, `consKsReduction`, `forgeKsReduction`,
    `revKsReduction`, `storedCredSigReduction`, `s5_single_use*`
  * No (`E` runs only in outer `ksAdv`/`ksOneAdv`; `s5_single_use*` is oracle-free)
  * `S5` is information-theoretic (`Pr = 0`); others unformalized (query-bounded / proof-list length
    `≤ q` only; no formal PPT time bound)
*
  * Credential: `P_CRED` & adaptive continuing-chain privacy (`pCredAdv_voleAct_le*`,
    `pCredAdaptiveAdv_voleAct_le*`)
  * `hideReduction` (vs. `zkReduction`, `lrAdv`, `adaptiveLrAdv`, `adaptiveToPrivAdv`)
  * `hideReduction`: yes (`P.nizk.simSetup`, `P.nizk.simProve`, no extractor); others: no
  * Unformalized (query-bounded only; no formal PPT time bound; `hideReduction` depends on `simProve`
    runtime)
*
  * Credential: S3-style challenge binding (`chalBindAdv_voleAct_le*`)
  * `chalBindSigReduction`, `chalBindCollReduction`, `chalBindHideReduction`,
    `chalBindOpenCollReduction` (vs. `chalBindZkReduction`, `chalBindSeReduction`)
  * Sig/Coll/Hide/OpenColl: yes (`seSetup`, `simProve`, `E` internally); ZK/SE: no
  * Unformalized (query-bounded only; no formal PPT time bound; depends on `seSetup`/`simProve`/`E`
    runtime)
*
  * Auth, Deploy, & Moderation (incl. `PresentationBinding` & `WideBalance`)
  * `Deployment.reduction`, `tracedReduction`, `presToModAdv`, `Deployment.reductionW`, `comap`,
    `Mac.sufAdv_le_vqForge`, `Sig.sufAdv_le_sufCma`, `WireCodec.*`
  * No NIZK extractor or simulator anywhere in these layers
  * `S5`, body `S8`, strict `S9`, refund caps/conservation are unconditional (`Pr = 0`); all
    computational reductions are unformalized (query-bounded only; no formal PPT time bound)
*
  * Composed (`jointGame`, `bindingExp`, `revGame`, `e2ePrivGame`, `jointGameW`)
  * `ihatAdv`, `actAdv`, `authAdv`, `revActAdv`, `revAuthAdv`, `ihatAdvW`, `actAdvW`, `authAdvW`,
    `bindingRedAt`, `e2eActAdv`
  * Single-layer composed reductions invoke no extractor/simulator themselves (`bindingRedAt` and
    dynamic `e2ePrivGame` use non-uniform `snap` advice); VOLE discharges (`e2e_rate_limit_u16_vole`,
    `e2e_S6_voleAct`) inherit `ext`/`extSetup`/`E` from Endorsement and Credential
  * Unformalized (query-bounded only; no formal PPT time bound)
*
  * Request Binding Mode 1: `EndorsementBind` & `Presentation`
  * `ihatReqGrantAdv`, `ihatWireToReq`, `ihatTransplantBinder`, `twoStageCollFinder`,
    `presBind_rom_hiding_le_128`
  * Adapters invoke no extractor/simulator; Mode 1a discharges inherit `ext`/`simSetup`/`simProve`
    from Endorsement
  * `fastPath_equiv` and `presBind_rom_hiding_le_128` (ROM) are information-theoretic; all
    computational reductions are unformalized (query-bounded only; no formal PPT time bound)
*
  * Request Binding Mode 1: `CredentialSpendBind` (`.honest`, weak-SE `com'`, strong-SE `pres`, and
    `Interleaved`)
  * `bind*SigReduction`, `bind*CollReduction`, `bind*HideReduction`, `bind*OpenCollReduction`,
    `ibind*SigReduction`, `ibind*CollReduction`, `ibind*HideReduction`, `ibind*OpenCollReduction`
    (vs. `bind*ZkReduction`, `bind*SeReduction`, `bindPresStrongSeReduction`, `ibind*Zk/Se`,
    `interleavedConsAdv`)
  * Sig/Coll/Hide/OpenColl reductions: yes (`seSetup`, `simProve`, `E` internally); ZK/SE/Cons
    reductions: no (`E` runs only in outer SE experiment)
  * `S5` is unconditional (`Pr = 0`); all computational reductions are unformalized (query-bounded
    only; no formal PPT time bound; Sig/Coll/Hide/OpenColl depend on `seSetup`/`simProve`/`E`
    runtime)
*
  * Request Binding Mode 2: `Sender` (incl. `Moderator` & random 32-octet nonce birthday variants)
  * `authAdv`, `senderAdv`, `hideAdvRed`, `prfDist`, `randNonceToHideAdv`, `malModMacAdv`,
    `randMalModMacAdv`, `malModVqForger`, `randMalModVqForger`, `bindRed`, `coverRed`
  * No NIZK extractor or simulator anywhere in `RequestBinding.Sender`
  * `Mode.keep` properties and `eval_bad_le_birthday` (`q(q-1)/2^257`) are information-theoretic;
    all computational reductions are unformalized (query-bounded only; no formal PPT time bound)
:::
::::

:::callout (kind := "scope") (title := "Honest summary of runtime formalization")
None of the computational reductions in `MoleSpec` currently carry a formal PPT time bound. Every
reduction is an explicit Lean program in `ProbOracleComp` with explicit oracle-query counts (and
proof-list length bounds where applicable), so reviewers can inspect its structure directly, and
any reduction marked "Yes" above additionally assumes efficient external extraction (`ext`, `E`,
`extSetup`, `seSetup`) or NIZK simulation (`simSetup`, `simProve`).
:::

# Concrete query-overhead index
%%%
tag := "query-overhead"
%%%

Oracle-querying reductions, explicit attack adversaries, and proof-list extraction reductions in
`MoleSpec` ship with machine-checked `IsQueryBounded`, `IsCostBounded`, or list-length theorems
(except the composed `vqToForger` wrapper in {name Deploy.Mac.sufAdv_le_forge}`Mac.sufAdv_le_forge`,
which relies on `cslib-frontier`'s `isQueryBounded_vqToForgerOn`, the nine earlier attack
adversaries in {module}`MoleSpec.Moderation.Necessity`—the three newer ones (two attack
adversaries and one honest-execution adversary) do carry
`IsQueryBounded` proofs—and `Composed.Witness.soundBinder` and
`Composed.Witness.constBindReplayBinder`; `macTagged`, `macAsciiTagged`, `sigTagged`, and
`sigAsciiTagged` compose `isQueryBounded_comap` with `isQueryBounded_toVqForger` /
`isQueryBounded_toSufForger` rather than adding standalone wrappers; likewise, in
`RequestBinding.MoleOnly`, `moleOnly_ihat_wire_S1`/`_S2` compose `isQueryBounded_ihatWireToReq`,
`moleOnly_ihat_unlink_discharge` reuses `Endorsement.{privacyZK,hideReduction,rfCost}_queries`, and
four one-line composed wrappers—for `moleOnly_act_S4_binary_voleAct`,
`moleOnly_act_S4_multi`/`_H2_multi`, `moleOnly_act_S6_multi`, and `lrAdv` applied to
`spendPrivToAct`—are composed directly from the indexed lemmas rather than duplicated). The table
below indexes the main theorems:

::::scroll
:::table +header (align := left)
*
  * Reduction theorem
  * Input budget
  * Output budget
  * Target oracle
*
  * {name Endorsement.oneMoreReduction_queries}`oneMoreReduction_queries`
  * `q`
  * `q`
  * `IHAT-OMUF` issuance (`N` Anchors)
*
  * {name Endorsement.signing_queries}`signing_queries`
  * `q`
  * `q`
  * Single-key signature (`N ×` adv loss)
*
  * {name Endorsement.bindingZK_queries}`bindingZK_queries`
  * —
  * `1`
  * Proof / simulator oracle
*
  * {name Endorsement.extractReduction_queries}`extractReduction_queries`
  * —
  * `1`
  * Simulation-extraction oracle
*
  * {name Endorsement.targetPRF_queries}`targetPRF_queries`
  * —
  * `1`
  * Single-point PRF oracle
*
  * {name Endorsement.evidence_length_le}`evidence_length_le`,
    {name Endorsement.redeemExtract_length_le}`redeemExtract_length_le`
  * `r` redemptions
  * `≤ r` proofs
  * `multiExtractFailExperiment` (length)
*
  * {name Endorsement.viewProgram_queries}`viewProgram_queries`,
    {name Endorsement.privacyZK_queries}`privacyZK_queries`
  * `v` shows
  * `v`
  * Proof / simulator oracle
*
  * {name Endorsement.hideReduction_queries}`hideReduction_queries`
  * `u` grants
  * `u`
  * Left-or-right commitment (`u ×` loss)
*
  * {name Endorsement.rfReduction_queries}`rfReduction_queries`,
    {name Endorsement.rfCost_queries}`rfCost_queries`
  * `w` coords
  * `w` (`v` or `v + 1`)
  * Multi-key / `u` single-key PRF hybrids
*
  * {name Endorsement.CrossPlan.collisionPRF_queries}`CrossPlan.collisionPRF_queries`
  * —
  * `1`
  * Single-key PRF (`deriveAt`)
*
  * {name Endorsement.ctxFreeAdversary_queries}`ctxFreeAdversary_queries`
  * —
  * `1`
  * `rateGame` issuance (attack)
*
  * {name Endorsement.isQueryBounded_adaptiveOmufRed}`…_adaptiveOmufRed`,
    {name Endorsement.isQueryBounded_ihatSingleKeyForger_adaptiveOmufRed}`…_ihatSingleKeyForger_…`,
    {name Endorsement.length_le_adaptiveOmufRed}`length_le_adaptiveOmufRed`
  * `q`
  * `q` / `q` / `≤ q` pfs
  * `IHAT-OMUF` / 1-key sig / output len
*
  * {name Endorsement.isQueryBounded_adaptivePrivRed}`…_adaptivePrivRed`
  * `q`
  * `4 * q`
  * `AdaptiveOQ` (`checkKey`-free)
*
  * {name Endorsement.isQueryBounded_adaptiveH1Dist}`…_adaptiveH1Dist`,
    {name Endorsement.isCostBounded_checkKey_adaptiveH1Dist}`isCostBounded_checkKey_…`
  * `q` / any
  * `4 * q + 1` / `≤ 1`
  * `AdaptiveKeyOQ` total / `checkKeyCost`
*
  * {name Credential.Reduction.isQueryBounded_adv}`Reduction.isQueryBounded_adv`
  * `n` (`k`/step)
  * `k * n`
  * Generic stateful reduction
*
  * {name Credential.isQueryBounded_multiReduction}`isQueryBounded_multiReduction`,
    {name Credential.isQueryBounded_multiReductionAny}`…_multiReductionAny`,
    {name Credential.isQueryBounded_multiHonestAnyReduction}`…_multiHonestAnyReduction`,
    {name Credential.isQueryBounded_multiBinReduction}`…_multiBinReduction`
  * `q`
  * `q`
  * Single planted Moderator (`n ×` sum)
*
  * {name Credential.isQueryBounded_trackConsAdv}`…_trackConsAdv`,
    {name Credential.isQueryBounded_trackForgeAdv}`…_trackForgeAdv`,
    {name Credential.isQueryBounded_trackBinAdv}`…_trackBinAdv`,
    {name Credential.isQueryBounded_s4AnyReduction}`…_s4AnyReduction`,
    {name Credential.isQueryBounded_h2AnyReduction}`…_h2AnyReduction`,
    {name Credential.isQueryBounded_s4BinAnyReduction}`…_s4BinAnyReduction`
  * `q`
  * `q`
  * `consGame` / `forgeGame` / `binGame`
*
  * {name Credential.isQueryBounded_liftToMulti}`isQueryBounded_liftToMulti`
  * `q`
  * `q`
  * Multi-Moderator game (attack lift)
*
  * {name Credential.isQueryBounded_toCons}`isQueryBounded_toCons`
  * `q`
  * `q`
  * 16-bit `consGame` (from `binGame`)
*
  * {name Credential.isQueryBounded_lrAdv}`isQueryBounded_lrAdv`
  * `q`
  * `q`
  * `privRealGame` / `privIdealGame`
*
  * {name Credential.isQueryBounded_selectiveFailureSpendAdv}`…_selectiveFailureSpendAdv`,
    {name Credential.isQueryBounded_selectiveFailureInvalidAdv}`…_selectiveFailureInvalidAdv`,
    {name Credential.isQueryBounded_noKeyCheckAdv}`…_noKeyCheckAdv`
  * —
  * `7` / `7` / `5`
  * `P_CRED` (attacks)
*
  * {name Credential.isQueryBounded_noInitAttack}`…_noInitAttack`,
    {name Credential.isQueryBounded_noCtxAttack}`…_noCtxAttack`,
    {name Credential.isQueryBounded_noRangeConsAttack}`…_noRangeConsAttack`,
    {name Credential.isQueryBounded_noCtxReplayAttack}`…_noCtxReplayAttack`,
    {name Credential.isQueryBounded_noRangeAttack}`…_noRangeAttack`
  * —
  * `2` / `2` / `2` / `3` / `3`
  * `consGame` / `honestGame` (attacks)
*
  * {name Credential.isQueryBounded_twoStageToZkAdv}`isQueryBounded_twoStageToZkAdv`
  * —
  * `1`
  * `zkRealGame` / `zkSimGame` (embedding)
*
  * {name Credential.isQueryBounded_zkReduction}`isQueryBounded_zkReduction`,
    {name Credential.isQueryBounded_zkReduction_lrAdv}`…_lrAdv`
  * `q`
  * `2 * q`
  * Multi-query `zkRealGame` / `zkSimGame`
*
  * {name Credential.isQueryBounded_hideReduction}`isQueryBounded_hideReduction`,
    {name Credential.isQueryBounded_hideReduction_lrAdv}`…_lrAdv`
  * `q`
  * `2 * q`
  * Multi-query `hideGame` (`2q ×` 1-msg)
*
  * {name Credential.isQueryBounded_forgeSigReduction}`isQueryBounded_forgeSigReduction`,
    {name Credential.isQueryBounded_h2_sigReduction}`…_h2_sigReduction`
  * `q`
  * `q`
  * `sigGame` / `eufCmaExperiment` (`H2`)
*
  * {name Credential.isQueryBounded_consSigReduction}`isQueryBounded_consSigReduction`,
    {name Credential.isQueryBounded_s4_sigReduction}`…_s4_sigReduction`,
    {name Credential.isQueryBounded_s4_binary_sigReduction}`…_s4_binary_sigReduction`
  * `q`
  * `q`
  * `sigGame` / `eufCmaExperiment` (`S4`)
*
  * {name Credential.isQueryBounded_revSigReduction}`isQueryBounded_revSigReduction`,
    {name Credential.isQueryBounded_s6_sigReduction}`…_s6_sigReduction`,
    {name Credential.isQueryBounded_storedCredSigReduction}`…_storedCredSigReduction`
  * `q`
  * `q`
  * `sigGame` / `eufCmaExperiment` (`S6`, stored)
*
  * {name Credential.length_le_of_mem_support_consKsReduction}`…_consKsReduction`,
    {name Credential.length_le_of_mem_support_s4_ksReduction}`…_s4_ksReduction`,
    {name Credential.length_le_of_mem_support_s4_binary_ksReduction}`…_s4_binary_ksReduction`,
    {name Credential.length_le_of_mem_support_revKsReduction}`…_revKsReduction`,
    {name Credential.length_le_of_mem_support_s6_ksReduction}`…_s6_ksReduction`
  * `q`
  * `≤ q` proofs
  * `ksAdv` → `q × ksOneAdv` (length)
*
  * {name Auth.Adversary.isQueryBounded_comap}`Adversary.isQueryBounded_comap`
  * `n`
  * `n`
  * Encoded `Auth.game`
*
  * {name Auth.isQueryBounded_transplant}`Auth.isQueryBounded_transplant`,
    {name Deploy.isQueryBounded_maul}`Deploy.isQueryBounded_maul`,
    {name Deploy.isQueryBounded_maulWith}`Deploy.isQueryBounded_maulWith`
  * —
  * `2`
  * `Auth.game` (attacks)
*
  * {name Deploy.Mac.isQueryBounded_uncurryAdversary}`Mac.isQueryBounded_uncurryAdversary`,
    {name Deploy.Sig.isQueryBounded_uncurryRoleAdversary}`Sig.…_uncurryRoleAdversary`
  * `n`
  * `3 * n`
  * `Mac` / `Sig` over `I × AuthRole`
*
  * {name Deploy.Sig.isQueryBounded_uncurryIssuerAdversary}`Sig.…_uncurryIssuerAdversary`
  * `n`
  * `2 * n`
  * `Sig` over `I × AuthIssuer`
*
  * {name Deploy.Mac.isQueryBounded_reindexAdversary}`Mac.…_reindexAdversary`,
    {name Deploy.Sig.isQueryBounded_reindexAdversary}`Sig.…_reindexAdversary`
  * `q`
  * `q`
  * Reindexed `Mac` / `Sig`
*
  * {name Deploy.Mac.isQueryBounded_toVqForger}`Mac.isQueryBounded_toVqForger`,
    {name Deploy.Sig.isQueryBounded_toSufForger}`Sig.isQueryBounded_toSufForger`
  * `q`
  * `q`
  * Single-key `vqForge` / `sufCma`
*
  * {name Deploy.isQueryBounded_macPerRoleVqForger}`…_macPerRoleVqForger`,
    {name Deploy.isQueryBounded_sigPerRoleSufForger}`…_sigPerRoleSufForger`,
    {name Deploy.isQueryBounded_sigAsymSufForger}`…_sigAsymSufForger`
  * `q`
  * `3*q` / `3*q` / `2*q`
  * Single-key `vqForge` / `sufCma` (loose)
*
  * {name Deploy.Sig.isQueryBounded_unpadAdversary}`Sig.isQueryBounded_unpadAdversary`
  * `n`
  * `n`
  * Unpadded `Sig`
*
  * {name Moderation.Deployment.isQueryBounded_reduction}`Deployment.isQueryBounded_reduction`,
    {name Moderation.Deployment.isQueryBounded_tracedReduction}`…_tracedReduction`
  * `n`
  * `2 * n`
  * `Auth.game` on `Moderation.Msg`
*
  * {name Moderation.isQueryBounded_crossRPOriginAdversary}`…_crossRPOriginAdversary`,
    {name Moderation.isQueryBounded_finalizeAfterRevokeAdversary}`…_finalizeAfterRevokeAdversary`,
    {name Moderation.isQueryBounded_honestAcceptAdversary}`…_honestAcceptAdversary`
  * —
  * `3` / `5` / `3`
  * `Moderation` (2 attacks, 1 honest)
*
  * {name Moderation.WireCodec.isQueryBounded_macTaggedVqForger}`WireCodec.…_macTaggedVqForger`,
    {name Moderation.WireCodec.isQueryBounded_macAsciiTaggedVqForger}`…_macAsciiTaggedVqForger`,
    {name Moderation.WireCodec.isQueryBounded_sigTaggedSufForger}`…_sigTaggedSufForger`,
    {name Moderation.WireCodec.isQueryBounded_sigAsciiTaggedSufForger}`…_sigAsciiTaggedSufForger`,
    {name Moderation.WireCodec.isQueryBounded_asciiTaggedReduction}`…_asciiTaggedReduction`,
    {name Moderation.WireCodec.isQueryBounded_opaqueReduction}`…_opaqueReduction`,
    {name Moderation.WireCodec.isQueryBounded_opaqueAsciiTaggedReduction}`…_opaqueAsciiTagged…`
  * `n`
  * `2 * n`
  * `vqForge` / `sufCma` / encoded `Auth`
*
  * {name Moderation.WireCodec.isQueryBounded_macPerRoleVqForger}`WireCodec.…_macPerRoleVqForger`,
    {name Moderation.WireCodec.isQueryBounded_sigPerRoleSufForger}`…_sigPerRoleSufForger`,
    {name Moderation.WireCodec.isQueryBounded_sigAsymSufForger}`…_sigAsymSufForger`
  * `n`
  * `3*(2*n)` / `3*(2*n)` / `2*(2*n)`
  * Single-key `vqForge` / `sufCma` (loose)
*
  * {name Composed.isQueryBounded_corruptRPList}`Composed.isQueryBounded_corruptRPList`
  * `rs`
  * `rs.length`
  * `Auth.game` (`corrupt`)
*
  * {name Composed.Config.isQueryBounded_ihatGrantAdv}`Config.…_ihatGrantAdv`,
    {name Composed.Config.isQueryBounded_ihatAdv}`…_ihatAdv`
  * `q`
  * `q`
  * `IHAT` issuance
*
  * {name Composed.Config.length_le_of_mem_support_ihatGrantAdv}`Config.length_le_…_ihatGrantAdv`,
    {name Composed.Config.length_le_of_mem_support_ihatAdv}`…_ihatAdv`,
    {name Composed.length_le_redeemExtract_ihatAdv}`length_le_redeemExtract_ihatAdv`
  * `q`
  * `≤ q` proofs
  * Output list length
*
  * {name Composed.isQueryBounded_ihatSingleKeyForger_ihatAdv}`…_ihatSingleKeyForger_ihatAdv`
  * `q`
  * `q`
  * Single-Anchor `eufCmaExperiment` (`N ×` loss)
*
  * {name Composed.Config.isQueryBounded_actMultiAdv}`Config.…_actMultiAdv`,
    {name Composed.Config.isQueryBounded_actAdv}`…_actAdv`
  * `q`
  * `2 * q`
  * `multiCons` / `consGame`
*
  * {name Composed.isQueryBounded_consSigReduction_actAdv}`…_consSigReduction_actAdv`
  * `q`
  * `2 * q`
  * `sigGame` / `eufCmaExperiment` (`S4`, rate limit; loose)
*
  * {name Composed.Config.isQueryBounded_authAdv}`Config.isQueryBounded_authAdv`
  * `q`
  * `max 2 maxRps * q`
  * `Auth.game` (no `corruptModerator` caching)
*
  * {name Composed.Config.isQueryBounded_revActMultiAdv}`Config.…_revActMultiAdv`,
    {name Composed.Config.isQueryBounded_revActAdv}`…_revActAdv`
  * `q`
  * `q`
  * `multiHonest` / `honestGame`
*
  * {name Composed.isQueryBounded_revSigReduction_revActAdv}`…_revSigReduction_revActAdv`
  * `q`
  * `q`
  * `sigGame` / `eufCmaExperiment` (`S6`)
*
  * {name Composed.Config.isQueryBounded_revAuthAdv}`Config.isQueryBounded_revAuthAdv`
  * `q`
  * `max 2 maxRps * q`
  * `Auth.game` (`revGame`)
*
  * {name Composed.isQueryBounded_issueBatch}`Composed.isQueryBounded_issueBatch`
  * `v` slots
  * `v`
  * `PrivQuery.issue`
*
  * {name Composed.isQueryBounded_e2eActAdv}`…_e2eActAdv`,
    {name Composed.isQueryBounded_e2eActLrAdv}`…_e2eActLrAdv`
  * `q₁, q₂`
  * `q₁ + q₂`
  * `pCredExperiment` / `privRealGame`
*
  * {name Composed.isQueryBounded_seqActLrAdv}`…_seqActLrAdv`
  * `q`
  * `q`
  * `privRealGame` / `privIdealGame`
*
  * {name Composed.isQueryBounded_e2eSelectiveFailureSpendAdv}`…_e2eSelectiveFailureSpendAdv`
  * —
  * `7`
  * `e2ePrivGame` attack (`spend`)
*
  * {name Composed.Witness.sound_isQueryBounded_authAdv}`Witness.sound_…_authAdv`,
    {name Composed.Witness.isQueryBounded_honestRunAdv}`…_honestRunAdv`,
    {name Composed.Witness.isQueryBounded_honestRevokeAdv}`…_honestRevokeAdv`,
    {name Composed.Witness.isQueryBounded_dynIssueBatchAdv_prepare}`…_dynIssueBatchAdv_prepare`,
    {name Composed.Witness.isQueryBounded_dynIssueBatchAdv_spend}`…_spend`
  * `q` / —
  * `2 * q` / `8` / `7` / `2` / `2`
  * `Composed.Witness` runs
*
  * {name MoleOnly.isQueryBounded_ihatReqGrantAdv}`MoleOnly.…_ihatReqGrantAdv`,
    {name MoleOnly.isQueryBounded_ihatReqOneMore}`…_ihatReqOneMore`,
    {name MoleOnly.isQueryBounded_ihatReqSingleKeyForger}`…_ihatReqSingleKeyForger`,
    {name MoleOnly.isQueryBounded_ihatWireToReq}`…_ihatWireToReq`
  * `q`
  * `q`
  * `Issue` / OMUF / 1-key `eufCma` (`N ×`) / `ihatReqGame`
*
  * {name MoleOnly.length_le_ihatReqRedeemExtract}`MoleOnly.length_le_ihatReq…`
  * `q`
  * `≤ q`
  * `multiExtractFail` proof list
*
  * {name MoleOnly.isQueryBounded_ihatBind_extract}`MoleOnly.…_ihatBind_extract`,
    {name MoleOnly.isQueryBounded_ihatBind_zk}`…_ihatBind_zk`,
    {name MoleOnly.isQueryBounded_ihatBind_prf}`…_ihatBind_prf`
  * —
  * `1`
  * `simExtractFail` / `zkAdv` / `PRF`
*
  * {name MoleOnly.isQueryBounded_multiSpendSignReduction}`MoleOnly.…_multiSpendSign…`,
    {name MoleOnly.isQueryBounded_binSpendToSpendSign}`…_binSpendToSpendSign`,
    {name MoleOnly.isQueryBounded_spendWireToInner}`…_spendWireToInner`
  * `q`
  * `q`
  * `spendSignGame`
*
  * {name MoleOnly.isQueryBounded_spendConsAdv}`MoleOnly.…_spendConsAdv`,
    {name MoleOnly.isQueryBounded_spendCons_sigReduction}`…_spendCons_sigReduction`,
    {name MoleOnly.isQueryBounded_spendForge_sigReduction}`…_spendForge_sigReduction`
  * `q`
  * `2 * q`
  * `ModQuery` / `eufCma` (`sig`: 2× loose)
*
  * {name MoleOnly.length_le_spendCons_ksReduction}`MoleOnly.length_le_spendCons…`,
    {name MoleOnly.length_le_spendHonest_ksReduction}`…_spendHonest_ksReduction`
  * `q`
  * `≤ 2 * q` / `≤ q`
  * `ksAdv` proof list (`Cons`: 2× loose)
*
  * {name MoleOnly.isQueryBounded_spendHonestAdv}`MoleOnly.…_spendHonestAdv`,
    {name MoleOnly.isQueryBounded_spendHonest_sigReduction}`…_spendHonest_sigReduction`
  * `q`
  * `q`
  * `HonestQuery` / `eufCma`
*
  * {name MoleOnly.isQueryBounded_bindZkReduction}`MoleOnly.…_bindZkReduction`,
    {name MoleOnly.isQueryBounded_bindSeReduction}`…_bindSeReduction`,
    {name MoleOnly.isQueryBounded_bindSigReduction}`…_bindSigReduction`
  * `q`
  * `q`
  * `Credential.zkAdv` / `crsSimExtract` / `eufCma`
*
  * {name MoleOnly.isQueryBounded_bindHideReduction}`MoleOnly.…_bindHideReduction`
  * any
  * `1`
  * `hideGame` (no `hA` needed; `q ×` outer)
*
  * {name MoleOnly.isQueryBounded_spendPrivToAct}`MoleOnly.…_spendPrivToAct`,
    {name MoleOnly.isQueryBounded_spendPriv_zkReduction}`…_spendPriv_zkReduction`,
    {name MoleOnly.isQueryBounded_spendPriv_hideReduction}`…_spendPriv_hideReduction`
  * `q`
  * `q` / `2 * q` / `2 * q`
  * `PrivQuery` / `zkAdv` / `hideGame`
*
  * {name MoleOnly.isQueryBounded_distinctPairAdv}`MoleOnly.…_distinctPairAdv`,
    {name MoleOnly.isQueryBounded_spendPrivDistinct_zkReduction}`…_Distinct_zkReduction`,
    {name MoleOnly.isQueryBounded_spendPrivDistinct_hideReduction}`…_Distinct_hideReduction`
  * `q`
  * `4 * q` / `8 * q` / `8 * q`
  * `PrivQuery` / `zk` / `hide` (`8q`: 4× loose)
*
  * {name MoleOnly.isQueryBounded_spendTransplantAdv}`MoleOnly.…_spendTransplantAdv`,
    {name MoleOnly.isQueryBounded_rawIssueShadowAdv}`…_rawIssueShadowAdv`,
    {name MoleOnly.isQueryBounded_pollutingDosAdv}`…_pollutingDosAdv`
  * —
  * `3` / `4` / `3`
  * `spendSignGame` / `ihatReqGame` (attacks)
*
  * {name MoleOnly.Witness.isQueryBounded_honestSpend100To75Adv}`MoleOnly.…_honestSpend100…`,
    {name MoleOnly.Witness.isQueryBounded_honestSpendWireAdv}`…_honestSpendWireAdv`,
    {name MoleOnly.Witness.isQueryBounded_honestIhatReqAdv}`…_honestIhatReqAdv`,
    {name MoleOnly.Witness.isQueryBounded_honestIhatWireAdv}`…_honestIhatWireAdv`
  * —
  * `2` / `3` / `2` / `2`
  * `MoleOnly.Witness` honest traces
*
  * {name RequestBinding.Sender.isQueryBounded_authAdv}`Sender.…_authAdv`
  * `q`
  * `2 * q`
  * `Auth.game rp.msch`
*
  * {name RequestBinding.Sender.length_log_le}`Sender.length_log_le`,
    {name RequestBinding.Sender.length_sent_le}`…_sent_le`,
    {name RequestBinding.Sender.length_coll_le}`…_coll_le`
  * `q`
  * `≤ q`
  * `RpState` log lengths
*
  * {name RequestBinding.Sender.isQueryBounded_senderAdv}`Sender.…_senderAdv`,
    {name RequestBinding.Sender.isQueryBounded_toEufForger}`…_toEufForger`,
    {name RequestBinding.Sender.isQueryBounded_signatureForger}`…_signatureForger`
  * `q`
  * `q`
  * `sa.scheme` / 1-key `eufCma` (`N ×`)
*
  * {name RequestBinding.Sender.isQueryBounded_hideAdvRed}`Sender.…_hideAdvRed`,
    {name RequestBinding.Sender.isQueryBounded_prfDist}`…_prfDist`
  * `q`
  * `q`
  * `hideGame` / `PRF` (`2 ×` terms)
*
  * {name RequestBinding.Sender.isQueryBounded_postAsAttacker}`Sender.…_postAsAttacker`,
    {name RequestBinding.Sender.isQueryBounded_resignAttacker}`…_resignAttacker`,
    {name RequestBinding.Sender.isQueryBounded_stripAttacker}`…_stripAttacker`,
    {name RequestBinding.Sender.isQueryBounded_swapAttacker}`…_swapAttacker`
  * —
  * `3` / `3` / `3` / `6`
  * `Sender.game` (attacks)
*
  * {name RequestBinding.Sender.isQueryBounded_unsaltedAttacker}`Sender.…_unsaltedAttacker`,
    {name RequestBinding.Sender.isQueryBounded_sharedKeyAttacker}`…_sharedKeyAttacker`,
    {name RequestBinding.Sender.isQueryBounded_repeatedSaltAttacker}`…_repeatedSaltAttacker`
  * —
  * `1` / `1` / `2`
  * `senderHidingGame` (attacks)
*
  * {name RequestBinding.Sender.isQueryBounded_honestSpendAdv}`Sender.…_honestSpendAdv`,
    {name RequestBinding.Sender.isQueryBounded_honestUnauthAdv}`…_honestUnauthAdv`
  * —
  * `4` / `3`
  * `Sender.game` (honest traces)
*
  * {name RequestBinding.Sender.isQueryBounded_comapHideAdv}`Sender.…_comapHideAdv`,
    {name RequestBinding.Sender.isQueryBounded_computeComToHideAdv}`…_computeComToHideAdv`
  * `q`
  * `q`
  * `senderHidingGame` (`Option SenderId`)
*
  * {name RequestBinding.Sender.isQueryBounded_hmacCommitPrfDist}`Sender.…_hmacCommitPrfDist`
  * `TwoStage`
  * `1`
  * `PRF` (`salt`-keyed, `2 ×` terms)
*
  * {name RequestBinding.Sender.isQueryBounded_malModMacAdv}`Sender.…_malModMacAdv`,
    {name RequestBinding.Sender.isQueryBounded_saltMacToAuth}`…_saltMacToAuth`,
    {name RequestBinding.Sender.isQueryBounded_malModCommitAdv}`…_malModCommitAdv`,
    {name RequestBinding.Sender.isQueryBounded_saltMacPrfDist}`…_saltMacPrfDist`,
    {name RequestBinding.Sender.isQueryBounded_slotMacAdv}`…_slotMacAdv`,
    {name RequestBinding.Sender.isQueryBounded_malModVqForger}`…_malModVqForger`,
    {name RequestBinding.Sender.isQueryBounded_vqForgerComap}`…_vqForgerComap`
  * `q`
  * `q`
  * `saltMacGame` / `commitMac` / `PRF` / `Fin q` MAC / `vqForge`
*
  * {name RequestBinding.Sender.isQueryBounded_postFromAttacker}`Sender.…_postFromAttacker`,
    {name RequestBinding.Sender.isQueryBounded_presTransplantAttacker}`…_presTransplantAttacker`,
    {name RequestBinding.Sender.isQueryBounded_malModStripAttacker}`…_malModStripAttacker`,
    {name RequestBinding.Sender.isQueryBounded_malModStripMacAttacker}`…_malModStripMacAttacker`,
    {name RequestBinding.Sender.isQueryBounded_omissionAttacker}`…_omissionAttacker`,
    {name RequestBinding.Sender.isQueryBounded_malModMaulAttacker}`…_malModMaulAttacker`,
    {name RequestBinding.Sender.isQueryBounded_malModForgePbAttacker}`…_malModForgePbAttacker`
  * —
  * `3` / `3` / `4` / `2` / `1` / `4` / `3`
  * `Sender.game` / `malModGame` / `computeCom` hiding
*
  * {name Presentation.isQueryBounded_unblindedGuessAttacker}`Presentation.…_unblindedGuess…`,
    {name Presentation.isQueryBounded_reusedBlindLinkAttacker}`…_reusedBlindLink…`,
    {name Presentation.isQueryBounded_colludingRpAttacker}`…_colludingRp…`
  * —
  * `1` / `2` / `1`
  * `presBind*HidingGame` (attacks)
*
  * {name Moderation.isQueryBounded_presToModAdv}`Moderation.…_presToModAdv`,
    {name Moderation.isQueryBounded_presReduction}`…_presReduction`,
    {name Moderation.isQueryBounded_presTraceAdv}`…_presTraceAdv`
  * `n` / `n` / —
  * `n` / `2 * n` / `3`
  * `Moderation.Query` / `Auth.game` / `PresQuery`
:::
::::

The live-key binding reduction `Config.bindingRedAt` is an `Endorsement.Binder` whose two
oracle-free `ProbComp` callbacks (`issue` and `finish`) resume phases 2 and 3 (`A.issue` and
`A.run`) locally from the embedded snapshot `snap`, so it needs no `IsQueryBounded` theorem.
Likewise, `Endorsement.adaptiveCollisionFinder`, the `RequestBinding.Sender` collision and adapter
reductions (`bindRed`, `sameSaltRed`, `coverRed`, `bodyCoverRed`, `digestRed`, `presCollRed`,
`sharedKeyCollRed`, `repeatedSaltCollRed`, `toBindingAdv`, and `senderHideOneRed` wrapping
`hideOneReduction`), `Presentation.twoStageCollFinder`, and the `RequestBinding.MoleOnly` collision,
binding, and adapter reductions (`ihatSigBaseCollFinder`, `ihatOriginCollFinder`,
`ihatBodyCollFinder`, `spendDigestCollFinder`, `spendPresCollFinder`, `spendBodyCollFinder`,
`bindCollReduction`, `bindOpenCollReduction`, `ihatWireBinder`, `IhatReqBinder.toBinder`,
`ihatTransplantBinder`, `HashCR.toFinder`, and `HashCR.toConstFinder`, alongside upstream
`uniformReduction`, `targetHider`, `ihatOmufTagCollider`, `ihatOmufComBinder`,
`ihatOmufRedeemExtractAdv`—whose proof-list length bound is tabulated above—`consCrsDist`,
`forgeCrsDist`, `revCrsDist`, `consBindReduction`, `revBindReduction`, `guessProof`, and
`hideOneReduction`) are oracle-free `ProbComp`, two-stage, or binder programs.

Query bounds compose cleanly. For example, running an `n`-request moderation adversary over an
encoded per-role MAC makes at most `3 * (2 * n)` queries to the underlying multi-key MAC:

```lean
example {I K M R Nf T W β : Type}
    [DecidableEq M] [DecidableEq R]
    [DecidableEq Nf] [DecidableEq T]
    (D : Moderation.Deployment I M R)
    (enc : Moderation.Msg M R Nf T → AuthRole × W)
    (A : Moderation.Adversary
      (AuthRole → K) Unit M R Nf T β)
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) :
    (Deploy.Mac.uncurryAdversary
      ((D.reduction A).comap enc) ()).IsQueryBounded
      (3 * (2 * n)) :=
  Deploy.Mac.isQueryBounded_uncurryAdversary
    (Auth.Adversary.isQueryBounded_comap enc
      (D.isQueryBounded_reduction hA)) ()
```

# The axiom-audit contract
%%%
tag := "axiom-audit"
%%%

Continuous integration (`.github/workflows/lean.yml`, on `lean/**` changes) and local verification
enforce four checks from `lean/`:

```
lake build --wfail --iofail
lake env lean scripts/CheckAxioms.lean
lake exe mole-spec-book
python3 scripts/check_draft_refs.py --site _site
```

A separate lightweight workflow (`.github/workflows/lean-refs.yml`) runs
`scripts/check_draft_refs.py` without `--site` on draft and Lean reference changes so draft-only
edits are checked without rebuilding Lean.

The axiom audit inspects *every* declaration stored in every compiled `MoleSpec.*` module:
20,832 declarations across 97 modules (97 on disk), including instances, generated declarations,
and private helper lemmas, excluding only the prose and examples under `MoleSpec.Book.*` (which
render to 18 HTML pages in `_site`, including the four Reviewer Guide pages). All protocol layers,
their three-layer composition, and both Mode 1 and Mode 2 request binding are included; no
placeholder modules remain. It enforces four invariants:

1. *Standard axioms only:* every declaration's transitive axiom set is a subset of
   {lean}`propext`, {lean}`Classical.choice`, and {lean}`Quot.sound`. Any unfinished proof
   (`sorryAx`), any `native_decide` compiler-trust axiom, and any custom `axiom` declaration
   causes the script to list the offending declaration and exit with status `1`.
2. *Constant safety:* `scripts/CheckAxioms.lean` rejects `axiom`, `opaque`, `partial`, and `unsafe`
   declarations (including unsafe inductives, constructors, and recursors), quotient primitives,
   `@[implemented_by]`, and `@[extern]`. The only allowed exceptions are Lean's compiler-generated
   `T.ctorIdx` and `T.ctorIdx._impl` on safe inductives with `numCtors ≠ 1`, and `f._unsafe_rec`
   matching a safe, non-extern recursive definition `f` of the same type.
3. *Complete module coverage:* every non-book `.lean` module on disk (`MoleSpec.lean` and
   `MoleSpec/` excluding `MoleSpec/Book/`) must be imported by {module}`MoleSpec` (97 loaded, 97 on
   disk), so an unimported file cannot bypass the audit.
4. *Duplicate-free headline registry:* across the scaffold (11), the five base-layer barrel modules
   (716), the composition suite (216), the shared presentation-binding module (38), the Mode 2
   sender-binding suite (380), and the Mode 1 MOLE-only request-binding suite (314), 1,675 unique
   headline theorems are registered in `scripts/CheckAxioms.lean` and checked to be distinct,
   present, and theorems in the compiled environment (`Architecture`: 5, `Games`: 6,
   `Endorsement`: 98, `Credential`: 178, `Auth`: 23, `Deploy`: 152, `Moderation`: 265,
   `Composed`: 216, `RequestBinding.Presentation`: 38, `RequestBinding.Sender`: 380,
   `RequestBinding.MoleOnly`: 314; the `Credential` group includes
   {name OracleGame.run_of_readOnly}`OracleGame.run_of_readOnly`,
   {name OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad}`…_identicalUntilBad`, and
   {name OracleGame.eval_run_eq_of_kernel}`OracleGame.eval_run_eq_of_kernel`, and the `Deploy`
   group includes the `Auth`/`AuthScheme` pullback theorems). Deleting, renaming, or duplicating a
   registered theorem fails the build.

:::callout (kind := "note") (title := "What the audit does not check")
`CheckAxioms.lean` reads compiled `.olean` modules rather than running a second independent
kernel, and it cannot verify that a Lean definition matches the English text of an Internet-Draft
or that a theorem's hypotheses are satisfiable. Draft alignment is checked by reading each
definition beside its cited section; satisfiability is checked by the concrete `Witness`
namespaces in {ref "endorsement-witness"}[Endorsements],
{ref "credential-witness"}[Credentials],
{ref "moderation-witness"}[The Moderation Protocol],
{ref "composed-witness"}[Three-Layer Composition], and Request Binding
({ref "reqbind-m1-witness"}[Mode 1] and {ref "reqbind-witness"}[Mode 2]).
:::
