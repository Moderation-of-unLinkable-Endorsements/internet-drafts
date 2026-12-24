import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto
open MoleSpec

#doc (Manual) "Assumptions and Axiom Ledger" =>
%%%
tag := "assumptions"
shortTitle := "Assumptions"
%%%

This chapter is a reference for specification authors and reviewers. It collects every security
and privacy goal in one place, links each to its Lean theorem (hover any name for its exact
signature, or click to jump to its documentation box), separates what is *discharged* from what
remains *assumed*, tabulates concrete query overhead, and states the axiom-audit contract.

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
  * {badge "proved"}[Discharged] `1/|Nullifier| + primitiveCost` (or `1/|NfKey|`)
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
:::
::::

## Moderation and authenticator layers
%%%
tag := "catalog-moderation"
%%%

All Moderation theorems live in `MoleSpec.Moderation` (see
{ref "moderation"}[The Moderation Protocol]). Here `n` is the number of protocol requests made by
the adversary `A`, `ufAdv` and `eufAdv` abbreviate `auth.ufAdv (D.reduction A)` and
`auth.eufAdv (D.reduction A)`, and `orig` abbreviates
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
  * {name Moderation.S8_game_eq_zero}`S8_game_eq_zero`
  * `spendNonce = true` (full `Spent` body)
  * {badge "zero"}[Pr = 0]
  * Unconditional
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
    {name Moderation.max_revocation_game_le}`max_revocation_game_le`
  * `zeroDefault`, `spendNonce`, `orig`; explicit grant; uncorrupted key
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
  * {name Moderation.mod_refund_conservation_game_eq_zero}`mod_refund_conservation_game_eq_zero`,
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
  * {name Endorsement.ihatOneMoreAdv}`ihatOneMoreAdv`
  * {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`
  * `N ×` sig EUF-CMA + tag collision + com binding + redeem extraction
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
  * {name AuthScheme.ufAdv}`ufAdv` (role split), {name AuthScheme.eufAdv}`eufAdv`
  * {name AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv}`ufAdv_le_ufRoleAdv_add_roleSepAdv`,
    {name AuthScheme.eufAdv_le_ufAdv}`eufAdv_le_ufAdv`
  * `ufRoleAdv + roleSepAdv`; `eufAdv ≤ ufAdv` (same adversary, same run)
*
  * `ufAdv` of {name Deploy.macTagged}`macTagged`, {name Deploy.macPerRole}`macPerRole`
  * {name Deploy.macTagged_ufAdv}`macTagged_ufAdv`,
    {name Deploy.macPerRole_ufAdv_eq_sufAdv}`macPerRole_ufAdv_eq_sufAdv`
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` over `I` or `I × AuthRole` (exact equality; `= eufAdv` for
    `Mac.ofDet`)
*
  * `ufAdv` / `eufAdv` of {name Deploy.sigTagged}`sigTagged`, {name Deploy.sigAsym}`sigAsym`
  * {name Deploy.sig_suf_ufAdv}`sig_suf_ufAdv`, {name Deploy.sig_euf_eufAdv}`sig_euf_eufAdv`,
    {name Deploy.sigAsym_ufAdv_eq_sufAdv}`sigAsym_ufAdv_eq_sufAdv`
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` (`I` or `I × AuthIssuer`),
    {name Deploy.Sig.eufAdv}`Sig.eufAdv` (`I`, `sigTagged` only)
*
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` (i.i.d. `Fin N`)
  * {name Deploy.Mac.sufAdv_le_vqForge}`sufAdv_le_vqForge`,
    {name Deploy.Mac.sufAdv_le_forge}`sufAdv_le_forge`
  * `N × vqForgeExperiment` (or `N * Q_v × forgeExperiment`); `3N ×` for `macPerRole`
*
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` (i.i.d. `Fin N`)
  * {name Deploy.Sig.sufAdv_le_sufCma}`sufAdv_le_sufCma`,
    {name Deploy.Sig.ofScheme_sufAdv_le_sufCma}`ofScheme_sufAdv_le_sufCma`
  * `N × sufCmaExperiment`; `2N ×` for `sigAsym`
*
  * {name Moderation.WireCodec}`WireCodec` pullbacks
  * {name Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge}`ufAdv_macTaggedAuth_le_vqForge`,
    {name Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge}`…_macPerRoleAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma}`…_sigTaggedAuth_…`,
    {name Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma}`…_sigAsymAuth_…`
  * Single-key `vqForgeExperiment` / `sufCmaExperiment` from `Moderation.Msg`
*
  * `ufAdv` of {name Deploy.lookup}`lookup`
  * {name Deploy.lookup_ufAdv}`lookup_ufAdv`
  * `0` (no cryptographic assumption)
:::
::::

## Leaf cryptographic assumptions
%%%
tag := "leaf-assumptions"
%%%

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
  * `bindingLaterVerify` / `realViewLaterVerify` (`S.scheme` bridge)
  * Wire-level `S3*`, `P_*`, `H1`
  * {badge "assumed"}[Assumed]
*
  * Moderator tag signature
  * {name Credential.sigUfAdv}`sigUfAdv` = `eufCmaExperiment` on `TagMsg` (incl. `Salt`)
  * `H2`, `S4`, `S6`
  * {badge "assumed"}[Assumed]
*
  * Credential commitment (binding)
  * {name Credential.bindAdv}`bindAdv` = `bindingExperiment` on `ComMsg`
  * `S4`, `S6`
  * {badge "assumed"}[Assumed]
*
  * Credential commitment (hiding)
  * Single-message `hidingExperiment` (via `hideAdv_eq_mul_hidingExperiment`)
  * `P_CRED`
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
  * {name Credential.zkAdv}`zkAdv` (multi-query; embeds `zkAdvantage` via
    {name Credential.zkAdv_twoStageToZkAdv}`zkAdv_twoStageToZkAdv`)
  * `P_CRED`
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
  * Deployment signature (existential)
  * {name Deploy.Sig.eufAdv}`Sig.eufAdv` (multi-key, adaptive corrupt; no single-key bridge yet)
  * `S7_payload`, `S8_nullifier`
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
  with unkeyed `H` in `crAdv`. `H1` reserves show index `65535` in
  `Domain C = C.Context × Fin 65536` (requiring `deriveAt` to be a PRF on the full 16-bit index
  space, queried at `v + 1` points). For `S.scheme`, universal
  {name Endorsement.IhatScheme.UniqueVerifier}`UniqueVerifier` fails on `uov-Ip` whenever
  `|anchors| ≥ 2`, so the wire-level bridge uses per-signature `NoLaterVerifier` /
  `bindingLaterVerify` / `realViewLaterVerify` (and a Client storing its issuer's `pk` avoids
  scanning).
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
  with shared `chal` and `s`, and `PairRule.joint` is a game-level synchronization rule. `chal`
  sits in `SpendStmt` unconstrained by `spendRel`, without a standalone `S3`-style malleability
  theorem in `Credential`.
* *Transport, timing, and configuration consistency:* HTTPS, network-level anonymity, timing
  correlation between issuance and redemption, holdbacks, and globally consistent retrieval of
  {name}`ModeratorConfig` are assumed outside the games.
* *Moderation and deployment simplifications:* `Moderation` assumes honest Moderators, maps each
  Relying Party `r : R` to one Moderator, uses 256-bit per-RP counter nonces (`Nonce`), and
  restricts amounts to `U16` (whereas `CredentialKey.balanceWidth` allows `1..64` and the draft's
  HMAC examples use `I2OSP(·, 4)`). `CapOk` allows `amount ≤ spend + maxTopUp` (net-positive
  top-ups up to `maxTopUp`); `State.NoTopUp` and `State.ModNoTopUp` are conjuncts of the winning
  event, not `PresentOk` gates. {name Moderation.WireCodec}`WireCodec` packs `params` with `ctx`
  inside `WireMsg.receipt.spendContext`, unlike `{#receipts}`'s `spend_context`-only input. In
  {name Deploy.sigAsym}`sigAsym`, each index `i` gets its own Moderator key pair and `corrupt i`
  reveals both key pairs (and `Query.forge` includes `.receipt`). {name Deploy.lookup}`lookup`
  issues a global sequential counter (`log.length`) and models unforgeability only, not privacy.

# Concrete query-overhead index
%%%
tag := "query-overhead"
%%%

Oracle-querying reductions, explicit attack adversaries, and proof-list extraction reductions in
`MoleSpec` ship with machine-checked `IsQueryBounded` or list-length theorems (except the composed
`vqToForger` wrapper in {name Deploy.Mac.sufAdv_le_forge}`Mac.sufAdv_le_forge`, which relies on
`cslib-frontier`'s `isQueryBounded_vqToForgerOn`):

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
  * {name Credential.Reduction.isQueryBounded_adv}`Reduction.isQueryBounded_adv`
  * `n` (`k`/step)
  * `k * n`
  * Generic stateful reduction
*
  * {name Credential.isQueryBounded_multiReduction}`isQueryBounded_multiReduction`,
    {name Credential.isQueryBounded_multiBinReduction}`…_multiBinReduction`
  * `q`
  * `q`
  * Single planted Moderator (`n ×` sum)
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
  * {name Credential.isQueryBounded_selectiveFailureSpendAdv}`…_selectiveFailureSpendAdv`
  * —
  * `7`
  * `P_CRED` `.individual` (attack)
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
    {name Credential.isQueryBounded_s6_sigReduction}`…_s6_sigReduction`
  * `q`
  * `q`
  * `sigGame` / `eufCmaExperiment` (`S6`)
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
    {name Deploy.isQueryBounded_maul}`Deploy.isQueryBounded_maul`
  * —
  * `2`
  * `Auth.game` (attacks)
*
  * {name Deploy.Mac.isQueryBounded_uncurryAdversary}`Mac.isQueryBounded_uncurryAdversary`
  * `n`
  * `3 * n`
  * `Mac` over `I × AuthRole`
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
    {name Deploy.isQueryBounded_sigAsymSufForger}`…_sigAsymSufForger`
  * `q`
  * `3 * q` / `2 * q`
  * Single-key `vqForge` / `sufCma` (loose)
*
  * {name Deploy.Sig.isQueryBounded_unpadAdversary}`Sig.isQueryBounded_unpadAdversary`
  * `n`
  * `n`
  * Unpadded `Sig`
*
  * {name Moderation.Deployment.isQueryBounded_reduction}`Deployment.isQueryBounded_reduction`
  * `n`
  * `2 * n`
  * `Auth.game` on `Moderation.Msg`
*
  * {name Moderation.WireCodec.isQueryBounded_macTaggedVqForger}`WireCodec.…_macTaggedVqForger`,
    {name Moderation.WireCodec.isQueryBounded_sigTaggedSufForger}`…_sigTaggedSufForger`
  * `n`
  * `2 * n`
  * Single-key `vqForge` / `sufCma`
*
  * {name Moderation.WireCodec.isQueryBounded_macPerRoleVqForger}`WireCodec.…_macPerRoleVqForger`,
    {name Moderation.WireCodec.isQueryBounded_sigAsymSufForger}`…_sigAsymSufForger`
  * `n`
  * `3*(2*n)` / `2*(2*n)`
  * Single-key `vqForge` / `sufCma` (loose)
:::
::::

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

# Pending: three-layer composition
%%%
tag := "pending-layers"
%%%

:::callout (kind := "pending") (title := "Not yet included in this revision")
The entry-point module {module}`MoleSpec.Composed` is currently an empty placeholder in
`lean/MoleSpec/`. Its theorems and matching chapter will connect the checked Endorsement,
Credential, and Moderation layers; neither row below is claimed as proved yet.
:::

::::scroll
:::table +header (align := left)
*
  * Layer
  * Planned goal
  * Intended statement
  * Status
*
  * Composed (3-layer)
  * End-to-end spend cap
  * Total RP spends bounded by `init_bal * L * (#Anchor grants) + authorized refunds`, via
    explicit single-primitive reductions.
  * {badge "pending"}[Pending]
*
  * Composed (3-layer)
  * End-to-end binding, revocation, privacy
  * Unified `S3a`/`S3b`/`S7`/`S9`, `S6`/`S10`/`S10b`, and `P_GRANT`/`P_CROSS`/`P_MULTI`/`P_CRED`
    across Endorsement, Credential, and Moderation.
  * {badge "pending"}[Pending]
:::
::::

# The axiom-audit contract
%%%
tag := "axiom-audit"
%%%

Continuous integration and local verification enforce three checks from `lean/`:

```
lake build --wfail --iofail
lake env lean scripts/CheckAxioms.lean
lake exe mole-spec-book
```

The axiom audit inspects *every* declaration stored in every compiled `MoleSpec.*` module—currently
6,343 declarations across 55 modules, including instances, generated declarations, and private
helper lemmas—excluding only the prose and examples under `MoleSpec.Book.*`. It enforces two
invariants:

1. *Standard axioms only:* every declaration's transitive axiom set is a subset of
   {lean}`propext`, {lean}`Classical.choice`, and {lean}`Quot.sound`. Any unfinished proof
   (`sorryAx`), any `native_decide` compiler-trust axiom, and any custom `axiom` declaration
   causes the script to list the offending declaration and exit with status `1`.
2. *Headline registry:* across the scaffold (11) and the five base-layer barrel modules (384), 395
   unique headline theorems are cataloged and verified to exist as theorems in the compiled
   environment (`Architecture`: 5, `Games`: 6, `Endorsement`: 77, `Credential`: 125, `Auth`: 8,
   `Deploy`: 61, `Moderation`: 113; the `Credential` barrel includes
   {name OracleGame.run_of_readOnly}`OracleGame.run_of_readOnly`,
   {name OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad}`…_identicalUntilBad`, and
   {name OracleGame.eval_run_eq_of_kernel}`OracleGame.eval_run_eq_of_kernel`, and the `Deploy`
   barrel includes the `Auth`/`AuthScheme` pullback theorems). `scripts/CheckAxioms.lean` checks
   its registered headline list against the compiled environment so deleting or renaming a
   registered theorem fails the build.

:::callout (kind := "note") (title := "What the audit does not check")
`CheckAxioms.lean` reads compiled `.olean` modules rather than running a second independent
kernel, and it cannot verify that a Lean definition matches the English text of an Internet-Draft
or that a theorem's hypotheses are satisfiable. Draft alignment is checked by reading each
definition beside its cited section; satisfiability is checked by the concrete `Witness`
namespaces in {ref "endorsement-witness"}[Endorsements],
{ref "credential-witness"}[Credentials], and
{ref "moderation-witness"}[The Moderation Protocol].
:::
