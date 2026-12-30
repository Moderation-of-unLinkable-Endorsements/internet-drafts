import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open MoleSpec

#doc (Manual) "Credential Reviewer Guide" =>
%%%
tag := "review-credential"
shortTitle := "Review: Credentials"
%%%

This short guide maps the Credential layer (`VOLE-ACT`, {ref "credential"}[Credentials]) in
recommended reading order: abstract games and privacy models first, then the VOLE-ACT
construction and headline theorems (including challenge binding and adaptive continuing-chain
unlinkability), and finally the named cryptographic and structural assumptions. Every
`file:line` pointer below is checked automatically by `lean/scripts/check_draft_refs.py`.

# Security games (reading order)
%%%
tag := "review-credential-games"
%%%

Start with the abstract scheme and single-Moderator games (`consGame`, `honestGame`, `binGame`),
then the multi-Moderator lift, then the privacy, adaptive-privacy, and challenge-binding games.

::::scroll
:::table +header (align := left)
*
  * Declaration
  * Location
  * Role in the Credential layer
*
  * {name Credential.ActScheme}`ActScheme`
  * `MoleSpec/Credential/Defs.lean:91`
  * Width-parametric (`Balance w`) Credential scheme syntax
*
  * {name Credential.ActPrivScheme}`ActPrivScheme`
  * `MoleSpec/Credential/Defs.lean:157`
  * Privacy-extended scheme carrying `simSetup` and simulated presentation generation
*
  * {name Credential.Ledger}`Ledger`
  * `MoleSpec/Credential/Defs.lean:179`
  * Moderator bookkeeping (`seen`, `issued`, `issuedCount`, `spent`, `HasAccepted`)
*
  * {name Credential.consGame}`consGame`
  * `MoleSpec/Credential/Defs.lean:298`
  * Single-Moderator credit-conservation (`S4`), unforgeability (`H2`), and single-use (`S5`) game
*
  * {name Credential.honestGame}`honestGame`
  * `MoleSpec/Credential/Defs.lean:468`
  * Honest-Client update-chain revocation and coverage (`S6`) game (no raw `issue`)
*
  * {name Credential.binGame}`binGame`
  * `MoleSpec/Credential/Defs.lean:565`
  * Exact two-valued (`ok = 1`, `blocked = 0`) specialization of `consGame`
*
  * {name Credential.multiGame}`multiGame`
  * `MoleSpec/Credential/MultiModerator.lean:68`
  * `n`-Moderator lift with adaptive corruption and adversary-named target `(m, out)`
*
  * {name Credential.multiGameAny}`multiGameAny`
  * `MoleSpec/Credential/MultiModerator.lean:334`
  * Simultaneous multi-Moderator lift quantifying over any uncorrupted Moderator `m`
*
  * {name Credential.storedCredGame}`storedCredGame`
  * `MoleSpec/Credential/Discharge.lean:773`
  * Single-Moderator initial-issuance authenticity game (`finalizeIssue`)
*
  * {name Credential.privRealGame}`privRealGame`
  * `MoleSpec/Credential/Privacy.lean:254`
  * Malicious-Moderator unlinkability game (real world, governed by `PairRule`)
*
  * {name Credential.pCredExperiment}`pCredExperiment`
  * `MoleSpec/Credential/Privacy.lean:411`
  * Left-or-right `P_CRED` unlinkability experiment (`b = false` vs. `b = true`)
*
  * {name Credential.adaptivePrivRealGame}`adaptivePrivRealGame`
  * `MoleSpec/Credential/AdaptivePrivacy.lean:201`
  * Adaptive continuing-chain unlinkability game (real world, arbitrary spend/refund/continue)
*
  * {name Credential.chalBindExperiment}`chalBindExperiment`
  * `MoleSpec/Credential/ChallengeBind.lean:226`
  * S3-style challenge-binding experiment (honest spend on `chal`, forgery on distinct `chal'`)
*
  * {name Credential.voleAct}`voleAct`
  * `MoleSpec/Credential/VoleAct.lean:475`
  * Salted, proof-free VOLE-ACT instantiation parameterized by `VoleActPrims` and `Binding`
*
  * {name Credential.spendRel}`spendRel`
  * `MoleSpec/Credential/VoleAct.lean:227`
  * VOLE-ACT spend relation (leaves `st.chal` unconstrained, matching the VOLE-ACT circuit)
:::
::::

# Headline theorems (reading order)
%%%
tag := "review-credential-theorems"
%%%

Review the abstract security and privacy theorems, then the VOLE-ACT discharges (including
challenge binding and adaptive continuing-chain unlinkability), and finally the ablation attacks.

::::scroll
:::table +header (align := left)
*
  * Theorem
  * Location
  * Property proved
*
  * {name Credential.s5_single_use_prob}`s5_single_use_prob`
  * `MoleSpec/Credential/Invariant.lean:157`
  * `S5`: unconditional probability-0 nullifier replay per `(m, ctx)`
*
  * {name Credential.s4_credit_conservation}`s4_credit_conservation`
  * `MoleSpec/Credential/Security.lean:195`
  * `S4`: multi-Moderator credit conservation reduced to single-Moderator `actConservationAdv`
*
  * {name Credential.h2_unforgeability}`h2_unforgeability`
  * `MoleSpec/Credential/Security.lean:219`
  * `H2`: unissued-context unforgeability (`issuedCount = 0 ∧ HasAccepted`, including `s = 0`)
*
  * {name Credential.s4_binary}`s4_binary`
  * `MoleSpec/Credential/Security.lean:326`
  * Binary `ok`/`blocked` specialization of `S4`
*
  * {name Credential.s6_revocation_sticks}`s6_revocation_sticks`
  * `MoleSpec/Credential/Security.lean:250`
  * `S6`: revoked balance-0 Credentials cannot fund any `s ≥ 1` spend
*
  * {name Credential.s6_honest_credentials_cover}`s6_honest_credentials_cover`
  * `MoleSpec/Credential/Security.lean:261`
  * `S6` coverage: accepted spends are covered by positive-balance honest notes
*
  * {name Credential.s4_credit_conservation_any}`s4_credit_conservation_any`
  * `MoleSpec/Credential/Security.lean:965`
  * Simultaneous `S4` across all uncorrupted Moderators and contexts
*
  * {name Credential.pCredAdv_le}`pCredAdv_le`
  * `MoleSpec/Credential/Privacy.lean:688`
  * `P_CRED`: update-chain unlinkability under `PairRule.joint` or `PairRule.retire`
*
  * {name Credential.pCredAdaptiveAdv_le}`pCredAdaptiveAdv_le`
  * `MoleSpec/Credential/AdaptivePrivacy.lean:722`
  * Adaptive unlinkability over continuing Credential chains (`≤ sim(F) + sim(T)`)
*
  * {name Credential.voleAct_correct}`voleAct_correct`
  * `MoleSpec/Credential/Discharge.lean:134`
  * Completeness and balance invariant of salted proof-free VOLE-ACT
*
  * {name Credential.s4_voleAct_u16}`s4_voleAct_u16`
  * `MoleSpec/Credential/Discharge.lean:478`
  * 16-bit VOLE-ACT `S4` discharge to `distAdvantage`, `ksAdv`, `sigUfAdv`, and `bindAdv`
*
  * {name Credential.h2_voleAct}`h2_voleAct`
  * `MoleSpec/Credential/Discharge.lean:500`
  * VOLE-ACT `H2` discharge (no commitment-binding term needed)
*
  * {name Credential.s6_voleAct_u16}`s6_voleAct_u16`
  * `MoleSpec/Credential/Discharge.lean:606`
  * 16-bit VOLE-ACT `S6` discharge (requires `P.sig.Correct`)
*
  * {name Credential.voleAct_stored_cred_issued}`voleAct_stored_cred_issued`
  * `MoleSpec/Credential/Discharge.lean:860`
  * Initial-issuance authenticity (`finalizeIssue`) reduced to `sigUfAdv`
*
  * {name Credential.pCredAdv_voleAct_u16_le}`pCredAdv_voleAct_u16_le`
  * `MoleSpec/Credential/Discharge.lean:273`
  * 16-bit VOLE-ACT `P_CRED` discharge to multi-query `zkAdv` and single-message hiding
*
  * {name Credential.pCredAdaptiveAdv_voleAct_u16_le}`pCredAdaptiveAdv_voleAct_u16_le`
  * `MoleSpec/Credential/AdaptivePrivacy.lean:3640`
  * 16-bit VOLE-ACT adaptive continuing-chain unlinkability discharge
*
  * {name Credential.spendRel_indep_chal}`spendRel_indep_chal`
  * `MoleSpec/Credential/ChallengeBind.lean:67`
  * Confirms `spendRel` leaves `st.chal` unconstrained (faithful to the VOLE-ACT circuit)
*
  * {name Credential.chalBindAdv_voleAct_le_hiding}`chalBindAdv_voleAct_le_hiding`
  * `MoleSpec/Credential/ChallengeBind.lean:1247`
  * S3-style challenge binding for VOLE-ACT under fresh-statement (weak) `weakSimExtractAdv`
*
  * {name Credential.chalBindAdv_voleAct_u16_le}`chalBindAdv_voleAct_u16_le`
  * `MoleSpec/Credential/ChallengeBind.lean:1275`
  * 16-bit specialization of `chalBindAdv_voleAct_le_hiding`
*
  * {name Credential.selective_failure_links}`selective_failure_links`
  * `MoleSpec/Credential/Privacy.lean:1040`
  * Sharpness: `PairRule.individual` breaks `P_CRED` with advantage `1`
*
  * {name Credential.noInit_breaks_s4}`noInit_breaks_s4`
  * `MoleSpec/Credential/Attacks.lean:849`
  * Ablation: omitting `is_init` breaks multi-Moderator `S4` with probability `1`
*
  * {name Credential.noCtx_breaks_s4}`noCtx_breaks_s4`
  * `MoleSpec/Credential/Attacks.lean:860`
  * Ablation: omitting `ctx_cred` breaks multi-Moderator `S4` with probability `1`
*
  * {name Credential.noRange_breaks_s6}`noRange_breaks_s6`
  * `MoleSpec/Credential/Attacks.lean:871`
  * Ablation: replacing integer addition by modular equality breaks `S6` with probability `1`
:::
::::

# Named cryptographic and structural assumptions
%%%
tag := "review-credential-assumptions"
%%%

All VOLE-ACT security, privacy, and challenge-binding theorems reduce to the explicit primitive
experiments and structural guards below (runtime efficiency is audited in
{ref "extractor-efficiency-audit"}[Extractor and simulator efficiency audit]).

::::scroll
:::table +header (align := left)
*
  * Assumption / interface
  * Location
  * Scope and discharge status
*
  * {name Credential.VoleActPrims}`VoleActPrims`
  * `MoleSpec/Credential/VoleAct.lean:174`
  * Primitive bundle (`sig`, deterministic-opening `com`, CRS-model `nizk`)
*
  * {name Credential.sigUfAdv}`sigUfAdv`
  * `MoleSpec/Credential/Prims.lean:101`
  * Tag signature unforgeability (`= eufCmaExperiment`, leaf assumption)
*
  * {name Credential.bindAdv}`bindAdv`
  * `MoleSpec/Credential/Prims.lean:176`
  * Commitment binding (`= bindingExperiment`, leaf assumption)
*
  * {name Credential.hideAdv}`hideAdv`
  * `MoleSpec/Credential/Prims.lean:191`
  * Multi-query commitment hiding; discharged to `q * hidingExperiment`
*
  * {name Credential.zkAdv}`zkAdv`
  * `MoleSpec/Credential/Prims.lean:295`
  * Multi-theorem adaptive zero-knowledge advantage (leaf assumption)
*
  * {name Credential.ksAdv}`ksAdv`
  * `MoleSpec/Credential/Prims.lean:383`
  * Multi-proof knowledge soundness under `extSetup` and `E`; reduced to `q * ksOneAdv`
*
  * {name Credential.ksOneAdv}`ksOneAdv`
  * `MoleSpec/Credential/Prims.lean:400`
  * Single-proof knowledge soundness with deterministic `Extractor` (leaf assumption)
*
  * {name Credential.weakSimExtractAdv}`weakSimExtractAdv`
  * `MoleSpec/Credential/ChallengeBind.lean:123`
  * Fresh-statement (weak) joint-CRS simulation-extractability for `chalBindAdv_voleAct_le*`
    (leaf assumption; bridged to `MintPresent.simExtractFailExperiment`)
*
  * {name Credential.PairRule}`PairRule`
  * `MoleSpec/Credential/Privacy.lean:89`
  * Game-level admissibility rule (`.joint` / `.retire` vs. broken `.individual`)
:::
::::
