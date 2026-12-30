import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open MoleSpec
open MoleSpec.RequestBinding

#doc (Manual) "Request Binding Reviewer Guide" =>
%%%
tag := "review-request-binding"
shortTitle := "Review: Request Binding"
%%%

This short guide maps the Request Binding layer ({ref "request-binding"}[Request Binding]) across
all three sub-packages in recommended reading order: shared opaque `presentation_binding` profiles
(`Presentation`), Mode 1 MOLE-only HTTP request signing (`MoleOnly`, including the weak-SE `com'`
vs. strong-SE full-presentation split and interleaved `.honest` game), and Mode 2 external sender
authentication (`Sender`, including malicious-Moderator binding and uniform 32-octet random-nonce
birthday bounds). Every `file:line` pointer below is checked automatically by
`lean/scripts/check_draft_refs.py`.

# Security games (reading order)
%%%
tag := "review-reqbind-games"
%%%

Start with the shared `AppProfile` contract, then Mode 1a (Endorsement signing), Mode 1b
(Credential spend signing and its interleaved `.honest` extension), and finally Mode 2 (honest-
and malicious-Moderator sender binding, hiding, and random 32-octet nonce games).

::::scroll
:::table +header (align := left)
*
  * Declaration
  * Location
  * Role in the Request Binding layer
*
  * {name Presentation.AppProfile}`AppProfile`
  * `MoleSpec/RequestBinding/Presentation.lean:110`
  * Shared opaque 32-octet `presentation_binding` profile (`≥ 128`-bit blinding, label separation)
*
  * {name Presentation.presBindRomGame}`presBindRomGame`
  * `MoleSpec/RequestBinding/Presentation.lean:601`
  * Single-challenge random-oracle Moderator-hiding game (`≤ 2 * qH / 2 ^ 128`)
*
  * {name MoleOnly.HttpRequest}`HttpRequest`
  * `MoleSpec/RequestBinding/MoleOnly/Rfc9421.lean:243`
  * Normalized HTTP request model for RFC 9421 Section 2.5 and candidate `;body` framing
*
  * {name MoleOnly.VerifyPolicy}`VerifyPolicy`
  * `MoleSpec/RequestBinding/MoleOnly/Rfc9421.lean:659`
  * Verifier policy (`requireFullCoverage`, `requireContentDigest`, `requireStrictBodyBound`)
*
  * {name MoleOnly.ihatReqGame}`ihatReqGame`
  * `MoleSpec/RequestBinding/MoleOnly/EndorsementBind.lean:482`
  * Mode 1a Endorsement request-signing game (`.fastPath` vs. `.verifyFirst`)
*
  * {name MoleOnly.SpendSignMode}`SpendSignMode`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:224`
  * Mode 1b oracle toggle (`.full` vs. `.honest` terminal-per-slot spend signing)
*
  * {name MoleOnly.spendSignGame}`spendSignGame`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:529`
  * Mode 1b Credential spend-signing game (`S4`, `H2`, `S5`, `S6`, and `reqBind`)
*
  * {name MoleOnly.interleavedSpendSignGame}`interleavedSpendSignGame`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Interleaved.lean:235`
  * Additive interleaved `.honest` game allowing `spendSign`, `submit`, `refund`, and `finalize`
*
  * {name MoleOnly.spendPrivExperiment}`spendPrivExperiment`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:3519`
  * Mode 1b spend-signed request unlinkability (shared request per pair)
*
  * {name MoleOnly.spendPrivDistinctExperiment}`spendPrivDistinctExperiment`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:3740`
  * Mode 1b distinct-request unlinkability under `PairRule.retire`
*
  * {name Sender.game}`Sender.game`
  * `MoleSpec/RequestBinding/Sender/Defs.lean:789`
  * Mode 2 honest-Moderator game for Prop. 1 (binding), Prop. 2 (vouching), and `PresBound`
*
  * {name Sender.senderHidingGame}`senderHidingGame`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:200`
  * Mode 2 Prop. 3 Moderator-hiding game (distinct/counter nonces)
*
  * {name Sender.randNonceHidingGame}`randNonceHidingGame`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:1613`
  * Additive Prop. 3 hiding game sampling uniform random 32-octet nonces (`+ q(q-1)/2^257`)
*
  * {name Sender.malModGame}`malModGame`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:198`
  * Mode 2 malicious-Moderator sender-binding game (adversary holds `k` + `forge`, counter nonces)
*
  * {name Sender.randMalModGame}`randMalModGame`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:3152`
  * Additive malicious-Moderator binding game sampling uniform random 32-octet nonces
:::
::::

# Headline theorems (reading order)
%%%
tag := "review-reqbind-theorems"
%%%

Review shared `presentation_binding` theorems first, then Mode 1a, Mode 1b (highlighting the split
between weak-SE `com'` binding and strong-SE full-presentation binding plus the interleaved
`.honest` theorems), and finally Mode 2 binding, vouching, hiding, and malicious-Moderator bounds.

::::scroll
:::table +header (align := left)
*
  * Theorem
  * Location
  * Property proved
*
  * {name Presentation.digestCollAdv_twoStage_sameHash_le}`digestCollAdv_twoStage_sameHash_le`
  * `MoleSpec/RequestBinding/Presentation.lean:315`
  * Tight `1x` shared-hash collision composition across inner `AppProfile` and outer digest
*
  * {name Presentation.presBind_rom_hiding_le_128}`presBind_rom_hiding_le_128`
  * `MoleSpec/RequestBinding/Presentation.lean:988`
  * Random-oracle Moderator hiding (`≤ 2 * qH / 2 ^ 128`) for `≥ 128`-bit blinding
*
  * {name MoleOnly.SignatureBase.formatRfc9421_inj_on_valid}`formatRfc9421_inj_on_valid`
  * `MoleSpec/RequestBinding/MoleOnly/Rfc9421.lean:2160`
  * Injectivity of RFC 9421 text serialization on `ValidRfc9421` signature bases
*
  * {name MoleOnly.fastPath_equiv}`fastPath_equiv`
  * `MoleSpec/RequestBinding/MoleOnly/EndorsementBind.lean:502`
  * Exact equivalence of nullifier-first `.fastPath` and `.verifyFirst` (sequential/atomic)
*
  * {name MoleOnly.moleOnly_ihat_reqBind_discharge}`moleOnly_ihat_reqBind_discharge`
  * `MoleSpec/RequestBinding/MoleOnly/EndorsementBind.lean:1544`
  * Mode 1a Endorsement request binding discharged to VOLE-IHAT primitives and `HashCR`
*
  * {name MoleOnly.moleOnly_ihat_cross_purpose_bind}`moleOnly_ihat_cross_purpose_bind`
  * `MoleSpec/RequestBinding/MoleOnly/PresentationBind.lean:925`
  * Domain separation between Endorsement presentation binding and redemption issuance
*
  * {name MoleOnly.moleOnly_act_S4_voleAct}`moleOnly_act_S4_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:3264`
  * Mode 1b quota conservation (`S4`) discharged to VOLE-ACT primitives (all modes)
*
  * {name MoleOnly.moleOnly_act_S6_voleAct}`moleOnly_act_S6_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:3358`
  * Mode 1b revocation (`S6`) discharged to VOLE-ACT primitives (`.honest`)
*
  * {name MoleOnly.moleOnly_act_reqBind_voleAct}`moleOnly_act_reqBind_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind.lean:104`
  * Original Mode 1b request binding covering `(req, sctx, sb, s)` under weak SE (`.honest`)
*
  * {name MoleOnly.actBindComAdv_voleAct_le_hiding_noteQueries}`actBindComAdv_voleAct_le_hiding_noteQueries`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Discharge.lean:4774`
  * Weak-SE `com'` discharge tightened to note-creating queries `qNote`
*
  * {name MoleOnly.moleOnly_act_reqBind_com_voleAct}`moleOnly_act_reqBind_com_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind.lean:278`
  * Additive weak-SE request + `com'` binding protecting Client change/refund without strong SE
*
  * {name MoleOnly.moleOnly_act_reqBind_pres_voleAct}`moleOnly_act_reqBind_pres_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind.lean:393`
  * Additive strong-SE full-presentation binding (`e.pres ≠ a.pres`, including proof `π`)
*
  * {name MoleOnly.moleOnly_act_interleaved_S4}`moleOnly_act_interleaved_S4`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Interleaved.lean:885`
  * Interleaved `.honest` quota conservation (`S4`)
*
  * {name MoleOnly.moleOnly_act_interleaved_reqBind_com_voleAct}`moleOnly_act_interleaved_reqBind_com_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Interleaved.lean:6230`
  * Interleaved `.honest` weak-SE request + `com'` VOLE-ACT discharge
*
  * {name MoleOnly.moleOnly_act_interleaved_reqBind_pres_voleAct}`moleOnly_act_interleaved_reqBind_pres_voleAct`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Interleaved.lean:6278`
  * Interleaved `.honest` strong-SE full-presentation VOLE-ACT discharge
*
  * {name MoleOnly.moleOnly_act_unlink_voleAct_hiding}`moleOnly_act_unlink_voleAct_hiding`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Game.lean:4028`
  * Mode 1b spend-signed request unlinkability (shared request per pair)
*
  * {name Sender.binding_std_euf}`binding_std_euf`
  * `MoleSpec/RequestBinding/Sender/Binding.lean:1570`
  * Mode 2 Prop. 1 sender binding in `Mode.commit` (`≤ msch.eufAdv + bind`)
*
  * {name Sender.bound_presBound_and_vouched_std_euf}`bound_presBound_and_vouched_std_euf`
  * `MoleSpec/RequestBinding/Sender/Vouching.lean:634`
  * Joint Mode 2 sender binding, receipt `presentation_binding`, and sender vouching
*
  * {name Sender.hiding_opt_prf_draft_32}`hiding_opt_prf_draft_32`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:1015`
  * Mode 2 Prop. 3 Moderator hiding (32-octet SHA-256 commitment, distinct nonces)
*
  * {name Sender.hiding_opt_prf_hmac32}`hiding_opt_prf_hmac32`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:1316`
  * Standard-model PRF-only Prop. 3 hiding for HMAC-SHA-256 commitments (distinct nonces)
*
  * {name Sender.hiding_opt_prf_draft_rand32}`hiding_opt_prf_draft_rand32`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:1981`
  * Additive uniform 32-octet random-nonce Prop. 3 hiding (SHA-256, `+ q(q-1)/2^257`)
*
  * {name Sender.hiding_opt_prf_hmac32_rand32}`hiding_opt_prf_hmac32_rand32`
  * `MoleSpec/RequestBinding/Sender/Hiding.lean:2009`
  * Additive uniform 32-octet random-nonce Prop. 3 hiding (HMAC-SHA-256, `+ q(q-1)/2^257`)
*
  * {name Sender.malMod_binding_commit_draft32}`malMod_binding_commit_draft32`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:2150`
  * Malicious-Moderator Prop. 1 binding (SHA-256 secret-prefix MAC, counter nonces)
*
  * {name Sender.malMod_binding_commit_hmac32}`malMod_binding_commit_hmac32`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:2192`
  * Malicious-Moderator Prop. 1 binding (HMAC-SHA-256, counter nonces)
*
  * {name Sender.malMod_binding_commit_draft32_randNonce}`malMod_binding_commit_draft32_randNonce`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:4001`
  * Additive random 32-octet nonce malicious-Moderator binding (SHA-256, `+ q(q-1)/2^257`)
*
  * {name Sender.malMod_binding_commit_hmac32_randNonce}`malMod_binding_commit_hmac32_randNonce`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:4039`
  * Additive random 32-octet nonce malicious-Moderator binding (HMAC-SHA-256, `+ q(q-1)/2^257`)
:::
::::

# Named cryptographic and structural assumptions
%%%
tag := "review-reqbind-assumptions"
%%%

Key leaf assumptions and explicit primitive-bridge boundaries in Request Binding (see
{ref "extractor-efficiency-audit"}[Extractor and simulator efficiency audit] for extractor
runtime accounting).

::::scroll
:::table +header (align := left)
*
  * Assumption / interface
  * Location
  * Scope and discharge status
*
  * {name MoleOnly.HashCR}`HashCR`
  * `MoleSpec/RequestBinding/MoleOnly/Rfc9421.lean:2507`
  * Concrete collision-resistant hash wrapper bridged to `cslib-frontier` `collisionExperiment`
*
  * {name MoleOnly.crsSimExtractAdv}`crsSimExtractAdv`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Discharge.lean:162`
  * Fresh-statement (weak) joint-CRS simulation-extractability; sufficient for `(req, sctx, sb, s)`
    and `com'` binding (`moleOnly_act_*reqBind_com_voleAct`)
*
  * {name MoleOnly.strongCrsSimExtractAdv}`strongCrsSimExtractAdv`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Discharge.lean:272`
  * Strong joint-CRS simulation-extractability (forged `(stmt, pi)` not in simulation log);
    needed for `e.pres ≠ a.pres` (`moleOnly_act_*reqBind_pres_voleAct`); showing strong SE for
    Fiat-Shamir VOLEitH remains an open primitive-bridge item (tracking item 5)
*
  * {name MoleOnly.crsSimExtractAdv_le_strongCrsSimExtractAdv}`crsSimExtractAdv_le_strongCrsSimExtractAdv`
  * `MoleSpec/RequestBinding/MoleOnly/CredentialSpendBind/Discharge.lean:280`
  * Proves weak SE is bounded by strong SE
*
  * {name Sender.Mode}`Sender.Mode`
  * `MoleSpec/RequestBinding/Sender/Defs.lean:178`
  * Stateful `.keep` vs. mandatory-commitment `.commit` (and ablated `.commitOmitUnauth`)
*
  * {name Sender.SaltSource}`Sender.SaltSource`
  * `MoleSpec/RequestBinding/Sender/Defs.lean:257`
  * RP-only salt derivation (`ofFn`, `prf` under independent `k_rp`, `fresh`)
*
  * {name Sender.sameSaltBindAdv}`sameSaltBindAdv`
  * `MoleSpec/RequestBinding/Sender/Binding.lean:1300`
  * Same-salt commitment binding advantage; discharged to `bindingExperiment` / `hashCollExp`
*
  * {name Sender.saltMacGame}`saltMacGame`
  * `MoleSpec/RequestBinding/Sender/Moderator.lean:443`
  * Secret-salt MAC game for malicious-Moderator binding (discharged to `PRF + q * vqForge`)
*
  * {name Sender.coverAdv}`coverAdv`
  * `MoleSpec/RequestBinding/Sender/Vouching.lean:94`
  * Coverage collision advantage for Prop. 2 vouching (`= 0` under `CoversRequest`)
*
  * {name Sender.digestAdv}`digestAdv`
  * `MoleSpec/RequestBinding/Sender/Vouching.lean:118`
  * Unkeyed body-digest collision advantage (e.g., RFC 9530 `Content-Digest`)
:::
::::
