import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open MoleSpec

#doc (Manual) "Endorsement Reviewer Guide" =>
%%%
tag := "review-endorsement"
shortTitle := "Review: Endorsements"
%%%

This short guide maps the Endorsement layer (`VOLE-IHAT`, {ref "endorsement"}[Endorsements]) in
recommended reading order for cryptographic review: first the security and privacy games, then
the headline theorems, and finally the named cryptographic and structural assumptions. Every
`file:line` pointer below names the exact declaration-start line under `lean/` and is verified
automatically by `lean/scripts/check_draft_refs.py`.

# Security games (reading order)
%%%
tag := "review-endorsement-games"
%%%

Read the abstract scheme and binding interface first, then the static rate, binding, privacy, and
key-secrecy games, and finally the adaptive multi-Moderator interactive games.

::::scroll
:::table +header (align := left)
*
  * Declaration
  * Location
  * Role in the Endorsement layer
*
  * {name Endorsement.IhatScheme}`IhatScheme`
  * `MoleSpec/Endorsement/Defs.lean:51`
  * Salted, proof-free, late-binding VOLE-IHAT syntax and correctness interface
*
  * {name Endorsement.IhatPrivScheme}`IhatPrivScheme`
  * `MoleSpec/Endorsement/Defs.lean:88`
  * Privacy extension adding commitment hiding, NIZK simulator, and `deriveNf` PRF
*
  * {name Endorsement.Binding}`Binding`
  * `MoleSpec/Endorsement/Defs.lean:101`
  * Hash binding from `(origin, issue_req)` to `(ctx_red, challenge_digest)`
*
  * {name Endorsement.rateGame}`rateGame`
  * `MoleSpec/Endorsement/Security.lean:81`
  * Fixed-Moderator issuance/redemption game for `S1` (zero-grant) and `S2` (multishow)
*
  * {name Endorsement.bindingTrace}`bindingTrace`
  * `MoleSpec/Endorsement/Binding.lean:130`
  * Single-target honest-issue trace feeding `S3a` and `S3b` non-malleability
*
  * {name Endorsement.bindingGame}`bindingGame`
  * `MoleSpec/Endorsement/Binding.lean:335`
  * Combined malleability and hash-collision experiment for `S3a`, `S3b`, and `S3_joint`
*
  * {name Endorsement.realView}`realView`
  * `MoleSpec/Endorsement/Hybrid.lean:68`
  * Batch real-world view for `P_GRANT`, `P_CROSS`, `P_MULTI`, and `H1`
*
  * {name Endorsement.keyGame}`keyGame`
  * `MoleSpec/Endorsement/KeySecrecy.lean:48`
  * Nullifier-key secrecy game for `H1` (real world)
*
  * {name Endorsement.adaptiveRateGame}`adaptiveRateGame`
  * `MoleSpec/Endorsement/Adaptive.lean:651`
  * Interactive multi-Moderator game for simultaneous adaptive `S1` and `S2`
*
  * {name Endorsement.adaptiveS3Game}`adaptiveS3Game`
  * `MoleSpec/Endorsement/Adaptive.lean:804`
  * Interactive adaptive request/origin binding game (`adaptive_S3_le`)
*
  * {name Endorsement.adaptiveUnlinkGame}`adaptiveUnlinkGame`
  * `MoleSpec/Endorsement/Adaptive.lean:1243`
  * Interactive adaptive unlinkability game with per-client abort (`adaptive_unlinkability`)
*
  * {name Endorsement.adaptiveH1Game}`adaptiveH1Game`
  * `MoleSpec/Endorsement/Adaptive.lean:1409`
  * Interactive adaptive key-secrecy game (`adaptive_H1`)
:::
::::

# Headline theorems (reading order)
%%%
tag := "review-endorsement-theorems"
%%%

Inspect the abstract game bounds first, then the primitive-level discharges and wire-level
`S.scheme` bridges, and finally the adaptive interactive counterparts.

::::scroll
:::table +header (align := left)
*
  * Theorem
  * Location
  * Property proved
*
  * {name Endorsement.S1}`S1`
  * `MoleSpec/Endorsement/Security.lean:111`
  * Zero-grant unforgeability (`g = 0` implies no accepted redemption) via `ihatOneMoreAdv`
*
  * {name Endorsement.S2}`S2`
  * `MoleSpec/Endorsement/Security.lean:123`
  * Bounded multishow (`L * g < a` redemptions bounded by `ihatOneMoreAdv`)
*
  * {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`
  * `MoleSpec/Endorsement/Discharge.lean:61`
  * Discharges `ihatOneMoreAdv` to `N`-Anchor EUF-CMA, tag CR, commitment binding, extraction
*
  * {name Endorsement.S3a}`S3a`
  * `MoleSpec/Endorsement/Binding.lean:369`
  * Issuance-request binding (`≤ ihatMalleateAdv + crAdv`)
*
  * {name Endorsement.S3b}`S3b`
  * `MoleSpec/Endorsement/Binding.lean:376`
  * Moderator/origin binding (`≤ ihatMalleateAdv + crAdv`)
*
  * {name Endorsement.S3_joint}`S3_joint`
  * `MoleSpec/Endorsement/Adaptive.lean:85`
  * Joint `(origin, issue_req)` binding under a single `bindingGame` call
*
  * {name Endorsement.crAdv_le}`crAdv_le`
  * `MoleSpec/Endorsement/Binding.lean:321`
  * Splits `crAdv` into `H.red` (16-byte) and `H.digest` (32-byte) collisions
*
  * {name Endorsement.malleability_discharge}`malleability_discharge`
  * `MoleSpec/Endorsement/Target.lean:129`
  * Discharges `ihatMalleateAdv` to sim-extract, `uniformTarget`, hiding, PRF, and ZK
*
  * {name Endorsement.P_GRANT}`P_GRANT`
  * `MoleSpec/Endorsement/Privacy.lean:60`
  * Grant and Anchor hiding (`≤ 2 * ihatSimAdv`)
*
  * {name Endorsement.P_CROSS}`P_CROSS`
  * `MoleSpec/Endorsement/Privacy.lean:78`
  * Cross-Moderator unlinkability under separated `ctx_red` (`≤ 2 * ihatSimAdv`)
*
  * {name Endorsement.P_MULTI}`P_MULTI`
  * `MoleSpec/Endorsement/Privacy.lean:97`
  * Multishow unlinkability across distinct show indices (`≤ 2 * ihatSimAdv`)
*
  * {name Endorsement.ihatSimAdv_le}`ihatSimAdv_le`
  * `MoleSpec/Endorsement/Privacy.lean:102`
  * Discharges `ihatSimAdv` to multi-theorem ZK, commitment hiding, and single-key PRF
*
  * {name Endorsement.H1}`H1`
  * `MoleSpec/Endorsement/KeySecrecy.lean:106`
  * Nullifier-key secrecy (`≤ 1 / |Nullifier| + simGap`)
*
  * {name Endorsement.H1_discharge}`H1_discharge`
  * `MoleSpec/Endorsement/KeySecrecy.lean:134`
  * Primitive discharge of `H1` via reserved show index `65535`
*
  * {name Endorsement.bindingTrace_scheme_advantage_le}`bindingTrace_scheme_advantage_le`
  * `MoleSpec/Endorsement/Binding.lean:239`
  * Wire-level `S.scheme` bridge for `bindingTrace` up to `bindingLaterVerify`
*
  * {name Endorsement.realView_scheme_advantage_le}`realView_scheme_advantage_le`
  * `MoleSpec/Endorsement/Hybrid.lean:194`
  * Wire-level `S.scheme` bridge for `realView` up to `realViewLaterVerify`
*
  * {name Endorsement.adaptive_S1S2_discharge}`adaptive_S1S2_discharge`
  * `MoleSpec/Endorsement/Adaptive.lean:772`
  * Interactive simultaneous `S1`/`S2` across all Moderators (factor `1` in `M`, discharged)
*
  * {name Endorsement.adaptive_S3_le}`adaptive_S3_le`
  * `MoleSpec/Endorsement/Adaptive.lean:847`
  * Adaptive `S3` reduced to `adaptiveMalleateAdv + crAdv`
*
  * {name Endorsement.adaptive_unlinkability}`adaptive_unlinkability`
  * `MoleSpec/Endorsement/Adaptive.lean:1336`
  * Adaptive unlinkability reduced to two `adaptiveSimAdv` terms
*
  * {name Endorsement.adaptive_H1}`adaptive_H1`
  * `MoleSpec/Endorsement/Adaptive.lean:1443`
  * Adaptive `H1` reduced to `adaptiveSimKeyAdv`
:::
::::

# Named cryptographic and structural assumptions
%%%
tag := "review-endorsement-assumptions"
%%%

The leaf assumptions and undischarged adaptive interfaces for this layer live at the following
locations (see also {ref "extractor-efficiency-audit"}[Extractor and simulator efficiency audit]).

::::scroll
:::table +header (align := left)
*
  * Assumption / interface
  * Location
  * Scope and discharge status
*
  * {name Endorsement.ihatOneMoreAdv}`ihatOneMoreAdv`
  * `MoleSpec/Endorsement/Security.lean:51`
  * Intermediate one-more advantage; discharged by `ihatOneMoreAdv_le` to EUF-CMA, tag CR, binding,
    and straight-line extraction (`ext`)
*
  * {name Endorsement.ihatMalleateAdv}`ihatMalleateAdv`
  * `MoleSpec/Endorsement/Binding.lean:298`
  * Intermediate malleability advantage; discharged by `malleability_discharge`
*
  * {name Endorsement.crAdv}`crAdv`
  * `MoleSpec/Endorsement/Binding.lean:315`
  * Unkeyed hash collision advantage on `H.red` (16-byte) and `H.digest` (32-byte)
*
  * {name Endorsement.zkAdv}`zkAdv`
  * `MoleSpec/Endorsement/GameHelpers.lean:57`
  * Multi-theorem zero-knowledge advantage for the redemption proof system (leaf assumption)
*
  * {name Endorsement.uniformTarget}`uniformTarget`
  * `MoleSpec/Endorsement/Target.lean:64`
  * Nullifier preimage resistance under chosen-key target evaluation (leaf assumption)
*
  * {name Endorsement.simGap}`simGap`
  * `MoleSpec/Endorsement/Hybrid.lean:327`
  * Real-vs-ideal view gap; discharged to ZK, hiding, and finite-domain PRF
*
  * {name Endorsement.IhatScheme.NoLaterVerifier}`IhatScheme.NoLaterVerifier`
  * `MoleSpec/Endorsement/Defs.lean:220`
  * Structural verifier-uniqueness guard avoiding later-index signature matches in `S.scheme`
*
  * {name Endorsement.bindingLaterVerify}`bindingLaterVerify`
  * `MoleSpec/Endorsement/Binding.lean:172`
  * Explicit wire-bridge escape term when `NoLaterVerifier` is omitted in `bindingTrace`
*
  * {name Endorsement.realViewLaterVerify}`realViewLaterVerify`
  * `MoleSpec/Endorsement/Hybrid.lean:98`
  * Explicit wire-bridge escape term when `NoLaterVerifier` is omitted in `realView`
*
  * {name Endorsement.adaptiveMalleateAdv}`adaptiveMalleateAdv`
  * `MoleSpec/Endorsement/Adaptive.lean:823`
  * Undischarged interactive malleability assumption for `adaptive_S3_le`
*
  * {name Endorsement.adaptiveSimAdv}`adaptiveSimAdv`
  * `MoleSpec/Endorsement/Adaptive.lean:1141`
  * Undischarged interactive simulation assumption for `adaptive_unlinkability`
*
  * {name Endorsement.adaptiveSimKeyAdv}`adaptiveSimKeyAdv`
  * `MoleSpec/Endorsement/Adaptive.lean:1167`
  * Undischarged interactive key-simulation assumption for `adaptive_H1`
:::
::::
