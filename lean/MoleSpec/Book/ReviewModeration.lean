import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open MoleSpec

#doc (Manual) "Moderation Reviewer Guide" =>
%%%
tag := "review-moderation"
shortTitle := "Review: Moderation"
%%%

This short guide maps the Moderation protocol layer (including its underlying authenticator and
deployment abstractions in {ref "auth-deploy"}[Authenticators and Deployments], the additive
`presentation_binding` and `1..64`-bit `WideBalance` extensions in
{ref "moderation"}[The Moderation Protocol], and the three-layer composition in
{ref "composed"}[Three-Layer Composition]) in recommended reading order. Every `file:line`
pointer below is checked automatically by `lean/scripts/check_draft_refs.py`.

# Security games (reading order)
%%%
tag := "review-moderation-games"
%%%

Read the abstract `AuthScheme` interface and the core `Moderation` protocol game first, then the
traced, `presentation_binding`, and parameterized-width (`1..64` bits) games, and finally the
three-layer composed games.

::::scroll
:::table +header (align := left)
*
  * Declaration
  * Location
  * Role in the Moderation and Composed layers
*
  * {name AuthScheme}`AuthScheme`
  * `MoleSpec/Auth/Defs.lean:113`
  * Multi-key authenticator abstraction supporting MACs, signatures, and lookups
*
  * {name Moderation.Fixes}`Fixes`
  * `MoleSpec/Moderation/Defs.lean:94`
  * Toggleable protocol rules (`spendNonce`, `origin`, `zeroDefault`, `oneUpdate`)
*
  * {name Moderation.Deployment}`Deployment`
  * `MoleSpec/Moderation/Defs.lean:122`
  * Multi-Moderator, multi-Relying-Party topology with possibly shared platform keys `keyOf`
*
  * {name Moderation.Msg}`Msg`
  * `MoleSpec/Moderation/Defs.lean:175`
  * Core 16-bit protocol messages (`.spend`, `.receipt`, `.refund`; unchanged by extensions)
*
  * {name Moderation.exp}`exp`
  * `MoleSpec/Moderation/Step.lean:253`
  * Core Moderation protocol security experiment (`S5`, `S7` to `S10b`, 16-bit caps)
*
  * {name Moderation.tracedExp}`tracedExp`
  * `MoleSpec/Moderation/Trace.lean:253`
  * Event-log wrapper proving strict temporal precedence and earlier-only `KeyLeaked` escapes
*
  * {name Moderation.presExp}`presExp`
  * `MoleSpec/Moderation/PresentationBinding.lean:450`
  * Additive 32-octet `presentation_binding` multi-RP moderation experiment
*
  * {name Moderation.finalizeBalanceW}`finalizeBalanceW`
  * `MoleSpec/Moderation/WideBalance.lean:108`
  * Width-parameterized (`1..64` bits) balance update enforcing `s ≤ bal` and `t' + r < 2 ^ w`
*
  * {name Moderation.expW}`expW`
  * `MoleSpec/Moderation/WideBalance.lean:642`
  * Additive parameterized-width (`1..64` bits) Moderation experiment with `Deploy.U32` wire amounts
*
  * {name Composed.Config.jointGame}`Config.jointGame`
  * `MoleSpec/Composed/Defs.lean:786`
  * Unified three-layer game (Endorsement + 16-bit Credential + Moderation)
*
  * {name Composed.Config.bindingExp}`Config.bindingExp`
  * `MoleSpec/Composed/Defs.lean:912`
  * Live-key three-phase Endorsement binding experiment (`e2e_S3a`, `e2e_S3b`)
*
  * {name Composed.Config.revGame}`Config.revGame`
  * `MoleSpec/Composed/Defs.lean:1138`
  * Honest-Client three-layer revocation game (`e2e_S6*`, `e2e_rev_*`)
*
  * {name Composed.e2ePrivGame}`e2ePrivGame`
  * `MoleSpec/Composed/Privacy.lean:358`
  * Two-hop three-layer unlinkability game (`e2e_unlinkability_dynamic`)
*
  * {name Composed.ConfigW.jointGameW}`ConfigW.jointGameW`
  * `MoleSpec/Composed/WideBalance.lean:661`
  * Additive parameterized-width (`1..64` bits, `U32` wire) composed three-layer game
:::
::::

# Headline theorems (reading order)
%%%
tag := "review-moderation-theorems"
%%%

Inspect the core Moderation theorems first (`S5`, `S7` to `S10b`, refund caps), then wire
bridges, additive `presentation_binding` and `WideBalance` theorems, and finally the composed
end-to-end bounds.

::::scroll
:::table +header (align := left)
*
  * Theorem
  * Location
  * Property proved
*
  * {name Moderation.S5_game_eq_zero}`S5_game_eq_zero`
  * `MoleSpec/Moderation/Security.lean:1113`
  * `S5`: unconditional probability-0 nullifier replay at honest Moderators
*
  * {name Moderation.S7_game_le}`S7_game_le`
  * `MoleSpec/Moderation/Security.lean:1138`
  * `S7` (tag-exact): delivered receipt authenticity bounded by `ufAdv`
*
  * {name Moderation.S7_payload_game_le}`S7_payload_game_le`
  * `MoleSpec/Moderation/Security.lean:1152`
  * `S7` (payload): receipt payload authenticity bounded by `eufAdv`
*
  * {name Moderation.S8_game_eq_zero}`S8_game_eq_zero`
  * `MoleSpec/Moderation/Security.lean:1159`
  * `S8`: unconditional no-RP-replay under `spendNonce = true`
*
  * {name Moderation.S8_global_ctx_game_le}`S8_global_ctx_game_le`
  * `MoleSpec/Moderation/Security.lean:1525`
  * Global `(ctx, nf)` replay resistance bounded by known-key `collAdv`
*
  * {name Moderation.S9_game_le}`S9_game_le`
  * `MoleSpec/Moderation/Security.lean:1173`
  * `S9`: cross-origin receipt rejection under `origin = true ∨ Injective D.keyOf`
*
  * {name Moderation.S10_game_le}`S10_game_le`
  * `MoleSpec/Moderation/Security.lean:1190`
  * `S10`: refund enforcement under `zeroDefault` and `oneUpdate` (`≤ ufAdv`)
*
  * {name Moderation.strict_revocation_game_le}`strict_revocation_game_le`
  * `MoleSpec/Moderation/Security.lean:1224`
  * Strict zero-credit revocation enforcement under `zeroDefault`, `spendNonce`, and origin binding
*
  * {name Moderation.S10b_game_le}`S10b_game_le`
  * `MoleSpec/Moderation/Security.lean:1246`
  * `S10b`: ungranted refund rejection (`≤ ufAdv`)
*
  * {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`
  * `MoleSpec/Moderation/Security.lean:1299`
  * Unconditional 16-bit refund conservation under `oneUpdate = true`
*
  * {name Moderation.S10_trace_le}`S10_trace_le`
  * `MoleSpec/Moderation/Trace.lean:1230`
  * Strict temporal precedence for `S10` with earlier-only `KeyLeaked` escape
*
  * {name Moderation.WireCodec.S10_macTagged_le_vqForge}`WireCodec.S10_macTagged_le_vqForge`
  * `MoleSpec/Moderation/Bridge.lean:658`
  * Concrete wire-level `S10` reduced to `N * vqForgeExperiment`
*
  * {name Moderation.WireCodec.S10_sigAsym_le_sufCma}`WireCodec.S10_sigAsym_le_sufCma`
  * `MoleSpec/Moderation/Bridge.lean:669`
  * Concrete asymmetric-signature `S10` reduced to `2 * N * sufCmaExperiment`
*
  * {name Moderation.WireCodec.S10_opaque_macAsciiTagged_le}`WireCodec.S10_opaque_macAsciiTagged_le`
  * `MoleSpec/Moderation/Bridge.lean:1243`
  * Opaque-receipt bridge dropping plaintext `SpendParams` (adds `collAdv`)
*
  * {name Moderation.pres_deliver_bound_macPresAsciiTagged_vqForge_le}`pres_deliver_bound_macPresAsciiTagged_vqForge_le`
  * `MoleSpec/Moderation/PresentationBinding.lean:703`
  * Multi-RP 32-octet `presentation_binding` delivery bound reduced to `vqForgeExperiment`
*
  * {name Moderation.finalizeBalanceW_eq_some_iff}`finalizeBalanceW_eq_some_iff`
  * `MoleSpec/Moderation/WideBalance.lean:113`
  * Exact characterization of `1..64`-bit balance update (`s ≤ bal` and `t' + r < 2 ^ w`)
*
  * {name Moderation.S10_wide_le}`S10_wide_le`
  * `MoleSpec/Moderation/WideBalance.lean:1511`
  * Parameterized-width (`1..64` bits, `U32` wire) `S10` bound (`≤ ufAdv`)
*
  * {name Moderation.CapOk_iff_CapOkW_16}`CapOk_iff_CapOkW_16`
  * `MoleSpec/Moderation/WideBalance.lean:1821`
  * Exact specialization of `CapOkW` to existing `CapOk` at `w = 16`
*
  * {name Moderation.WireCodec.toWireW_toWide_eq_toWire}`WireCodec.toWireW_toWide_eq_toWire`
  * `MoleSpec/Moderation/WideBalance.lean:1828`
  * Exact wire-encoding compatibility of `toWireW` with existing `toWire` at `w = 16`
*
  * {name Composed.e2e_rate_limit_u16_vole}`e2e_rate_limit_u16_vole`
  * `MoleSpec/Composed/Discharge.lean:172`
  * End-to-end 16-bit rate limit discharged to VOLE-IHAT, VOLE-ACT, and `auth.ufAdv`
*
  * {name Composed.e2e_S6_voleAct}`e2e_S6_voleAct`
  * `MoleSpec/Composed/Discharge.lean:247`
  * End-to-end revocation discharged to VOLE-ACT primitives and `auth.ufAdv`
*
  * {name Composed.e2e_unlinkability_dynamic}`e2e_unlinkability_dynamic`
  * `MoleSpec/Composed/Privacy.lean:636`
  * Two-hop dynamic end-to-end unlinkability (`2 * E[ihatSimAdv] + 2 * actSimAdvMax`)
*
  * {name Composed.voleAct_finalizeUpdate_matches_finalizeBalanceW}`voleAct_finalizeUpdate_matches_finalizeBalanceW`
  * `MoleSpec/Composed/WideBalance.lean:122`
  * Proves VOLE-ACT `finalizeUpdate` enforces the same `t' + r < 2 ^ w` overflow guard
*
  * {name Composed.e2e_rate_limit_wide}`e2e_rate_limit_wide`
  * `MoleSpec/Composed/WideBalance.lean:3494`
  * End-to-end rate limit for arbitrary `ValidBalanceWidth w` (`1..64` bits) with `U32` wire amounts
*
  * {name Composed.e2e_rate_limit_wide_16}`e2e_rate_limit_wide_16`
  * `MoleSpec/Composed/WideBalance.lean:3554`
  * 16-bit specialization of `e2e_rate_limit_wide`
:::
::::

# Named cryptographic and structural assumptions
%%%
tag := "review-moderation-assumptions"
%%%

All Moderation and Composed theorems reduce to the authenticator advantages and structural guards
below (zero NIZK extractors are invoked in `Auth`, `Deploy`, or `Moderation`; see
{ref "extractor-efficiency-audit"}[Extractor and simulator efficiency audit]).

::::scroll
:::table +header (align := left)
*
  * Assumption / interface
  * Location
  * Scope and discharge status
*
  * {name AuthScheme.ufAdv}`AuthScheme.ufAdv`
  * `MoleSpec/Auth/Adv.lean:506`
  * Multi-key strong unforgeability with role separation; discharged to `vqForge` or `sufCma`
*
  * {name AuthScheme.eufAdv}`AuthScheme.eufAdv`
  * `MoleSpec/Auth/Adv.lean:517`
  * Multi-key existential unforgeability (for `S7_payload`, `S8_nullifier`)
*
  * {name AuthScheme.collAdv}`AuthScheme.collAdv`
  * `MoleSpec/Auth/Adv.lean:784`
  * Known-key tag collision advantage (leaf assumption for `S8_*_ctx` and `opaque_ufAdv_le`)
*
  * {name Deploy.Mac.sufAdv}`Deploy.Mac.sufAdv`
  * `MoleSpec/Deploy/Instances.lean:124`
  * Multi-key MAC unforgeability; discharged to `N * vqForgeExperiment` (`sufAdv_le_vqForge`)
*
  * {name Deploy.Mac.sufAdv_le_vqForge}`Deploy.Mac.sufAdv_le_vqForge`
  * `MoleSpec/Deploy/MultiKey.lean:689`
  * Single-key reduction from i.i.d. `Fin N` MACs to `cslib-frontier` `vqForgeExperiment`
*
  * {name Deploy.Sig.sufAdv}`Deploy.Sig.sufAdv`
  * `MoleSpec/Deploy/Instances.lean:494`
  * Multi-key strong signature unforgeability; discharged to `N * sufCmaExperiment`
*
  * {name Deploy.Sig.sufAdv_le_sufCma}`Deploy.Sig.sufAdv_le_sufCma`
  * `MoleSpec/Deploy/MultiKey.lean:1088`
  * Single-key reduction from i.i.d. `Fin N` signatures to `cslib-frontier` `sufCmaExperiment`
*
  * {name Moderation.ValidBalanceWidth}`ValidBalanceWidth`
  * `MoleSpec/Moderation/WideBalance.lean:70`
  * Structural balance-width predicate (`1 ≤ w ∧ w ≤ 64`) paired with 4-octet `Deploy.U32` amounts
*
  * {name Moderation.UpdateOverflowOk}`UpdateOverflowOk`
  * `MoleSpec/Moderation/WideBalance.lean:100`
  * Explicit refund/finalize overflow condition (`t' + r < 2 ^ w`)
:::
::::
