module

public import MoleSpec.RequestBinding.MoleOnly.Rfc9421
public import MoleSpec.RequestBinding.MoleOnly.EndorsementBind
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind
public import MoleSpec.RequestBinding.MoleOnly.PresentationBind
public import MoleSpec.RequestBinding.MoleOnly.Necessity
public import MoleSpec.RequestBinding.MoleOnly.Witness

/-!
# MOLE-only HTTP request binding

This package formalizes MOLE-only request binding, where a single MOLE proof (either an Endorsement
redemption or a Credential spend) directly signs an HTTP request via its RFC 9421 Section 2.5
signature base, with no separate sender-authentication proof to tie to it.

* `MoleSpec.RequestBinding.MoleOnly.Rfc9421`: normalized HTTP requests (`HttpRequest`), RFC 9421
  Section 2.5 `SignatureBase`, `VerifyPolicy` (including `requireStrictBodyBound`), header-carried
  vs. candidate/prototype `;body` (`application/http-signed-body+cbor`) transport with explicit
  `R_inner` / `R_wire` separation, `canWrapByCarrier` / `wrapByCarrier`, full header/body
  `labelBijectionOk`, zero-circularity, downgrade/dual-carrier/non-canonical/oversized/
  digest-mismatch rejection (`maxBodyBytes` enforced on both carriers in `extractSigned` and
  `extractAny`), `SignatureBase.ValidRfc9421` and `SignatureBase.formatRfc9421_inj_on_valid` (with
  UTF-8/bit-string injectivity, `sigBase_validRfc9421`, and necessity counterexamples), and
  `HashCR` / `digestCollAdv` bridged to `Cslib.Crypto.collisionExperiment`,
  `collisionGameFor`, and `collisionGame`.
* `MoleSpec.RequestBinding.MoleOnly.EndorsementBind`: MOLE-only Endorsement request signing layered
  on `MoleSpec.Endorsement` (`challenge_digest = challengeDigest (sigBase req)`,
  `ctx_red = red orig`), proving `fastPath_equiv`, `failedVerify_preserves_nullifiers`,
  `moleOnly_ihat_S1`, `moleOnly_ihat_S2`, `moleOnly_ihat_reqBind` (plus field-specific,
  `body_strict`, `sigBase`-only keyed, wire-level, and primitive-discharge variants), and
  `moleOnly_ihat_unlink` (including multishow, cross-origin, wire-level, and primitive-discharge
  variants).
* `MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind` (re-exporting `CredentialSpendBind.Game`,
  `CredentialSpendBind.Discharge`, and `CredentialSpendBind.Interleaved`): MOLE-only Credential
  spend signing layered on `MoleSpec.Credential`
  (`challenge_digest = spendDigest sctx (sigBase req)`), proving five separate theorems (not one
  joint bound) for the same spend proof: quota conservation (`moleOnly_act_S4`, `U16`, binary
  `Standing`, `moleOnly_act_H2`), single-use replay prevention (`moleOnly_act_S5`), revocation and
  honest coverage (`moleOnly_act_S6`), request binding (`moleOnly_act_reqBind` including spend
  amount `s`, `body_strict`, `sigBase`-only `_keyed`, `actBindAdv_voleAct_le`,
  `moleOnly_act_reqBind_voleAct`, `moleOnly_act_reqBind_voleAct_u16`,
  `moleOnly_act_reqBind_body_voleAct`, `moleOnly_act_reqBind_amount_voleAct`, additive weak-SE
  `com'` binding `moleOnly_act_reqBind_com_voleAct`, additive strong-SE full-presentation binding
  `moleOnly_act_reqBind_pres_voleAct`, and the additive interleaved `.honest` game
  `moleOnly_act_interleaved_*` lifting the terminal-per-slot restriction), and unlinkability
  (`moleOnly_act_unlink` for `PairRule.joint` and `PairRule.retire`, plus
  `moleOnly_act_unlink_distinct` for distinct requests under `PairRule.retire`).
* `MoleSpec.RequestBinding.MoleOnly.PresentationBind`: opaque 32-octet `presentation_binding`
  generalization layered over `CredentialSpendBind` and `MoleSpec.Endorsement`
  (`SpendPresBinding`, `IhatPresBinding`, `DerivePresentationDigest` and
  `"MOLE-Endorsement-Presentation-v1"` instantiations, two-stage and tight `1×` shared-hash
  `AppProfile` / `rfc9421Profile` / `rfc9421TextProfile` bounds, VOLE-ACT and IHAT discharges,
  cross-purpose separation
  from `"MOLE-Redemption-Issuance-v1"`, and `redemption_context` non-contamination plus
  limit-bypass necessity).
* `MoleSpec.RequestBinding.MoleOnly.Necessity`: probability-`1` counterexamples for the core ablated
  checks, with explicit `IsQueryBounded` proofs for every oracle adversary
  (`reqFree_spend_transplant_eq_one`, `reqFree_endorsement_transplant_eq_one`,
  `omitted_body_digest_swap_eq_one`, `colliding_digest_transplant_eq_one`,
  `polluting_nullifier_dos_eq_one`, and `rawIssue_shadows_spend_nf_eq_one` showing disabling
  `rawIssue` is necessary for VOLE-ACT `UnrevealedHonestNf`-based binding).
* `MoleSpec.RequestBinding.MoleOnly.Witness`: non-vacuous concrete toy witnesses (computable
  `DeterministicEnvelopeCodec`, injective and colliding `HashCR` families, an inhabitation-only
  non-collision-resistant 32-octet `WireSpendReqBinding`, honest Endorsement and `U16` `100 → 75`
  Credential spend traces with `Pr = 1`, hypothesis-inhabitation instantiations of the main bounds,
  `Pr = 1` necessity witnesses, and `Pr = 0` verbatim-replay and non-polluting DoS baselines).

## Scope boundaries

* **Pre-normalized HTTP, `Origin`, CBOR, and `HashCR`:** `HttpRequest` holds normalized fields
  (no HTTP/1.1 vs. HTTP/2 framing, no `;key=` selectors, exact pre-normalized `Content-Type`
  matching, lowercase RFC 9110 `tchar+` header names); `Origin` models a canonicalized
  `host[:port]` under a fixed `https` scheme (no `@scheme` component). `;body` /
  `application/http-signed-body+cbor` is a candidate/prototype framing, not yet standardized, and
  `DeterministicEnvelopeCodec` abstracts canonical RFC 8949 CBOR without `< 2^64` length bounds or
  a byte-level CBOR parser. `SignatureParams.serialize` escapes `\` and `"` in a fixed parameter
  order with mandatory fields; `formatRfc9421` is not globally injective on `SignatureBase`, but is
  injective on the decidable `SignatureBase.ValidRfc9421` subset
  (`SignatureBase.formatRfc9421_inj_on_valid`; `VerifyPolicy.checkReq` alone does not enforce
  LF-freeness). `HashCR` bridges are concrete non-oracle `ProbComp` equalities requiring globally
  injective `encode` (so `formatRfc9421` cannot be wrapped directly on all of
  `SignatureBase String String`; see `digestCollAdv_formatRfc9421_le_collisionExperiment_on` and
  `Presentation.rfc9421TextProfile`), fixing `valid = true` and non-dependent `Digest`
  (concrete single-`n` only for fixed finite `Digest`), and fixing a shared `d : Param` in
  end-to-end discharges; `moleOnly_{ihat,act}_reqBind_keyed` are `sigBase`-only with unkeyed
  `bodyHash` and target `collisionGameFor` only. In `EndorsementBind` and `CredentialSpendBind`, no
  concrete domain-separation tag or length-prefixed framing is prescribed; `PresentationBind`
  supplies the proposed `"MOLE-Credential-Presentation-v1"` and `"MOLE-Endorsement-Presentation-v1"`
  domain-separated inputs (with illustrative `rfc9421ProfileLabel` for the inner profile).
* **Uniform reject and sequential execution on the nullifier fast path:** `fastPath_equiv` holds
  for a sequential/atomic `ihatVerifyStep` and its `Option C.Nullifier` reply (accept vs. reject).
  Concurrent HTTP verifiers must still perform an atomic post-verify `insert_if_absent` to prevent
  TOCTOU double-spends. Distinct error codes or verification timing can distinguish `.fastPath`
  from `.verifyFirst` on an invalid proof carrying an already-seen nullifier, and `acceptsMeta`
  (including `bodyHash`, plus `extractAny` in `ihatWireGame`) runs before the `seen` lookup.
* **Inherited Endorsement scope:** `EndorsementBind` inherits `MoleSpec.Endorsement`'s fixed-origin,
  single-policy, static-honest-Anchor `S1`/`S2`, fixed-target single-show same-nullifier binding,
  static-batch all-or-nothing-abort stored-`pk` unlinkability, plain-model deterministic
  `Extractor`, `MoleSpec.Endorsement`-defined `zkAdv`/`uniformTarget`/`targetHideCost`, and the
  draft divergences noted in `MoleSpec.Endorsement.Defs` (plus omitting the `0x7014` `Token`
  wrapper).
* **Co-located spend verification and `SpendSignMode.honest`:** `spendSignGame` co-locates proof
  verification and `Ledger` (no separate Relying Party to Moderator receipt forwarding), accepts an
  unauthenticated `sctx`, shares one fixed `VerifyPolicy` across honest signers and `submit`, does
  not bind `com'` or `π`, and proves no `.full`-mode per-client quota-theft bound. The VOLE-ACT
  binding discharge `actBindAdv_voleAct_le` holds in `SpendSignMode.honest` (where `spendSign` is
  terminal per slot, stranding change, with adaptive `corruptClient` on other currently `.live`
  slots), uses `MoleSpec.Credential.Prims`'s multi-theorem adaptive `zkAdv` and joint-CRS
  fresh-statement simulation-extractability (whereas `S4`/`H2`/`S6` take `extSetup`), and inherits
  `MoleSpec.Credential.VoleAct`'s draft divergences. `rawIssue_shadows_spend_nf_eq_one` shows
  disabling `rawIssue` is necessary (while `corruptClient` + `submit` + `refund` is a second
  unmechanized shadowing vector, and disabling `refund`/`finalize` on unmodified honest `spendSign`
  outputs is a modeling restriction). `spendPrivDistinctExperiment` gates on `ShadowClient` (no
  direct `RealState` equivalence lemma) and neither unlinkability theorem covers distinct requests
  on continuing update chains. Bridging joint-CRS simulation-extractability to Fiat-Shamir VOLEitH
  requires a separate random-oracle analysis, and reductions count oracle queries rather than
  running time.

## Headline results

The names below are listed in the form used by `headlineTheorems` in `scripts/CheckAxioms.lean`, so
that the audit can check that each still exists, is a theorem, and depends on the standard axioms
only.

```
-- MoleSpec.RequestBinding.MoleOnly.Rfc9421
`MoleSpec.RequestBinding.MoleOnly.eq_params_and_agree_of_sigBase_eq,
`MoleSpec.RequestBinding.MoleOnly.sigBase_carrier_ne,
`MoleSpec.RequestBinding.MoleOnly.sigBase_eq_of_not_mem_contentDigest,
`MoleSpec.RequestBinding.MoleOnly.origin_eq_of_sigBase_eq,
`MoleSpec.RequestBinding.MoleOnly.bodyHash_eq_of_sigBase_eq,
`MoleSpec.RequestBinding.MoleOnly.body_eq_or_coll_of_sigBase_eq,
`MoleSpec.RequestBinding.MoleOnly.eq_or_body_coll_of_sigBase_eq,
`MoleSpec.RequestBinding.MoleOnly.DeterministicEnvelopeCodec.decode_injective_on_some,
`MoleSpec.RequestBinding.MoleOnly.isSome_wrapByCarrier,
`MoleSpec.RequestBinding.MoleOnly.extractHeader_wrapHeader,
`MoleSpec.RequestBinding.MoleOnly.extractBody_wrapBody,
`MoleSpec.RequestBinding.MoleOnly.wrapBody_zero_circularity,
`MoleSpec.RequestBinding.MoleOnly.wrapHeader_zero_circularity,
`MoleSpec.RequestBinding.MoleOnly.extractAny_wrapHeader,
`MoleSpec.RequestBinding.MoleOnly.extractAny_wrapBody,
`MoleSpec.RequestBinding.MoleOnly.extractHeader_rejects_body_params,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_header_params,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_wrapHeader,
`MoleSpec.RequestBinding.MoleOnly.extractHeader_rejects_wrapBody,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_dual_carrier,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_unlisted_body_label,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_noncanonical,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_wire_digest_mismatch,
`MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_oversized,
`MoleSpec.RequestBinding.MoleOnly.SignatureParams.serialize_carrier_ne,
`MoleSpec.RequestBinding.MoleOnly.utf8Octets_injective,
`MoleSpec.RequestBinding.MoleOnly.PrintableAscii.not_mem_lf,
`MoleSpec.RequestBinding.MoleOnly.PrintableAscii.not_mem_cr,
`MoleSpec.RequestBinding.MoleOnly.ComponentValue.renderText_inj_of_matchesId,
`MoleSpec.RequestBinding.MoleOnly.SignatureParams.PrintableAsciiStrings.lfFreeStrings,
`MoleSpec.RequestBinding.MoleOnly.HttpRequest.PrintableAsciiValues.lfFreeValues,
`MoleSpec.RequestBinding.MoleOnly.sigBase_validRfc9421,
`MoleSpec.RequestBinding.MoleOnly.sigBase_validRfc9421_of_printableAscii,
`MoleSpec.RequestBinding.MoleOnly.escapeSfString_append_quote_inj,
`MoleSpec.RequestBinding.MoleOnly.ComponentId.serialize_inj_on_valid,
`MoleSpec.RequestBinding.MoleOnly.SignatureParams.serialize_inj_on_valid,
`MoleSpec.RequestBinding.MoleOnly.SignatureBase.formatRfc9421_inj_on_valid,
`MoleSpec.RequestBinding.MoleOnly.utf8Octets_formatRfc9421_inj_on_valid,
`MoleSpec.RequestBinding.MoleOnly.bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid,
`MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_lf,
`MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_lf_sigBase,
`MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_tag_erasure,
`MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_reserved_header,
`MoleSpec.RequestBinding.MoleOnly.SignatureBase.encodeBits_injective,
`MoleSpec.RequestBinding.MoleOnly.digestCollAdv_eq_zero_of_injective,
`MoleSpec.RequestBinding.MoleOnly.HashCR.eval_collExperiment_eq,
`MoleSpec.RequestBinding.MoleOnly.HashCR.digestCollAdv_eq_collisionExperiment,
`MoleSpec.RequestBinding.MoleOnly.HashCR.keyedCollAdv_eq_collisionGameFor,
`MoleSpec.RequestBinding.MoleOnly.HashCR.keyedCollAdv_eq_collisionGame,
`MoleSpec.RequestBinding.MoleOnly.HashCR.digestCollAdv_toFixedBytes_eq,
`MoleSpec.RequestBinding.MoleOnly.digestCollAdv_le_collisionExperiment_on,
`MoleSpec.RequestBinding.MoleOnly.digestCollAdv_formatRfc9421_le_collisionExperiment_on,
-- MoleSpec.RequestBinding.MoleOnly.EndorsementBind
`MoleSpec.RequestBinding.MoleOnly.verifyRedeem_eq_some_nf,
`MoleSpec.RequestBinding.MoleOnly.fastPath_replay_skips_verify,
`MoleSpec.RequestBinding.MoleOnly.ihatVerifyStep_fastPath_eq_verifyFirst,
`MoleSpec.RequestBinding.MoleOnly.failedVerify_preserves_nullifiers,
`MoleSpec.RequestBinding.MoleOnly.failedVerify_preserves_nullifiers_pr,
`MoleSpec.RequestBinding.MoleOnly.fastPath_equiv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_single_use_pr,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqGrantAdv,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqOneMore,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqSingleKeyForger,
`MoleSpec.RequestBinding.MoleOnly.length_le_ihatReqRedeemExtract,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S1,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S2,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S1_discharge,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S2_discharge,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatWireToReq,
`MoleSpec.RequestBinding.MoleOnly.ihatWire_fastPath_equiv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_wire_S1,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_wire_S2,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_sigBase,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_origin,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_origin_ctxRed,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_covered,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_carrier_bind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_body,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_body_strict,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_of_bodyHash_inj,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_discharge,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_keyed,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_extract,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_zk,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_prf,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_wire,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_grant,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_multishow,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_cross,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_discharge,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_wire,
-- MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind (Game, Discharge, end-to-end)
`MoleSpec.RequestBinding.MoleOnly.spend_failedVerify_preserves_nullifiers,
`MoleSpec.RequestBinding.MoleOnly.revoked_client_cannot_spendSign,
`MoleSpec.RequestBinding.MoleOnly.spendSignGame_inv,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_multiSpendSignReduction,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S5,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S5_multi,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendConsAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_multi,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_binSpendToSpendSign,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_binary,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2_multi,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendHonestAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_cover,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_all,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_multi,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct_ksOne,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_binary_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct_ksOne,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_all_voleAct,
`MoleSpec.RequestBinding.MoleOnly.length_le_spendCons_ksReduction,
`MoleSpec.RequestBinding.MoleOnly.length_le_spendHonest_ksReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendCons_sigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendForge_sigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendHonest_sigReduction,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_sigBase,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_spendCtx,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_origin,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_covered,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_carrier_bind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_amount,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body_strict,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_of_bodyHash_inj,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_multi,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_keyed,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendWireToInner,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_wire,
`MoleSpec.RequestBinding.MoleOnly.eval_fst_simExtOfSimSetup,
`MoleSpec.RequestBinding.MoleOnly.eval_crsSimExtractExperiment_eq_simExtractFail,
`MoleSpec.RequestBinding.MoleOnly.crsSimExtractAdv_eq_zero_of_sound,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindHideReduction,
`MoleSpec.RequestBinding.MoleOnly.actBindAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_amount_voleAct,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivToAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_two_mul_of_class,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_two_mul,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_distinctPairAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_distinct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct_hiding,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_distinct_voleAct,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPriv_zkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPriv_hideReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivDistinct_zkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivDistinct_hideReduction,
-- MoleSpec.RequestBinding.MoleOnly.PresentationBind
`MoleSpec.RequestBinding.MoleOnly.credPresentationInput_empty_ne_nonempty,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind_draft,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S5,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S4,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_H2,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S6,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_profile,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_draft_sameHash,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_rfc9421_draft,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind_draft_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_draft_voleAct,
`MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.toReqBindingAt_bind_eq,
`MoleSpec.RequestBinding.MoleOnly.ihat_crAdv_le_digestCollAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_discharge,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_draft,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_draft16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_profile_bind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_profile_bind_draft_sameHash,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_rfc9421_bind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_rfc9421Text_bind,
`MoleSpec.RequestBinding.MoleOnly.ihat_rfc9421_req_eq_or_body_coll,
`MoleSpec.RequestBinding.MoleOnly.endorsePres_ne_issuance_or_coll,
`MoleSpec.RequestBinding.MoleOnly.endorsePurposeInput_ne_of_isLeft_ne,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_cross_purpose_bind,
`MoleSpec.RequestBinding.MoleOnly.ihatPres_coord_indep_pb,
`MoleSpec.RequestBinding.MoleOnly.ihatPres_nullifier_indep_pb,
`MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_distinct_coords,
`MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_bypasses_limit,
`MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_valid_witness,
-- MoleSpec.RequestBinding.MoleOnly.Necessity
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendTransplantAdv,
`MoleSpec.RequestBinding.MoleOnly.reqFree_spend_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.colliding_spend_digest_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.chalFree_spend_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.omitted_body_digest_swap_eq_one,
`MoleSpec.RequestBinding.MoleOnly.colliding_body_digest_swap_eq_one,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_rawIssueShadowAdv,
`MoleSpec.RequestBinding.MoleOnly.rawIssue_shadows_spend_nf_eq_one,
`MoleSpec.RequestBinding.MoleOnly.reqFree_endorsement_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.colliding_digest_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.chalFree_endorsement_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.omitted_body_digest_swap_ihat_eq_one,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_pollutingDosAdv,
`MoleSpec.RequestBinding.MoleOnly.polluting_nullifier_dos_eq_one,
`MoleSpec.RequestBinding.MoleOnly.fastPath_no_polluting_dos_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.verifyFirst_no_polluting_dos_eq_zero,
-- MoleSpec.RequestBinding.MoleOnly.Witness
`MoleSpec.RequestBinding.MoleOnly.Witness.bitEnvelopeCodec_rejects_bad_octet,
`MoleSpec.RequestBinding.MoleOnly.Witness.bitEnvelopeCodec_rejects_trailing,
`MoleSpec.RequestBinding.MoleOnly.Witness.req0_wrapBody_zero_circularity,
`MoleSpec.RequestBinding.MoleOnly.Witness.req0_extractBody_rejects_noncanonical,
`MoleSpec.RequestBinding.MoleOnly.Witness.formatRfc9421_body_example,
`MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestSpend100To75Adv,
`MoleSpec.RequestBinding.MoleOnly.Witness.honest_spend_100_to_75_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestSpendWireAdv,
`MoleSpec.RequestBinding.MoleOnly.Witness.honest_spend_wire_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_reqBind_le,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_reqBind_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S4_le_eufCma,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_H2_le_eufCma,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S6_le_eufCma,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S5_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_spendTransplant_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_reqFree_spend_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_colliding_spend_digest_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_omitted_body_digest_swap_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_colliding_body_digest_swap_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_rawIssue_shadows_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_spendPrivAdv_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_spendPrivDistinctAdv_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_chalFree_spend_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestIhatReqAdv,
`MoleSpec.RequestBinding.MoleOnly.Witness.honest_ihat_req_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestIhatWireAdv,
`MoleSpec.RequestBinding.MoleOnly.Witness.honest_ihat_wire_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqBind_le,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqBind_discharge,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_S1_le,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_S2_le,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_transplant_bound_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqFree_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_colliding_digest_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_chalFree_transplant_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_omitted_body_digest_swap_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_polluting_dos_eq_one,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_fastPath_no_dos_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_verifyFirst_no_dos_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_multishow_eq_zero,
`MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_cross_eq_zero,
-- CredentialSpendBind: weak-SE com', strong-SE full-pres, and interleaved .honest
`MoleSpec.RequestBinding.MoleOnly.isCostBounded_spendNoteCreateCost_of_queryBounded,
`MoleSpec.RequestBinding.MoleOnly.actBindAdv_le_actBindComAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_comOnly,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com,
`MoleSpec.RequestBinding.MoleOnly.actBindComAdv_le_actBindPresAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_presOnly,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres,
`MoleSpec.RequestBinding.MoleOnly.crsSimExtractAdv_le_strongCrsSimExtractAdv,
`MoleSpec.RequestBinding.MoleOnly.strongCrsSimExtractAdv_eq_zero_of_sound,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresStrongSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComHideReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresHideReduction,
`MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_noteQueries,
`MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_hiding_noteQueries,
`MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le_noteQueries,
`MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_comOnly_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres_voleAct_u16,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_presOnly_voleAct,
`MoleSpec.RequestBinding.MoleOnly.interleavedSpendSignGame_inv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_S5,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedConsAdv,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_S4,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_H2,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_com,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_pres,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindComZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindPresZkReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresStrongSeReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresSigReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindHideReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComHideReduction,
`MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresHideReduction,
`MoleSpec.RequestBinding.MoleOnly.actBindInterleavedAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindInterleavedAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.actBindComInterleavedAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindComInterleavedAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.actBindPresInterleavedAdv_voleAct_le,
`MoleSpec.RequestBinding.MoleOnly.actBindPresInterleavedAdv_voleAct_le_hiding,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_com_voleAct,
`MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_pres_voleAct
```
-/
