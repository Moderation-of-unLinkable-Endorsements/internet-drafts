import VersoManual
import MoleSpec.RequestBinding
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal
open MoleSpec
open MoleSpec.RequestBinding.Presentation
open MoleSpec.RequestBinding.MoleOnly
open MoleSpec.RequestBinding.Sender

#doc (Manual) "Request Binding" =>
%%%
tag := "request-binding"
shortTitle := "Request binding"
%%%

A Relying Party receiving a MOLE presentation over HTTP can bind it to a request in two distinct
modes, and *both* are checked side by side in {module}`MoleSpec.RequestBinding`. In
*Mode 1 (MOLE-only request signing)*, a single MOLE proof—either an Endorsement redemption
(Mode 1a) or a Credential spend (Mode 1b)—directly signs the canonical RFC 9421 HTTP signature base
and proves authorization or quota, with no separate sender credential. In
*Mode 2 (MOLE plus external sender authentication)*, the Relying Party receives _both_ a MOLE
Receipt and separate evidence of who sent the HTTP request—such as an RFC 9421 HTTP Message
Signature (as in Web Bot Auth), a DPoP proof (RFC 9449), a client TLS certificate, a TLS exporter
value, a cookie, or a bearer token—and attributes the spend to that sender. Without binding the two
together, anyone who obtains a Receipt can deliver it to `response_url` under their own
credentials.

The opening section covers the shared {module}`MoleSpec.RequestBinding.Presentation` module
(38 registered headline theorems), formalizing the proposed 32-octet opaque `presentation_binding`
application-profile contract (`AppProfile`, `≥ 128`-bit blinding, collision composition,
illustrative RFC 9421 bit-encoded and text-form profiles and the platform-signed `Signature-Agent`
profile, standard-model and
random-oracle-model Moderator hiding, and guessing/linking attacks). The next six sections cover
{module}`MoleSpec.RequestBinding.MoleOnly` (Mode 1: eight submodules plus the
`RequestBinding.MoleOnly` barrel, 256 registered headline theorems), layering RFC 9421 Section 2.5
signature bases (including text-form `formatRfc9421` injectivity on `ValidRfc9421`), candidate
`;body` framing, `HashCR` collision-resistance bridges, and the opaque
`presentation_binding` generalization (`MoleOnly.PresentationBind`) on top of
{module}`MoleSpec.Endorsement` and {module}`MoleSpec.Credential`. The remaining nine sections cover
{module}`MoleSpec.RequestBinding.Sender` (Mode 2: nine submodules plus the `RequestBinding.Sender`
barrel, 366 registered headline theorems), transcribing the updated proposed `sender-binding`
section ("Binding a Spend to the Sender of a Request") extending `{#spend-context}` of
`draft-authors-mole-moderator-protocol` (fixed 32-octet lengths, reserved `"none" || 0x00`
unauthenticated sentinel, mandatory commitment in `Mode.commit`, both the plain SHA-256 and
additive HMAC-SHA-256 commitment variants, two-way authentication-status
rejection, authenticated-or-not hiding, and malicious-Moderator binding in `Sender.Moderator`)
together with receipt-carried `presentation_binding` and platform-signed `Signature-Agent`
composition, alongside four concrete sender-authenticator families, necessity counterexamples, and
consistency witnesses.

{requestBindingFlowFigure}

::::scroll
:::table +header (align := left)
*
  * Submodule
  * Topic / property
  * Main Lean results
  * Result
*
  * `Presentation`
  * Shared: `AppProfile`, blinding, ROM hiding, attacks
  * {name AppProfile.encode_injective}`AppProfile.encode_inj…`,
    {name digestCollAdv_twoStage_sameHash_le}`…_twoStage_sameHash_le`,
    {name}`presBind_rom_hiding_le_128`,
    {name unblinded_presBind_guess_eq_one}`unblinded_…_eq_one`
  * {badge "proved"}[≤ 2qH/2¹²⁸] / {badge "attack"}[1]
*
  * `MoleOnly.Rfc9421`
  * Mode 1: RFC 9421, `;body`, `HashCR`
  * {name eq_or_body_coll_of_sigBase_eq}`eq_or_body_coll_…`,
    {name wrapBody_zero_circularity}`wrapBody_zero_circ…`,
    {name SignatureBase.encodeBits_injective}`encodeBits_injective`,
    {name SignatureBase.formatRfc9421_inj_on_valid}`formatRfc9421_inj_on_valid`,
    {name HashCR.digestCollAdv_eq_collisionExperiment}`…_eq_collisionExperiment`
  * {badge "proved"}[exact / inj]
*
  * `MoleOnly.EndorsementBind`
  * Mode 1a: IHAT fast path, `S1`/`S2`, bind, unlink
  * {name}`fastPath_equiv`, {name}`moleOnly_ihat_S1_discharge`,
    {name moleOnly_ihat_reqBind_discharge}`…_ihat_reqBind_discharge`,
    {name moleOnly_ihat_unlink_discharge}`…_ihat_unlink_discharge`
  * {badge "zero"}[0] / {badge "proved"}[Discharged]
*
  * `…SpendBind.Game`
  * Mode 1b: `S4`/`H2`/`S5`/`S6`, bind, unlink
  * {name}`moleOnly_act_S5`, {name}`moleOnly_act_S4_voleAct`,
    {name}`moleOnly_act_S6_voleAct`, {name}`moleOnly_act_reqBind`,
    {name}`moleOnly_act_unlink_distinct`
  * {badge "zero"}[0] / {badge "proved"}[Discharged]
*
  * `…SpendBind.Discharge`
  * Mode 1b: VOLE-ACT `actBindAdv` (`.honest`)
  * {name eval_crsSimExtractExperiment_eq_simExtractFail}`eval_crsSimExtract…`,
    {name}`actBindAdv_voleAct_le`,
    {name actBindAdv_voleAct_le_hiding}`actBindAdv_…_le_hiding`
  * {badge "proved"}[Discharged]
*
  * `…CredentialSpendBind`
  * Mode 1b: end-to-end VOLE-ACT `reqBind`
  * {name moleOnly_act_reqBind_voleAct}`…_reqBind_voleAct`,
    {name moleOnly_act_reqBind_voleAct_u16}`…_voleAct_u16`,
    {name moleOnly_act_reqBind_body_voleAct}`…_body_voleAct`,
    {name moleOnly_act_reqBind_amount_voleAct}`…_amount_voleAct`
  * {badge "proved"}[Discharged]
*
  * `MoleOnly.PresentationBind`
  * Mode 1: opaque 32-octet `pb`, profiles, cross-purpose
  * {name}`moleOnly_act_presBind_draft`,
    {name moleOnly_act_reqBind_rfc9421_draft}`…_act_reqBind_rfc9421_draft`,
    {name}`moleOnly_ihat_presBind_draft16`,
    {name}`moleOnly_ihat_cross_purpose_bind`
  * {badge "proved"}[Discharged] / {badge "attack"}[Bypass]
*
  * `MoleOnly.Necessity`
  * Mode 1: 11 attacks + 2 DoS controls
  * {name rawIssue_shadows_spend_nf_eq_one}`rawIssue_shadows_…_eq_one`,
    {name polluting_nullifier_dos_eq_one}`polluting_nf_dos_eq_one`,
    {name fastPath_no_polluting_dos_eq_zero}`fastPath_no_…_eq_zero`
  * {badge "attack"}[Pr = 1] / {badge "zero"}[0]
*
  * `MoleOnly.Witness`
  * Mode 1: honest traces & toy witnesses
  * {name Witness.honest_spend_100_to_75_eq_one}`honest_spend_100_to_75…`,
    {name Witness.honest_ihat_wire_eq_one}`honest_ihat_wire_eq_one`,
    {name Witness.reqSound_act_reqBind_voleAct_u16}`reqSound_…_voleAct_u16`
  * {badge "proved"}[Pr = 1 / 0]
*
  * `Sender.Encoding`
  * Byte-level formulas & domain separation
  * {name}`senderSaltInput_injective`, {name}`senderCommitInput_append_inj`,
    {name boundSpendContextInput_taggedEnc_inj}`boundSpendContext…_inj`,
    {name}`labeledSenderId_inj`
  * {badge "proved"}[inj / sep]
*
  * `Sender.Defs`
  * Game, `Mode`, `SaltSource`, ghost independence
  * {name}`challengeOracle_keep_indep_sender`, {name}`postOracle_commit_indep_ghost`,
    {name}`SaltSource.consistent_prf`
  * {badge "proved"}[exact]
*
  * `Sender.Binding`
  * Property 1: binding & unauth rejection
  * {name}`binding_keep`, {name}`binding_std_sameSalt`, {name}`binding_std_euf`,
    {name}`unauth_rejected_keep`, {name}`unauth_rejected_commit_euf`
  * {badge "zero"}[0] / {badge "proved"}[≤ euf + bind]
*
  * `Sender.Vouching`
  * Property 2: honest-sender vouching
  * {name}`vouched_std`, {name}`vouched_keep`, {name}`vouched_and_bound_std_euf`,
    {name}`vouchedBody_std`
  * {badge "proved"}[≤ euf + cover] (+ Prop. 1)
*
  * `Sender.Hiding`
  * Property 3: hiding from Moderator (holds `k`)
  * {name}`hiding_keep`, {name}`hiding_keep_computeCom`, {name}`hiding_fresh_eq`,
    {name}`hiding_prf`, {name}`hiding_prf_draft_fixed`,
    {name}`hiding_opt_prf_hmac32`
  * {badge "zero"}[0] / {badge "proved"}[≤ 2 PRF + q·hide]
*
  * `Sender.Instances`
  * `AuthMethod`, `draftHashCommitment`, `Sig.eufAdv`, 4 mechanisms
  * {name}`sig_eufAdv_le_eufCma`, {name}`vouched_signature`, {name}`vouched_connection`,
    {name}`binding_headersOnly_std`, {name}`binding_bearer_std`
  * {badge "proved"}[Discharged]
*
  * `Sender.Moderator`
  * Malicious-Moderator binding (`k` leaked) & ablations
  * {name}`malMod_binding_keep`, {name}`malMod_binding_commit`,
    {name malMod_binding_commit_draft32}`malMod_…_draft32`,
    {name malMod_binding_commit_hmac32}`malMod_…_hmac32`,
    {name}`malMod_strip_omitUnauth`, {name}`omission_leaks_computeCom`
  * {badge "proved"}[PRF + q·vq] / {badge "attack"}[1]
*
  * `Sender.Necessity`
  * Sender, sentinel, and `pb` counterexamples + companions
  * {name}`unbound_resign`, {name}`headers_only_swap`, {name}`bearer_swap`,
    {name}`unreserved_sentinel_strip`, {name}`unchecked_presBind_transplant`,
    {name}`omitted_sigAgent_transplant`, {name}`shared_key_breaks_hiding_eq`
  * {badge "attack"}[1 / 1 − bind]
*
  * `Sender.Witness`
  * Honest traces & concrete witnesses
  * {name}`honest_spend_keep`, {name}`honest_spend_commit`, {name}`Witness.binding_std_eq_zero`,
    {name Witness.hiding_prf_draft_fixed_eq_zero}`hiding_prf_draft_fixed…`
  * {badge "proved"}[Pr = 1 / 0]
:::
::::

# Shared: opaque `presentation_binding` and application profiles
%%%
tag := "reqbind-presentation"
%%%

{module}`MoleSpec.RequestBinding.Presentation` formalizes the application-profile contract for the
proposed 32-octet opaque {name}`PresentationBinding` (proposed `presentation-binding` and
`binding-profiles` sections), shared by Mode 1 ({ref "reqbind-m1-presbind"}[Mode 1 presentation
binding]) and Mode 2 ({ref "reqbind-binding"}[Mode 2 binding] and
{ref "reqbind-instances"}[Concrete instantiations]; byte-level `challenge_digest` and receipt
encodings are in {ref "auth-pres-enc"}[Authenticators and Deployments], and the multi-RP moderation
wrapper is in {ref "moderation-pres-binding"}[The Moderation Protocol]).

Each {name}`AppProfile` specifies a NUL-free profile label, a fixed blinding-value length
`blindLen ≥ 16` octets (`≥ 128` bits, {name}`AppProfile.blindBits_ge`), and an injective
`encodeInput`, computing:

```
presentation_binding = hash(label || 0x00 || blind || encodeInput(x))
```

When `DerivePresentationDigest` (or the Endorsement presentation digest) and the inner
`AppProfile` share the same `hash` (such as SHA-256),
{name}`digestCollAdv_twoStage_sameHash_le` avoids a factor-2 union bound and gives a tight `1×`
{name}`digestCollAdv` term via {name}`twoStageCollFinder` (while {name}`digestCollAdv_comp_le`
handles distinct outer and inner hashes). Three illustrative, non-normative profiles are provided:
{name}`rfc9421Profile` (wrapping {name}`SignatureBase.encodeBits` via
{name}`encodeSignatureBaseOctets` for Mode 1), {name}`rfc9421TextProfile` (hashing raw RFC 9421
Section 2.5 UTF-8 text `utf8Octets ∘ SignatureBase.formatRfc9421 ∘ Subtype.val` over
{name}`ValidRfc9421Base`, using {name}`utf8Octets_formatRfc9421_inj_on_valid`), and
{name}`platformSigProfile` (covering a
platform's `Signature-Agent` alongside the non-receipt request parts for Mode 2, with
{name}`platformInput_unprefixed_collision` showing why `Signature-Agent` must be length-prefixed).

{docstring MoleSpec.RequestBinding.Presentation.AppProfile}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.blindBits_ge}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.card_blind_ge}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.encode}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.eval}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.toHashCommitment}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.encode_inj}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.encode_injective}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.encode_ne_labeled}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.encode_ne_of_label_ne}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.crossProfile_eq_implies_coll}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.keyedCollExp}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.binding_le_keyedColl}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.binding_le_digestCollAdv}

{docstring MoleSpec.RequestBinding.Presentation.twoStageCollFinder}

{docstring MoleSpec.RequestBinding.Presentation.digestCollAdv_comp_le}

{docstring MoleSpec.RequestBinding.Presentation.digestCollAdv_twoStage_sameHash_le}

{docstring MoleSpec.RequestBinding.Presentation.digestCollAdv_derivePresentationDigest_eq}

{docstring MoleSpec.RequestBinding.Presentation.digestCollAdv_deriveEndorsementPresentationDigest_eq}

{docstring MoleSpec.RequestBinding.Presentation.digestCollAdv_appProfile_eq}

{docstring MoleSpec.RequestBinding.Presentation.PlatformBindingInput}

{docstring MoleSpec.RequestBinding.Presentation.encodePlatformInput}

{docstring MoleSpec.RequestBinding.Presentation.encodePlatformInput_injective}

{docstring MoleSpec.RequestBinding.Presentation.platformInput_unprefixed_collision}

{docstring MoleSpec.RequestBinding.Presentation.platformSigProfile}

{docstring MoleSpec.RequestBinding.Presentation.encodeSignatureBaseOctets}

{docstring MoleSpec.RequestBinding.Presentation.encodeSignatureBaseOctets_injective}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421Profile}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421ProfileLabel_ne_platformSigProfileLabel}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421Profile_ne_platformSigProfile}

{docstring MoleSpec.RequestBinding.Presentation.ValidRfc9421Base}

{docstring MoleSpec.RequestBinding.Presentation.validRfc9421Base_nontrivial}

{docstring MoleSpec.RequestBinding.Presentation.encodeValidRfc9421Base_injective}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421TextProfile}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421TextProfile_ne_platformSigProfile}

## Moderator privacy and necessity of fresh, secret blinding
%%%
tag := "reqbind-presentation-privacy"
%%%

Because the Moderator sees `presentation_binding` (and not the Client's blinding value `blind`,
which is sent only to the Relying Party), {name}`presBind_hiding_eq` / {name}`presBind_hiding` /
{name}`AppProfile.hiding_le` bound `q`-challenge standard-model hiding by `q` times
`Commitment.Scheme.hidingExperiment`, and {name}`presBind_rom_hiding_le` /
{name}`presBind_rom_hiding_le_128` prove single-challenge random-oracle-model hiding with advantage
at most `2 * qH / 256 ^ P.blindLen ≤ 2 * qH / 2 ^ 128` for `qH` adaptive post-challenge
random-oracle queries. Three paired attacks (each with an exact `1 - Pr[collision]` form for
compressing hashes and an `= 1` form under non-collision) show why `blind` must be present, fresh
per presentation, and withheld from the Moderator: omitting it enables 1-query offline guessing,
reusing it enables 2-query linking, and sharing it with a colluding Relying Party enables 1-query
guessing.

:::callout (kind := "scope") (title := "Scope of application profiles and ROM hiding")
* *Illustrative labels and canonical `SignatureBase` encoding:* `rfc9421ProfileLabel` and
  `platformSigProfileLabel` are non-normative examples. {name}`rfc9421Profile` (kept for backward
  compatibility) wraps globally injective {name}`SignatureBase.encodeBits`, while
  {name}`rfc9421TextProfile` hashes raw UTF-8 {name}`SignatureBase.formatRfc9421` restricted to
  {name}`ValidRfc9421Base`. Both use `rfc9421ProfileLabel`, so a deployment should pick one
  encoding per label rather than running both under the same label.
* *Single-challenge ROM game:* {name}`presBindRomGame` fixes one challenge pair `(x₀, x₁)` before
  sampling a uniform `blind`, followed by `qH` adaptive post-challenge random-oracle queries (no
  pre-challenge RO phase and no multi-challenge ROM hybrid). It requires an honest Client and a
  non-colluding Relying Party ({name}`colluding_rp_presBind_guess_eq_one`).
* *Fixed `blindLen` and unkeyed hashes:* `AppProfile` fixes `blindLen ≥ 16` with a NUL-delimited
  label; other injective encodings (e.g. length-prefixed variable-length blinds of `≥ 128` bits)
  are outside this struct. As elsewhere, unkeyed `digestCollAdv` is meaningful only against the
  explicit collision-finding reduction.
:::

{docstring MoleSpec.RequestBinding.Presentation.presBindHidingGame}

{docstring MoleSpec.RequestBinding.Presentation.presBindHidingAdv}

{docstring MoleSpec.RequestBinding.Presentation.presBind_hiding_eq}

{docstring MoleSpec.RequestBinding.Presentation.presBind_hiding}

{docstring MoleSpec.RequestBinding.Presentation.AppProfile.hiding_le}

{docstring MoleSpec.RequestBinding.Presentation.presBindRomGame}

{docstring MoleSpec.RequestBinding.Presentation.presBindRomAdv}

{docstring MoleSpec.RequestBinding.Presentation.presBind_rom_hiding_le}

{docstring MoleSpec.RequestBinding.Presentation.presBind_rom_hiding_le_128}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421Profile_rom_hiding_le_128}

{docstring MoleSpec.RequestBinding.Presentation.rfc9421TextProfile_rom_hiding_le_128}

{docstring MoleSpec.RequestBinding.Presentation.isQueryBounded_unblindedGuessAttacker}

{docstring MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_eq}

{docstring MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_eq_one}

{docstring MoleSpec.RequestBinding.Presentation.isQueryBounded_reusedBlindLinkAttacker}

{docstring MoleSpec.RequestBinding.Presentation.reused_blind_presBind_link_eq}

{docstring MoleSpec.RequestBinding.Presentation.reused_blind_presBind_link_eq_one}

{docstring MoleSpec.RequestBinding.Presentation.isQueryBounded_colludingRpAttacker}

{docstring MoleSpec.RequestBinding.Presentation.colluding_rp_presBind_guess_eq}

{docstring MoleSpec.RequestBinding.Presentation.colluding_rp_presBind_guess_eq_one}

{docstring MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_witness}

# Mode 1: RFC 9421 and `;body` framing
%%%
tag := "reqbind-m1-rfc9421"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.Rfc9421` models the shared HTTP message layer for Mode 1
(52 headline theorems). A Client computes a canonical RFC 9421 Section 2.5 {name}`SignatureBase`
from its inner HTTP request and feeds a digest of that base (paired with `spend_context` for
Credential spends) into the MOLE proof's `challenge_digest`. No concrete domain-separation tag or
length-prefixed framing is fixed in the abstract `IhatReqBinding` / `SpendReqBinding` structures;
the proposed domain-separated `"MOLE-Credential-Presentation-v1"` and
`"MOLE-Endorsement-Presentation-v1"` framings (with an inner {name}`AppProfile` such as
{name}`rfc9421Profile` or text-form {name}`rfc9421TextProfile`) are instantiated in
{ref "reqbind-m1-presbind"}[Mode 1 presentation binding].

## Requests, signature bases, and verifier policy
%%%
tag := "reqbind-m1-sigbase"
%%%

{name}`HttpRequest` stores the method, canonical `@authority` (`origin : Origin`, modeling
`host[:port]` per RFC 9421 Section 2.2.3 with no scheme and default port stripped under a fixed
`https` scheme), `@target-uri`, dedicated `contentType` and `contentDigest` fields, remaining
non-reserved headers, and raw `body` octets. {name}`isValidHeaderName` requires a non-empty
lowercase RFC 9110 Section 5.6.2 `tchar+` string (via `isLowerTchar`), and
{name}`isReservedHeader` rejects anything failing `isValidHeaderName`—blocking `@`-prefixed
derived-component names such as `@method` and `@signature-params`, empty names, uppercase letters,
whitespace, quotes, backslashes, and control characters—together with `content-type`,
`content-digest`, `signature`, and `signature-input`.

{name}`sigBase` rejects duplicate or missing covered components and reserved header names. Equal
signature bases force equal {name}`SignatureParams` and agreement on all covered components
({name}`eq_params_and_agree_of_sigBase_eq`), separate `.header` from `.body`
({name}`sigBase_carrier_ne`), fix `origin` when `@authority` is covered
({name}`origin_eq_of_sigBase_eq`), and leave `body` and `contentDigest` unconstrained when
`content-digest` is omitted ({name}`sigBase_eq_of_not_mem_contentDigest`). Under
{name}`VerifyPolicy`, three body-binding toggles trade off flexibility against coverage:
`requireContentDigest` (default `true`) mandates a covered, verified `content-digest`;
`requireStrictBodyBound` enforces {name}`HttpRequest.StrictBodyBound` (either covered and verified,
or omitted with `contentDigest = none ∧ body = []`), accepting bodyless `;body` requests while
still allowing uncovered headers; and `requireFullCoverage` enforces
{name}`HttpRequest.FullyCovered` (strict `String.<` header order, no uncovered headers, and strict
body binding), giving {name}`eq_or_body_coll_of_sigBase_eq`.

{docstring MoleSpec.RequestBinding.MoleOnly.CarrierMode}

{docstring MoleSpec.RequestBinding.MoleOnly.signedBodyMediaType}

{docstring MoleSpec.RequestBinding.MoleOnly.isValidHeaderName}

{docstring MoleSpec.RequestBinding.MoleOnly.isReservedHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentId}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase}

{docstring MoleSpec.RequestBinding.MoleOnly.sigBase}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.StrictBodyBound}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.BodyWellFormed}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.FullyCovered}

{docstring MoleSpec.RequestBinding.MoleOnly.VerifyPolicy}

{docstring MoleSpec.RequestBinding.MoleOnly.VerifyPolicy.checkReq}

{docstring MoleSpec.RequestBinding.MoleOnly.eq_params_and_agree_of_sigBase_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.sigBase_carrier_ne}

{docstring MoleSpec.RequestBinding.MoleOnly.sigBase_eq_of_not_mem_contentDigest}

{docstring MoleSpec.RequestBinding.MoleOnly.origin_eq_of_sigBase_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.bodyHash_eq_of_sigBase_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.body_eq_or_coll_of_sigBase_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.eq_or_body_coll_of_sigBase_eq}

## Header and `;body` transport
%%%
tag := "reqbind-m1-carrier"
%%%

Because post-quantum VOLE-based proofs can exceed typical HTTP header limits, `Rfc9421` separates
the signed inner request `R_inner` from the transmitted {name}`WireRequest` `R_wire` across two
carriers. {name}`wrapHeader` places the proof in `headerSigs` (rejecting
`contentType = some signedBodyMediaType`). {name}`wrapBody` models the *candidate/prototype*
`;body` parameter and media type `application/http-signed-body+cbor` (not standardized in RFC 9421
or the core MOLE drafts), packing the inner media type, payload, and raw proof into a
{name}`SignedBodyEnvelope` encoded by a strict {name}`DeterministicEnvelopeCodec` (abstracting
RFC 8949 Section 4.2.1 deterministic CBOR, with keys ordered by `cborKeyLt`).

{name}`wrapBody_zero_circularity` (at `maxBodyBytes = none`) and
{name}`wrapHeader_zero_circularity` show that the reconstructed `R_inner` and its `sigBase` do not
depend on the proof bytes or outer envelope. {name}`labelBijectionOk` enforces a full bijection
between `sigInputs` and the header/body signature maps in both {name}`extractHeader` and
{name}`extractBody`, rejecting dangling or unlisted labels and dual-carrier placement. Both
{name}`extractSigned` and {name}`extractAny` enforce `maxBodyBytes` on *both* `.header` and `.body`
requests (so {name}`extractAny_wrapHeader` takes `hcap`); standalone {name}`extractHeader` is
uncapped.

{docstring MoleSpec.RequestBinding.MoleOnly.SignedBodyEnvelope}

{docstring MoleSpec.RequestBinding.MoleOnly.DeterministicEnvelopeCodec}

{docstring MoleSpec.RequestBinding.MoleOnly.DeterministicEnvelopeCodec.decode_injective_on_some}

{docstring MoleSpec.RequestBinding.MoleOnly.WireRequest}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapBody}

{docstring MoleSpec.RequestBinding.MoleOnly.canWrapByCarrier}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapByCarrier}

{docstring MoleSpec.RequestBinding.MoleOnly.isSome_wrapByCarrier}

{docstring MoleSpec.RequestBinding.MoleOnly.labelBijectionOk}

{docstring MoleSpec.RequestBinding.MoleOnly.extractHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody}

{docstring MoleSpec.RequestBinding.MoleOnly.extractSigned}

{docstring MoleSpec.RequestBinding.MoleOnly.extractAny}

{docstring MoleSpec.RequestBinding.MoleOnly.extractHeader_wrapHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_wrapBody}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapBody_zero_circularity}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapHeader_zero_circularity}

{docstring MoleSpec.RequestBinding.MoleOnly.extractAny_wrapHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.extractAny_wrapBody}

{docstring MoleSpec.RequestBinding.MoleOnly.extractHeader_rejects_body_params}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_header_params}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_wrapHeader}

{docstring MoleSpec.RequestBinding.MoleOnly.extractHeader_rejects_wrapBody}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_dual_carrier}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_unlisted_body_label}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_noncanonical}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_wire_digest_mismatch}

{docstring MoleSpec.RequestBinding.MoleOnly.extractBody_rejects_oversized}

## Text serialization, bit encoding, and `HashCR`
%%%
tag := "reqbind-m1-hashcr"
%%%

{name}`escapeSfString` escapes `\` and `"` per RFC 8941 / RFC 9651 Section 3.3.3 (without rejecting
non-printable ASCII), and {name}`SignatureParams.serialize` emits mandatory fields in a fixed
order (`;tag` before `;nonce`, trailing `;body` for `.body`) with unbounded `ℕ` timestamps,
separating carriers ({name}`SignatureParams.serialize_carrier_ne`).
{name}`SignatureBase.formatRfc9421` renders the RFC 9421 Section 2.5 line-based text without a
trailing newline, while {name}`SignatureBase.encodeBits` gives a computable, globally injective
bit-string encoding ({name}`SignatureBase.encodeBits_injective`). On the explicit, decidable
predicate {name}`SignatureBase.ValidRfc9421` (valid non-reserved lowercase `tchar+` header names in
`lines` and `params.components`, `sigBase`-consistent {name}`ComponentValue.MatchesId` tags, and
LF-free rendered values and string-valued parameters, implied by RFC 8941 / RFC 9110
{name}`PrintableAscii` `0x20..0x7E`), {name}`SignatureBase.formatRfc9421_inj_on_valid` proves the
text form injective, built from global prefix-freeness of quoted `sf-string`s
({name}`escapeSfString_append_quote_inj`), {name}`ComponentId.serialize_inj_on_valid`, and
{name}`SignatureParams.serialize_inj_on_valid`. Composing with {name}`utf8Octets_injective` and
`bytesToBitsBE_injective` yields {name}`utf8Octets_formatRfc9421_inj_on_valid` and
{name}`bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid`. {name}`sigBase_validRfc9421` (and
{name}`sigBase_validRfc9421_of_printableAscii`) shows every `sigBase` output on LF-free inputs is
valid, while four concrete counterexamples ({name}`formatRfc9421_collision_lf`,
{name}`formatRfc9421_collision_lf_sigBase`, {name}`formatRfc9421_collision_tag_erasure`, and
{name}`formatRfc9421_collision_reserved_header`) show each restriction is necessary.

{name}`HashCR` bridges concrete {name}`digestCollAdv` to `cslib-frontier`'s `collisionExperiment`,
`collisionGameFor`, and `collisionGame` (the games underlying `CollisionResistantFor` and
`CollisionResistant`), plus fixed-width output conversion
({name}`HashCR.digestCollAdv_toFixedBytes_eq`, assuming `∀ x, (H.eval d x).length = 8 * m`).
Because `HashCR.encode_injective` is *global*, it cannot directly wrap `formatRfc9421` on all of
`SignatureBase String String`; {name}`digestCollAdv_le_collisionExperiment_on` (instantiated for
`bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421` on `ValidRfc9421` by
{name}`digestCollAdv_formatRfc9421_le_collisionExperiment_on`) bridges domain-restricted encodings
and custom `valid` predicates at a fixed parameter `d` (with no keyed `collisionGameFor`
counterpart).

:::callout (kind := "caution") (title := "RFC 9421, ;body, and HashCR scope")
* *Pre-normalization and omitted HTTP details:* `@scheme` is omitted (`http://` vs. `https://` and
  unnormalized `:443` are not separated by `Origin` alone), and `origin`/`targetUri` consistency is
  assumed. `Content-Type` comparison against `signedBodyMediaType` is exact and case-sensitive
  (unlike RFC 9110 Section 8.3.1). HTTP/1.1 vs. HTTP/2 framing, `@path`, `@query`, `@query-param`,
  `@request-target`, component parameters (`;key=`, `;sf`, `;bs`, `;req`, `;tr`), and
  multi-algorithm RFC 9530 dictionaries are omitted; `content-length`, `transfer-encoding`,
  `content-encoding`, and `repr-digest` are copied verbatim across `wrapBody`/`reconstructInner`.
  `VerifyPolicy` omits `requireMethod`, `requireTargetUri`, `maxValidity`, `created ≤ expires` when
  `now = none`, and `nonce` checks; `pol.now` is static, `withOrigin` overwrites `expectedOrigin`,
  and `FullyCovered` rejects uncovered proxy-added headers (such as `Via` or `Forwarded`).
* *Bodyless `;body` requests and envelope idealization:* `reconstructInner` sets
  `contentDigest = none` whenever `env.contentType = none`, so default
  `requireContentDigest := true` rejects every bodyless `;body` request; set
  `requireContentDigest := false` with `requireStrictBodyBound := true` (or
  `requireFullCoverage := true`). `BodyWellFormed` also excludes `body ≠ []` with
  `contentType = none`, and `contentType = none, contentDigest = some (bodyHash []), body = []`
  (which can pass `checkReq` yet make `wrapBody` return `none`). `DeterministicEnvelopeCodec`
  omits RFC 8949 Section 4.2.1's `< 2 ^ 64` definite-length bounds, RFC 8941 `key` label syntax, and
  unique `Proof` encoding; `wrapBody`/`extractBody` allow nested envelopes and `GET`/`HEAD`, and
  `extractBody` permits an absent wire `Content-Digest`.
* *`formatRfc9421` and `HashCR`:* `SignatureParams.serialize` omits optional parameters, preserved
  incoming order, `body=?0`, non-boolean `body=`, and RFC 8941's 15-digit signed `sf-integer` cap.
  `formatRfc9421` does not itself reject CR/LF and erases `ComponentValue` tags, so it is injective
  only on {name}`SignatureBase.ValidRfc9421` (not globally; `VerifyPolicy.checkReq` alone does not
  enforce LF-freeness, and real RFC 9421 profiles also forbid CR and non-printable ASCII, enforce
  duplicate-free canonical component identifiers/parameters, and canonicalize upstream requests).
  `HashCR` hardcodes `valid = true`
  (no FIPS 180-4 `< 2 ^ 64`-bit limit) and non-dependent `Digest`: for fixed finite `Digest` (such
  as `Octets 32`), asymptotic `CollisionResistantFor` is false, so
  {name}`HashCR.keyedCollAdv_eq_collisionGameFor` is meaningful only as a concrete single-`n` bound
  unless `Digest` is infinite (such as `List Bool` in {name}`HashCR.keyedCollAdv_eq_collisionGame`).
  End-to-end discharges fix one shared `d : Param` for both `hChal` and `hBody`.
:::

{docstring MoleSpec.RequestBinding.MoleOnly.escapeSfString}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.serialize}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.serialize_carrier_ne}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase.formatRfc9421}

{docstring MoleSpec.RequestBinding.MoleOnly.utf8Octets_injective}

{docstring MoleSpec.RequestBinding.MoleOnly.PrintableAscii}

{docstring MoleSpec.RequestBinding.MoleOnly.PrintableAscii.not_mem_lf}

{docstring MoleSpec.RequestBinding.MoleOnly.PrintableAscii.not_mem_cr}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentId.Valid}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentValue.renderText}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentValue.MatchesId}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentValue.renderText_inj_of_matchesId}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.LfFreeStrings}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.PrintableAsciiStrings}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.PrintableAsciiStrings.lfFreeStrings}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.ValidRfc9421}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.LfFreeValues}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.PrintableAsciiValues}

{docstring MoleSpec.RequestBinding.MoleOnly.HttpRequest.PrintableAsciiValues.lfFreeValues}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase.ValidRfc9421}

{docstring MoleSpec.RequestBinding.MoleOnly.sigBase_validRfc9421}

{docstring MoleSpec.RequestBinding.MoleOnly.sigBase_validRfc9421_of_printableAscii}

{docstring MoleSpec.RequestBinding.MoleOnly.escapeSfString_append_quote_inj}

{docstring MoleSpec.RequestBinding.MoleOnly.ComponentId.serialize_inj_on_valid}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureParams.serialize_inj_on_valid}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase.formatRfc9421_inj_on_valid}

{docstring MoleSpec.RequestBinding.MoleOnly.utf8Octets_formatRfc9421_inj_on_valid}

{docstring MoleSpec.RequestBinding.MoleOnly.bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid}

{docstring MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_lf}

{docstring MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_lf_sigBase}

{docstring MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_tag_erasure}

{docstring MoleSpec.RequestBinding.MoleOnly.formatRfc9421_collision_reserved_header}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase.encodeBits}

{docstring MoleSpec.RequestBinding.MoleOnly.SignatureBase.encodeBits_injective}

{docstring MoleSpec.RequestBinding.MoleOnly.digestCollAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.digestCollAdv_eq_zero_of_injective}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR.eval_collExperiment_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR.digestCollAdv_eq_collisionExperiment}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR.keyedCollAdv_eq_collisionGameFor}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR.keyedCollAdv_eq_collisionGame}

{docstring MoleSpec.RequestBinding.MoleOnly.HashCR.digestCollAdv_toFixedBytes_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.digestCollAdv_le_collisionExperiment_on}

{docstring MoleSpec.RequestBinding.MoleOnly.digestCollAdv_formatRfc9421_le_collisionExperiment_on}

# Mode 1a: Endorsement request signing
%%%
tag := "reqbind-m1-ihat"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.EndorsementBind` layers Mode 1 HTTP request signing
directly onto {module}`MoleSpec.Endorsement` (40 headline theorems; Anchor Protocol
`{#presentation-creation}` and `{#presentation-verification}`, VOLE-IHAT `{#redemption}`). Via
{name}`IhatReqBinding`, a single Endorsement redemption proof sets
`challenge_digest = challengeDigest sb` and `ctx_red = red orig`, both authorizing and signing the
request.

## Nullifier fast path and single-use soundness
%%%
tag := "reqbind-m1-ihat-fastpath"
%%%

{name}`VerifyOrder` contrasts three verifier strategies in {name}`ihatVerifyStep`: `.verifyFirst`
(verify the proof, then check and insert `nf`), `.fastPath` (read the unverified nullifier via
total {name}`parseUnverifiedIhatNf`, reject immediately if already in `seen`, and insert `nf` only
after `verifyRedeem` succeeds), and `.polluting` (insert `nf` _before_ verifying, broken by
{name}`polluting_nullifier_dos_eq_one` below). Because {name}`verifyRedeem_eq_some_nf` ties any
accepted nullifier to `parseUnverifiedIhatNf rreq`, `.fastPath` skips `sigBase` and `verifyRedeem`
on replays ({name}`fastPath_replay_skips_verify`) yet produces the exact same outcome distribution
as `.verifyFirst` ({name}`ihatVerifyStep_fastPath_eq_verifyFirst`, {name}`fastPath_equiv`). For
every `order ≠ .polluting`, rejected submissions leave `rp` unchanged
({name}`failedVerify_preserves_nullifiers`), and {name}`failedVerify_preserves_nullifiers_pr` and
{name}`moleOnly_ihat_single_use_pr` have violation probability `0` (note the former checks
`seen = accepted.map nf` and `verifyRedeem`, omitting `checkReq`, which lives in
{name}`IhatRpState.Sound`; the latter checks `¬st.rp.seen.Nodup`).

:::callout (kind := "caution") (title := "Fast-path and Mode 1a scope boundaries")
* *Sequential/atomic execution (no TOCTOU):* `ihatVerifyStep` runs atomically without re-checking
  `seen` after `verifyRedeem`. A concurrent HTTP verifier must perform an atomic post-verify
  insert-if-absent to prevent a time-of-check-to-time-of-use double-spend.
* *Uniform rejection and pre-lookup work:* `ihatVerifyStep` returns
  `Option C.Nullifier × IhatRpState C Origin D × Bool` (reply, updated state, and
  `calledProofVerify`), and {name}`ihatReqGame` exposes only the `Option C.Nullifier` reply (accept
  vs. reject). Returning distinct error codes for replayed nullifiers and invalid proofs, or
  leaking verification timing (or `calledProofVerify`), distinguishes `.fastPath` from
  `.verifyFirst` on an invalid proof carrying a seen nullifier and creates an unauthenticated
  nullifier-membership oracle. Moreover, `acceptsMeta` (including `B.bodyHash req.body`)—and
  `extractAny` decoding/hashing in {name}`ihatWireGame`—still run _before_ the `seen` lookup.
* *Draft divergences and wire wrapper:* `Endorsement.IhatScheme` inherits
  {module}`MoleSpec.Endorsement.Defs`'s late-binding, multishow, proof-free-issuance,
  salted-signature model (versus early-binding, single-show, proof-bearing, unsalted
  `draft-authors-mole-vole-ihat` `{#redemption}`). It omits `draft-authors-mole-anchor-protocol`'s
  `0x7014` `Token` wrapper and fallible wire-length parsing (`parseUnverifiedIhatNf` is total on an
  already-parsed `IhatRedeemRequest`).
:::

{docstring MoleSpec.RequestBinding.MoleOnly.IhatReqBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.parseUnverifiedIhatNf}

{docstring MoleSpec.RequestBinding.MoleOnly.verifyRedeem_eq_some_nf}

{docstring MoleSpec.RequestBinding.MoleOnly.VerifyOrder}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatRpState}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatRpState.Sound}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatVerifyStep}

{docstring MoleSpec.RequestBinding.MoleOnly.fastPath_replay_skips_verify}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatVerifyStep_fastPath_eq_verifyFirst}

{docstring MoleSpec.RequestBinding.MoleOnly.failedVerify_preserves_nullifiers}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatReqQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatReqGame}

{docstring MoleSpec.RequestBinding.MoleOnly.fastPath_equiv}

{docstring MoleSpec.RequestBinding.MoleOnly.failedVerify_preserves_nullifiers_pr}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_single_use_pr}

## Zero-grant unforgeability and bounded multishow
%%%
tag := "reqbind-m1-ihat-rate"
%%%

For any `order ≠ .polluting`, a fixed `orig`, a single `pks`-determined `WellFormed` policy
(`presentationLimit ≤ 65535`), and static honest Anchors, {name}`moleOnly_ihat_S1` (zero-grant
unforgeability, not per-presentation traceability when `grants ≥ 1`) and {name}`moleOnly_ihat_S2`
(`l * g < a`) reduce to `Endorsement.ihatOneMoreAdv`. {name}`moleOnly_ihat_S1_discharge` and
{name}`moleOnly_ihat_S2_discharge` chain `Endorsement.ihatOneMoreAdv_le` to `N` times
`cslib-frontier`'s `eufCmaExperiment`, plus `ihatTagCollisionExperiment`, `bindingExperiment`, and
`multiExtractFailExperiment`. Query and extracted-proof-list bounds use total `q = q_iss + q_sub`;
the wire-level game {name}`ihatWireGame` lifts fast-path equivalence
({name}`ihatWire_fastPath_equiv`) and `S1`/`S2` ({name}`moleOnly_ihat_wire_S1`,
{name}`moleOnly_ihat_wire_S2`) via `ihatWireToReq`, whose query bound
{name}`isQueryBounded_ihatWireToReq` composes with the inner bounds.

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqGrantAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqOneMore}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatReqSingleKeyForger}

{docstring MoleSpec.RequestBinding.MoleOnly.length_le_ihatReqRedeemExtract}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S1}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S2}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S1_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_S2_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatWireQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatWireGame}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatWireToReq}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatWire_fastPath_equiv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_wire_S1}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_wire_S2}

## Request binding and primitive discharge
%%%
tag := "reqbind-m1-ihat-bind"
%%%

{name}`ihatReqBindGame` wraps `Endorsement.bindingTrace` (inheriting its fixed-target,
single-show, same-nullifier, stored-`pk` scope with abortable, possibly malicious Anchors) and
applies one shared `pol` via `pol.withOrigin` at both `T.orig` and `sub.orig`. Granular theorems
bound changes to `sb` ({name}`moleOnly_ihat_reqBind_sigBase`), `orig` via `@authority`
({name}`moleOnly_ihat_reqBind_origin`, needing `requireAuthority = true`) or via `B.red`
({name}`moleOnly_ihat_reqBind_origin_ctxRed`; note a 16-octet `ctx_red` gives roughly 64-bit
birthday collision security), covered components ({name}`moleOnly_ihat_reqBind_covered`), carrier
mode ({name}`moleOnly_ihat_carrier_bind`), and body under either `requireContentDigest = true`
({name}`moleOnly_ihat_reqBind_body`) or `requireStrictBodyBound = true`
({name}`moleOnly_ihat_reqBind_body_strict`). Under `requireFullCoverage = true`,
{name}`moleOnly_ihat_reqBind` bounds `T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb'` (while
{name}`moleOnly_ihat_reqBind_of_bodyHash_inj` drops the `bodyHash` term for injective `bodyHash`,
which is vacuous for finite `D`). {name}`moleOnly_ihat_reqBind_wire` takes
`hwrap : canWrapByCarrier B.bodyHash T.req T.params = true` and passes the wrapped `WireRequest`,
binding `R_inner` only (not `label`, sibling signatures, outer `Content-Digest`, `sub.policy`, or
`sub.proof`).

{name}`moleOnly_ihat_reqBind_discharge` (on `Endorsement.IhatPrivScheme`, `hfc`, and a fixed shared
`d : Param`) yields *seven* RHS terms with distinct provenance: four from `cslib-frontier`
(`simExtractFailExperiment`, `PRF.advantage`, and *two* `collisionExperiment` terms for `hChal` and
`hBody`) and three from {module}`MoleSpec.Endorsement` (`uniformTarget`, `targetHideCost` wrapping
`Commitment.Scheme.hidingExperiment`, and plain-model `Endorsement.zkAdv`). All three
oracle-bearing reductions are 1-query-bounded ({name}`isQueryBounded_ihatBind_extract`,
{name}`isQueryBounded_ihatBind_zk`, {name}`isQueryBounded_ihatBind_prf`). The deterministic,
stateless, plain-model extractor `ext` also runs inside `ihatOmufSingleKeyForger`,
`ihatOmufTagCollider`, `ihatOmufComBinder`, `targetHider`, `targetPRF`, and `uniformReduction` (no
running-time bound). Separately, {name}`moleOnly_ihat_reqBind_keyed` averages over `d ← setup n`
for `(T d).sb ≠ sb'` *only* (not `req`, `orig`, or `body`), keeps `bodyHash` unkeyed, targets
`collisionGameFor` only, lets `T` depend on `d` (not `n`), and leaves `Endorsement.changed`
undischarged.

{docstring MoleSpec.RequestBinding.MoleOnly.IhatReqTarget}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatReqSubmission}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatReqBinder}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatReqBindGame}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_sigBase}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_origin}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_origin_ctxRed}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_covered}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_carrier_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_body}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_body_strict}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_of_bodyHash_inj}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_keyed}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_extract}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_zk}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ihatBind_prf}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatWireSubmission}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_reqBind_wire}

## Unlinkability of Endorsement-signed requests
%%%
tag := "reqbind-m1-ihat-unlink"
%%%

Unlinkability inherits `Endorsement.Schedule`'s static-batch, all-or-nothing abort, and stored-`pk`
scope, with the HTTP request, `SignatureParams`, and carrier mode at each slot public and shared
across both challenge worlds. {name}`moleOnly_ihat_unlink_multishow` covers `2 ≤ v` shows at one
origin (equal or distinct `SignatureBase`s, distinct `showIndex`),
{name}`moleOnly_ihat_unlink_cross` covers two origins with separated `B.red` (even at equal
`showIndex`), and {name}`moleOnly_ihat_unlink_wire` post-processes the view through
{name}`wrapIhatView` (returning `Option` `WireRequest`s for bit-independent `reqs`, `labels`, and
`params` that the caller aligns with `P.intent`). {name}`moleOnly_ihat_unlink_discharge` bounds
`unlinkAdv` by `2 * max` of `Endorsement.primitiveCost` over `false` and `true`; its query bounds
are the upstream `Endorsement.privacyZK_queries`, `Endorsement.hideReduction_queries`, and
`Endorsement.rfCost_queries`.

{docstring MoleSpec.RequestBinding.MoleOnly.mkMultiShowChallenge}

{docstring MoleSpec.RequestBinding.MoleOnly.mkCrossOriginChallenge}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_grant}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_multishow}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_cross}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.wrapIhatView}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_unlink_wire}

# Mode 1b: Credential spend signing and quota
%%%
tag := "reqbind-m1-act"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind` (re-exporting
{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Game`,
{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Discharge`, and
{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Interleaved`, 132 registered headline
theorems total: 68 in `Game`, 26 in `Discharge`, 28 in `Interleaved`, and 10 in
`CredentialSpendBind`) models a *single* VOLE-ACT
Credential spend proof (`{#spending}`) with `challenge_digest = spendDigest sctx sb` that both
signs an HTTP request and proves 16-bit or binary quota. Note that `Game` holds the VOLE-ACT
primitive discharges for `S4`, `H2`, `S6`, and unlinkability as well as the abstract reductions.
The five property families below are *separate* theorems, not one joint bound: `S4`/`H2`/`S6`
discharges take `extSetup`, `reqBind_*voleAct*` take joint-CRS `seSetup`, and `unlink*` live in a
separate malicious-Moderator game.

## Game model and `SpendSignMode`
%%%
tag := "reqbind-m1-act-game"
%%%

{name}`SpendReqBinding` pairs `spendDigest` (uncurried as `pairDigest` over
`SCtx × SignatureBase Origin D`) with `bodyHash` over raw `OctetString` bodies;
{name}`WireSpendReqBinding` fixes 32-octet `ChallengeDigest` for both `D` and `Chal` (excluding
SHA-512). {name}`spendSignGame` splits honest signing (`spendSign`, which emits a presentation
without inserting its nullifier so a network attacker can intercept it) from acceptance (`submit`),
alongside atomic honest `present`, `issue`, `rawIssue`, `refund`, `finalize`, and adaptive
`corruptClient`.

In `SpendSignMode.full`, all eight oracles of `spendSignOracle` are enabled. In
`SpendSignMode.honest`, `rawIssue` and `refund` return `none` and `finalize` returns `false`
(`Bool`), keeping `issue`, `spendSign`, `present`, `submit`, and adaptive `corruptClient`. Because
`finalize` is disabled, `spendSign` is *terminal per slot* in `.honest`: calling `spendSign i`
traps slot `i` in `.pending ctx ps`, stranding its change `bal - s` and leaving `submit`'s returned
handle `sh` unusable (so `.honest` models arbitrary atomic `present` chains followed by at most one
interceptable `spendSign` per slot). Both `corruptClient` and `present` act *only* on `.live`
slots, never on `.pending` slots, so `ps` is never leaked. Disabling `rawIssue` is proved necessary
by {name}`rawIssue_shadows_spend_nf_eq_one`; `corruptClient` + `submit` + `refund` is a second
(unmechanized) shadowing vector via an attacker-chosen `nf' := nf` in `com'`, while disabling
`refund` and `finalize` on unmodified honest `spendSign` outputs is a modeling restriction.

:::callout (kind := "caution") (title := "Mode 1b game and draft-alignment scope")
* *Co-located ledger, unauthenticated `sctx`, and `s = 0`:* `submit` verifies `pres` and updates
  the Moderator's `Ledger` atomically (no separate RP-to-Moderator receipt forwarding). It accepts
  an arbitrary adversary-chosen `sctx` with no freshness check or binding to `s`, `max_top_up`,
  `moderator_url`, or `req.origin`. `S4` is aggregate per-context (no `.full`-mode per-client
  quota-theft bound). Zero-credit spends (`s = 0`) are permitted;
  {name}`revoked_client_cannot_spendSign` holds in all modes for `1 ≤ s`.
* *Unbound `com'` and `π`, fresh nullifiers, and final-state predicates:* {name}`SpendChangedAt`
  checks only `B.spendDigest` and `s`, not the change commitment `com'` or proof `π` (swapping
  `com'` is not flagged). Fresh-nullifier and cross-`ctx` transplants are excluded by
  {name}`UnrevealedHonestNf` (delegated to {name}`moleOnly_act_S6_cover` in `.honest`). Because
  predicates inspect the final `notes`, `revealed`, and `signed` logs, a `(ctx, nf)` shared with a
  revealed or honestly matching note suppresses a win—so there is no `q ^ 2 / |Nf|` birthday term
  (even `V.Nf = Unit` satisfies the bound).
* *Shared `VerifyPolicy` and `*_multi`:* `spendSign`, `present`, and `submit` share one fixed `pol`
  (unlike `EndorsementBind`'s per-origin `withOrigin`), so cross-origin and cross-carrier
  transplants are non-trivial only when `expectedOrigin = none` and `expectedCarrier = none`. The
  `*_multi` theorems target a single adversary-named uncorrupted Moderator `m : Fin n` (summing
  over `Fin n`; {name}`moleOnly_act_S5_multi` checks `∃ m`).
* *Inherited VOLE-ACT divergences and `PKDigest(P)`:* `voleAct` inherits the five divergences in
  {module}`MoleSpec.Credential.VoleAct` (salted proof-free `is_init` vs. `IssueRelation`, unmodeled
  `Tag` hash and inert `V.Salt`, `T_init = 0` permitted vs. rejected in `{#issuance}`,
  `finalizeUpdate` overflow-check timing, and `spendRel` ignoring `st.chal`) and the unkeyed
  `CK = Unit` (`KP800`) and CRS-versus-ROM notes in {module}`MoleSpec.Credential.Prims`. In
  addition, `SpendStmt` (defined in `MoleSpec.Credential.VoleAct`) carries `pk : V.SPK` directly
  rather than `draft-authors-mole-vole-act`'s 32-byte SHAKE256 `PKDigest(P)` digest.
:::

{docstring MoleSpec.RequestBinding.MoleOnly.SpendReqBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.WireSpendReqBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.PublicNullifier}

{docstring MoleSpec.RequestBinding.MoleOnly.voleActPublicNullifier}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendSignMode}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendClientSlot}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendSignQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendSignState}

{docstring MoleSpec.RequestBinding.MoleOnly.spendSignGame}

{docstring MoleSpec.RequestBinding.MoleOnly.spendSignExperiment}

{docstring MoleSpec.RequestBinding.MoleOnly.multiSpendSignExperiment}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_multiSpendSignReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.spend_failedVerify_preserves_nullifiers}

{docstring MoleSpec.RequestBinding.MoleOnly.revoked_client_cannot_spendSign}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendSignInv}

{docstring MoleSpec.RequestBinding.MoleOnly.spendSignGame_inv}

## Single-use, quota, unforgeability, and revocation
%%%
tag := "reqbind-m1-act-quota"
%%%

Single-use nullifiers (`S5`), aggregate quota conservation (`S4`, including 16-bit `U16` and binary
`Standing` via {name}`binSpendSignGame`), and unissued-context unforgeability (`H2`, reducing to
`actForgeAdv`) hold in *all* `SpendSignMode`s; revocation and honest-Credential coverage (`S6`,
`_cover`, `_all`, `_multi`) require `SpendSignMode.honest`. Note that
{name}`moleOnly_act_S4_voleAct_ksOne` (factor `2 * q`), {name}`moleOnly_act_S6_voleAct_ksOne`
(factor `q`), and {name}`moleOnly_act_S6_all_voleAct` state their signature and binding terms via
`sigUfAdv` and `bindAdv`, whereas the other VOLE-ACT discharges use `Pr[eufCmaExperiment]` and
`Pr[bindingExperiment]` directly (and `H2` needs no binding term). The `2 * q` bounds in
{name}`length_le_spendCons_ksReduction`, {name}`isQueryBounded_spendCons_sigReduction`, and
{name}`isQueryBounded_spendForge_sigReduction` are sound and 2× loose (inherited from
`spendConsAdv`).

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S5}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S5_multi}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendConsAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_multi}

{docstring MoleSpec.RequestBinding.MoleOnly.BinSpendQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.binSpendSignGame}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_binSpendToSpendSign}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_binary}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2_multi}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendHonestAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.spendS6Finish}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_cover}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_all}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_multi}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct_ksOne}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S4_binary_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_H2_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct_ksOne}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_S6_all_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.length_le_spendCons_ksReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.length_le_spendHonest_ksReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendCons_sigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendForge_sigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendHonest_sigReduction}

## Abstract request binding and wire transport
%%%
tag := "reqbind-m1-act-bind"
%%%

In any `SpendSignMode`, {name}`moleOnly_act_reqBind` (under `requireFullCoverage = true`) bounds
`FieldTransplanted` on `e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s` by
{name}`actBindAdv` plus *two* `digestCollAdv` terms (`B.pairDigest` and `B.bodyHash`).
{name}`moleOnly_act_reqBind_amount` bounds `e.s ≠ a.s` with *no* hash-collision terms at all, while
{name}`moleOnly_act_reqBind_body_strict` supports bodyless `;body` requests under
`requireStrictBodyBound = true` (and {name}`moleOnly_act_reqBind_of_bodyHash_inj` is vacuous for
finite `D`). {name}`moleOnly_act_reqBind_keyed` is stated in `ℝ≥0` (siblings are in `ℝ`), covers
`e.sb ≠ a.sb` *only*, keeps `bodyHash` unkeyed, targets `collisionGameFor` only, and leaves
{name}`SpendChanged` undischarged.

For wire transport, {name}`SpendWireQuery.inner` forwards *every* `SpendSignQuery` (including
unwrapped `spendSign` and `submit`, bypassing `wrapByCarrier`, `extractAny`, and `maxBodyBytes`,
which is conservative for upper bounds), while `spendSignWire` checks `canWrapByCarrier` _before_
querying `spendSign`. {name}`moleOnly_act_reqBind_wire` binds `R_inner` only.

{docstring MoleSpec.RequestBinding.MoleOnly.UnrevealedHonestNf}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendChangedAt}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendChanged}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.FieldTransplanted}

{docstring MoleSpec.RequestBinding.MoleOnly.SignedTransplanted}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_sigBase}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_spendCtx}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_origin}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_covered}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_carrier_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_amount}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body_strict}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_of_bodyHash_inj}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_multi}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_keyed}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendWireQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.spendSignWireGame}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendWireToInner}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_wire}

## VOLE-ACT discharge of `actBindAdv`
%%%
tag := "reqbind-m1-act-discharge"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Discharge` discharges
{name}`actBindAdv` for `voleAct w .full P` in `SpendSignMode.honest` (assuming `1 < 2 ^ w`,
`P.sig.Correct`, a `q`-query-bounded adversary `A`, and a joint-CRS `seSetup` whose `(CRS, Trap)`
marginal equals `P.nizk.simSetup`; {name}`simExtOfSimSetup` handles single-trapdoor schemes). No
`uniformTarget` assumption is needed. Because `seSetup` must simulate and extract under the *same*
CRS, dual-mode and statistically-ZK NIZKs are excluded; {name}`crsSimExtractAdv` is
fresh-statement (weak) simulation-extractability with a deterministic, stateless `Extractor` `E`
(allowing `simProve` on false statements), bridged to `cslib-frontier`'s
`MintPresent.simExtractFailExperiment` by
{name}`eval_crsSimExtractExperiment_eq_simExtractFail`. Bridging to Fiat–Shamir VOLEitH in the
random-oracle model is external.

::::hops
:::hop (step := "Hop 1: adaptive ZK") (cost := "≤ Credential.zkAdv (≤ q queries)")
Replace honest `P.nizk.prove` with `P.nizk.simProve` under `P.nizk.simSetup` via `bindZkReduction`
({name}`isQueryBounded_bindZkReduction`), paying {module}`MoleSpec.Credential.Prims`'s
multi-theorem adaptive {name}`Credential.zkAdv` (strictly stronger than `cslib-frontier`'s
single-theorem `CRSNIZK.zkAdvantage`).
:::
:::hop (step := "Hop 2: joint-CRS setup") (cost := "= 0 (matching marginal hse)")
Switch `P.nizk.simSetup` to `seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap)` using
`eval (Prod.fst <$> seSetup) = eval P.nizk.simSetup`.
:::
:::hop (step := "Hop 3: extract, forge, or collide") (cost := "≤ se + eufCma + bind (no q factor)")
Inspect the most recently accepted `SpendChangedAt` spend (first in prepended `accepted`). Either
extraction fails on a fresh statement (`bindSeReduction`, {name}`isQueryBounded_bindSeReduction`,
`≤ q` queries), the extracted tag signature is forged (`bindSigReduction`,
{name}`isQueryBounded_bindSigReduction`, `≤ q` queries), or the extracted opening disagrees with
the honest certified commitment (`bindCollReduction`).
:::
:::hop (step := "Hop 4: guess unrevealed note j*") (cost := "≤ q × (hide + bind)")
Guess the creation index `j* ∈ Fin q` (factor `q`), mask `corruptClient` on `j*` (exact by
`IdenticalUntilBad` since `j* ∉ revealed`), erase its opening, and plant a *single* `hideGame`
challenge `(m*, flipMsg hw m*)` via `bindHideReduction` ({name}`isQueryBounded_bindHideReduction`,
strictly `≤ 1` query, even without `hA`). In the flipped world, extracting `m*` collides with the
planted opening (`bindOpenCollReduction`).
:::
::::

Because `bindHideReduction` makes at most `1` query, applying
{name}`Credential.hideAdv_eq_mul_hidingExperiment` yields a *linear* factor `q` (not `q²`)
multiplying *both* `Commitment.Scheme.hidingExperiment` and `Commitment.Scheme.bindingExperiment`
on `bindOpenCollReduction`—giving `1 + q` binding terms total across two distinct reductions
(`bindCollReduction` and `bindOpenCollReduction`) in
{name}`actBindAdv_voleAct_le_hiding` (whereas {name}`actBindAdv_voleAct_le` is stated in terms of
`sigUfAdv`, `bindAdv`, and `hideAdv`):

$$`\begin{aligned}
\mathsf{actBindAdv}(A)
  &\le \mathsf{zkAdv}(\mathsf{bindZk})
     + \mathsf{crsSimExtractAdv}(\mathsf{bindSe}) \\
  &\quad + \Pr[\mathsf{eufCma}(\mathsf{bindSig})]
     + \Pr[\mathsf{bind}(\mathsf{bindColl})] \\
  &\quad + q \cdot \bigl(\mathsf{Adv}_{\mathrm{hide}}(R)
     + \Pr[\mathsf{bind}(\mathsf{bindOpenColl})]\bigr).
\end{aligned}`

`bindSigReduction`, `bindCollReduction`, `bindHideReduction`, and `bindOpenCollReduction` invoke
`seSetup`, `simProve`, and `E` internally (no running-time bound is formalized); `bindZkReduction`
and `bindSeReduction` do not invoke `E`, `td`, or `etd`. Chaining with `Game` and `HashCR` (at a
fixed shared `d : Param`) yields {name}`moleOnly_act_reqBind_voleAct`, its 16-bit specialization
{name}`moleOnly_act_reqBind_voleAct_u16`, {name}`moleOnly_act_reqBind_body_voleAct` (requiring
`requireContentDigest = true`), and the hash-free {name}`moleOnly_act_reqBind_amount_voleAct`.
The live example below instantiates {name}`moleOnly_act_reqBind_voleAct_u16` directly on
`reqSoundPrimsOf 16 sig` (showing all seven top-level summands—eight primitive terms, before the
witness collapses five and leaves three; see {ref "reqbind-m1-witness"}[Mode 1 witnesses] for the
surviving-RHS caveat):

```lean
open Credential RequestBinding.MoleOnly.Witness in
example {SPK SSK Sg Out : Type} [DecidableEq SPK]
    [Inhabited Sg]
    {sig : Signature.Scheme SPK SSK (ReqSoundTag 16) Sg}
    (hsig : sig.Correct)
    {A : SpendSignAdversary 16
      (voleActTypes (reqSoundTypesOf 16 SPK SSK Sg))
      String String (List Bool) Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let P := reqSoundPrimsOf 16 sig
    let se := simExtOfSimSetup P.nizk
    let B := SpendReqBinding.ofHashCR
      idSpendHash idBodyHash ()
    let S := (voleAct 16 .full P).toActScheme
    let hM := comMsg_nontrivial 16 (by decide)
      (reqSoundTypesOf 16 SPK SSK Sg)
    let cs := P.com.toScheme hM
    let R := hideOneReduction P.com hM (dummyMsg 16 _) 1
      (bindHideReduction 16 (by decide) P se
        reqSoundExtractor B strictPol q A)
    Pr[spendSignExperiment S B strictPol .honest
        (fun _ st => decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨
            e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      ((zkAdv P.nizk (spendRel 16 .full P)
          (bindZkReduction 16 P B strictPol A) : ℝ) +
        crsSimExtractAdv P.nizk se reqSoundExtractor
          (spendRel 16 .full P)
          (bindSeReduction 16 P B strictPol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction 16 P se
          reqSoundExtractor B strictPol A)] +
        Pr[cs.bindingExperiment (bindCollReduction 16 P se
          reqSoundExtractor B strictPol A)] +
        (q : ℝ) *
          ((Adv[cs.hidingExperiment R false,
              cs.hidingExperiment R true] : ℝ) +
            Pr[cs.bindingExperiment (bindOpenCollReduction
              16 (by decide) P se reqSoundExtractor
              B strictPol q A)])) +
      (Experiment.succProbability (collisionExperiment
        (Digest := fun _ => List Bool) idSpendHash.evalBits
        (fun _ _ _ => true) (idSpendHash.toConstFinder
          (spendDigestCollFinder S B strictPol .honest A))
        0 ()) : ℝ) +
      (Experiment.succProbability (collisionExperiment
        (Digest := fun _ => List Bool) idBodyHash.evalBits
        (fun _ _ _ => true) (idBodyHash.toConstFinder
          (spendBodyCollFinder S B strictPol .honest A))
        0 ()) : ℝ) := by
  dsimp only
  exact moleOnly_act_reqBind_voleAct_u16
    (reqSoundPrimsOf 16 sig) hsig
    (simExtOfSimSetup (reqSoundPrimsOf 16 sig).nizk)
    (eval_fst_simExtOfSimSetup _) reqSoundExtractor
    idSpendHash idBodyHash 0 () strictPol rfl hA
```

{docstring MoleSpec.RequestBinding.MoleOnly.simExtOfSimSetup}

{docstring MoleSpec.RequestBinding.MoleOnly.eval_fst_simExtOfSimSetup}

{docstring MoleSpec.RequestBinding.MoleOnly.crsSimExtractGame}

{docstring MoleSpec.RequestBinding.MoleOnly.crsSimExtractAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.eval_crsSimExtractExperiment_eq_simExtractFail}

{docstring MoleSpec.RequestBinding.MoleOnly.crsSimExtractAdv_eq_zero_of_sound}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_body_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_amount_voleAct}

## Weak-SE `com'` binding, strong-SE full-presentation binding, and interleaved `.honest`
%%%
tag := "reqbind-m1-act-split-interleaved"
%%%

Preserving {name}`SpendChangedAt` and all original `moleOnly_act_reqBind*` theorems intact, two
separate additive spend-binding theorems split change-commitment protection from full
presentation non-malleability:

1. *Weak-SE change-commitment (`com'`) binding:* parameterized by any commitment projection
   `presCom : T.Pres → Com` (instantiated concretely for VOLE-ACT by {name}`voleActPresCom`,
   extracting `com'`), {name}`SpendChangedComAt` and {name}`actBindComAdv` flag any accepted spend
   that alters `(chal, s)` or `presCom pres`. Because `com'` is part of the NIZK public statement
   `SpendStmt`, {name}`actBindComAdv_voleAct_le`, {name}`actBindComAdv_voleAct_le_hiding`, and
   {name}`moleOnly_act_reqBind_com_voleAct` (plus `_u16` and `_comOnly_voleAct`) discharge this
   strictly under the *existing fresh-statement (weak)* {name}`crsSimExtractAdv` assumption.
   Protecting Client change and refund therefore does not require strong
   simulation-extractability. In addition, {name}`actBindComAdv_voleAct_le_noteQueries` and
   {name}`actBindComAdv_voleAct_le_hiding_noteQueries` tighten the guessing factor from total
   queries `q` to note-creating queries `qNote` (via {name}`spendNoteCreateCost` and
   {name}`isCostBounded_spendNoteCreateCost_of_queryBounded`).
2. *Strong-SE full-presentation binding:* {name}`SpendChangedPresAt` and {name}`actBindPresAdv`
   flag any accepted spend that alters *any* part of the presentation, including the proof field
   `π` (`e.pres ≠ a.pres`). {name}`actBindPresAdv_voleAct_le`,
   {name}`actBindPresAdv_voleAct_le_hiding`, and {name}`moleOnly_act_reqBind_pres_voleAct` (plus
   `_u16`, `_presOnly_voleAct`, and `_noteQueries`) reduce this to an explicit strong
   simulation-extractability assumption {name}`strongCrsSimExtractAdv`, where a forged proof is
   any accepted `(stmt, pi)` pair not present in the simulation log (strictly stronger than weak
   SE: {name}`crsSimExtractAdv_le_strongCrsSimExtractAdv`).

:::callout (kind := "caution") (title := "Primitive-bridge obligation for strong simulation-extractability")
Weak fresh-statement simulation-extractability ({name}`crsSimExtractAdv`) suffices to bind
`req`, `sctx`, `sb`, `s`, and `com'` (protecting Client change and refund). Full-presentation
non-malleability (`e.pres ≠ a.pres`, covering proof malleability) requires the strictly stronger
{name}`strongCrsSimExtractAdv` assumption. Showing strong simulation-extractability for
Fiat-Shamir VOLEitH remains an open primitive-bridge obligation (tracking item 5).
:::

Separately, {module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Interleaved` lifts the
terminal-per-slot modeling restriction of `SpendSignMode.honest` while keeping the original
`SpendSignMode` and all `.honest` theorems intact. Its additive game
{name}`interleavedSpendSignGame` allows arbitrary interleaving of `spendSign`, `submit`,
honest-output `refund`, and `finalize` across continuing Client slots. It proves single-use
({name}`moleOnly_act_interleaved_S5`), conservation and unforgeability
({name}`moleOnly_act_interleaved_S4`, {name}`moleOnly_act_interleaved_H2`), abstract request
binding ({name}`moleOnly_act_interleaved_reqBind`, `_com`, `_pres`), and full VOLE-ACT discharges
for both weak-SE `com'` binding ({name}`actBindComInterleavedAdv_voleAct_le`,
{name}`actBindComInterleavedAdv_voleAct_le_hiding`,
{name}`moleOnly_act_interleaved_reqBind_com_voleAct`) and strong-SE full-presentation binding
({name}`actBindPresInterleavedAdv_voleAct_le`,
{name}`actBindPresInterleavedAdv_voleAct_le_hiding`,
{name}`moleOnly_act_interleaved_reqBind_pres_voleAct`), with explicit `IsQueryBounded` proofs for
every reduction.

{docstring MoleSpec.RequestBinding.MoleOnly.voleActPresCom}

{docstring MoleSpec.RequestBinding.MoleOnly.spendNoteCreateCost}

{docstring MoleSpec.RequestBinding.MoleOnly.isCostBounded_spendNoteCreateCost_of_queryBounded}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendChangedComAt}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindAdv_le_actBindComAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_comOnly}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendChangedPresAt}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv_le_actBindPresAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_presOnly}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres}

{docstring MoleSpec.RequestBinding.MoleOnly.strongCrsSimExtractGame}

{docstring MoleSpec.RequestBinding.MoleOnly.strongCrsSimExtractAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.crsSimExtractAdv_le_strongCrsSimExtractAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.strongCrsSimExtractAdv_eq_zero_of_sound}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresStrongSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindComHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_bindPresHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_noteQueries}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_hiding_noteQueries}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le_noteQueries}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_com_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_comOnly_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_pres_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_presOnly_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.interleavedSpendSignGame}

{docstring MoleSpec.RequestBinding.MoleOnly.interleavedSpendSignGame_inv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_S5}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedConsAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_S4}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_H2}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_com}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_pres}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindComZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_interleavedBindPresZkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresStrongSeReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresSigReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindComHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_ibindPresHideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindInterleavedAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindInterleavedAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComInterleavedAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindComInterleavedAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresInterleavedAdv_voleAct_le}

{docstring MoleSpec.RequestBinding.MoleOnly.actBindPresInterleavedAdv_voleAct_le_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_com_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_interleaved_reqBind_pres_voleAct}

## Unlinkability of spend-signed requests
%%%
tag := "reqbind-m1-act-unlink"
%%%

{name}`moleOnly_act_unlink` wraps `Credential.pCredExperiment` for `rule ≠ .individual` (both
`PairRule.joint` and `PairRule.retire`) when paired Clients sign a *shared* `(sctx, req, params)`
and spend `s`, inheriting honest `pp`, no-`reveal`, sequential single-pending-pair, and shared
`(pk, ctx, s, chal)`. {name}`moleOnly_act_unlink_two_mul_of_class` restricts to an `lrAdv`-closed
class `Adm`, whereas {name}`moleOnly_act_unlink_two_mul` quantifies over all `q`-bounded
`PrivAdversary`s (unbounded `hsim`). {name}`moleOnly_act_unlink_voleAct_hiding` (assuming
`1 < 2 ^ w` and `q`-bounded `A`) pays `2 * q` times
single-commitment `hidingExperiment` on each of the `false` and `true` branches.

{name}`moleOnly_act_unlink_distinct` lifts the shared-request restriction so paired Clients may
sign two *distinct* HTTP requests (with shared `(pk, ctx, s)`), provided both paired Credentials
retire (`PairRule.retire`). It is defined via `distinctPairRed` (`≤ 4 * q` queries) and gates on
{name}`ShadowClient`, which resets a `.live` slot to `.idle` on `.sign` only when `pol.checkReq`
succeeds, `PrivQuery.present` returns `none`, and `s ≤ bal.val` (leaving `sh` unchanged when
`checkReq` returns `none` or `s > bal.val`), and can still desync from
`RealState.clients` for abstract `ActPrivScheme`s whose `finalizeUpdate` does not enforce
`balance = rem + refundOf v < 2 ^ w` (no direct `RealState` equivalence lemma is mechanized). It
has {name}`moleOnly_act_unlink_distinct_voleAct` only (no `_hiding` or `_u16` variants), with
`8 * q` ZK/hiding query bounds (sound, 4× loose). *Neither* theorem covers two Clients signing
distinct HTTP requests (even distinct `nonce` or `created`) on *continuing* update chains
(`PairRule.joint`).

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPrivQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.spendPrivAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivToAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_two_mul_of_class}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_two_mul}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPrivDistinctQuery}

{docstring MoleSpec.RequestBinding.MoleOnly.ShadowClient}

{docstring MoleSpec.RequestBinding.MoleOnly.spendPrivDistinctAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_distinctPairAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_distinct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct_hiding}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_unlink_distinct_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPriv_zkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPriv_hideReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivDistinct_zkReduction}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendPrivDistinct_hideReduction}

# Mode 1: opaque `presentation_binding` for spends and Endorsements
%%%
tag := "reqbind-m1-presbind"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.PresentationBind` generalizes Mode 1 to the proposed
opaque 32-octet `presentation_binding` interface, layering directly over
{module}`MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind` and {module}`MoleSpec.Endorsement`
without changing their proofs.

* *Credential spends ({name}`SpendPresBinding`):* `spendDigest : SCtx → PresentationBinding → Chal`,
  with canonical {name}`SpendPresBinding.draft` calling {name}`Deploy.derivePresentationDigest`
  (`"MOLE-Credential-Presentation-v1"`). {name}`SpendPresBinding.toOpaqueReqBinding` embeds
  `(sctx, pb)` in `spendSignGame`'s `SCtx` slot, and {name}`moleOnly_act_presBind` uses a dedicated
  {name}`spendPresCollFinder` so the ignored dummy `SignatureBase` never causes a trivial
  collision. {name}`SpendPresBinding.toBlindedReqBinding` pairs `sctx` with a per-presentation
  `Octets P.blindLen` (visible to the adversary in the binding game, which is conservative for
  binding; privacy is in {ref "reqbind-presentation-privacy"}[Moderator privacy]), yielding
  two-stage, tight `1×` shared-hash, {name}`rfc9421Profile`, and VOLE-ACT-discharged bounds.
* *Endorsements ({name}`IhatPresBinding`):* passes `ctx_red` directly into
  `Endorsement.Binding.digest` (unlike `IhatReqBinding.toEndorsementBinding`), with canonical
  {name}`IhatPresBinding.draft` and {name}`IhatPresBinding.draft16` calling
  {name}`Deploy.deriveEndorsementPresentationDigest` (`"MOLE-Endorsement-Presentation-v1"`), and
  {name}`IhatPresBinding.toReqBindingAt` reusing single-origin `EndorsementBind` theorems
  (`fastPath_equiv`, `S1`, `S2`). {name}`moleOnly_ihat_rfc9421_bind` and
  {name}`moleOnly_ihat_rfc9421Text_bind` instantiate the tight `1×` shared-hash bound for
  {name}`rfc9421Profile` and text-form {name}`rfc9421TextProfile` (over {name}`ValidRfc9421Base`),
  respectively. {name}`moleOnly_ihat_cross_purpose_bind` separates non-issuance
  presentations from `"MOLE-Redemption-Issuance-v1"` Credential issuance with *no*
  `digestCollAdv red` term, because the two labels differ for all `redemption_context` values.
* *Keeping `presentation_binding` out of `redemption_context`:*
  {name}`ihatPres_coord_indep_pb` and {name}`ihatPres_nullifier_indep_pb` show that `pb` does not
  change the nullifier, while {name}`pb_in_redemptionContext_bypasses_limit` and
  {name}`pb_in_redemptionContext_valid_witness` show that mixing `pb` into `redemption_context`
  yields arbitrarily many valid `showIndex = 0` presentations with distinct nullifiers under
  `presentation_limit = 1`.

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPresBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPresBinding.draft}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPresBinding.toOpaqueReqBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.SpendPresBinding.toBlindedReqBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.spendPresCollFinder}

{docstring MoleSpec.RequestBinding.MoleOnly.credPresentationInput_empty_ne_nonempty}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind_draft}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S5}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S4}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_H2}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_pres_S6}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_profile}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_draft_sameHash}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_rfc9421_draft}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_presBind_draft_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_act_reqBind_draft_voleAct}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.draft}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.draft16}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.withProfile}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.toReqBindingAt}

{docstring MoleSpec.RequestBinding.MoleOnly.IhatPresBinding.toReqBindingAt_bind_eq}

{docstring MoleSpec.RequestBinding.MoleOnly.ihat_crAdv_le_digestCollAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_draft}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_presBind_draft16}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_profile_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_profile_bind_draft_sameHash}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_rfc9421_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_rfc9421Text_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.ihat_rfc9421_req_eq_or_body_coll}

{docstring MoleSpec.RequestBinding.MoleOnly.endorsePres_ne_issuance_or_coll}

{docstring MoleSpec.RequestBinding.MoleOnly.endorsePurposeInput}

{docstring MoleSpec.RequestBinding.MoleOnly.endorsePurposeInput_ne_of_isLeft_ne}

{docstring MoleSpec.RequestBinding.MoleOnly.endorsePurposeBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.moleOnly_ihat_cross_purpose_bind}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatPres_coord_indep_pb}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatPres_nullifier_indep_pb}

{docstring MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_distinct_coords}

{docstring MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_bypasses_limit}

{docstring MoleSpec.RequestBinding.MoleOnly.pb_in_redemptionContext_valid_witness}

# Mode 1: necessity and sharpness
%%%
tag := "reqbind-m1-necessity"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.Necessity` proves 11 probability-`1` attacks, 2
probability-`0` DoS controls, and 3 `IsQueryBounded` theorems (16 headline theorems). Every attack
is parametric and holds without assuming weakness of the remaining, non-ablated primitives.

::::scroll
:::table +header (align := left)
*
  * Ablation / control
  * Layer
  * Theorem
  * Outcome & budget
*
  * Request-free `spendDigest`
  * 1b (all modes)
  * {name reqFree_spend_transplant_eq_one}`reqFree_spend_…_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 3` q)
*
  * Colliding `spendDigest`
  * 1b (all modes)
  * {name colliding_spend_digest_transplant_eq_one}`colliding_spend_…_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 3` q)
*
  * `chal`-ignoring `S.verify`
  * 1b (`hsep`)
  * {name chalFree_spend_transplant_eq_one}`chalFree_spend_…_eq_one`
  * {badge "attack"}[actBind = 1] (`≤ 3` q)
*
  * Omitted `content-digest`
  * 1b (3 flags `false`)
  * {name omitted_body_digest_swap_eq_one}`omitted_body_…_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 3` q)
*
  * Colliding `bodyHash`
  * 1b (`hcd` covered)
  * {name colliding_body_digest_swap_eq_one}`colliding_body_…_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 3` q)
*
  * `rawIssue` in `.full`
  * 1b (`voleAct`)
  * {name rawIssue_shadows_spend_nf_eq_one}`rawIssue_shadows_…_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 4` q)
*
  * Request-free `challengeDigest`
  * 1a (non-oracle)
  * {name reqFree_endorsement_transplant_eq_one}`reqFree_endorse_…_eq_one`
  * {badge "attack"}[Pr = 1]
*
  * Colliding `challengeDigest`
  * 1a (non-oracle)
  * {name colliding_digest_transplant_eq_one}`colliding_digest_…_eq_one`
  * {badge "attack"}[Pr = 1]
*
  * `chal`-ignoring `redeemSys`
  * 1a (non-oracle)
  * {name chalFree_endorsement_transplant_eq_one}`chalFree_endorse_…_eq_one`
  * {badge "attack"}[Pr = 1] (`ihatReqBind`)
*
  * Omitted `content-digest`
  * 1a (3 flags `false`)
  * {name omitted_body_digest_swap_ihat_eq_one}`omitted_body_…_ihat_eq_one`
  * {badge "attack"}[Pr = 1]
*
  * `VerifyOrder.polluting`
  * 1a (`seen` DoS)
  * {name polluting_nullifier_dos_eq_one}`polluting_nf_dos_eq_one`
  * {badge "attack"}[Pr = 1] (`≤ 3` q)
*
  * `.fastPath` / `.verifyFirst`
  * 1a (same adv.)
  * {name fastPath_no_polluting_dos_eq_zero}`fastPath_no_…_eq_zero`,
    {name verifyFirst_no_polluting_dos_eq_zero}`verifyFirst_no_…_eq_zero`
  * {badge "zero"}[Pr = 0] (`≤ 3` q)
:::
::::

Two attacks carry special design weight. First, {name}`rawIssue_shadows_spend_nf_eq_one` shows why
`voleAct` cannot achieve `UnrevealedHonestNf`-based binding in `SpendSignMode.full`: because a
VOLE-ACT Client picks its own `nf` directly inside `Com` (`{#issuance}`), an attacker observing an
in-flight honest spend can call `rawIssue` to mint a *separate* Credential with the same `nf` and
get `req₁ ≠ req₀` accepted under `nf` with probability `1` while `Ledger.Conserved ctx` still
holds (even with `c = 0, s = 0` in `voleAct`, unlike `{#issuance}` which rejects `T_init = 0`;
there is no `actBindAdv = 1` corollary). Second, {name}`polluting_nullifier_dos_eq_one` shows that
inserting an unverified nullifier before proof verification poisons the honest Client's redemption
(`dos && accepted = [] ∧ seen.length = 1`), while {name}`fastPath_no_polluting_dos_eq_zero` and
{name}`verifyFirst_no_polluting_dos_eq_zero` prove `Pr[dos || (accepted.length ≠ 1)] = 0` against
the exact same 3-query adversary (which self-issues from a singleton `anchorSet = [pks anchor]`
under a `WellFormed` policy passing both `withinCap` checks and a universally rejected `badPf`).

:::callout (kind := "note") (title := "Premises and unablated checks in Mode 1 Necessity")
{name}`chalFree_spend_transplant_eq_one` proves `actBindAdv = 1` assuming `B.spendDigest`
separates the two pairs (`hsep`), whereas {name}`chalFree_endorsement_transplant_eq_one` proves
`ihatReqBindGame` `succProbability = 1` (not `ihatMalleateAdv = 1`). All four
{name}`ihatTransplantBinder` attacks are non-oracle `IhatReqBinder`s requiring a total,
non-aborting verified-signature `sign`. Both `omitted_body_digest_swap*` theorems require
`requireContentDigest`, `requireStrictBodyBound`, and `requireFullCoverage` all `false`, and
{name}`colliding_body_digest_swap_eq_one` assumes `content-digest ∈ params.components`. Checks
_not_ ablated here include `requireAuthority` (unneeded in
{name}`moleOnly_ihat_reqBind_origin_ctxRed` given collision-resistant `B.red`),
`requireContentType`, `requireFullCoverage = false` with `requireContentDigest = true`,
`expected*`/`now`, `sctx` omission, `B.red` collision, Endorsement `bodyHash` collision, `s' = s`,
`carrier`/envelope checks, `PairRule.individual`, `SpendPrivDistinctQuery` guards,
`CredentialSpendBind` nullifier-pollution order, and `refund`/`finalize`.
:::

{docstring MoleSpec.RequestBinding.MoleOnly.spendTransplantAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_spendTransplantAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.reqFree_spend_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.colliding_spend_digest_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.chalFree_spend_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.omitted_body_digest_swap_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.colliding_body_digest_swap_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.rawIssueShadowAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_rawIssueShadowAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.rawIssue_shadows_spend_nf_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.ihatTransplantBinder}

{docstring MoleSpec.RequestBinding.MoleOnly.reqFree_endorsement_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.colliding_digest_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.chalFree_endorsement_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.omitted_body_digest_swap_ihat_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.pollutingDosAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.isQueryBounded_pollutingDosAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.polluting_nullifier_dos_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.fastPath_no_polluting_dos_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.verifyFirst_no_polluting_dos_eq_zero}

# Mode 1: honest traces and witnesses
%%%
tag := "reqbind-m1-witness"
%%%

{module}`MoleSpec.RequestBinding.MoleOnly.Witness` exhibits concrete, unconditional consistency
witnesses (43 headline theorems): a computable canonical {name}`Witness.bitEnvelopeCodec` (one bit
per octet, _not_ RFC 8949 CBOR) with bad-octet `[2]` and trailing-byte rejection (`= none`),
`;body` zero-circularity on `req0` (`maxBodyBytes = none`), and a `POST` `rp.example`
`formatRfc9421` check; an honest `100 → 75` 16-bit spend-signed trace via atomic `present`
(checking `slot0HasBalance 75`, both `SpendSignMode`s and both carriers) plus a wire-level trace
via `spendSignWire` and `submitWire` at `maxBodyBytes = none` (checking `accepted.length = 1`,
`req0`, `acceptedSpendSum false = 25`, and `ledger.Conserved false`, with slot `0` left `.pending`
rather than checking `slot0HasBalance 75`), and honest Endorsement traces (request
and wire level, `order ≠ .polluting`); instantiations of the main security and unlinkability
bounds; and concrete `Pr = 1` witnesses for all 11 necessity attacks alongside the `Pr = 0` DoS
controls and verbatim-replay baselines.

:::callout (kind := "caution") (title := "What the concrete Mode 1 witnesses prove")
* *Hypothesis inhabitation, not `Pr = 0` or tightness:* no single toy witness makes all RHS terms
  of {name}`moleOnly_act_reqBind_voleAct_u16` or {name}`moleOnly_ihat_reqBind_discharge`
  simultaneously small. {name}`Witness.reqSound_act_reqBind_le` leaves `actBindAdv`;
  {name}`Witness.reqSound_act_reqBind_voleAct_u16` collapses `crsSimExtractAdv`, both
  `bindingExperiment` terms, and both `collisionExperiment` terms, leaving `zkAdv`,
  `Pr[sig.eufCmaExperiment]`, and `q * Adv[hidingExperiment]` (each advantage can reach `1`, so
  `q * Adv[hidingExperiment]` can reach `q`, because
  `reqSoundPrimsOf` is neither hiding nor ZK); `reqSound_act_{S4,H2,S6}_le_eufCma` leave
  `Pr[sig.eufCmaExperiment]` (`S6` uses `sig.Correct`, `.honest`, `spendS6Finish true`);
  {name}`Witness.ihat_reqBind_le` leaves `ihatMalleateAdv`;
  {name}`Witness.ihat_reqBind_discharge` quantifies over an arbitrary `ext` and leaves
  `simExtractFailExperiment` and `uniformTarget`; and `ihat_{S1,S2}_le` (`N = 1`,
  `order ≠ .polluting`) leave `ihatOneMoreAdv`.
* *Toy primitives and encodings:* {name}`Witness.reqEchoSig`, `reqPrivPrims.sig`, and `ihatSig`
  are _not_ EUF-CMA-secure; `reqPrivPrims`, `ihatPriv`, and `ihatChalFreeScheme` are neither
  binding nor sound; `ihatDerive` is invertible; `ihatCarriers.PK = Unit` allows only a single
  Anchor; `ihatRed` is not injective; `idBodyHash`, `idSigBaseHash`, and `idSpendHash` are
  non-compressing `List Bool` encodings; and {name}`Witness.wireSpendBinding` is unused,
  inhabitation-only (truncating/zero-padding to 32 octets), and not collision-resistant.
* *Baselines and uninstantiated siblings:* {name}`Witness.reqSound_spendTransplant_eq_zero` and
  {name}`Witness.ihat_transplant_bound_eq_zero` are verbatim-replay `Pr = 0` baselines only (there
  are no separate `Pr = 0` theorems for `rawIssueShadowAdv` in `.honest`,
  `omitted_body_digest_swap` under `strictPol`, or `colliding_body_digest_swap` under
  `idSpendBinding`). {name}`Witness.ihat_colliding_digest_transplant_eq_one` reuses
  `constIhatBinding`, and {name}`Witness.reqSound_colliding_spend_digest_transplant_eq_one`
  similarly reuses `constSpendBinding` (with `"spend-v1"` vs. `"spend-v2"`).
  {name}`Witness.ihat_unlink_eq_zero` routes through
  {name}`moleOnly_ihat_unlink_discharge`, while `ihat_unlink_{multishow,cross}_eq_zero` route
  directly through `moleOnly_ihat_unlink_{multishow,cross}`. Sibling variants
  (`S1`/`S2_discharge`, `*_keyed`, `*_wire` bounds, `*_multi`, `S4_binary*`, `S6_all*`) are not
  separately instantiated.
:::

```lean
open Credential RequestBinding.MoleOnly.Witness in
example (mode : SpendSignMode) (carrier : CarrierMode) :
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
    Pr[spendSignExperiment S idSpendBinding strictPol mode
        (fun ok st => ok && slot0HasBalance 75 st &&
          decide (st.accepted.length = 1 ∧
            st.acceptedSpendSum false = 25 ∧
            st.ledger.granted false = 100 ∧
            st.ledger.refunded false = 0 ∧
            st.ledger.Conserved false ∧
            ∃ a ∈ st.accepted, a.req = req0))
        (honestSpend100To75Adv carrier)] = 1 ∧
    Pr[spendSignExperiment S idSpendBinding strictPol mode
        win A] = 0 ∧
    Pr[spendSignExperiment S constSpendBinding strictPol
        mode win A] = 1 ∧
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
  exact ⟨honest_spend_100_to_75_eq_one mode carrier,
    reqSound_spendTransplant_eq_zero mode,
    reqSound_reqFree_spend_transplant_eq_one mode,
    reqSound_rawIssue_shadows_eq_one⟩
```

```lean
open RequestBinding.MoleOnly.Witness in
example (env : SignedBodyEnvelope Unit) (b : Octet) :
    let c := bitEnvelopeCodec BitCodec.unit
    let sb0 := postSb (idBodyHash.eval ()) body0 .header
    let A := pollutingDosAdv ihatScheme idIhatBinding
      origin0 (fun _ => ihatPolicy) (0 : Fin 1) req0
      (fullParams .header) sb0 none
    c.decode [⟨2, by decide⟩] = none ∧
    c.decode (c.encode env ++ [b]) = none ∧
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol
        origin0 (fun _ => ihatPolicy) .polluting
        (fun dos st => dos && decide
          (st.rp.accepted = [] ∧
            st.rp.seen.length = 1))).run A] = 1 ∧
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol
        origin0 (fun _ => ihatPolicy) .fastPath
        (fun dos st => dos || decide
          (st.rp.accepted.length ≠ 1))).run A] = 0 ∧
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol
        origin0 (fun _ => ihatPolicy) .verifyFirst
        (fun dos st => dos || decide
          (st.rp.accepted.length ≠ 1))).run A] = 0 :=
  ⟨bitEnvelopeCodec_rejects_bad_octet BitCodec.unit,
   bitEnvelopeCodec_rejects_trailing BitCodec.unit env b,
   ihat_polluting_dos_eq_one,
   ihat_fastPath_no_dos_eq_zero,
   ihat_verifyFirst_no_dos_eq_zero⟩
```

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.bitEnvelopeCodec}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.bitEnvelopeCodec_rejects_bad_octet}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.bitEnvelopeCodec_rejects_trailing}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.req0_wrapBody_zero_circularity}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.req0_extractBody_rejects_noncanonical}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.formatRfc9421_body_example}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.wireSpendBinding}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSoundPrimsOf}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqEchoSig}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestSpend100To75Adv}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.honest_spend_100_to_75_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestSpendWireAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.honest_spend_wire_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_reqBind_le}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_reqBind_voleAct_u16}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S4_le_eufCma}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_H2_le_eufCma}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S6_le_eufCma}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_act_S5_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_spendTransplant_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_reqFree_spend_transplant_eq_one}

{docstring RequestBinding.MoleOnly.Witness.reqSound_colliding_spend_digest_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_omitted_body_digest_swap_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_colliding_body_digest_swap_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqSound_rawIssue_shadows_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqPrivPrims}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_spendPrivAdv_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_spendPrivDistinctAdv_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.reqPriv_chalFree_spend_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihatPriv}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihatChalFreeScheme}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestIhatReqAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.honest_ihat_req_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.isQueryBounded_honestIhatWireAdv}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.honest_ihat_wire_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqBind_le}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqBind_discharge}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_S1_le}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_S2_le}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_transplant_bound_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_reqFree_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_colliding_digest_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_chalFree_transplant_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_omitted_body_digest_swap_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_polluting_dos_eq_one}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_fastPath_no_dos_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_verifyFirst_no_dos_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_multishow_eq_zero}

{docstring MoleSpec.RequestBinding.MoleOnly.Witness.ihat_unlink_cross_eq_zero}

# Mode 2: byte-level encodings and domain separation
%%%
tag := "reqbind-encoding"
%%%

{module}`MoleSpec.RequestBinding.Sender.Encoding` transcribes the three octet-string formulas of
the proposed `sender-binding` extension to `{#spend-context}`:

```
salt          = HMAC-SHA-256(k_rp, "MOLE-Sender-Salt-v1"
                  || 0x00 || nonce)               -- 32 octets
commitment    = SHA-256("MOLE-Sender-Commitment-v1"
                  || 0x00 || salt
                  || I2OSP(len(sender_id), 2) || sender_id)  -- 32 octets
spend_context = nonce || commitment
                  || HMAC(k, input || commitment)
```

In the updated `sender-binding` construction, `nonce`, `salt`, and `commitment` are each fixed to
32 octets ({name}`SenderNonce`, {name}`SenderSalt`, {name}`SenderCommitment`), `sender_id` carries
a NUL-delimited ASCII mechanism label, and unauthenticated requests share the reserved sentinel
`"none" || 0x00` ({name}`unauthSenderId`). The general-length encodings and their variable-length
collision counterexamples are retained alongside the fixed 32-octet and length-prefixed (`*Lp`)
constructions as necessity proofs.

Here {name}`senderSaltInput` has length `20 + nonce.length` (19-octet label plus `0x00`) and is
unconditionally injective on both arbitrary-length `OctetString` and fixed-length `FixedBytes n`
nonces. {name}`senderCommitInput` has length `28 + salt.length + senderId.length` (25-octet label,
`0x00`, and 2-octet length prefix).

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_injective}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInputFixed_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_inj_of_salt_length_eq}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_inj}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_fixed_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_append_inj}

Comparing {name}`senderCommitInput` against {name}`senderCommitInputNoLen` (which drops
`I2OSP(len(sender_id), 2)`) pinpoints what the 2-octet length prefix actually does:

* *Not needed for standalone injectivity with fixed-length salt:* because `sender_id` is the
  trailing field, {name}`senderCommitInputNoLen_inj_of_salt_len` still holds (and the `_h₁, _h₂`
  hypotheses of {name}`senderCommitInput_inj` record the RFC 8017 domain rather than being needed
  for standalone injectivity).
* *Needed for prefix-freeness:* dropping the prefix breaks prefix-freeness even for a fixed-length
  salt ({name}`senderCommitInputNoLen_not_prefixFree`), whereas keeping it gives
  {name}`senderCommitInput_append_inj` for `sender_id.length < 2 ^ 16`.
* *Does not rescue variable-length salt:* because `salt` has no length prefix of its own,
  `([], [0, 0])` and `([0, 2], [])` collide even _with_ the length prefix
  ({name}`senderCommitInput_collision_varSalt`). Fixing the salt length (such as 32-octet
  HMAC-SHA-256 output) is therefore essential.
* *Wrapping at `2 ^ 16`:* {name}`senderCommitInput_not_prefixFree_overflow` models the total Lean
  function `Deploy.i2osp 2` wrapping modulo `256 ^ 2` to `00 00` at length `65536`. RFC 8017 §4.1
  `I2OSP` and the Moderator Protocol instead reject lengths `≥ 2 ^ 16`; the theorem captures a
  truncating implementation and motivates bounding `sender_id` by {name}`Deploy.Field`.

```lean
example :
    senderCommitInput [] [0, 0] =
      senderCommitInput [0, 2] [] ∧
    senderSaltInput [] ≠ senderCommitInput [] [] :=
  ⟨by decide,
   senderSaltInput_ne_senderCommitInput [] [] []⟩
```

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_collision_varSalt}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_not_prefixFree_overflow}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_inj_of_salt_len}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_collision_varSalt}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_not_prefixFree}

For the bound spend context, {name}`boundSpendContextInput` concatenates `input ++ commitment`, and
{name}`boundSpendContext` concatenates `nonce ++ commitment ++ tag`. Separating a bound
`spend_context` from an unbound `nonce ++ tag` ({name}`boundSpendContext_ne_unbound`) requires
equal-length `nonce` and `tag` and `c ≠ []`. Appending `c` to {name}`Deploy.taggedEnc` is
unconditionally injective (because `taggedEnc` is prefix-free, {name}`taggedEnc_append_inj`) and
disjoint from every unbound `taggedEnc` message whenever `c ≠ []`. Appending `c` to untagged
{name}`Deploy.draftEnc` avoids colliding with an unbound `.spend` of the _same_ nonce length when
`c ≠ []`, but collides if nonces vary in length
({name}`boundSpendContextInput_draftEnc_collision_varNonce`) and inherits `draftEnc`'s `U32`
spend-versus-refund collision ({name}`boundSpendContextInput_draftEnc_refund_collision`, which does
not even require `c ≠ []`).

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_inj_of_commitment_len}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_collision_varLen}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext_ne_unbound}

{docstring MoleSpec.RequestBinding.Sender.taggedEnc_append_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_ne_unbound}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_collision_varNonce}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_refund_collision}

Domain-separation lemmas prove that {name}`senderSaltInput` and {name}`senderCommitInput` are
disjoint from each other, from every {name}`Deploy.taggedEnc` message, from
`boundSpendContextInput (taggedEnc _) _`, from all three `Deploy.asciiRoleLabel` prefixes, from
`"MOLE-Endorsement-Redemption-Context-v1" || 0x00`, from `"MOLE-Redemption-Issuance-v1" || 0x00`,
and from both presentation-digest inputs (`"MOLE-Credential-Presentation-v1"` and
`"MOLE-Endorsement-Presentation-v1"`), unified in the 9-label {name}`MoleDomainLabel` enumeration.
(Disjointness from `MOLE-EC-IHAT-ctx_red-v1` or untagged `draftEnc (.receipt ...)` is not proved
here; and domain separation alone never permits reusing `k_rp = k`, as
{name}`shared_key_breaks_hiding_eq` and {name}`malMod_shared_key_breaks_binding` prove below.)
Finally, {name}`labeledSenderId` separates a NUL-free mechanism label from a raw identifier with
`0x00`, whereas undelimited concatenation collides.

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_senderCommitInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_boundTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_boundTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_redemptionContext}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_redemptionContext}

{docstring MoleSpec.RequestBinding.Sender.labeledSenderId}

{docstring MoleSpec.RequestBinding.Sender.labeledSenderId_inj}

{docstring MoleSpec.RequestBinding.Sender.unlabeledSenderId_collision}

## Fixed 32-octet encodings, reserved sentinel, and 9-label separation
%%%
tag := "reqbind-encoding-32"
%%%

{name}`AuthSenderId` packages a NUL-free ASCII method label (distinct from `"none"`, via
{name}`ValidAuthMethod`) with a value whose combined `labeledSenderId` fits in `Deploy.Field`
(`< 65536` octets; {name}`encodeAuthSenderId?` is the fallible builder). {name}`encodeOptSenderId`
maps `some id` to `id.toField` and `none` to the reserved 5-octet {name}`unauthSenderId`
(`"none" || 0x00`), and is injective with `some id` always disjoint from `none`. The canonical
32-octet encodings ({name}`senderSaltInput32`, {name}`senderCommitInput32`,
{name}`boundSpendContextInput32`, {name}`boundSpendContext32`) are unconditionally injective;
{name}`senderCommitInput32_not_prefix` shows no valid commitment input is a strict prefix of
another (ruling out naive Merkle–Damgård suffix extension, though not replacing the explicit
secret-prefix MAC assumption in {ref "reqbind-moderator"}[Malicious-Moderator binding]). For
alternative constructions with variable-length salts or commitments, the length-prefixed `*Lp`
variants restore injectivity and prefix-freeness. Note that even with `Deploy.asciiTaggedEnc`,
variable-length nonces still collide when appending a commitment
({name}`boundSpendContextInput_asciiTaggedEnc_collision_varNonce`), whereas fixed-length nonces
give injectivity and separation from both `asciiTaggedEnc` and `presAsciiTaggedEnc`.

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_collision_varSalt_labeled}

{docstring MoleSpec.RequestBinding.Sender.unauthSenderId}

{docstring MoleSpec.RequestBinding.Sender.IsAsciiNoNul}

{docstring MoleSpec.RequestBinding.Sender.ValidAuthMethod}

{docstring MoleSpec.RequestBinding.Sender.labeledSenderId_ne_unauthSenderId}

{docstring MoleSpec.RequestBinding.Sender.AuthSenderId}

{docstring MoleSpec.RequestBinding.Sender.AuthSenderId.toField_injective}

{docstring MoleSpec.RequestBinding.Sender.AuthSenderId.toField_ne_unauth}

{docstring MoleSpec.RequestBinding.Sender.encodeAuthSenderId?}

{docstring MoleSpec.RequestBinding.Sender.encodeAuthSenderId?_isSome_iff}

{docstring MoleSpec.RequestBinding.Sender.encodeOptSenderId}

{docstring MoleSpec.RequestBinding.Sender.encodeOptSenderId_some_ne_none}

{docstring MoleSpec.RequestBinding.Sender.encodeOptSenderId_injective}

{docstring MoleSpec.RequestBinding.Sender.SenderNonce}

{docstring MoleSpec.RequestBinding.Sender.SenderSalt}

{docstring MoleSpec.RequestBinding.Sender.SenderCommitment}

{docstring MoleSpec.RequestBinding.Sender.ValidSaltKey}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput32}

{docstring MoleSpec.RequestBinding.Sender.deriveSenderSalt32}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput32_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32}

{docstring MoleSpec.RequestBinding.Sender.deriveSenderCommitment32}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32_append_inj}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32_inj}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32_not_prefix}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput32_opt_injective}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput32}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput32_injective}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext32}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext32_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext32_injective}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext32_ne_unbound}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_asciiTaggedEnc_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_asciiTaggedEnc_ne_asciiTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_asciiTaggedEnc_ne_presAsciiTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput32_asciiTaggedEnc_ne_presAsciiTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_asciiTaggedEnc_collision_varNonce}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputLp}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputLp_append_inj}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputLp_injective}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInputLp}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInputLp_append_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInputLp_injective}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_lp_append_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextLp}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextLp_inj}

{docstring MoleSpec.RequestBinding.Sender.MoleDomainLabel}

{docstring MoleSpec.RequestBinding.Sender.MoleDomainLabel.zero_not_mem}

{docstring MoleSpec.RequestBinding.Sender.MoleDomainLabel.octets_injective}

{docstring MoleSpec.RequestBinding.Sender.MoleDomainLabel.encode_ne_of_ne}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_asciiRole}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_asciiRole}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_credPresentationInput}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_credPresentationInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_endorsePresentationInput}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_endorsePresentationInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_redemptionIssuanceInput}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_redemptionIssuanceInput}

## Additive HMAC-SHA-256 commitment input and RFC 2104 key padding
%%%
tag := "reqbind-encoding-hmac"
%%%

Alongside the plain SHA-256 commitment input above (kept intact for backward compatibility),
{name}`senderHmacCommitInput` and {name}`deriveSenderHmacCommitment32` formalize the additive
HMAC-SHA-256 commitment variant:

```
commitment = HMAC-SHA-256(salt, "MOLE-Sender-Commitment-v1" || 0x00 || sender_id)
```

Because the fixed 32-octet `salt` sits in the HMAC key slot and nothing follows `sender_id`,
{name}`senderHmacCommitInput_injective` holds on arbitrary-length `OctetString`s without
`I2OSP(len(sender_id), 2)` or a `< 65536` bound, alongside
{name}`senderHmacCommitInput_opt_injective` (on `Option AuthSenderId`) and
{name}`senderHmacCommitInput_optRaw_injective` (on unbounded `OctetString`s distinct from
{name}`unauthSenderId`). It is domain-separated from {name}`senderSaltInput`, `Deploy.taggedEnc`,
`Deploy.asciiTaggedEnc`, and `Deploy.presAsciiTaggedEnc`. {name}`rfc2104Hmac32` models RFC 2104
Section 2 for a 64-octet-block, 32-octet-output hash and a fixed 32-octet key (`ipad = 0x36`,
`opad = 0x5c`): because `32 ≤ 64` is fixed, {name}`padVarKey64_eq_padKey64` avoids long-key hashing
and {name}`padKey64_injective` avoids trailing-zero ambiguity, so
{name}`rfc2104Hmac32_collision_extract` computably extracts a collision of `hash` from any
same-salt or cross-salt HMAC collision. {name}`rfc2104_varKey_zeroPad_collision` confirms that
variable-length keys (`[1]` vs. `[1, 0]`) collide on zero-padding.

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput}

{docstring MoleSpec.RequestBinding.Sender.deriveSenderHmacCommitment32}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_injective}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_opt_injective}

{docstring MoleSpec.RequestBinding.Sender.encodeOptRawSenderId}

{docstring MoleSpec.RequestBinding.Sender.encodeOptRawSenderId_injective}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_optRaw_injective}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_ne_senderSaltInput}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_ne_asciiRole}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_ne_asciiTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderHmacCommitInput_ne_presAsciiTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.padKey64}

{docstring MoleSpec.RequestBinding.Sender.padKey64_injective}

{docstring MoleSpec.RequestBinding.Sender.xorPad}

{docstring MoleSpec.RequestBinding.Sender.xorPad_involutive}

{docstring MoleSpec.RequestBinding.Sender.xorPad_injective}

{docstring MoleSpec.RequestBinding.Sender.rfc2104Hmac32}

{docstring MoleSpec.RequestBinding.Sender.rfc2104Hmac32CollPair}

{docstring MoleSpec.RequestBinding.Sender.rfc2104Hmac32_collision_extract}

{docstring MoleSpec.RequestBinding.Sender.padVarKey64}

{docstring MoleSpec.RequestBinding.Sender.padVarKey64_eq_padKey64}

{docstring MoleSpec.RequestBinding.Sender.rfc2104_varKey_zeroPad_collision}

# Mode 2: game model, modes, and salt sources
%%%
tag := "reqbind-defs"
%%%

{module}`MoleSpec.RequestBinding.Sender.Defs` sets up a concrete {name}`OracleGame` over
{name}`AuthScheme` and {name}`Credential.HashCommitment`. Senders are {name}`Principal` values:
`.honest j` (credentials held by the challenger in `SenderAuth.scheme`) or `.corrupt e` (whose
authentication the adversary controls), with `none : Option (Principal J E)` for unauthenticated
requests. {name}`MethodSeparated` captures per-mechanism injectivity and yields an injective
{name}`TaggedId` map.

{name RequestBinding.Sender.Mode}`Mode` selects one of four Relying Party behaviors, while
`RpConfig.allowUnauth` (default `false`) controls whether `response_url` accepts `none` deliveries
at all, and `RpConfig.checkPresBind` (default `true`) controls whether `postOracle` checks
`req.body.pb = rp.computePresBind req.hdr`:

* `Mode.keep` (stateful): stores the challenged `Option (Principal J E)` in `RpState.chal` and puts
  `none` in the spend context. On `post`, `keepGuard` requires the nonce to have been issued and
  the derived `Option SenderId` to match.
* `Mode.commit` (stateless with respect to the sender, mandatory commitment): fetches a per-nonce
  salt from {name}`SaltSource`, commits to `who.map ident : Option SenderId` (including `none`,
  mapped to the reserved `"none" || 0x00` sentinel in `draftOptHashCommitment32`), and *always*
  puts `some c` in the spend context ({name}`computeCom_commit_isSome`,
  {name}`challengeOracle_commit_isSome`). On `post`, the Relying Party immediately rejects any
  spend context with `com = none` ({name}`postOracle_commit_rejects_none_com`), recomputes the
  expected `some c`, and checks only the spent-nonce list `used`—never `chal`, `chalSalt`, or
  `coll`.
* `Mode.commitOmitUnauth` (ablated legacy stateless mode): commits to `some (ident p)` for
  authenticated requests and omits the commitment (`none`) for unauthenticated requests. Retained
  solely to prove the 1-bit omission leak ({name}`omission_leaks_computeCom`) and the
  malicious-Moderator stripping attack ({name}`malMod_strip_omitUnauth`).
* `Mode.unbound` (baseline): puts `none` in the spend context and never compares senders.

{docstring MoleSpec.RequestBinding.Sender.Principal}

{docstring MoleSpec.RequestBinding.Sender.TaggedId}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated.injective_taggedId}

{docstring MoleSpec.RequestBinding.Sender.Mode}

{docstring MoleSpec.RequestBinding.Sender.Msg}

{docstring MoleSpec.RequestBinding.Sender.Body}

{docstring MoleSpec.RequestBinding.Sender.Request}

{name}`SaltSource` unifies deterministic functions (`ofFn`), PRF-derived salts (`prf`), a single
reused secret salt (`fixed`), a public constant salt (`const`), and lazily memoized fresh salts
(`fresh`). All five satisfy {name}`SaltSource.Consistent` (repeated calls on the same nonce return
the same salt).

{docstring MoleSpec.RequestBinding.Sender.SaltSource}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.Consistent}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_ofFn}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_prf}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_const}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_fixed}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_fresh}

The adversary receives `(ck, authPub, senderPub)` and calls four oracles in {name}`Query`:
`challenge who` (fresh counter nonce `n : ℕ`, allowed even for honest `who` to model replayed
challenge-triggering requests), `moderate n com sc pb` (verifies `Msg.spend n com` and issues a
receipt on `Msg.receipt n com sc pb` for any caller, recording `(n, com, sc, pb)` in `moderated`),
`authn j req` (returns honest sender `j`'s evidence over `sa.covers req`), and `post who req ev`.
Once `postOracle` passes {name}`postEarlyReject` (`used`, `allowUnauth`, `keepGuard`, mandatory
`com.isSome` in `Mode.commit`, and `pb = computePresBind hdr` when `checkPresBind = true`) and
`b.com = expectedCom`, it verifies _both_ `Msg.spend` and `Msg.receipt` and calls `verifySender` _even when_ `ok1` or `ok2` is `false` (no short-circuiting),
updating `auth` (including `auth.forgeries`, which reads `auth.log`) and `senderAuth` on both
accept and reject.

Two syntactic independence theorems verify the mode implementations directly:
{name}`challengeOracle_keep_indep_sender` projects the reply plus five state fields
(`saltSt`, `rp.next`, `rp.used`, `auth`, `senderAuth`) and shows they do not depend on `who` in
`Mode.keep`; {name}`postOracle_commit_indep_ghost` projects the reply plus all nine non-ghost
fields (`ck`, `saltSt`, `rp.next`, `rp.used`, `rp.log`, `rp.sent`, `rp.moderated`, `auth`,
`senderAuth`) and shows `chal`, `chalSalt`, and `coll` are pure ghost state in `Mode.commit`.

{docstring MoleSpec.RequestBinding.Sender.RpTypes}

{docstring MoleSpec.RequestBinding.Sender.RpConfig}

{docstring MoleSpec.RequestBinding.Sender.SenderAuth}

{docstring MoleSpec.RequestBinding.Sender.SenderAuth.DistinctIds}

{docstring MoleSpec.RequestBinding.Sender.RpState}

{docstring MoleSpec.RequestBinding.Sender.Query}

{docstring MoleSpec.RequestBinding.Sender.computeCom}

{docstring MoleSpec.RequestBinding.Sender.computeCom_keep}

{docstring MoleSpec.RequestBinding.Sender.challengeOracle_keep_indep_sender}

{docstring MoleSpec.RequestBinding.Sender.postOracle_commit_indep_ghost}

{docstring MoleSpec.RequestBinding.Sender.postOracle_commit_verdict_indep_ghost}

{docstring MoleSpec.RequestBinding.Sender.postEarlyReject}

{docstring MoleSpec.RequestBinding.Sender.computeCom_commit_isSome}

{docstring MoleSpec.RequestBinding.Sender.challengeOracle_commit_isSome}

{docstring MoleSpec.RequestBinding.Sender.postOracle_commit_rejects_none_com}

{docstring MoleSpec.RequestBinding.Sender.postOracle_rejects_presBind_mismatch}

The security predicates evaluated on `RpState` define the experiments for Properties 1 and 2,
two-way authentication-status rejection, mandatory commitments, and receipt-carried
`presentation_binding`:

{docstring MoleSpec.RequestBinding.Sender.Bound}

{docstring MoleSpec.RequestBinding.Sender.BoundId}

{docstring MoleSpec.RequestBinding.Sender.RejectsUnauth}

{docstring MoleSpec.RequestBinding.Sender.RejectsAuthForUnauth}

{docstring MoleSpec.RequestBinding.Sender.RejectsAuthMismatch}

{docstring MoleSpec.RequestBinding.Sender.RejectsMissingCom}

{docstring MoleSpec.RequestBinding.Sender.RejectsUnauthBoundCtx}

{docstring MoleSpec.RequestBinding.Sender.PresBindMatches}

{docstring MoleSpec.RequestBinding.Sender.PresBound}

{docstring MoleSpec.RequestBinding.Sender.OnceEach}

{docstring MoleSpec.RequestBinding.Sender.ReceiptBacked}

{docstring MoleSpec.RequestBinding.Sender.Vouched}

{docstring MoleSpec.RequestBinding.Sender.VouchedBody}

:::callout (kind := "scope") (title := "Scope boundaries of the sender-binding game")
1. *Who paid is not proved:* `Query.moderate` lets any party obtain a Receipt for any valid spend
   context, modeling delegation of payment to an arbitrary Credential holder.
2. *Static sender partition:* corrupt or stolen-credential senders live in `E`; there is no
   adaptive sender-corruption query.
3. *Static, key-independent `SenderAuth.ident`:* `ident` does not depend on keys or tokens sampled
   by `sa.scheme.keyGen`, and `Query.post` supplies `who` explicitly instead of resolving `who`
   from `ev`. There is no `keyGen`, key-thumbprint, certificate-hash, or cookie-hash collision
   term; deployments must justify {name}`SenderAuth.DistinctIds` separately.
4. *Honest vs. malicious Moderator:* `game` (used in `Binding.lean` and `Vouching.lean`) keeps the
   `Unit`-indexed `rp.msch` key `k` uncorrupted, modeling an honest Moderator. A malicious
   Moderator holding `k` is modeled separately in {module}`MoleSpec.RequestBinding.Sender.Moderator`
   ({ref "reqbind-moderator"}[Malicious-Moderator binding]): in the ablated
   `Mode.commitOmitUnauth` with `allowUnauth = true`, it strips commitments with `Pr = 1`
   ({name}`malMod_strip_omitUnauth`), whereas in mandatory-commitment `Mode.commit` sender binding
   still holds under a secret-salt MAC assumption on `rp.commit` with `k_rp` independent of `k`,
   and in `Mode.keep` it holds unconditionally (`Pr = 0`). Receipt-level `PresBound` and
   {name}`receipt_backed_le` still require an honest Moderator ({name}`malMod_forges_presBind`).
5. *Single RP, abstract `Msg`, no `comap` bridge:* cross-RP and origin binding live in
   {ref "moderation"}[The Moderation Protocol]. {name}`Msg` omits `SpendParams` and `nullifier`,
   and no `AuthScheme.comap` bridge to `Encoding.lean` is proved here; bridging to
   `Deploy.taggedEnc` and `boundSpendContextInput` would additionally require `c ≠ []`,
   `Deploy.Field`-bounded nonces and tags (`< 2 ^ 16`), combined `nonce || c || tag` of length
   `< 2 ^ 16`, and fixed-length `nonce`, `c`, and `tag`.
6. *Observed sender evidence:* `Query.authn` returns `Ev` directly to the adversary (modeling an
   on-path proxy or leaked token, not an off-path attacker outside TLS).
7. *Whole-POST forwarding and final-state `Vouched`:* {name}`Vouched` and {name}`VouchedBody` do
   not stop an on-path attacker from forwarding an honest sender's _entire_ already-authenticated
   POST, and both inspect the final `s.sent` (so querying `authn j req` after a forgery masks that
   run's win; dropping the trailing query preserves the supremum over adversaries).
8. *Unbounded counter nonces:* `challenge` uses `0, 1, 2, ... : ℕ`, isolating sender binding from
   32-octet nonce wrap-around or birthday collisions.
9. *No session continuation or TLS internals:* the game ends when `post` accepts a receipt; later
   requests in the session and TLS internals are outside the model.
10. *Unkeyed hashes (`CK = Unit`):* for a fixed compressing hash such as SHA-256, concrete binding
    is meaningful against the explicit reduction (or a keyed family `CK`), since an unbounded
    adversary can hardcode a collision.
:::

# Mode 2, Property 1: sender binding
%%%
tag := "reqbind-binding"
%%%

{module}`MoleSpec.RequestBinding.Sender.Binding` proves that a receipt is *accepted only for
(attributed to)* the challenged sender—note the phrasing: Property 1 bounds _attribution_
(`s.chal nonce = some e.sender`), not whether an honest sender actually authenticated the POST
(that is Property 2). Consequently, every theorem in this section makes *zero* cryptographic
assumptions on `sa.scheme`, holding identically for message signatures, DPoP, TLS, cookies, and
bearer tokens.

The invariant {name RequestBinding.Sender.Inv}`Inv` combines unconditional bookkeeping
({name}`BaseInv`), authenticity of `rp.msch` when `auth.eufForged = false` ({name}`GoodAuth`), and
sender-evidence correspondence when
`senderAuth.eufForged = false` ({name}`GoodSender`). Whenever `rp.salts.Consistent`, every
collision recorded in the ghost list `coll` shares the _same_ salt
({name}`coll_sameSalt_of_consistent`).

{docstring MoleSpec.RequestBinding.Sender.BaseInv}

{docstring MoleSpec.RequestBinding.Sender.GoodAuth}

{docstring MoleSpec.RequestBinding.Sender.GoodSender}

{docstring MoleSpec.RequestBinding.Sender.Inv}

{docstring MoleSpec.RequestBinding.Sender.inv_of_mem_support}

{docstring MoleSpec.RequestBinding.Sender.coll_sameSalt_of_consistent}

In `Mode.keep`, {name}`binding_keep_id`, {name}`unauth_rejected_keep`,
{name}`auth_for_unauth_rejected_keep`, and {name}`auth_mismatch_rejected_keep` have violation
probability `0` with no cryptographic assumptions, and sender-level {name}`binding_keep` has
violation probability `0` assuming `sa.DistinctIds` (all even when `allowUnauth = true` and against
a malicious Moderator). In _any_ mode, `onceEach_game` has violation probability `0`, and
{name}`presBind_matches_eq_zero` holds whenever `checkPresBind = true`. In `Mode.commit`,
{name}`commit_rejects_missing_com` has violation probability `0` (rejecting every `com = none`
spend context),
while {name}`unauth_rejected_bound_context` holds for `rp.mode ≠ .commit` (since in `Mode.commit`,
unauthenticated requests intentionally carry a commitment to `none`). Setting
`allowUnauth = false` rejects every unauthenticated POST (`log.any (·.sender.isNone)`). Three
length bounds cap `log`, `sent`, and `coll` by `q` for any `q`-query adversary.

{docstring MoleSpec.RequestBinding.Sender.onceEach_game}

{docstring MoleSpec.RequestBinding.Sender.binding_keep_id}

{docstring MoleSpec.RequestBinding.Sender.binding_keep}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_keep}

{docstring MoleSpec.RequestBinding.Sender.auth_for_unauth_rejected_keep}

{docstring MoleSpec.RequestBinding.Sender.auth_mismatch_rejected_keep}

{docstring MoleSpec.RequestBinding.Sender.commit_rejects_missing_com}

{docstring MoleSpec.RequestBinding.Sender.presBind_matches_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_of_not_allowUnauth}

{docstring MoleSpec.RequestBinding.Sender.no_unauth_accepted_of_not_allowUnauth}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_bound_context}

{docstring MoleSpec.RequestBinding.Sender.length_log_le}

{docstring MoleSpec.RequestBinding.Sender.length_sent_le}

{docstring MoleSpec.RequestBinding.Sender.length_coll_le}

In `Mode.commit`, {name}`authAdv` simulates the game against `Auth.game rp.msch` using at most
`2 * q` queries (since `moderate` and `post` each make up to two `rp.msch` calls). That yields
payload-level receipt backing {name}`receipt_backed_le` (matching `(nonce, com, sc, pb)`, not
tag-exact `rc`) and, when `checkPresBind = true`, {name}`pres_bound_le` (and
{name}`bound_and_presBound_keep` in `Mode.keep`). Because `Mode.commit` commits to `none` for
unauthenticated requests, rejecting authentication-status mismatches in *both* directions
({name}`unauth_rejected_commit_sameSalt` / `_euf` / `unauth_rejected_commit`,
{name}`auth_for_unauth_rejected_commit_sameSalt` / `_euf`, and
{name}`auth_mismatch_rejected_commit_sameSalt` / `_euf`) pays `eufAdv` (or `ufAdv`) plus
commitment binding on `Option SenderId`, still needing no `DistinctIds` (whereas ablated
{name}`unauth_rejected_commitOmitUnauth_euf` pays only `eufAdv` against an honest Moderator).

For sender-level binding (requiring `sa.DistinctIds` in {name}`binding_std_sameSalt`,
{name}`binding_std_euf`, and {name}`binding_std`), because the Relying Party recomputes the salt
itself, a consistent salt source needs only *same-salt* binding ({name}`binding_std_sameSalt` and
{name}`binding_std_id_sameSalt`, via {name}`sameSaltBindAdv`, strictly weaker than
`Commitment.Scheme.bindingExperiment`, as {name}`sameSaltBindAdv_le_bindingExperiment` and
{name}`Witness.xorCommit` show). For an _arbitrary_ salt source, {name}`binding_std_euf` and
{name}`binding_std` (and identifier-level {name}`binding_std_id_euf` / {name}`binding_std_id`,
without `DistinctIds`) reduce directly to `bindingExperiment`, given a nontriviality witness
`hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁` (no `defaultId` argument is needed because `none`
serves as the fallback). Joint {name}`bound_and_presBound_commit_sameSalt` and
{name}`bound_and_presBound_commit_euf` combine `Bound` and `PresBound` with a *single* `eufAdv`
term, and {name}`presBound_proj_le` / {name}`presBound_intended_le` lift `PresBound` to any header
projection `proj` (such as `Signature-Agent`) up to `collExp rp.computePresBind`. Both oracle-free
reductions `bindRed` and `sameSaltRed` return the most recently recorded collision (`coll.head?`,
since `coll` is newest-first).

{docstring MoleSpec.RequestBinding.Sender.authAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_authAdv}

{docstring MoleSpec.RequestBinding.Sender.pr_authEufForged_eq}

{docstring MoleSpec.RequestBinding.Sender.receipt_backed_le}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commit_euf}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commit}

{docstring MoleSpec.RequestBinding.Sender.sameSaltBindAdv}

{docstring MoleSpec.RequestBinding.Sender.sameSaltBindAdv_le_bindingExperiment}

{docstring MoleSpec.RequestBinding.Sender.binding_std_id}

{docstring MoleSpec.RequestBinding.Sender.binding_std_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.binding_std_euf}

{docstring MoleSpec.RequestBinding.Sender.binding_std}

{docstring MoleSpec.RequestBinding.Sender.pres_bound_le}

{docstring MoleSpec.RequestBinding.Sender.bound_and_presBound_keep}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commitOmitUnauth_euf}

{docstring MoleSpec.RequestBinding.Sender.binding_std_id_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.binding_std_id_euf}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commit_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.auth_for_unauth_rejected_commit_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.auth_for_unauth_rejected_commit_euf}

{docstring MoleSpec.RequestBinding.Sender.auth_mismatch_rejected_commit_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.auth_mismatch_rejected_commit_euf}

{docstring MoleSpec.RequestBinding.Sender.bound_and_presBound_commit_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.bound_and_presBound_commit_euf}

{docstring MoleSpec.RequestBinding.Sender.collExp}

{docstring MoleSpec.RequestBinding.Sender.PresProjBound}

{docstring MoleSpec.RequestBinding.Sender.presCollRed}

{docstring MoleSpec.RequestBinding.Sender.presBound_proj_le}

{docstring MoleSpec.RequestBinding.Sender.presBound_intended_le}

# Mode 2, Property 2: sender vouching
%%%
tag := "reqbind-vouching"
%%%

{module}`MoleSpec.RequestBinding.Sender.Vouching` asks whether every POST accepted for an honest
sender `j` was actually *authenticated by* `j` (either the full request, {name}`Vouched`, or its
receipt body, {name}`VouchedBody`). Existential unforgeability (`sa.scheme.eufAdv`) suffices:
mauling a signature on an already-authenticated request does not break vouching. The reduction
{name}`senderAdv` makes at most `q` queries, and the computable, oracle-free reductions `coverRed`,
`bodyCoverRed`, and `digestRed` scan `log` and `sent` (each of length `≤ q`).

Four coverage predicates characterize `sa.covers`: exact full-request or body coverage drives
{name}`coverAdv` or {name}`bodyCoverAdv` to `0`, while digest coverage (such as RFC 9530
`Content-Digest`) reduces them to {name}`digestAdv`.

{docstring MoleSpec.RequestBinding.Sender.CoversBody}

{docstring MoleSpec.RequestBinding.Sender.CoversRequest}

{docstring MoleSpec.RequestBinding.Sender.CoversBodyDigest}

{docstring MoleSpec.RequestBinding.Sender.CoversRequestDigest}

{docstring MoleSpec.RequestBinding.Sender.coverAdv}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv}

{docstring MoleSpec.RequestBinding.Sender.digestAdv}

{docstring MoleSpec.RequestBinding.Sender.coverAdv_eq_zero_of_coversRequest}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv_eq_zero_of_coversBody}

{docstring MoleSpec.RequestBinding.Sender.coverAdv_le_digestAdv}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv_le_digestAdv}

{docstring MoleSpec.RequestBinding.Sender.senderAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_senderAdv}

{docstring MoleSpec.RequestBinding.Sender.pr_senderEufForged_eq}

{name}`vouched_std` (and `vouched_std_uf`) holds in _every_ mode. Note that {name}`vouched_keep`
bounds the *joint* experiment `boundAndVouchedExp` in `Mode.keep` (under `sa.DistinctIds`) with
zero `rp.msch` or commitment cost, matching {name}`vouched_and_bound_std_euf` and
{name}`vouched_and_bound_std` in `Mode.commit`.

{docstring MoleSpec.RequestBinding.Sender.vouched_std}

{docstring MoleSpec.RequestBinding.Sender.vouched_std_uf}

{docstring MoleSpec.RequestBinding.Sender.vouched_keep}

{docstring MoleSpec.RequestBinding.Sender.vouched_and_bound_std_euf}

{docstring MoleSpec.RequestBinding.Sender.vouched_and_bound_std}

{docstring MoleSpec.RequestBinding.Sender.bound_presBound_and_vouched_std_euf}

{docstring MoleSpec.RequestBinding.Sender.vouched_of_coversRequest}

{docstring MoleSpec.RequestBinding.Sender.vouched_of_coversRequestDigest}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_std}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBody}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBodyDigest}

# Mode 2, Property 3: hiding the sender from the Moderator
%%%
tag := "reqbind-hiding"
%%%

In {module}`MoleSpec.RequestBinding.Sender.Hiding`, the malicious Moderator receives
`(ck, authPub, k)`—including the *full* shared RP–Moderator key `k` (exact for shared-key HMAC,
conservative for asymmetric signatures)—but _not_ the Relying Party's private salt-source state
(such as `k_rp`). On each adaptive {name}`HideQuery` `⟨nonce, left, right⟩` with a fresh `nonce`,
the challenger commits to `if b then right else left`, tags `mkSpend nonce c` under `k`, and
returns `some (c, sc)`; repeated nonces return `none`.

In `Mode.keep`, the Moderator's advantage is `0` unconditionally—both in the standalone
arbitrary-`Nonce` {name}`hiding_keep` and in {name}`hiding_keep_computeCom`, which is wired
through {name}`computeCom` over `Option (Principal J E)` and therefore also hides `some _` versus
`none`. With `SaltSource.fresh H.openGen`, {name}`hiding_fresh_eq` gives an exact equality with
`q` times single-message `Commitment.Scheme.hidingExperiment` (via `hideAdvRed`, `≤ q` queries).
With `SaltSource.prf keyGenRp F enc` (requiring `k_rp` independent of `k`, injective `enc`, and
uniform `H.openGen`), {name}`hiding_prf` chains three hops, paying *two* `q`-query PRF terms
(worlds `false` and `true`) plus `q` times `hidingExperiment`:

::::hops
:::hop (step := "Hop 1: PRF → fresh (b = false)") (cost := "≤ prfAdvantage (≤ q queries)")
Replace `F k_rp (enc nonce)` with a random function via `prfDist ... false A`
({name}`isQueryBounded_prfDist`). Because `enc` is injective, nonces are distinct, and `H.openGen`
is uniform, the ideal world matches `Credential.hideGame H false`.
:::
:::hop (step := "Hop 2: flip b = false → true") (cost := "= q × hidingExperiment")
Reduce multi-query commitment hiding on `hideAdvRed` ({name}`isQueryBounded_hideAdvRed`) to `q`
times single-message `Commitment.Scheme.hidingExperiment` via
{name}`Credential.hideAdv_eq_mul_hidingExperiment`.
:::
:::hop (step := "Hop 3: fresh → PRF (b = true)") (cost := "≤ prfAdvantage (≤ q queries)")
Replace the random function back with `F k_rp (enc nonce)` in world `b = true` via
`prfDist ... true A` (a second `q`-query PRF term, not collapsed into `false`).
:::
::::

$$`\begin{aligned}
\mathsf{senderHidingAdv}(A)
  &\le \mathsf{prfAdv}(\mathsf{prfDist}_{\mathrm{false}}\; A)
     + q \cdot \mathsf{Adv}_{\mathrm{hide}}(\mathsf{senderHideOneRed}\; A) \\
  &\quad + \mathsf{prfAdv}(\mathsf{prfDist}_{\mathrm{true}}\; A).
\end{aligned}`

When `Krp` and `In` are finite and `keyGenRp = ProbComp.uniform Krp`,
{name}`prfAdvantage_uniform_eq_advantage` switches to `Cslib.Crypto.PRF.advantage`
({name}`hiding_prf_finite`). {name}`hiding_prf_draft` specializes {name}`hiding_prf` to
{name}`senderSaltInput` (targeting `PRF.prfAdvantage`), while {name}`hiding_prf_draft_fixed`
specializes {name}`hiding_prf_finite` to `senderSaltInputFixed n` (such as `n = 32`) with a
uniform finite `Krp` (targeting `PRF.advantage`).

{docstring MoleSpec.RequestBinding.Sender.HideQuery}

{docstring MoleSpec.RequestBinding.Sender.senderHidingGame}

{docstring MoleSpec.RequestBinding.Sender.senderHidingAdv}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyHidingGame}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyHidingAdv}

{docstring MoleSpec.RequestBinding.Sender.hiding_keep}

{docstring MoleSpec.RequestBinding.Sender.senderHidingComputeComGame}

{docstring MoleSpec.RequestBinding.Sender.hiding_keep_computeCom}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_hideAdvRed}

{docstring MoleSpec.RequestBinding.Sender.hiding_fresh_eq}

{docstring MoleSpec.RequestBinding.Sender.hiding_fresh}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_prfDist}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf}

{docstring MoleSpec.RequestBinding.Sender.prfAdvantage_uniform_eq_advantage}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_finite}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_draft}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_draft_fixed}

## Authenticated-or-not hiding (`Option SenderId` and `computeCom`)
%%%
tag := "reqbind-hiding-opt"
%%%

Because `Mode.commit` now commits to every `Option SenderId` (including `none`),
{name}`OptHideQuery` and the `hiding_opt_*` theorems compare *any* two `Option SenderId` values,
including `some id` versus `none` (with {name}`hiding_opt_prf_draft_32` specializing to 32-octet
`SenderNonce` and {name}`senderSaltInput32`, and {name}`hiding_auth_of_opt` recovering
authenticated-only hiding as a corollary via {name}`senderHidingAdv_comap`). The
`hiding_commit_computeCom_*` theorems wire this directly through `Sender.Defs`'s
{name}`computeCom` in {name}`senderHidingComputeComGame`, matching {name}`hiding_keep_computeCom`
and contrasting with {name}`omission_leaks_computeCom` (`Adv = 1`) in `Mode.commitOmitUnauth`.

{docstring MoleSpec.RequestBinding.Sender.OptHideQuery}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_comapHideAdv}

{docstring MoleSpec.RequestBinding.Sender.senderHidingAdv_comap}

{docstring MoleSpec.RequestBinding.Sender.hiding_auth_of_opt}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_fresh_eq}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_fresh}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_finite}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_draft}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_draft_32}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_computeComToHideAdv}

{docstring MoleSpec.RequestBinding.Sender.eval_senderHidingComputeComGame_commit}

{docstring MoleSpec.RequestBinding.Sender.hiding_commit_computeCom_fresh_eq}

{docstring MoleSpec.RequestBinding.Sender.hiding_commit_computeCom_fresh}

{docstring MoleSpec.RequestBinding.Sender.hiding_commit_computeCom_prf}

{docstring MoleSpec.RequestBinding.Sender.hiding_commit_computeCom_prf_draft}

## Standard-model PRF hiding for HMAC-based commitments
%%%
tag := "reqbind-hiding-hmac"
%%%

For the additive HMAC-SHA-256 commitment variant (`com () m r = F r (enc m)` with uniform `r`),
{name}`hmacCommitment_hiding_le_prf` reduces single-commitment
`Commitment.Scheme.hidingExperiment` directly in the standard model to two 1-query
`PRF.prfAdvantage` terms of `F` (via {name}`hmacCommitPrfDist`, bounded by
{name}`isQueryBounded_hmacCommitPrfDist`), with no random-oracle assumption.
{name}`hiding_opt_prf_hmac32` (32-octet `SenderNonce` and {name}`senderSaltInput32`) and
{name}`hiding_commit_computeCom_prf_hmac32` (wired through {name}`computeCom` in `Mode.commit`)
combine this with {name}`hiding_opt_prf` and {name}`hiding_commit_computeCom_prf_draft`, reducing
full multi-challenge adaptive hiding entirely to `PRF.prfAdvantage` (two `q`-query terms for
`k_rp` plus `q` times two 1-query terms for the uniform 32-octet `salt`).

{docstring MoleSpec.RequestBinding.Sender.hmacCommitPrfDist}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_hmacCommitPrfDist}

{docstring MoleSpec.RequestBinding.Sender.hmacCommitment_hiding_le_prf}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_hmac32}

{docstring MoleSpec.RequestBinding.Sender.hiding_commit_computeCom_prf_hmac32}

## Random 32-octet nonces and the birthday collision term
%%%
tag := "reqbind-hiding-rand32"
%%%

Preserving all counter-nonce / distinct-nonce theorems above intact, {name}`randNonceHidingGame`
and {name}`randNonceHidingAdv` model a stateless Relying Party that samples a fresh uniform
32-octet nonce (`SenderNonce`) on every challenge query instead of enforcing counter uniqueness.
{name}`eval_bad_le_birthday` and {name}`randNonceHidingAdv_le_senderHidingAdv_add_birthday`
reduce the random-nonce hiding game to {name}`senderHidingAdv` (via {name}`randNonceToHideAdv`,
bounded by {name}`isQueryBounded_randNonceToHideAdv`) plus the standard birthday-collision term
`q * (q - 1) / (2 * Fintype.card Nonce)`. Specializing to 32-octet nonces (`2 ^ 256`) gives
{name}`randNonceHidingAdv_le_senderHidingAdv_add_birthday_32` (`+ q * (q - 1) / 2 ^ 257`),
yielding the concrete SHA-256 and HMAC-SHA-256 hiding corollaries
{name}`hiding_opt_prf_draft_rand32` and {name}`hiding_opt_prf_hmac32_rand32`.

{docstring MoleSpec.RequestBinding.Sender.randNonceHidingGame}

{docstring MoleSpec.RequestBinding.Sender.randNonceHidingAdv}

{docstring MoleSpec.RequestBinding.Sender.eval_bad_le_birthday}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_randNonceToHideAdv}

{docstring MoleSpec.RequestBinding.Sender.randNonceHidingAdv_le_senderHidingAdv_add_birthday}

{docstring MoleSpec.RequestBinding.Sender.randNonceHidingAdv_le_senderHidingAdv_add_birthday_32}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_draft_rand32}

{docstring MoleSpec.RequestBinding.Sender.hiding_opt_prf_hmac32_rand32}

:::callout (kind := "caution") (title := "Scope boundaries of Moderator hiding")
1. *Nonce uniqueness and random 32-octet birthday term:* {name}`senderHidingGame` returns `none`
   on repeated nonces, while the additive random-nonce game {name}`randNonceHidingGame`
   explicitly samples uniform 32-octet nonces and proves the birthday-collision term
   `q * (q - 1) / 2 ^ 257` on top of the distinct-nonce reduction
   ({name}`hiding_opt_prf_draft_rand32`, {name}`hiding_opt_prf_hmac32_rand32`).
2. *Mandatory commitment eliminates the passive 1-bit omission leak:* in `Mode.commit`,
   `hiding_opt_*` and `hiding_commit_computeCom_*` cover `some id` versus `none` as well as two
   authenticated senders. The 1-bit presence leak remains only in the ablated
   `Mode.commitOmitUnauth` ({name}`omission_leaks_computeCom`, `Adv = 1`).
3. *Honest Relying Party:* the spend context is opaque to the Client, so a malicious RP can leak
   `sender_id` to the Moderator undetected.
4. *No `post` oracle, sender collusion, or side channels:* *any* malicious Moderator (whether
   shared-key MAC holding `k` or asymmetric-signature holding its own receipt-signing key) that
   colludes with candidate sender `id₀` can issue a receipt for a seen spend context `(n, c, sc)`
   and POST it as `id₀` to test whether `n` was challenged to `id₀` (and, when
   `allowUnauth = true`, can actively probe whether a seen spend context was unauthenticated by
   issuing a receipt and delivering it unauthenticated as `none`, consuming the nonce if accepted so
   the honest Client's own delivery fails, in _both_ `Mode.keep` and `Mode.commit`). Ambient
   credentials sent to the Moderator and network/timing metadata are likewise outside the game.
5. *Plain SHA-256 vs. HMAC-SHA-256 commitment hiding:* for plain SHA-256
   ({name}`draftHashCommitment`), `hiding_prf*` assumes `Commitment.Scheme.hidingExperiment`
   directly (no random-oracle-model hiding proof is mechanized here; only its binding reduction to
   {name}`hashCollExp` in {ref "reqbind-instances"}[Concrete instantiations]). For the additive
   HMAC-SHA-256 variant, {name}`hmacCommitment_hiding_le_prf` and {name}`hiding_opt_prf_hmac32`
   discharge hiding directly to standard-model `PRF.prfAdvantage` with no random-oracle assumption.
:::

# Mode 2: concrete instantiations and the `Sig.eufAdv` bridge
%%%
tag := "reqbind-instances"
%%%

{module}`MoleSpec.RequestBinding.Sender.Instances` supplies three building blocks—mechanism-labeled
sender IDs, the proposed hash commitment, and a multi-key-to-single-key `Sig.eufAdv` reduction—and
instantiates {name}`SenderAuth` for four mechanism families. Every `binding_*` and
`bound_and_vouched_*` theorem below requires `Function.Injective ident`.

::::scroll
:::table +header (align := left)
*
  * Mechanism family
  * Constructor & `covers`
  * Prop. 1 (binding)
  * Prop. 2 (vouching)
*
  * RFC 9421 + `Content-Digest` (RFC 9530)
  * {name}`signatureAuth`, `(hdr, dg body)`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "proved"}[Yes] `N · eufCma + digestAdv`
*
  * Client TLS cert / TLS exporter
  * {name}`connectionAuth`, full `Request`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "proved"}[Yes] `conn.eufAdv` (or `ufAdv`)
*
  * RFC 9421 w/o `Content-Digest`; DPoP
  * {name}`headersOnlyAuth`, `hdr` only
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "attack"}[No] {name}`headers_only_swap` (`Pr = 1`)
*
  * Cookie or bearer token
  * {name}`bearerAuth`, `()`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "attack"}[No] {name}`bearer_swap` (`Pr = 1`)
:::
::::

## Method labels, `draftHashCommitment`, and single-key `Sig.eufAdv`
%%%
tag := "reqbind-instances-building"
%%%

{name}`AuthMethod` provides six *illustrative, non-standardized* NUL-free ASCII labels
(`"http-msg-sig"`, `"dpop"`, `"tls-client-cert"`, `"tls-exporter"`, `"cookie"`, `"bearer"`) that
feed {name}`labeledSenderId` via {name}`encodeMethodId` and {name}`encodeMethodIdField`.
{name}`draftHashCommitment` wraps {name}`senderCommitInput` over fixed-length `FixedBytes saltLen`
salts and `Deploy.Field` sender IDs (choose `openGen = ProbComp.uniform (FixedBytes 32)` to pair
with {name}`hiding_prf_draft` and {name}`hiding_prf_draft_fixed`), reducing `bindingExperiment` to
{name}`hashCollExp` (binding only; `CK = Unit` carries the unkeyed-hash caveat, and no ROM hiding
proof is included). Alongside it, {name}`draftHmacCommitment32` (arbitrary-length `OctetString`),
{name}`draftOptHmacCommitment32` (`Option AuthSenderId`), and
{name}`draftOptMethodHmacCommitment32` (arbitrary-length `Option (TaggedId AuthMethod OctetString)`)
wrap {name}`senderHmacCommitInput` and reduce both same-salt and cross-salt `bindingExperiment` of
`rfc2104Hmac32 sha256` directly to {name}`hashCollExp` of `sha256` via
{name}`rfc2104Hmac32CollPair`.

{docstring MoleSpec.RequestBinding.Sender.AuthMethod}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.zero_not_mem_label}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.label_injective}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodId}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodIdField}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodId_injective}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated.injective_encodeMethodId}

{docstring MoleSpec.RequestBinding.Sender.draftHashCommitment}

{docstring MoleSpec.RequestBinding.Sender.hashCollExp}

{docstring MoleSpec.RequestBinding.Sender.draftHashCommitment_binding_le_hashColl}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.isAsciiNoNul_label}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.label_ne_unauth}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.validAuthMethod_label}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodId_ne_unauthSenderId}

{docstring MoleSpec.RequestBinding.Sender.encodeOptMethodId}

{docstring MoleSpec.RequestBinding.Sender.encodeOptMethodId_injective}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated.injective_encodeOptMethodId}

{docstring MoleSpec.RequestBinding.Sender.draftOptHashCommitment32}

{docstring MoleSpec.RequestBinding.Sender.draftOptHashCommitment32_binding_le_hashColl}

{docstring MoleSpec.RequestBinding.Sender.draftHmacCommitment32}

{docstring MoleSpec.RequestBinding.Sender.draftOptHmacCommitment32}

{docstring MoleSpec.RequestBinding.Sender.draftOptMethodHmacCommitment32}

{docstring MoleSpec.RequestBinding.Sender.draftHmacCommitment32_comap_binding_le_hashColl}

{docstring MoleSpec.RequestBinding.Sender.draftHmacCommitment32_binding_le_hashColl}

{docstring MoleSpec.RequestBinding.Sender.draftOptHmacCommitment32_binding_le_hashColl}

{docstring MoleSpec.RequestBinding.Sender.draftOptMethodHmacCommitment32_binding_le_hashColl}

As the existential-unforgeability counterpart of {name}`Deploy.Sig.sufAdv_le_sufCma` (which
`Deploy.MultiKey` does not itself provide), {name}`toEufForger` reduces i.i.d. `Fin N`
{name}`Deploy.Sig.eufAdv`—with adaptive corruption, no verification-query loss, and
`[Inhabited W] [Inhabited T]`—directly to `cslib-frontier`'s single-key
`Signature.Scheme.eufCmaExperiment` with factor `N` and query budget `q`.

{docstring MoleSpec.RequestBinding.Sender.toEufForger}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_toEufForger}

{docstring MoleSpec.RequestBinding.Sender.sig_eufAdv_le_eufCma}

{docstring MoleSpec.RequestBinding.Sender.ofScheme_eufAdv_le_eufCma}

## Four sender-authenticator families
%%%
tag := "reqbind-instances-families"
%%%

For {name}`signatureAuth`, modeling the signed input as {name}`signatureCover`
(`signatureCover dg req = (req.hdr, dg req.body)`) carries three implicit deployment assumptions:
(1) the Relying
Party verifies that the `Content-Digest` header actually equals `dg req.body`, (2) the RFC 9421
signature-base serialization of `(hdr, digest)` is injective, and (3) `Hdr` contains only covered
request components.

{docstring MoleSpec.RequestBinding.Sender.signatureCover}

{docstring MoleSpec.RequestBinding.Sender.signatureAuth}

{docstring MoleSpec.RequestBinding.Sender.signatureAuth_complete}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_signatureForger}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature_auth}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature_one}

{docstring MoleSpec.RequestBinding.Sender.binding_signature_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_signature_std}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_keep}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_euf}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature}

{docstring MoleSpec.RequestBinding.Sender.connectionAuth}

{docstring MoleSpec.RequestBinding.Sender.vouched_connection}

{docstring MoleSpec.RequestBinding.Sender.vouched_connection_uf}

{docstring MoleSpec.RequestBinding.Sender.binding_connection_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_connection_std}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_keep}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_std}

{docstring MoleSpec.RequestBinding.Sender.headersOnlyAuth}

{docstring MoleSpec.RequestBinding.Sender.binding_headersOnly_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_headersOnly_std}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme_complete}

{docstring MoleSpec.RequestBinding.Sender.bearerAuth}

{docstring MoleSpec.RequestBinding.Sender.binding_bearer_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_bearer_std}

## Platform-signed requests and `Signature-Agent` composition
%%%
tag := "reqbind-instances-platform"
%%%

When a platform signs requests on behalf of a Client, {name}`PlatformHdr` pairs a
{name}`PlatformBindingInput` (`signatureAgent` plus non-receipt `requestParts`) with the Client's
blinding value, and {name}`platformComputePresBind` evaluates an {name}`AppProfile` (such as
{name}`platformSigProfile`). The theorems below compose the two orthogonal guarantees:
`presentation_binding` binds *what* the spend is for (including `Signature-Agent`), while Mode 2
sender binding and vouching limit *who* can deliver the receipt. (Here
`platform_bound_presBound_and_vouched_commit` checks `PresBound` against `rp.computePresBind`;
`platform_sigAgent_bound_le` adds `digestCollAdv hash` to tie `Signature-Agent` itself when
`rp.computePresBind = platformComputePresBind P hash`.)

{docstring MoleSpec.RequestBinding.Sender.PlatformHdr}

{docstring MoleSpec.RequestBinding.Sender.platformComputePresBind}

{docstring MoleSpec.RequestBinding.Sender.platformCollToOctets}

{docstring MoleSpec.RequestBinding.Sender.pr_collExp_platformComputePresBind_le}

{docstring MoleSpec.RequestBinding.Sender.platform_sigAgent_bound_le}

{docstring MoleSpec.RequestBinding.Sender.platform_bound_and_presBound_keep}

{docstring MoleSpec.RequestBinding.Sender.platform_bound_presBound_and_vouched_commit}

# Mode 2: malicious-Moderator sender binding
%%%
tag := "reqbind-moderator"
%%%

In a shared-key MAC deployment, the Moderator holds the same key `k` as the Relying Party and can
forge arbitrary `Msg.spend` and `Msg.receipt` tags.
{module}`MoleSpec.RequestBinding.Sender.Moderator` defines {name}`malModGame`, which runs the
*exact* `challengeOracle`, `moderateOracle`, `authnOracle`, and `postOracle` of `Sender.Defs`,
hands `k` to the adversary in {name}`MalModPub`, and adds `MalModQuery.forge` (calling
`Auth.issueOracle rp.msch` on any `Msg`, so stateful/lookup authenticators and randomized
signatures are also covered). The Relying Party's salt source `rp.salts` (e.g. `k_rp`) stays secret
and independent of `k`.

In `Mode.keep`, binding and two-way auth-mismatch violations remain `Pr = 0` unconditionally, and in
`Mode.commit`, accepting a missing commitment has `Pr = 0`. For `Mode.commit`,
{name}`malMod_bindingId_le_saltMac` reduces `malModBindingIdExp` (covering both issued and unissued
nonces, without a pending-nonce table) to {name}`saltMacGame` via {name}`malModMacAdv` (`≤ q`
queries, and at most *one* `issue` query per nonce/salt by
{name}`malModMacAdv_one_issue_per_nonce`). Three downstream steps discharge `saltMacGame`:

1. *`SaltSource.ofFn` → {name}`commitMac`:* {name}`malMod_binding_commit` (and `_id`, `_uf`,
   `malMod_auth_mismatch_commit`) bounds violation by `(commitMac rp.commit saltGen).eufAdv` (zero
   `corrupt` queries, `≤ q` queries).
2. *`SaltSource.prf` → `SaltSource.fresh`:* {name}`pr_saltMac_prf_le_fresh` and
   {name}`malMod_binding_commit_prf` pay *one* `q`-query `PRF.prfAdvantage` term for injective
   `enc`.
3. *`SaltSource.fresh` → single-key `vqForgeExperiment`:* {name}`slotMacAdv` allocates at most `q`
   distinct nonces into `Fin q` i.i.d. salt slots (via an identical-until-bad overflow hop and
   lazy-to-eager kernel coupling), discharging via {name}`Deploy.Mac.sufAdv_le_vqForge` to
   `q * Pr[vqForgeExperiment ...]` ({name}`malMod_binding_commit_fresh_vqForge`,
   {name}`malMod_binding_commit_prf_vqForge`, {name}`malMod_binding_commit_draft32` for the
   plain-hash 32-octet {name}`draftOptHashCommitment32`, and {name}`malMod_binding_commit_hmac32` /
   {name}`malMod_binding_commit_hmac32_raw` for the additive HMAC-SHA-256
   {name}`draftOptHmacCommitment32`, with {name}`isQueryBounded_malModVqForger` and
   {name}`isQueryBounded_vqForgerComap`).

:::callout (kind := "caution") (title := "Assumptions and scope of malicious-Moderator binding")
* *Secret-salt MAC assumption (stronger than hiding + binding):* `r ↦ (id ↦ H.com ck id r)` is
  treated as a MAC keyed by the secret salt `r` (at most one tag query per salt, plus verification
  queries from `post`). {name}`malMod_malleable_commit_breaks_binding` (instantiated on
  {name}`Witness.optAddCommit`) proves hiding plus same-salt binding alone does *not* suffice. For
  `SHA-256("MOLE-Sender-Commitment-v1" || 0x00 || salt || I2OSP(len(sender_id), 2) || sender_id)`,
  {name}`senderCommitInput32_not_prefix` rules out naive Merkle–Damgård suffix extension for
  `len(sender_id) < 65536`, but full secret-prefix MAC unforgeability of SHA-256 is an *explicit
  assumption* (`vqForgeExperiment` / `commitMac.eufAdv`), not proved in the ROM or from collision
  resistance here. Switching to the additive HMAC-SHA-256 variant
  ({name}`draftOptHmacCommitment32`, {name}`malMod_binding_commit_hmac32`,
  {name}`malMod_binding_commit_hmac32_raw`) replaces that secret-prefix hash assumption with
  standard HMAC-SHA-256 unforgeability with verification queries (`vqForgeExperiment` on
  `Deploy.Mac.ofDet commitHmac`) under a uniform 32-octet `salt`.
* *Independent `k_rp` and distinct vs. random 32-octet nonces:* reusing `k_rp = k` breaks binding
  with `Pr = 1` ({name}`malMod_shared_key_breaks_binding`). The counter-nonce theorems
  `malMod_binding_commit_draft32` and `malMod_binding_commit_hmac32` take an injective
  `encNonce : ℕ → OctetString`; the additive random 32-octet nonce theorems
  ({name}`malMod_binding_commit_randNonce_le`, {name}`malMod_binding_commit_draft32_randNonce`,
  {name}`malMod_binding_commit_hmac32_randNonce`, and
  {name}`malMod_binding_commit_hmac32_raw_randNonce`) sample uniform 32-octet nonces and add the
  explicit birthday term `q * (q - 1) / 2 ^ 257`.
* *Receipt `presentation_binding` and active probing:* holding `k` (or, in an asymmetric-signature
  deployment, its own receipt-signing key), a malicious Moderator can forge a receipt for any `pb`
  without calling `moderate` ({name}`malMod_forges_presBind`, `Pr = 1`), even while sender binding
  still holds. Likewise, on a mixed `allowUnauth = true` endpoint, *any* Moderator (not only one
  holding `k`) can actively probe whether a seen spend context was unauthenticated by issuing a
  receipt and delivering it as `none` (consuming the nonce if accepted).
:::

{docstring MoleSpec.RequestBinding.Sender.MalModPub}

{docstring MoleSpec.RequestBinding.Sender.MalModQuery}

{docstring MoleSpec.RequestBinding.Sender.malModGame}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_keep_id}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_keep}

{docstring MoleSpec.RequestBinding.Sender.malMod_auth_mismatch_keep}

{docstring MoleSpec.RequestBinding.Sender.malMod_commit_rejects_missing_com}

{docstring MoleSpec.RequestBinding.Sender.SaltMacQuery}

{docstring MoleSpec.RequestBinding.Sender.saltMacGame}

{docstring MoleSpec.RequestBinding.Sender.commitMacAt}

{docstring MoleSpec.RequestBinding.Sender.commitMac}

{docstring MoleSpec.RequestBinding.Sender.malModMacAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModMacAdv}

{docstring MoleSpec.RequestBinding.Sender.malModMacAdv_one_issue_per_nonce}

{docstring MoleSpec.RequestBinding.Sender.malMod_bindingId_le_saltMac}

{docstring MoleSpec.RequestBinding.Sender.malMod_bindingIdAt_le_saltMac}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_saltMacToAuth}

{docstring MoleSpec.RequestBinding.Sender.pr_saltMac_ofFn_le_commitMac}

{docstring MoleSpec.RequestBinding.Sender.malModCommitAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModCommitAdv}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_id}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_uf}

{docstring MoleSpec.RequestBinding.Sender.malMod_auth_mismatch_commit}

{docstring MoleSpec.RequestBinding.Sender.saltMacPrfDist}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_saltMacPrfDist}

{docstring MoleSpec.RequestBinding.Sender.pr_saltMac_prf_le_fresh}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_prf}

{docstring MoleSpec.RequestBinding.Sender.slotMacAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_slotMacAdv}

{docstring MoleSpec.RequestBinding.Sender.pr_saltMac_fresh_le_vqForge}

{docstring MoleSpec.RequestBinding.Sender.malModVqForger}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModVqForger}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_fresh_vqForge}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_prf_vqForge}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_draft32}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_hmac32}

{docstring MoleSpec.RequestBinding.Sender.vqForgerComap}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_vqForgerComap}

{docstring MoleSpec.RequestBinding.Sender.pr_vqForge_ofDet_comap_eq}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_hmac32_raw}

## Random 32-octet nonces in malicious-Moderator binding
%%%
tag := "reqbind-moderator-rand32"
%%%

Preserving all counter-nonce malicious-Moderator theorems above intact, {name}`randMalModGame`
and {name}`randMalModBindingExp` sample a uniform 32-octet `SenderNonce` per challenge query.
{name}`malMod_binding_commit_randNonce_le` reduces `randMalModBindingExp` to the PRF advantage,
single-key `q * vqForgeExperiment`, and the explicit birthday collision term
`q * (q - 1) / (2 * Fintype.card Nonce)`, instantiated at 32-octet nonces (`q * (q - 1) / 2 ^ 257`)
for plain SHA-256 ({name}`malMod_binding_commit_draft32_randNonce`) and for HMAC-SHA-256
({name}`malMod_binding_commit_hmac32_randNonce`, {name}`malMod_binding_commit_hmac32_raw_randNonce`),
with explicit query bounds ({name}`isQueryBounded_randMalModMacAdv`,
{name}`isQueryBounded_nonceSaltMacPrfDist`, {name}`isQueryBounded_nonceSaltMacToNatAdv`,
{name}`isQueryBounded_randMalModVqForger`).

{docstring MoleSpec.RequestBinding.Sender.randMalModGame}

{docstring MoleSpec.RequestBinding.Sender.randMalModBindingExp}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_randMalModMacAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_nonceSaltMacPrfDist}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_nonceSaltMacToNatAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_randMalModVqForger}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_randNonce_le}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_draft32_randNonce}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_hmac32_randNonce}

{docstring MoleSpec.RequestBinding.Sender.malMod_binding_commit_hmac32_raw_randNonce}

{docstring MoleSpec.RequestBinding.Sender.malModSharedKeyGame}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModStripAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModStripMacAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_omissionAttacker}

{docstring MoleSpec.RequestBinding.Sender.omission_leaks_computeCom}

{docstring MoleSpec.RequestBinding.Sender.omission_leaks_computeCom_guess}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModMaulAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_malModForgePbAttacker}

{docstring MoleSpec.RequestBinding.Sender.malMod_strip_omitUnauth}

{docstring MoleSpec.RequestBinding.Sender.malMod_strip_omitUnauth_binding}

{docstring MoleSpec.RequestBinding.Sender.malMod_strip_omitUnauth_mac}

{docstring MoleSpec.RequestBinding.Sender.malMod_shared_key_breaks_binding}

{docstring MoleSpec.RequestBinding.Sender.malMod_malleable_commit_breaks_binding}

{docstring MoleSpec.RequestBinding.Sender.malMod_forges_presBind}

# Mode 2: necessity and sharpness
%%%
tag := "reqbind-necessity"
%%%

{module}`MoleSpec.RequestBinding.Sender.Necessity` gives the ten original primary counterexamples
(plus companions) together with six additional counterexamples for an unreserved unauthenticated
sentinel and missing `presentation_binding` checks, showing that each core requirement is necessary
for _any_ complete `rp.msch` (MACs, randomized signatures, or lookups—not only deterministic MACs).
Malicious-Moderator (`rp.msch`-forging) and `Mode.commitOmitUnauth` attacks are in
{ref "reqbind-moderator"}[Malicious-Moderator binding]; three other drops—`enc` injectivity in
`hiding_prf`, a public constant salt `SaltSource.const`, and the `used` replay check—are not
separately modeled here.

::::scroll
:::table +header (align := left)
*
  * Dropped requirement
  * Primary theorem (+ companions)
  * Breaks
  * Queries
  * Result
*
  * `Mode.unbound`
  * {name}`unbound_resign`
  * Prop. 1 (`Bound`)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Constant / colliding `com`
  * {name}`const_commit_resign`, {name}`colliding_commit_resign`
  * Prop. 1 (`Mode.commit`)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * `Mode.unbound`, `allowUnauth`
  * {name}`unbound_strip_unauth`
  * `RejectsUnauth`
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Colliding `ident`
  * {name}`same_ident_resign`
  * Prop. 1 (any mode)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Missing method label
  * {name}`cross_method_resign`
  * Prop. 1 (any mode)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Headers-only (`covers = hdr`)
  * {name}`headers_only_swap`, {name}`headers_only_swap_body`
  * Prop. 2 (any mode)
  * `≤ 6`
  * {badge "attack"}[Pr = 1]
*
  * Bearer / cookie token
  * {name}`bearer_swap`, {name}`bearer_swap_body`, {name}`bearerScheme_swap_body`
  * Prop. 2 (any mode)
  * `≤ 6`
  * {badge "attack"}[Pr = 1]
*
  * Unsalted commitment
  * {name}`unsalted_breaks_hiding` (+ `_guess`)
  * Prop. 3 (hiding)
  * `≤ 1`
  * {badge "attack"}[Adv = 1]
*
  * Shared key `k_rp = k`
  * {name}`shared_key_breaks_hiding` (+ `_guess`, `_eq`, `_ge`)
  * Prop. 3 (hiding)
  * `≤ 1`
  * {badge "sharp"}[1 / 1 − bind]
*
  * Reused salt (`SaltSource.fixed`)
  * {name}`repeated_salt_breaks_hiding` (+ `_eq`, `_ge`)
  * Prop. 3 (hiding)
  * `≤ 2`
  * {badge "sharp"}[1 / 1 − bind]
:::
::::

:::callout (kind := "note") (title := "Hypotheses and compressing-hash companions")
* *Completeness and consistency:* the binding and swap attacks assume `rp.msch.Complete`;
  `colliding_commit_resign`, `same_ident_resign`, `cross_method_resign`, and all swap attacks also
  assume `rp.salts.Consistent`, and `headers_only_swap*` assumes `scheme.Complete`.
  {name}`cross_method_resign` applies to any `methodOf`/`rawOf` (even {name}`MethodSeparated`;
  `_hdiff` is a distinct-method guard).
* *Single-use `σ` in `swapAttacker`:* `swapAttacker` intercepts `j`'s proof `σ` and submits it to
  the RP only _once_, so `jti` replay tracking does not block first-use interception (only reuse
  after `j`'s own POST arrives).
* *Support-wide `hne` vs. `1 - sameSaltBindAdv`:* the `= 1` hiding theorems assume a support-wide
  non-collision premise `hne` (stronger than computational binding, and not guaranteed for
  compressing SHA-256 over `2 ^ 256` keys or salts). The `_eq` and `_ge` companions assume only
  `id₀ ≠ id₁` (and `n₀ ≠ n₁` for repeated salt, plus an explicit `hId : ∃ x₀ x₁, x₀ ≠ x₁` for
  `_ge`) and give exact `1 - sameSaltBindAdv` and
  `≥ 1 - Pr[bindingExperiment]` in `ℝ` (not truncated `ℝ≥0`), composing directly with
  {name}`draftHashCommitment_binding_le_hashColl` via `field_nontrivial`.
:::

```lean
example {CK C K PA V T : Type} [DecidableEq C]
    (keyGen : ProbComp CK) (hash : CK → OctetString → C)
    (openGen : ProbComp (FixedBytes 32))
    (msch : AuthScheme Unit K PA V T)
    (mkSpend : OctetString → C → V)
    (F : K → OctetString → FixedBytes 32)
    (nonce : OctetString) {id₀ id₁ : Deploy.Field}
    (hid : id₀ ≠ id₁) :
    let H := draftHashCommitment 32 keyGen hash openGen
    let B := toBindingAdv H id₀
      (sharedKeyCollRed msch F senderSaltInput
        nonce id₀ id₁)
    1 - Pr[hashCollExp keyGen hash fun ck =>
        (fun w =>
          (senderCommitInput w.opening₀.toList w.msg₀.val,
           senderCommitInput w.opening₁.toList w.msg₁.val))
          <$> B ck] ≤
      (sharedKeyHidingAdv H msch mkSpend F senderSaltInput
        (sharedKeyAttacker H F senderSaltInput
          nonce id₀ id₁) : ℝ) := by
  intro H B
  have h1 := shared_key_breaks_hiding_ge H field_nontrivial
    msch mkSpend F senderSaltInput nonce hid
  have h2 := draftHashCommitment_binding_le_hashColl 32
    keyGen hash openGen B
  exact (sub_le_sub_left h2 1).trans h1
```

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_postAsAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_resignAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_stripAttacker}

{docstring MoleSpec.RequestBinding.Sender.unbound_resign}

{docstring MoleSpec.RequestBinding.Sender.const_commit_resign}

{docstring MoleSpec.RequestBinding.Sender.colliding_commit_resign}

{docstring MoleSpec.RequestBinding.Sender.unbound_strip_unauth}

{docstring MoleSpec.RequestBinding.Sender.same_ident_resign}

{docstring MoleSpec.RequestBinding.Sender.cross_method_resign}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_swapAttacker}

{docstring MoleSpec.RequestBinding.Sender.swap_breaks_vouchedBody}

{docstring MoleSpec.RequestBinding.Sender.headers_only_swap_body}

{docstring MoleSpec.RequestBinding.Sender.headers_only_swap}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme_swap_body}

{docstring MoleSpec.RequestBinding.Sender.bearer_swap_body}

{docstring MoleSpec.RequestBinding.Sender.bearer_swap}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_unsaltedAttacker}

{docstring MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding_guess}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_sharedKeyAttacker}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_guess}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyCollRed}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_eq}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_ge}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_repeatedSaltAttacker}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.repeatedSaltCollRed}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_eq}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_ge}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_postFromAttacker}

{docstring MoleSpec.RequestBinding.Sender.unreserved_sentinel_strip}

{docstring MoleSpec.RequestBinding.Sender.unreserved_sentinel_upgrade}

{docstring MoleSpec.RequestBinding.Sender.dropReceiptPb}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_presTransplantAttacker}

{docstring MoleSpec.RequestBinding.Sender.unchecked_presBind_transplant}

{docstring MoleSpec.RequestBinding.Sender.unauth_presBind_transplant}

{docstring MoleSpec.RequestBinding.Sender.omitted_field_presBind_transplant}

{docstring MoleSpec.RequestBinding.Sender.omitted_sigAgent_transplant}

# Mode 2: honest traces and consistency witnesses
%%%
tag := "reqbind-witness"
%%%

{module}`MoleSpec.RequestBinding.Sender.Witness` checks non-degeneracy with honest-spend traces
(`honestSpendAdv`, `≤ 4` queries; `honestUnauthAdv`, `≤ 3` queries; note `_hmode` is unused in
{name}`honest_spend_commit` because consistency suffices in any mode, and
{name}`honest_unauth_succeeds` takes `rp.salts.Consistent` and checks `PresBound`) and instantiates
the core positive bounds and necessity counterexamples on concrete types (finite senders,
IDs, headers, salts, commitments, and PRF domains; `ℕ` lookup tags and `List (ℕ × Fin 2)` /
`List (ℕ × Fin 3)` / `List (ℕ × (Option (Fin 2) → Fin 256))` salt state; companion
variants `colliding_commit_resign`, `*_body`, `*_guess`, and `*_eq`/`*_ge` are not separately
instantiated).

:::callout (kind := "caution") (title := "What the concrete Sender witnesses prove")
* *Soundness (`soundTypes`: `J = E = Fin 2`, `SenderId = Fin 4`):* {name}`Witness.pairCommit`
  outputs `(id?, salt)` over `Option (Fin 4)` (perfectly binding) alongside {name}`Deploy.lookup`
  (`ufAdv = 0`) and {name}`Witness.soundPb`, giving `Pr = 0` for every adversary (including joint
  {name}`Witness.bound_and_presBound_commit_eq_zero`); {name}`Witness.vouched_connection_eq_zero`
  invokes {name}`vouched_connection_uf`.
* *Signatures ({name}`Witness.echoSig`):* `echoSig` is a hypothesis-inhabitation witness only,
  _not_ EUF-CMA-secure (a 0-query forger outputting `(m, some m)` wins with probability `1`).
  {name}`Witness.vouched_signature_of_scheme` is parametric in any `Signature.Scheme` (`N = 2`,
  `dg = id`); {name}`Witness.vouched_signature_zero_query_eq_zero` holds only for the trivial
  adversary `fun _ => pure ()`; and {name}`Witness.binding_signature_eq_zero` uses `VK = Unit`.
* *Hiding, same-salt binding, and malleability ({name}`Witness.xorCommit`,
  {name}`Witness.optAddCommit`, {name}`Witness.tablePrf`, {name}`Witness.tableMac`):* `xorCommit`
  computes `x + r` in `Fin 2` with uniform `r`, achieving _both_ perfect hiding and
  `sameSaltBindAdv = 0`, while failing distinct-opening `bindingExperiment` with probability `1`
  ({name}`Witness.xor_bindingExperiment_eq_one`). Over `Option (Fin 2)` (on `xorTypes`,
  `J = E = Unit`, `SenderId = Fin 2`, `Salt = Com = Fin 3`), {name}`Witness.optAddCommit` computes
  `encOptFin2 x + r` in `Fin 3`, giving `Adv = 0` authenticated-or-not hiding and `Pr = 0`
  honest-Moderator binding ({name}`Witness.xor_binding_std_sameSalt_eq_zero`), yet `Pr = 1`
  malicious-Moderator malleability via `c ↦ c + 1` ({name}`Witness.malMod_malleable_commit_eq_one`).
  {name}`Witness.malMod_binding_commit_fresh_vqForge_le` and
  {name}`Witness.platform_sigAgent_bound_witness_le` are hypothesis-inhabitation instantiations
  retaining the explicit `vqForgeExperiment` and `digestCollAdv hash` RHS terms.
  {name}`Witness.tableMac` produces a 1-bit tag and is _not_ unforgeable; it is used solely in
  hiding witnesses where the Moderator already holds `k`. {name}`Witness.hiding_fresh_eq_zero`
  invokes {name}`hiding_fresh_eq`, and {name}`Witness.hiding_prf_draft_fixed_eq_zero` /
  {name}`Witness.hiding_opt_prf_draft_32_eq_zero` cover 32-octet nonces.
:::

```lean
example :
    Pr[bindingExp (Witness.soundRp .unbound)
        Witness.soundConn
        (resignAttacker 0 0 false
          (Witness.soundPb false))] = 1 ∧
    Pr[bindingExp (Witness.soundRp .commit)
        Witness.soundConn
        (resignAttacker 0 0 false
          (Witness.soundPb false))] = 0 ∧
    Pr[bindingExp (Witness.soundRp .keep)
        Witness.soundConn
        (resignAttacker 0 0 false
          (Witness.soundPb false))] = 0 :=
  ⟨Witness.unbound_resign_eq_one,
   Witness.binding_std_eq_zero _,
   Witness.binding_keep_eq_zero _⟩

example (B : Unit →
    ProbComp (Option (Fin 2 × Fin 2 × Fin 2))) :
    sameSaltBindAdv Witness.xorCommit B = 0 ∧
    Pr[(Witness.xorCommit.toScheme
        Witness.fin2_nontrivial).bindingExperiment
      (fun _ => pure ⟨0, 0, 0, 1, 1⟩)] = 1 :=
  ⟨Witness.xorCommit_sameSaltBindAdv_eq_zero B,
   Witness.xor_bindingExperiment_eq_one⟩

example :
    let F := Witness.tablePrf (Fin 4) (Fin 2)
    let A : HideAdversary Unit Unit (Fin 4 → Fin 2)
        (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
      sharedKeyAttacker Witness.xorCommit F id 0 0 1
    sharedKeyHidingAdv Witness.xorCommit
        (Witness.tableMac (Fin 4)) Prod.mk F id A = 1 ∧
    senderHidingAdv Witness.xorCommit
        (Witness.tableMac (Fin 4)) Prod.mk
        (SaltSource.prf (ProbComp.uniform (Fin 4 → Fin 2))
          F id) A = 0 :=
  ⟨Witness.shared_key_breaks_hiding_eq_one,
   Witness.hiding_prf_eq_zero _
     (isQueryBounded_sharedKeyAttacker
       Witness.xorCommit _ id 0 0 1)⟩
```

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_honestSpendAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_honestUnauthAdv}

{docstring MoleSpec.RequestBinding.Sender.honest_spend_keep}

{docstring MoleSpec.RequestBinding.Sender.honest_spend_commit}

{docstring MoleSpec.RequestBinding.Sender.honest_unauth_succeeds}

{docstring MoleSpec.RequestBinding.Sender.Witness.pairCommit}

{docstring MoleSpec.RequestBinding.Sender.Witness.pairCommit_binding_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_keep_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_commit_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_unauth_succeeds_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_keep_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_std_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_connection_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.bound_and_vouched_connection_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.echoSig}

{docstring MoleSpec.RequestBinding.Sender.Witness.echoSig_correct}

{docstring MoleSpec.RequestBinding.Sender.Witness.digestAdv_id_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_of_scheme}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_le}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_zero_query_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_signature_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_signature_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_perfectlyHiding}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_hiding_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_sameSaltBindAdv_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xor_bindingExperiment_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.tablePrf}

{docstring MoleSpec.RequestBinding.Sender.Witness.tablePrf_advantage_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.tableMac}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_fresh_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero_of_len}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xor_binding_std_sameSalt_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.unbound_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.const_commit_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unbound_strip_unauth_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.same_ident_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.crossMethod_separated}

{docstring MoleSpec.RequestBinding.Sender.Witness.cross_method_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.headers_only_swap_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.bearer_swap_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unsalted_breaks_hiding_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.shared_key_breaks_hiding_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.repeated_salt_breaks_hiding_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.soundPb}

{docstring MoleSpec.RequestBinding.Sender.Witness.bound_and_presBound_commit_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.encOptFin2}

{docstring MoleSpec.RequestBinding.Sender.Witness.encOptFin2_injective}

{docstring MoleSpec.RequestBinding.Sender.Witness.optAddCommit}

{docstring MoleSpec.RequestBinding.Sender.Witness.optAddCommit_perfectlyHiding}

{docstring MoleSpec.RequestBinding.Sender.Witness.optAddCommit_hiding_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.optAddCommit_sameSaltBindAdv_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_opt_prf_draft_32_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_commit_computeCom_fresh_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.malMod_binding_keep_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.malMod_binding_commit_fresh_vqForge_le}

{docstring MoleSpec.RequestBinding.Sender.Witness.malMod_strip_omitUnauth_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.omission_leaks_computeCom_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.malMod_malleable_commit_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.malMod_forges_presBind_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unreserved_sentinel_strip_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unreserved_sentinel_upgrade_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unchecked_presBind_transplant_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unauth_presBind_transplant_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.omitted_sigAgent_transplant_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.platform_sigAgent_bound_witness_le}
