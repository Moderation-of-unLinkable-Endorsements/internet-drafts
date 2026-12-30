module

public import MoleSpec.Architecture
public import MoleSpec.Games
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Bind

/-!
# HTTP requests, RFC 9421 signature bases, and collision resistance

This module models the HTTP message layer for MOLE-only request binding, where a single MOLE proof
(an Endorsement redemption or a Credential spend) directly signs an HTTP request by setting its
`challenge_digest` from the canonical RFC 9421 Section 2.5 signature base (and, for Credential
spends, the `spend_context`).

* **Requests and signature bases.** `HttpRequest` holds the method, canonical authority
  (`@authority`, `host[:port]` without a URI scheme under a fixed `https` scheme), target URI
  (`@target-uri`), dedicated `Content-Type` and `Content-Digest` fields, other non-reserved
  headers, and raw body octets. `SignatureParams` holds the covered `ComponentId` list, metadata
  (`created`, `expires`, `alg`, `keyid`, `tag`, `nonce`), and `carrier : CarrierMode` (`.header`
  vs. `.body`, modeling the candidate `;body` parameter). `sigBase` rejects duplicate or missing
  covered components and any header name rejected by `isReservedHeader` (reserved fields, empty or
  non-lowercase or non-`tchar` names, and `@`-prefixed derived-component names), producing the
  canonical `SignatureBase`. `SignatureParams.serialize` escapes `\` and `"` per RFC 8941 / RFC 9651
  Section 3.3.3 in a fixed-order, mandatory-field format and separates header-carried from
  body-carried outputs (`SignatureParams.serialize_carrier_ne`). `SignatureBase.formatRfc9421`
  renders the RFC 9421 Section 2.5 line-based text (without a trailing newline); it is not globally
  injective on `SignatureBase String String`, and `SignatureBase.formatRfc9421_inj_on_valid` proves
  it injective on the explicit, decidable `SignatureBase.ValidRfc9421` subset (alongside
  `utf8Octets_formatRfc9421_inj_on_valid`, `bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid`,
  `sigBase_validRfc9421`, and concrete collision counterexamples showing each restriction is
  needed). `SignatureBase.encodeBits` gives a computable, globally injective bit-string encoding
  (from injective `Origin` and `D` encodings), and `digestCollAdv_le_collisionExperiment_on` (with
  its `formatRfc9421` specialization `digestCollAdv_formatRfc9421_le_collisionExperiment_on`)
  bridges domain-restricted serializations that are injective and valid on a finder's supported
  outputs.
* **Header-carried vs. body-carried transport (`R_inner` vs. `R_wire`).** `wrapHeader` places a
  proof in the `Signature` header dictionary of `WireRequest`. `wrapBody` places a raw proof inside
  a canonical `SignedBodyEnvelope` using the candidate/prototype `;body` framing and media type
  `application/http-signed-body+cbor` (not yet standardized in RFC 9421 or the core MOLE drafts),
  serialized by a strict `DeterministicEnvelopeCodec` (abstracting RFC 8949 Section 4.2.1
  deterministic CBOR, with keys ordered by `cborKeyLt`), leaving `R_inner` distinct from `R_wire`.
  `canWrapByCarrier` and `wrapByCarrier` expose the carrier-indexed precondition and wrapper.
  `extractHeader`, `extractBody`, `extractSigned`, and `extractAny` implement extraction, with
  round-trip reconstruction, **zero circularity** (the reconstructed `R_inner` and its `sigBase` are
  independent of the proof and wire envelope when `maxBodyBytes = none`), exact header/body label
  bijection (`labelBijectionOk`, rejecting unlisted or dangling labels), and **downgrade rejection**
  (mismatched `carrier`, dual placement, unlisted body labels, non-canonical envelopes, oversized
  bodies, and wire `Content-Digest` mismatches are rejected; flipping `carrier` also changes
  `SignatureBase`).
* **Collision resistance (`HashCR`, `digestCollAdv`).** Concrete collision-finding advantages are
  bridged to `Cslib.Crypto.collisionExperiment`, `Cslib.Crypto.collisionGameFor`, and
  `Cslib.Crypto.collisionGame` in `CslibFrontier.Crypto.Computational.CollisionResistant` (the
  games underlying `CollisionResistantFor` and `CollisionResistant`), without Turing-machine
  running-time boilerplate.

## Modeling scope

* **Structured request, `@authority`, and canonicalization.** `HttpRequest` assumes header names,
  field values, and `Content-Type` media types are already normalized per RFC 9110 / RFC 9421
  Section 2.1 (lowercased names, combined duplicate fields, stripped obsolete whitespace, and
  lowercased `type/subtype` without media-type parameters for `Content-Type`, since comparison with
  `signedBodyMediaType` is exact and case-sensitive rather than case-insensitive as in RFC 9110
  Section 8.3.1). `Origin` models a
  canonicalized `host[:port]` authority (RFC 9421 Section 2.2.3, no scheme, default port stripped)
  under a fixed `https` scheme; `@scheme` is omitted, so `http://` vs. `https://` and unnormalized
  `:443` are not separated by `Origin` alone, and consistency between `req.origin` and
  `req.targetUri` is assumed from pre-normalization. `isReservedHeader` (via `isValidHeaderName`)
  excludes `content-type`, `content-digest`, `signature`, `signature-input`, empty names,
  non-lowercase or non-RFC-9110-`tchar` names, and `@`-prefixed derived-component names (such as
  `@method` and `@signature-params`) from `ComponentId.header` and `HttpRequest.FullyCovered`.
* **Omitted HTTP, RFC 9421, RFC 9530, and `VerifyPolicy` details.** HTTP/1.1 vs. HTTP/2 framing,
  derived components `@path`, `@query`, `@query-param`, `@scheme`, and `@request-target`, and
  component parameters `;key=`, `;sf`, `;bs`, `;req`, and `;tr` are omitted. `content-length`,
  `transfer-encoding`, `content-encoding`, and `repr-digest` are neither reserved nor stripped
  across `wrapBody`/`reconstructInner` (which copy `headers` verbatim). `contentDigest : Option D`
  collapses RFC 9530's multi-algorithm dictionary to a single `bodyHash`. `resolveComponent` uses
  first-match `List.lookup` when `requireFullCoverage = false`; `FullyCovered` enforces strict
  `String.<` header order and rejects uncovered proxy-added headers (such as `Via` or `Forwarded`).
  `VerifyPolicy` omits `requireMethod`, `requireTargetUri`, `maxValidity`, `created ≤ expires` when
  `now = none`, and `nonce` checks; `pol.now` is static across a game, and `VerifyPolicy.withOrigin`
  overwrites `pol.expectedOrigin`. `;body` is not restricted by HTTP method (so `GET`/`HEAD` are
  not rejected), `extractBody` permits an absent wire `Content-Digest`, and `wrapBody`/`extractBody`
  permit nested envelopes (`env.contentType = some signedBodyMediaType`, unlike `wrapHeader`).
  `extractSigned` and `extractAny` enforce `maxBodyBytes` on both `.header` and `.body` requests;
  standalone `extractHeader` enforces no body-size cap.
* **Bodyless `;body` requests and `BodyWellFormed`.** `reconstructInner` sets
  `contentDigest = none` whenever `env.contentType = none`, so `VerifyPolicy`'s default
  `requireContentDigest := true` rejects every bodyless `;body` request. Use
  `requireContentDigest := false` with `requireStrictBodyBound := true` (or
  `requireFullCoverage := true`) to accept and body-bind bodyless `;body` requests. Conversely, a
  request with `contentType = none`, `contentDigest = some (bodyHash [])`, and `body = []` can pass
  `checkReq` yet fail `BodyWellFormed` (so `wrapBody` returns `none`); `BodyWellFormed` also
  excludes RFC 9110 requests with `body ≠ []` and `contentType = none`.
* **Fixed-order text serializer (`formatRfc9421`).** `SignatureParams.serialize` mandates
  `created`, `expires`, `alg`, `keyid`, and `tag` in a fixed order (`;tag` before `;nonce`,
  trailing `;body` for `.body`), uses unbounded `ℕ` timestamps (rather than RFC 8941 15-digit
  signed `sf-integer`s `≤ 999999999999999`), and does not model optional parameters, preserved
  incoming `Signature-Input` order, `body=?0`, or non-boolean `body=`. `escapeSfString` escapes `\`
  and `"` without rejecting non-printable-ASCII characters. `formatRfc9421` does not reject CR/LF
  in rendered values and erases `ComponentValue` constructor tags, so it is not globally injective
  (`formatRfc9421_collision_lf`, `formatRfc9421_collision_lf_sigBase`,
  `formatRfc9421_collision_tag_erasure`, `formatRfc9421_collision_reserved_header`). On
  `SignatureBase.ValidRfc9421` (valid non-reserved lowercase `tchar+` header names in `lines` and
  `params.components`, `sigBase`-consistent `ComponentValue` tags, and LF-free rendered values and
  string-valued parameters, implied by RFC 8941 / RFC 9110 `PrintableAscii` `0x20..0x7E`),
  `SignatureBase.formatRfc9421_inj_on_valid` proves injectivity. `VerifyPolicy.checkReq` alone does
  not enforce LF-freeness; `sigBase_validRfc9421` derives `ValidRfc9421` from `sigBase` plus
  `HttpRequest.LfFreeValues` and `SignatureParams.LfFreeStrings`.
* **Abstract deterministic CBOR codec.** `DeterministicEnvelopeCodec` specifies the round-trip,
  canonicality, and unique-encoding laws of RFC 8949 Section 4.2.1 rather than implementing a
  byte-level CBOR parser. `SignedBodyEnvelope.Canonical` idealizes away RFC 8949 Section 4.2.1's
  `< 2^64` definite-length bounds (indefinite-length items are forbidden), RFC 8941 `key` label
  syntax, and unique `Proof` encoding; `cborKeyLt` matches RFC 8949 Section 4.2.1 for UTF-8
  lengths `< 2^64`. `MoleSpec.RequestBinding.MoleOnly.Witness` provides a concrete canonical
  (non-CBOR) codec witness confirming consistency.
* **`HashCR`, global injectivity, and unkeyed vs. keyed hashing.** `HashCR.encode_injective`
  requires **global** injectivity on all of `α`, so `HashCR` cannot directly wrap
  `bytesToBitsBE ∘ utf8Octets ∘ formatRfc9421` on all of `SignatureBase String String` (which
  collides outside `ValidRfc9421`); use `digestCollAdv_formatRfc9421_le_collisionExperiment_on` (or
  the general `digestCollAdv_le_collisionExperiment_on`, fixed-parameter only; no keyed
  `collisionGameFor` counterpart is provided) for domain-restricted encodings and custom `valid`
  predicates, or restrict the domain to `Presentation.ValidRfc9421Base`. The
  `HashCR` bridges hardcode `valid := fun _ _ _ => true` (so they do not express FIPS 180-4
  SHA-256's `< 2^64`-bit input limit) and a non-dependent `Digest := fun _ => Digest` (unlike
  `CollisionResistantFor`'s `Digest : Param → Type`). For a fixed unkeyed compressing function
  (`Param = Unit`, such as SHA-256) or a fixed `d : Param`, `digestCollAdv` is a concrete reduction
  target for an explicit finder (an unbounded finder can hardcode a collision). Likewise, for any
  fixed finite `Digest` (such as `ChallengeDigest = Octets 32`), asymptotic `CollisionResistantFor`
  is false because `|Digest| + 1` is constant in `n`, so `keyedCollAdv_eq_collisionGameFor` is
  meaningful only as a concrete single-`n` bound unless `Digest` is infinite (for example
  `List Bool` with output length growing with `d`, as in `keyedCollAdv_eq_collisionGame`).
* **No running-time bounds.** Like `MoleSpec.Games`, this module bounds concrete probabilities (and
  its collision finders are non-oracle `ProbComp`s) without modeling Turing-machine running time.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Carrier modes, covered components, and HTTP requests -/

/-- How a MOLE proof is carried on an HTTP request. -/
inductive CarrierMode where
  /-- Carried in the HTTP `Signature` header field (no `;body` parameter). -/
  | header
  /-- Carried as raw bytes in a candidate/prototype `application/http-signed-body+cbor` envelope
  (`;body` set; not yet standardized in RFC 9421 or the core MOLE drafts). -/
  | body
  deriving DecidableEq, Repr

/-- Candidate/prototype media type of the deterministic CBOR envelope for body-carried signatures
(not yet standardized in RFC 9421 or the core MOLE drafts). Matched by exact, case-sensitive string
equality, assuming pre-normalized lowercase `type/subtype` without parameters (RFC 9110 Section
8.3.1). -/
def signedBodyMediaType : String := "application/http-signed-body+cbor"

/-- Whether `c` is a lowercase RFC 9110 Section 5.6.2 token character (`tchar` with uppercase ASCII
excluded). -/
def isLowerTchar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
    c == '!' || c == '#' || c == '$' || c == '%' || c == '&' || c == '\'' ||
    c == '*' || c == '+' || c == '-' || c == '.' || c == '^' || c == '_' ||
    c == '`' || c == '|' || c == '~'

/-- Whether `name` is a non-empty, lowercase RFC 9110 Section 5.6.2 HTTP field name (excluding
empty names, uppercase letters, `@`-prefixed RFC 9421 derived-component names, quotes, backslashes,
whitespace, and control characters). -/
def isValidHeaderName (name : String) : Bool :=
  !name.toList.isEmpty && name.toList.all isLowerTchar

/-- Header names disallowed in `ComponentId.header` and `HttpRequest.FullyCovered`: any name failing
`isValidHeaderName` (blocking empty, non-lowercase, non-`tchar`, and `@`-prefixed derived-component
names such as `@method`, `@authority`, `@target-uri`, and `@signature-params`), plus the four
representation and signature-carrier fields `content-type`, `content-digest`, `signature`, and
`signature-input`. -/
def isReservedHeader (name : String) : Bool :=
  !isValidHeaderName name ||
    name == "content-type" || name == "content-digest" ||
    name == "signature" || name == "signature-input"

/-- An RFC 9421 covered component identifier for a single-proof MOLE-only request. -/
inductive ComponentId where
  /-- The `@method` derived component (RFC 9421 Section 2.2.1). -/
  | method
  /-- The `@authority` derived component (RFC 9421 Section 2.2.3): canonicalized `host[:port]`
  without a URI scheme, under a fixed `https` scheme (`@scheme` is not modeled). -/
  | authority
  /-- The `@target-uri` derived component (RFC 9421 Section 2.2.2). -/
  | targetUri
  /-- The `content-type` HTTP field. -/
  | contentType
  /-- The `content-digest` HTTP field (RFC 9530). -/
  | contentDigest
  /-- Any other normalized, non-reserved HTTP header field. -/
  | header (name : String)
  deriving DecidableEq, Repr

/-- The resolved value of one covered component in a `SignatureBase`. -/
inductive ComponentValue (Origin D : Type) where
  /-- A textual derived-component or header-field value. -/
  | text (val : String)
  /-- A canonical origin (`@authority`). -/
  | origin (val : Origin)
  /-- A `Content-Digest` value. -/
  | digest (val : D)
  deriving DecidableEq, Repr

/-- RFC 9421 Section 2.3 signature parameters (`@signature-params`), including the `carrier` flag
representing the absence (`.header`) or presence (`.body`) of `;body`. -/
@[ext] structure SignatureParams where
  /-- Ordered list of covered component identifiers. -/
  components : List ComponentId
  /-- Creation timestamp (`created`, Unix seconds). -/
  created : ℕ
  /-- Expiration timestamp (`expires`, Unix seconds). -/
  expires : ℕ
  /-- Signature algorithm identifier (`alg`). -/
  alg : String
  /-- Key or policy identifier (`keyid`). -/
  keyid : String
  /-- Application-specific signature tag (`tag`). -/
  tag : String
  /-- Optional per-signature nonce (`nonce`). -/
  nonce : Option String
  /-- Carrier mode: `.header` (default) or `.body` (`;body` parameter). -/
  carrier : CarrierMode
  deriving DecidableEq, Repr

/-- Default signature parameters (used only as a non-colliding fallback in reductions). -/
instance instInhabitedSignatureParams : Inhabited SignatureParams :=
  ⟨⟨[], 0, 0, "", "", "", none, .header⟩⟩

/-- A normalized HTTP request (either `R_inner` before wrapping or `R_wire` on the wire), with
`Origin` as the canonical authority type and `D` as the `Content-Digest` value type.
`Signature-Input` and `Signature` live on `WireRequest`, never here, keeping the signed request
view structurally free of its own proof. -/
@[ext] structure HttpRequest (Origin D : Type) where
  /-- HTTP request method (for example `"GET"` or `"POST"`). -/
  method : String
  /-- Canonical target authority (`@authority`, RFC 9421 Section 2.2.3): `host[:port]` without a URI
  scheme, under a fixed `https` scheme. Consistency with `targetUri` is assumed from
  pre-normalization. -/
  origin : Origin
  /-- Target URI (`@target-uri`, RFC 9421 Section 2.2.2). -/
  targetUri : String
  /-- Optional pre-normalized `Content-Type` media type (lowercased `type/subtype`, no parameters).
  -/
  contentType : Option String
  /-- Optional `Content-Digest` header value (RFC 9530). -/
  contentDigest : Option D
  /-- Other normalized HTTP header fields (excluding `isReservedHeader` names when canonical). -/
  headers : List (String × String)
  /-- Raw request body octets. -/
  body : OctetString
  deriving DecidableEq

/-- A canonical RFC 9421 Section 2.5 signature base: the ordered `(component, value)` lines
followed by the `@signature-params` metadata. -/
@[ext] structure SignatureBase (Origin D : Type) where
  /-- Resolved `(component, value)` lines in the order of `params.components`. -/
  lines : List (ComponentId × ComponentValue Origin D)
  /-- The `@signature-params` line attached to the signature base. -/
  params : SignatureParams
  deriving DecidableEq, Repr

/-- Default empty signature base (used only as a non-colliding fallback in reductions). -/
instance instInhabitedSignatureBase (Origin D : Type) : Inhabited (SignatureBase Origin D) :=
  ⟨⟨[], default⟩⟩

/-! ### Constructing and inverting signature bases -/

section SigBase

variable {Origin D : Type}

/-- Resolve one covered component against an `HttpRequest`. Returns `none` when an optional field
is absent or when `ComponentId.header` names a reserved header. -/
def resolveComponent (req : HttpRequest Origin D) :
    ComponentId → Option (ComponentValue Origin D)
  | .method => some (.text req.method)
  | .authority => some (.origin req.origin)
  | .targetUri => some (.text req.targetUri)
  | .contentType => req.contentType.map .text
  | .contentDigest => req.contentDigest.map .digest
  | .header name =>
    if isReservedHeader name then none else (req.headers.lookup name).map .text

/-- Resolve a single component into a `(component, value)` line. -/
def resolveLine (req : HttpRequest Origin D) (c : ComponentId) :
    Option (ComponentId × ComponentValue Origin D) :=
  (resolveComponent req c).map fun v => (c, v)

/-- Build the canonical RFC 9421 Section 2.5 `SignatureBase` of `req` under `params`. Rejects
duplicate component identifiers (RFC 9421 Section 2.5, step 2) and missing or reserved
components. -/
def sigBase (req : HttpRequest Origin D) (params : SignatureParams) :
    Option (SignatureBase Origin D) :=
  if params.components.Nodup then
    (params.components.mapM (resolveLine req)).map fun lines => ⟨lines, params⟩
  else none

/-- Two requests agree on every component in `cs`. -/
def AgreeOnCovered (req₀ req₁ : HttpRequest Origin D) (cs : List ComponentId) : Prop :=
  ∀ c ∈ cs, resolveComponent req₀ c = resolveComponent req₁ c

/-- Decidability of `AgreeOnCovered`. -/
instance instDecidableAgreeOnCovered [DecidableEq Origin] [DecidableEq D]
    (req₀ req₁ : HttpRequest Origin D) (cs : List ComponentId) :
    Decidable (AgreeOnCovered req₀ req₁ cs) :=
  inferInstanceAs (Decidable (∀ c ∈ cs, resolveComponent req₀ c = resolveComponent req₁ c))

/-- A successful `sigBase` records the exact `params` and verifies `params.components.Nodup`. -/
theorem sigBase_eq_some_iff {req : HttpRequest Origin D} {params : SignatureParams}
    {sb : SignatureBase Origin D} :
    sigBase req params = some sb ↔
      params.components.Nodup ∧ sb.params = params ∧
        params.components.mapM (resolveLine req) = some sb.lines := by
  unfold sigBase
  split_ifs with hnd
  · simp only [Option.map_eq_some_iff, hnd, true_and]
    constructor
    · rintro ⟨lines, hmap, rfl⟩
      exact ⟨rfl, hmap⟩
    · rintro ⟨hp, hmap⟩
      cases sb
      dsimp only at hp hmap
      subst hp
      exact ⟨_, hmap, rfl⟩
  · simp [hnd]

/-- Helper: if `mapM (resolveLine req)` yields the same list of lines on `req₀` and `req₁`, then
both requests resolve every component in `cs` to the same value. -/
private theorem agree_of_mapM_resolveLine_eq {req₀ req₁ : HttpRequest Origin D} :
    ∀ {cs : List ComponentId} {lines : List (ComponentId × ComponentValue Origin D)},
      cs.mapM (resolveLine req₀) = some lines →
      cs.mapM (resolveLine req₁) = some lines →
      AgreeOnCovered req₀ req₁ cs
  | [], _, _, _, _, hc => by cases hc
  | c :: cs, lines, h₀, h₁, x, hx => by
    simp only [List.mapM_cons, Option.pure_def] at h₀ h₁
    cases hl₀ : resolveLine req₀ c with
    | none => simp [hl₀] at h₀
    | some l₀ =>
      cases hls₀ : cs.mapM (resolveLine req₀) with
      | none => simp [hl₀, hls₀] at h₀
      | some ls₀ =>
        cases hl₁ : resolveLine req₁ c with
        | none => simp [hl₁] at h₁
        | some l₁ =>
          cases hls₁ : cs.mapM (resolveLine req₁) with
          | none => simp [hl₁, hls₁] at h₁
          | some ls₁ =>
            rw [hl₀, hls₀] at h₀
            rw [hl₁, hls₁] at h₁
            obtain ⟨rfl, rfl⟩ :=
              List.cons.inj ((Option.some.inj h₀).trans (Option.some.inj h₁).symm)
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [resolveLine, Option.map_eq_some_iff] at hl₀ hl₁
              obtain ⟨v₀, hv₀, rfl⟩ := hl₀
              obtain ⟨v₁, hv₁, hv⟩ := hl₁
              rw [hv₀, hv₁, (Prod.mk.inj hv).2]
            · exact agree_of_mapM_resolveLine_eq hls₀ hls₁ x hx

/-- Helper: `mapM (resolveLine req)` is unchanged when `resolveComponent` agrees on `cs`. -/
private theorem mapM_resolveLine_congr {req₀ req₁ : HttpRequest Origin D} :
    ∀ {cs : List ComponentId}, AgreeOnCovered req₀ req₁ cs →
      cs.mapM (resolveLine req₀) = cs.mapM (resolveLine req₁)
  | [], _ => rfl
  | c :: cs, h => by
    have hc : resolveLine req₀ c = resolveLine req₁ c := by
      simp only [resolveLine, h c List.mem_cons_self]
    have hcs := mapM_resolveLine_congr fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.mapM_cons, hc, hcs]

/-- Equal signature bases force equal `SignatureParams` and agreement on all covered components. -/
theorem eq_params_and_agree_of_sigBase_eq {req₀ req₁ : HttpRequest Origin D}
    {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : sigBase req₀ p₀ = some sb) (h₁ : sigBase req₁ p₁ = some sb) :
    p₀ = p₁ ∧ AgreeOnCovered req₀ req₁ p₀.components := by
  obtain ⟨-, hp₀, hm₀⟩ := sigBase_eq_some_iff.mp h₀
  obtain ⟨-, hp₁, hm₁⟩ := sigBase_eq_some_iff.mp h₁
  have hp : p₀ = p₁ := hp₀.symm.trans hp₁
  subst hp
  exact ⟨rfl, agree_of_mapM_resolveLine_eq hm₀ hm₁⟩

/-- **Header vs. body domain separation.** Signature bases produced under distinct carrier modes
(`.header` vs. `.body`) are always distinct, regardless of the requests. -/
theorem sigBase_carrier_ne {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D} (h₀ : sigBase req₀ p₀ = some sb₀)
    (h₁ : sigBase req₁ p₁ = some sb₁) (hc : p₀.carrier ≠ p₁.carrier) : sb₀ ≠ sb₁ := by
  intro heq
  subst heq
  exact hc (congrArg SignatureParams.carrier (eq_params_and_agree_of_sigBase_eq h₀ h₁).1)

/-- Changing the body (or `Content-Digest`) of a request when `content-digest` is not covered
leaves `sigBase` completely unchanged. -/
theorem sigBase_eq_of_not_mem_contentDigest (req : HttpRequest Origin D) (params : SignatureParams)
    (hcd : ComponentId.contentDigest ∉ params.components) (cd' : Option D) (body' : OctetString) :
    sigBase { req with contentDigest := cd', body := body' } params = sigBase req params := by
  unfold sigBase
  split_ifs
  · congr 1
    refine mapM_resolveLine_congr fun c hc => ?_
    cases c with
    | contentDigest => exact absurd hc hcd
    | _ => rfl
  · rfl

/-- If `@authority` is covered, equal signature bases force equal origins. -/
theorem origin_eq_of_sigBase_eq {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb : SignatureBase Origin D} (h₀ : sigBase req₀ p₀ = some sb)
    (h₁ : sigBase req₁ p₁ = some sb) (hauth : ComponentId.authority ∈ p₀.components) :
    req₀.origin = req₁.origin := by
  have ha := (eq_params_and_agree_of_sigBase_eq h₀ h₁).2 .authority hauth
  simpa [resolveComponent] using ha

/-- If `content-digest` is covered, equal signature bases force equal `contentDigest` headers. -/
theorem contentDigest_eq_of_sigBase_eq {req₀ req₁ : HttpRequest Origin D}
    {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : sigBase req₀ p₀ = some sb) (h₁ : sigBase req₁ p₁ = some sb)
    (hcd : ComponentId.contentDigest ∈ p₀.components) :
    req₀.contentDigest = req₁.contentDigest := by
  have ha := (eq_params_and_agree_of_sigBase_eq h₀ h₁).2 .contentDigest hcd
  simp only [resolveComponent] at ha
  cases hd₀ : req₀.contentDigest <;> cases hd₁ : req₁.contentDigest <;>
    simp_all

/-! ### `Content-Digest`, body well-formedness, and full coverage -/

/-- RFC 9530 `Content-Digest` check when `content-digest` is covered: if `params` covers
`content-digest`, `req.contentDigest` must equal `some (bodyHash req.body)`. -/
def HttpRequest.ContentDigestOk (bodyHash : OctetString → D) (req : HttpRequest Origin D)
    (params : SignatureParams) : Prop :=
  ComponentId.contentDigest ∈ params.components → req.contentDigest = some (bodyHash req.body)

/-- Decidability of `HttpRequest.ContentDigestOk`. -/
instance instDecidableContentDigestOk [DecidableEq D] (bodyHash : OctetString → D)
    (req : HttpRequest Origin D) (params : SignatureParams) :
    Decidable (req.ContentDigestOk bodyHash params) :=
  inferInstanceAs (Decidable (_ → _))

/-- Strict body binding: either `content-digest` is covered and matches `bodyHash req.body`, or
`content-digest` is omitted and the request is strictly bodyless (`contentDigest = none` and
`body = []`). This blocks swapping a bodyless request for a bodied one. -/
def HttpRequest.StrictBodyBound (bodyHash : OctetString → D) (req : HttpRequest Origin D)
    (params : SignatureParams) : Prop :=
  (ComponentId.contentDigest ∈ params.components ∧ req.contentDigest = some (bodyHash req.body)) ∨
    (ComponentId.contentDigest ∉ params.components ∧ req.contentDigest = none ∧ req.body = [])

/-- Decidability of `HttpRequest.StrictBodyBound`. -/
instance instDecidableStrictBodyBound [DecidableEq D] (bodyHash : OctetString → D)
    (req : HttpRequest Origin D) (params : SignatureParams) :
    Decidable (req.StrictBodyBound bodyHash params) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Inner-request representation invariant for body-carried wrapping: either the request carries a
`Content-Type` together with a matching `Content-Digest` of its body, or it is bodyless with
neither header set. Note that this excludes `contentType = none` with `contentDigest = some _`
(even when `body = []`) and RFC 9110 requests with `body ≠ []` and `contentType = none`; also,
bodyless `BodyWellFormed` requests are rejected when `VerifyPolicy.requireContentDigest = true`
(use `requireStrictBodyBound = true` or `requireFullCoverage = true` instead). -/
def HttpRequest.BodyWellFormed (bodyHash : OctetString → D) (req : HttpRequest Origin D) : Prop :=
  (req.contentType.isSome = true ∧ req.contentDigest = some (bodyHash req.body)) ∨
    (req.contentType = none ∧ req.contentDigest = none ∧ req.body = [])

/-- Decidability of `HttpRequest.BodyWellFormed`. -/
instance instDecidableBodyWellFormed [DecidableEq D] (bodyHash : OctetString → D)
    (req : HttpRequest Origin D) : Decidable (req.BodyWellFormed bodyHash) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Full request coverage: `@method`, `@authority`, and `@target-uri` are covered; `content-type`
is covered whenever present; `StrictBodyBound` holds; and `req.headers` is strictly sorted by
name, contains no reserved headers, and has every header covered by `params`. Under `FullyCovered`,
no field of `HttpRequest` can be altered without changing `SignatureBase` or colliding `bodyHash`.
-/
def HttpRequest.FullyCovered (bodyHash : OctetString → D) (req : HttpRequest Origin D)
    (params : SignatureParams) : Prop :=
  ComponentId.method ∈ params.components ∧
    ComponentId.authority ∈ params.components ∧
    ComponentId.targetUri ∈ params.components ∧
    (req.contentType.isSome = true → ComponentId.contentType ∈ params.components) ∧
    req.StrictBodyBound bodyHash params ∧
    req.headers.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ h ∈ req.headers, isReservedHeader h.1 = false ∧ ComponentId.header h.1 ∈ params.components

/-- Decidability of `HttpRequest.FullyCovered`. -/
instance instDecidableFullyCovered [DecidableEq D] (bodyHash : OctetString → D)
    (req : HttpRequest Origin D) (params : SignatureParams) :
    Decidable (req.FullyCovered bodyHash params) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ h ∈ req.headers, _))

/-- When `content-digest` is covered and both requests pass `ContentDigestOk`, equal signature
bases imply equal body hashes (so distinct bodies collide `bodyHash`). -/
theorem bodyHash_eq_of_sigBase_eq {bodyHash : OctetString → D}
    {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : sigBase req₀ p₀ = some sb) (h₁ : sigBase req₁ p₁ = some sb)
    (hcd : ComponentId.contentDigest ∈ p₀.components)
    (hok₀ : req₀.ContentDigestOk bodyHash p₀) (hok₁ : req₁.ContentDigestOk bodyHash p₁) :
    bodyHash req₀.body = bodyHash req₁.body := by
  have hp : p₀ = p₁ := (eq_params_and_agree_of_sigBase_eq h₀ h₁).1
  have hdeq := contentDigest_eq_of_sigBase_eq h₀ h₁ hcd
  rw [hok₀ hcd, hok₁ (hp ▸ hcd)] at hdeq
  exact Option.some.inj hdeq

/-- When both requests satisfy `StrictBodyBound` and produce the same `SignatureBase`, either their
bodies are equal (including the strictly bodyless case with `content-digest` omitted) or their
bodies are distinct and collide under `bodyHash`. -/
theorem body_eq_or_coll_of_sigBase_eq {bodyHash : OctetString → D}
    {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : sigBase req₀ p₀ = some sb) (h₁ : sigBase req₁ p₁ = some sb)
    (hsb₀ : req₀.StrictBodyBound bodyHash p₀) (hsb₁ : req₁.StrictBodyBound bodyHash p₁) :
    req₀.body = req₁.body ∨ (req₀.body ≠ req₁.body ∧ bodyHash req₀.body = bodyHash req₁.body) := by
  obtain ⟨rfl, -⟩ := eq_params_and_agree_of_sigBase_eq h₀ h₁
  rcases hsb₀ with ⟨hcd, hd₀⟩ | ⟨hncd, -, hb₀⟩
  · rcases hsb₁ with ⟨-, hd₁⟩ | ⟨hncd, -, -⟩
    · have hdeq := contentDigest_eq_of_sigBase_eq h₀ h₁ hcd
      have hbh : bodyHash req₀.body = bodyHash req₁.body :=
        Option.some.inj (hd₀.symm.trans (hdeq.trans hd₁))
      by_cases hb : req₀.body = req₁.body
      · exact .inl hb
      · exact .inr ⟨hb, hbh⟩
    · exact absurd hcd hncd
  · rcases hsb₁ with ⟨hcd, -⟩ | ⟨-, -, hb₁⟩
    · exact absurd hcd hncd
    · exact .inl (hb₀.trans hb₁.symm)

/-- A successful `List.lookup` witnesses membership of `(k, v)` in the association list. -/
private theorem mem_of_lookup_eq_some {β : Type} :
    ∀ {l : List (String × β)} {k : String} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k', v') :: xs, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      simp only [hk, Option.some.injEq] at h
      obtain rfl := eq_of_beq hk
      subst h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- Lookup in a list with strictly increasing keys returns `some v` for every member `(k, v)`. -/
private theorem lookup_eq_some_of_pairwise :
    ∀ {l : List (String × String)} {k v : String},
      l.Pairwise (fun a b => a.1 < b.1) → (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, hm => by cases hm
  | (k', v') :: xs, k, v, hp, hm => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with heq | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [List.lookup]
    · have hlt : k' < k := hp.1 (k, v) hm
      have hne : (k == k') = false :=
        beq_false_of_ne fun heq => Std.lt_irrefl (heq ▸ hlt)
      simp only [List.lookup, hne]
      exact lookup_eq_some_of_pairwise hp.2 hm

/-- Two lists strictly sorted by key that have the same elements are equal. -/
private theorem eq_of_pairwise_lt_of_subset :
    ∀ {l₀ l₁ : List (String × String)},
      l₀.Pairwise (fun a b => a.1 < b.1) → l₁.Pairwise (fun a b => a.1 < b.1) →
      (∀ x, x ∈ l₀ ↔ x ∈ l₁) → l₀ = l₁
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: xs, b :: ys, hp₀, hp₁, h => by
    rw [List.pairwise_cons] at hp₀ hp₁
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha
      · rfl
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with hb | hb
        · exact hb.symm
        · exact absurd (Std.lt_trans (hp₀.1 b hb) (hp₁.1 a ha)) Std.lt_irrefl
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_subset hp₀.2 hp₁.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (hp₀.1 x hx) Std.lt_irrefl
      · exact hx'
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
      · exact absurd (hp₁.1 x hx) Std.lt_irrefl
      · exact hx'

/-- **Full-coverage signature-base binding.** If two `FullyCovered` requests produce the same
`SignatureBase`, then either `req₀ = req₁` or their bodies are distinct and collide under
`bodyHash` (and `p₀ = p₁` follows separately from `eq_params_and_agree_of_sigBase_eq`). -/
theorem eq_or_body_coll_of_sigBase_eq {bodyHash : OctetString → D}
    {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : sigBase req₀ p₀ = some sb) (h₁ : sigBase req₁ p₁ = some sb)
    (hfc₀ : req₀.FullyCovered bodyHash p₀) (hfc₁ : req₁.FullyCovered bodyHash p₁) :
    req₀ = req₁ ∨ (req₀.body ≠ req₁.body ∧ bodyHash req₀.body = bodyHash req₁.body) := by
  obtain ⟨rfl, hagree⟩ := eq_params_and_agree_of_sigBase_eq h₀ h₁
  obtain ⟨hm, ha, hu, hct₀, hsb₀, hpw₀, hhd₀⟩ := hfc₀
  obtain ⟨-, -, -, hct₁, hsb₁, hpw₁, hhd₁⟩ := hfc₁
  have hmethod : req₀.method = req₁.method := by
    simpa [resolveComponent] using hagree .method hm
  have horigin : req₀.origin = req₁.origin := by
    simpa [resolveComponent] using hagree .authority ha
  have huri : req₀.targetUri = req₁.targetUri := by
    simpa [resolveComponent] using hagree .targetUri hu
  have hct : req₀.contentType = req₁.contentType := by
    by_cases hmem : ComponentId.contentType ∈ p₀.components
    · have h := hagree .contentType hmem
      simp only [resolveComponent] at h
      cases c₀ : req₀.contentType <;> cases c₁ : req₁.contentType <;> simp_all
    · cases c₀ : req₀.contentType with
      | some _ => exact absurd (hct₀ (by simp [c₀])) hmem
      | none =>
        cases c₁ : req₁.contentType with
        | some _ => exact absurd (hct₁ (by simp [c₁])) hmem
        | none => rfl
  have hheaders : req₀.headers = req₁.headers := by
    refine eq_of_pairwise_lt_of_subset hpw₀ hpw₁ fun ⟨k, v⟩ => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨hres, hcov⟩ := hhd₀ (k, v) hx
      have hl := hagree (.header k) hcov
      simp only [resolveComponent, hres, Bool.false_eq_true, ↓reduceIte,
        lookup_eq_some_of_pairwise hpw₀ hx, Option.map_some] at hl
      cases hl₁ : req₁.headers.lookup k with
      | none => simp [hl₁] at hl
      | some v' =>
        simp only [hl₁, Option.map_some, Option.some.injEq, ComponentValue.text.injEq] at hl
        exact hl ▸ mem_of_lookup_eq_some hl₁
    · obtain ⟨hres, hcov⟩ := hhd₁ (k, v) hx
      have hl := hagree (.header k) hcov
      simp only [resolveComponent, hres, Bool.false_eq_true, ↓reduceIte,
        lookup_eq_some_of_pairwise hpw₁ hx, Option.map_some] at hl
      cases hl₀ : req₀.headers.lookup k with
      | none => simp [hl₀] at hl
      | some v' =>
        simp only [hl₀, Option.map_some, Option.some.injEq, ComponentValue.text.injEq] at hl
        exact hl ▸ mem_of_lookup_eq_some hl₀
  rcases hsb₀ with ⟨hcd, hd₀⟩ | ⟨hncd, hd₀, hb₀⟩
  · rcases hsb₁ with ⟨-, hd₁⟩ | ⟨hncd, -, -⟩
    · have hdeq := contentDigest_eq_of_sigBase_eq h₀ h₁ hcd
      have hbh : bodyHash req₀.body = bodyHash req₁.body :=
        Option.some.inj (hd₀.symm.trans (hdeq.trans hd₁))
      by_cases hb : req₀.body = req₁.body
      · exact .inl (HttpRequest.ext hmethod horigin huri hct hdeq hheaders hb)
      · exact .inr ⟨hb, hbh⟩
    · exact absurd hcd hncd
  · rcases hsb₁ with ⟨hcd, -⟩ | ⟨-, hd₁, hb₁⟩
    · exact absurd hcd hncd
    · exact .inl (HttpRequest.ext hmethod horigin huri hct (hd₀.trans hd₁.symm) hheaders
        (hb₀.trans hb₁.symm))

end SigBase

/-! ### Verifier request policy -/

/-- Request-level policy checked by a verifier (and by honest signers) before computing or
checking a MOLE proof over an RFC 9421 signature base. -/
structure VerifyPolicy (Origin : Type) where
  /-- Expected canonical origin, when pinned to a single Relying Party. -/
  expectedOrigin : Option Origin := none
  /-- Expected `alg` parameter, when restricted. -/
  expectedAlg : Option String := none
  /-- Expected `keyid` parameter, when restricted. -/
  expectedKeyId : Option String := none
  /-- Expected `tag` parameter, when restricted. -/
  expectedTag : Option String := none
  /-- Verifier clock used to check `created ≤ now ∧ now ≤ expires`, when enforced. -/
  now : Option ℕ := none
  /-- Require `@authority` to be a covered component. -/
  requireAuthority : Bool := true
  /-- Require `content-digest` to be a covered component (and hence verified against `body`).
  Note: setting this to `true` rejects bodyless `;body` requests reconstructed by `extractBody`
  (which sets `contentDigest = none`); set `false` and enable `requireStrictBodyBound` (or
  `requireFullCoverage`) to accept and body-bind bodyless `;body` requests. -/
  requireContentDigest : Bool := true
  /-- Require `HttpRequest.StrictBodyBound` (either `content-digest` is covered and verified, or it
  is omitted and `contentDigest = none ∧ body = []`), supporting bodyless `;body` requests while
  still permitting uncovered headers. -/
  requireStrictBodyBound : Bool := false
  /-- Require `content-type` to be a covered component. -/
  requireContentType : Bool := false
  /-- Require `HttpRequest.FullyCovered` (no uncovered headers and strict body binding). -/
  requireFullCoverage : Bool := false
  /-- Expected carrier mode (`.header` or `.body`), when restricted to one transport. -/
  expectedCarrier : Option CarrierMode := none
  deriving DecidableEq

namespace VerifyPolicy

variable {Origin D : Type}

/-- Pin a policy's expected origin to `orig`, overwriting any prior `pol.expectedOrigin`. -/
def withOrigin (pol : VerifyPolicy Origin) (orig : Origin) : VerifyPolicy Origin :=
  { pol with expectedOrigin := some orig }

/-- Boolean check of all metadata, coverage, and `Content-Digest` constraints of `pol`. Whenever
`content-digest` is listed in `params.components`, `req.contentDigest` is checked against
`bodyHash req.body` even if `pol.requireContentDigest = false`. -/
def acceptsMeta [DecidableEq Origin] [DecidableEq D] (pol : VerifyPolicy Origin)
    (bodyHash : OctetString → D) (req : HttpRequest Origin D) (params : SignatureParams) : Bool :=
  pol.expectedOrigin.all (fun o => decide (req.origin = o)) &&
    pol.expectedAlg.all (fun a => decide (params.alg = a)) &&
    pol.expectedKeyId.all (fun k => decide (params.keyid = k)) &&
    pol.expectedTag.all (fun t => decide (params.tag = t)) &&
    pol.now.all (fun t => decide (params.created ≤ t ∧ t ≤ params.expires)) &&
    (!pol.requireAuthority || decide (ComponentId.authority ∈ params.components)) &&
    (!pol.requireContentDigest || decide (ComponentId.contentDigest ∈ params.components)) &&
    (!pol.requireStrictBodyBound || decide (req.StrictBodyBound bodyHash params)) &&
    (!pol.requireContentType || decide (ComponentId.contentType ∈ params.components)) &&
    (!pol.requireFullCoverage || decide (req.FullyCovered bodyHash params)) &&
    pol.expectedCarrier.all (fun c => decide (params.carrier = c)) &&
    decide (req.ContentDigestOk bodyHash params)

/-- Validate `(req, params)` against `pol` and return its canonical `SignatureBase`. -/
def checkReq [DecidableEq Origin] [DecidableEq D] (pol : VerifyPolicy Origin)
    (bodyHash : OctetString → D) (req : HttpRequest Origin D) (params : SignatureParams) :
    Option (SignatureBase Origin D) :=
  if pol.acceptsMeta bodyHash req params then sigBase req params else none

variable [DecidableEq Origin] [DecidableEq D] {pol : VerifyPolicy Origin}
  {bodyHash : OctetString → D} {req : HttpRequest Origin D} {params : SignatureParams}
  {sb : SignatureBase Origin D}

/-- `checkReq` returns `some sb` iff `acceptsMeta` holds and `sigBase req params = some sb`. -/
theorem checkReq_eq_some_iff :
    pol.checkReq bodyHash req params = some sb ↔
      pol.acceptsMeta bodyHash req params = true ∧ sigBase req params = some sb := by
  unfold checkReq
  split_ifs with h <;> simp [h]

/-- A request passing `checkReq` satisfies `ContentDigestOk`. -/
theorem contentDigestOk_of_checkReq (h : pol.checkReq bodyHash req params = some sb) :
    req.ContentDigestOk bodyHash params := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.2

/-- A request passing `checkReq` with `expectedOrigin = some orig` has `req.origin = orig`. -/
theorem origin_eq_of_checkReq {orig : Origin} (ho : pol.expectedOrigin = some orig)
    (h : pol.checkReq bodyHash req params = some sb) : req.origin = orig := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, ho, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1.1.1.1.1.1.1.1.1.1.1

/-- A request passing `checkReq` with `requireAuthority = true` covers `@authority`. -/
theorem authority_mem_of_checkReq (ha : pol.requireAuthority = true)
    (h : pol.checkReq bodyHash req params = some sb) :
    ComponentId.authority ∈ params.components := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, ha, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hm
  exact hm.1.1.1.1.1.1.2

/-- A request passing `checkReq` with `requireContentDigest = true` covers `content-digest`. -/
theorem contentDigest_mem_of_checkReq (hcd : pol.requireContentDigest = true)
    (h : pol.checkReq bodyHash req params = some sb) :
    ComponentId.contentDigest ∈ params.components := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, hcd, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hm
  exact hm.1.1.1.1.1.2

/-- A request passing `checkReq` with `requireStrictBodyBound = true` satisfies
`StrictBodyBound`. -/
theorem strictBodyBound_of_checkReq (hsbb : pol.requireStrictBodyBound = true)
    (h : pol.checkReq bodyHash req params = some sb) :
    req.StrictBodyBound bodyHash params := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, hsbb, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hm
  exact hm.1.1.1.1.2

/-- A request passing `checkReq` with `requireFullCoverage = true` is `FullyCovered`. -/
theorem fullyCovered_of_checkReq (hfc : pol.requireFullCoverage = true)
    (h : pol.checkReq bodyHash req params = some sb) :
    req.FullyCovered bodyHash params := by
  have hm := (checkReq_eq_some_iff.mp h).1
  simp only [acceptsMeta, hfc, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hm
  exact hm.1.1.2

/-- When `content-digest` is not covered and none of `requireContentDigest`,
`requireStrictBodyBound`, or `requireFullCoverage` is set, swapping the body and `contentDigest`
leaves `checkReq` unchanged. -/
theorem checkReq_eq_of_not_mem_contentDigest (hrcd : pol.requireContentDigest = false)
    (hrsbb : pol.requireStrictBodyBound = false)
    (hrfc : pol.requireFullCoverage = false)
    (hcd : ComponentId.contentDigest ∉ params.components)
    (cd' : Option D) (body' : OctetString) :
    pol.checkReq bodyHash { req with contentDigest := cd', body := body' } params =
      pol.checkReq bodyHash req params := by
  have hok₁ : ({ req with contentDigest := cd', body := body' } : HttpRequest Origin D)
      |>.ContentDigestOk bodyHash params := fun h => absurd h hcd
  have hok₀ : req.ContentDigestOk bodyHash params := fun h => absurd h hcd
  simp only [checkReq, acceptsMeta, hrcd, hrsbb, hrfc, Bool.not_false, Bool.true_or,
    decide_eq_true hok₁, decide_eq_true hok₀,
    sigBase_eq_of_not_mem_contentDigest req params hcd cd' body']

end VerifyPolicy

/-! ### Header-carried vs. body-carried transport (`R_inner` vs. `R_wire`) -/

/-- UTF-8 bytes of a string as an `OctetString`. -/
def utf8Octets (s : String) : OctetString :=
  s.toUTF8.toList.map fun b => ⟨b.toNat, b.toNat_lt⟩

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : ℕ) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  unfold ByteArray.toList.loop
  split_ifs with hi
  · rw [byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r), List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hsz : i < bs.data.size := by simpa [ByteArray.size_data] using hi
    have hlen : i < bs.data.toList.length := by simpa only [Array.length_toList] using hsz
    have hget : bs.get! i = bs.data.toList[i] := by
      cases bs with
      | mk d => simp [ByteArray.get!, hsz]
    rw [hget, List.drop_eq_getElem_cons hlen]
  · have hge : bs.data.toList.length ≤ i := by
      rw [Array.length_toList, ByteArray.size_data]
      exact Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i

private theorem byteArray_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs 0 []

/-- `utf8Octets` is injective on all Lean `String`s (UTF-8 encoding is injective). -/
theorem utf8Octets_injective : Function.Injective utf8Octets := by
  intro a b h
  have hbyte : Function.Injective (fun x : UInt8 => (⟨x.toNat, x.toNat_lt⟩ : Octet)) := by
    intro x y hxy
    exact UInt8.toNat_inj.mp (congrArg Fin.val hxy)
  have hlist : a.toUTF8.toList = b.toUTF8.toList := List.map_injective_iff.mpr hbyte h
  simp only [String.toUTF8_eq_toByteArray, byteArray_toList_eq_data] at hlist
  have hba : a.toByteArray = b.toByteArray := by
    cases ha : a.toByteArray with
    | mk da =>
      cases hb : b.toByteArray with
      | mk db =>
        rw [ha, hb] at hlist
        exact congrArg ByteArray.mk (Array.toList_inj.mp hlist)
  exact String.toByteArray_inj.mp hba

/-- RFC 8949 Section 4.2.1 bytewise lexicographic order on deterministically encoded CBOR text
string keys: shorter UTF-8 byte strings sort first, and equal-length strings sort
lexicographically by byte value. -/
def cborKeyLt (a b : String) : Prop :=
  (utf8Octets a).length < (utf8Octets b).length ∨
    ((utf8Octets a).length = (utf8Octets b).length ∧ utf8Octets a < utf8Octets b)

/-- Decidability of `cborKeyLt`. -/
instance instDecidableCborKeyLt (a b : String) : Decidable (cborKeyLt a b) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- `cborKeyLt` is irreflexive. -/
theorem cborKeyLt_irrefl (a : String) : ¬cborKeyLt a a := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- A `cborKeyLt`-ordered pair of keys consists of distinct strings. -/
theorem ne_of_cborKeyLt {a b : String} (h : cborKeyLt a b) : a ≠ b := by
  rintro rfl
  exact cborKeyLt_irrefl a h

/-- The `application/http-signed-body+cbor` envelope carrying an optional inner payload (with its
inner `Content-Type`) and one or more raw binary MOLE proofs keyed by signature label. -/
@[ext] structure SignedBodyEnvelope (Proof : Type) where
  /-- Inner `Content-Type`, present iff `payload` is present. -/
  contentType : Option String
  /-- Inner application payload, present iff `contentType` is present. -/
  payload : Option OctetString
  /-- Non-empty map from signature label to raw proof, sorted by `cborKeyLt` when canonical. -/
  signatures : List (String × Proof)
  deriving DecidableEq

/-- Canonicality of a `SignedBodyEnvelope`: `contentType` and `payload` are present together,
`signatures` is non-empty, and signature labels are strictly sorted by `cborKeyLt`. -/
def SignedBodyEnvelope.Canonical {Proof : Type} (env : SignedBodyEnvelope Proof) : Prop :=
  env.contentType.isSome = env.payload.isSome ∧
    env.signatures ≠ [] ∧
    env.signatures.Pairwise fun a b => cborKeyLt a.1 b.1

/-- Decidability of `SignedBodyEnvelope.Canonical`. -/
instance instDecidableEnvelopeCanonical {Proof : Type} (env : SignedBodyEnvelope Proof) :
    Decidable env.Canonical :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A canonical envelope has no duplicate signature labels. -/
theorem SignedBodyEnvelope.Canonical.nodup_labels {Proof : Type} {env : SignedBodyEnvelope Proof}
    (h : env.Canonical) : (env.signatures.map Prod.fst).Nodup :=
  List.pairwise_map.mpr (h.2.2.imp fun hab => ne_of_cborKeyLt hab)

/-- A strict deterministic envelope codec (abstracting RFC 8949 Section 4.2.1 deterministic CBOR):
canonical envelopes round-trip, `decode` accepts only canonical envelopes, and every accepted byte
string is the unique canonical encoding of its decoded envelope (rejecting non-minimal heads,
unsorted or duplicate keys, and trailing bytes). Idealizes away RFC 8949 Section 4.2.1's `< 2^64`
definite-length bounds (since `Canonical` leaves item lengths unbounded), RFC 8941 `key` label
syntax, and unique `Proof` encoding. -/
structure DeterministicEnvelopeCodec (Proof : Type) where
  /-- Encode an envelope to its canonical wire octets. -/
  encode : SignedBodyEnvelope Proof → OctetString
  /-- Strictly decode canonical wire octets, rejecting any non-canonical encoding. -/
  decode : OctetString → Option (SignedBodyEnvelope Proof)
  /-- Every canonical envelope decodes back to itself. -/
  decode_encode : ∀ env, env.Canonical → decode (encode env) = some env
  /-- Every accepted byte string decodes to a canonical envelope. -/
  canonical_of_decode : ∀ raw env, decode raw = some env → env.Canonical
  /-- Strict determinism: every accepted byte string equals `encode` of its decoded envelope. -/
  encode_of_decode : ∀ raw env, decode raw = some env → encode env = raw

/-- Strict determinism implies that two accepted wire payloads decoding to the same envelope are
byte-identical (no envelope-encoding malleability). -/
theorem DeterministicEnvelopeCodec.decode_injective_on_some {Proof : Type}
    (codec : DeterministicEnvelopeCodec Proof) {raw₀ raw₁ : OctetString}
    {env : SignedBodyEnvelope Proof} (h₀ : codec.decode raw₀ = some env)
    (h₁ : codec.decode raw₁ = some env) : raw₀ = raw₁ :=
  (codec.encode_of_decode raw₀ env h₀).symm.trans (codec.encode_of_decode raw₁ env h₁)

/-- An HTTP request on the wire (`R_wire`), pairing the HTTP request with its `Signature-Input` and
`Signature` header dictionaries. -/
@[ext] structure WireRequest (Origin D Proof : Type) where
  /-- The wire-level HTTP request `R_wire`. -/
  http : HttpRequest Origin D
  /-- Parsed `Signature-Input` dictionary entries `(label, params)`. -/
  sigInputs : List (String × SignatureParams)
  /-- Parsed `Signature` header dictionary entries `(label, proof)`. -/
  headerSigs : List (String × Proof)
  deriving DecidableEq

section Transport

variable {Origin D Proof : Type}

/-- Wrap a header-carried MOLE proof onto `rInner`. Requires `params.carrier = .header` and that
`rInner.contentType` does not equal `some signedBodyMediaType` (exact, case-sensitive comparison;
`contentType` is assumed pre-normalized). -/
def wrapHeader (rInner : HttpRequest Origin D) (label : String) (params : SignatureParams)
    (pf : Proof) : Option (WireRequest Origin D Proof) :=
  if params.carrier = .header ∧ rInner.contentType ≠ some signedBodyMediaType then
    some ⟨rInner, [(label, params)], [(label, pf)]⟩
  else none

/-- Build the singleton `SignedBodyEnvelope` for `rInner` and `(label, pf)`. -/
def mkBodyEnvelope (rInner : HttpRequest Origin D) (label : String) (pf : Proof) :
    SignedBodyEnvelope Proof :=
  ⟨rInner.contentType, rInner.contentType.map fun _ => rInner.body, [(label, pf)]⟩

/-- Every singleton envelope produced by `mkBodyEnvelope` is canonical. -/
theorem mkBodyEnvelope_canonical (rInner : HttpRequest Origin D) (label : String) (pf : Proof) :
    (mkBodyEnvelope rInner label pf).Canonical := by
  refine ⟨?_, List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩
  simp only [mkBodyEnvelope]
  cases rInner.contentType <;> rfl

/-- Wrap a body-carried (`;body`) MOLE proof and `rInner` into a wire request `R_wire` with
candidate/prototype media type `application/http-signed-body+cbor` and a freshly computed wire
`Content-Digest`. Requires `params.carrier = .body` and `rInner.BodyWellFormed bodyHash`. Unlike
`wrapHeader`, nested envelopes (`rInner.contentType = some signedBodyMediaType`) are not rejected,
and `rInner.headers` is copied verbatim. -/
def wrapBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (rInner : HttpRequest Origin D) (label : String)
    (params : SignatureParams) (pf : Proof) : Option (WireRequest Origin D Proof) :=
  if params.carrier = .body ∧ rInner.BodyWellFormed bodyHash then
    let wireBody := codec.encode (mkBodyEnvelope rInner label pf)
    let rWire : HttpRequest Origin D :=
      { rInner with
        contentType := some signedBodyMediaType
        contentDigest := some (bodyHash wireBody)
        body := wireBody }
    some ⟨rWire, [(label, params)], []⟩
  else none

/-- Whether `(rInner, params)` satisfies the carrier-specific precondition of `wrapByCarrier`
(`contentType ≠ some signedBodyMediaType` for `.header`; `BodyWellFormed bodyHash` for `.body`). -/
def canWrapByCarrier [DecidableEq D] (bodyHash : OctetString → D)
    (rInner : HttpRequest Origin D) (params : SignatureParams) : Bool :=
  match params.carrier with
  | .header => decide (rInner.contentType ≠ some signedBodyMediaType)
  | .body => decide (rInner.BodyWellFormed bodyHash)

/-- Wrap an honest `(req, params, pf)` into a `WireRequest` according to `params.carrier`. -/
def wrapByCarrier [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (req : HttpRequest Origin D) (label : String)
    (params : SignatureParams) (pf : Proof) : Option (WireRequest Origin D Proof) :=
  match params.carrier with
  | .header => wrapHeader req label params pf
  | .body => wrapBody codec bodyHash req label params pf

/-- `wrapByCarrier` succeeds iff `canWrapByCarrier` holds (independent of `label` and `pf`). -/
theorem isSome_wrapByCarrier [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (req : HttpRequest Origin D) (label : String)
    (params : SignatureParams) (pf : Proof) :
    (wrapByCarrier codec bodyHash req label params pf).isSome =
      canWrapByCarrier bodyHash req params := by
  unfold wrapByCarrier canWrapByCarrier
  cases hc : params.carrier with
  | header =>
    simp only [wrapHeader, hc, true_and]
    split_ifs with h <;> simp [h]
  | body =>
    simp only [wrapBody, hc, true_and]
    split_ifs with h <;> simp [h]

/-- Exact header/body label bijection check for a `WireRequest` (RFC 9421 Sections 4.1–4.2, given
duplicate-free key lists): every `.body` entry of `sigInputs` lies in `bodySigs` and not
`headerSigs`; every `.header` entry of `sigInputs` lies in `headerSigs` and not `bodySigs`; every
label in `headerSigs` is declared in `sigInputs` with `carrier = .header`; and every label in
`bodySigs` is declared in `sigInputs` with `carrier = .body`. -/
def labelBijectionOk (sigInputs : List (String × SignatureParams))
    (headerSigs bodySigs : List (String × Proof)) : Bool :=
  sigInputs.all (fun lp =>
    let inH := (headerSigs.lookup lp.1).isSome
    let inB := (bodySigs.lookup lp.1).isSome
    match lp.2.carrier with
    | .body => inB && !inH
    | .header => inH && !inB) &&
  headerSigs.all (fun lp =>
    match sigInputs.lookup lp.1 with
    | some p => decide (p.carrier = .header)
    | none => false) &&
  bodySigs.all (fun lp =>
    match sigInputs.lookup lp.1 with
    | some p => decide (p.carrier = .body)
    | none => false)

/-- Reconstruct the inner request `R_inner` from `rWire` and a decoded `SignedBodyEnvelope`,
recomputing the inner `Content-Digest` from the inner payload when present. -/
def reconstructInner (bodyHash : OctetString → D) (rWire : HttpRequest Origin D)
    (env : SignedBodyEnvelope Proof) : HttpRequest Origin D :=
  match env.contentType, env.payload with
  | some ct, some payload =>
    { rWire with
      contentType := some ct
      contentDigest := some (bodyHash payload)
      body := payload }
  | _, _ =>
    { rWire with contentType := none, contentDigest := none, body := [] }

/-- Extract a header-carried MOLE-only `(R_inner, params, proof)` for `label`. Rejects duplicate
dictionary keys, `application/http-signed-body+cbor` requests (exact, case-sensitive match assuming
pre-normalized `contentType`), dangling/orphan labels or `;body` entries in `sigInputs` (via
`labelBijectionOk wire.sigInputs wire.headerSigs []`), and any `params` with `carrier = .body`
(preventing body-to-header downgrade). Standalone `extractHeader` imposes no body-size cap; use
`extractSigned` or `extractAny` to enforce `maxBodyBytes` on both carriers. -/
def extractHeader (label : String) (wire : WireRequest Origin D Proof) :
    Option (HttpRequest Origin D × SignatureParams × Proof) :=
  if (wire.sigInputs.map Prod.fst).Nodup ∧ (wire.headerSigs.map Prod.fst).Nodup ∧
      wire.http.contentType ≠ some signedBodyMediaType ∧
      labelBijectionOk wire.sigInputs wire.headerSigs [] = true then
    match wire.sigInputs.lookup label, wire.headerSigs.lookup label with
    | some params, some pf =>
      if params.carrier = .header then some (wire.http, params, pf) else none
    | _, _ => none
  else none

/-- Extract a body-carried (`;body`) `(R_inner, params, proof)` for `label`. Enforces the optional
body-size cap `maxBodyBytes`, exact case-sensitive `application/http-signed-body+cbor` media type
(assuming pre-normalized `contentType`), wire `Content-Digest` (when present; absent wire
`Content-Digest` is allowed), duplicate-free header dictionaries, strict deterministic envelope
decoding, exact header/body label bijection (`labelBijectionOk`), and `params.carrier = .body`
(preventing header-to-body downgrade). Nested inner envelopes
(`env.contentType = some signedBodyMediaType`) are not rejected. -/
def extractBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) (label : String)
    (wire : WireRequest Origin D Proof) :
    Option (HttpRequest Origin D × SignatureParams × Proof) :=
  if maxBodyBytes.all (fun cap => decide (wire.http.body.length ≤ cap)) &&
      decide (wire.http.contentType = some signedBodyMediaType) &&
      wire.http.contentDigest.all (fun d => decide (d = bodyHash wire.http.body)) &&
      decide ((wire.sigInputs.map Prod.fst).Nodup) &&
      decide ((wire.headerSigs.map Prod.fst).Nodup) then
    match codec.decode wire.http.body with
    | none => none
    | some env =>
      if labelBijectionOk wire.sigInputs wire.headerSigs env.signatures then
        match wire.sigInputs.lookup label, env.signatures.lookup label with
        | some params, some pf =>
          if params.carrier = .body then
            some (reconstructInner bodyHash wire.http env, params, pf)
          else none
        | _, _ => none
      else none
  else none

/-- Extract a signed request in the caller-selected `CarrierMode`, enforcing `maxBodyBytes` on
`wire.http.body.length` in both `.header` and `.body` modes. -/
def extractSigned [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) (mode : CarrierMode)
    (label : String) (wire : WireRequest Origin D Proof) :
    Option (HttpRequest Origin D × SignatureParams × Proof) :=
  match mode with
  | .header =>
    if maxBodyBytes.all (fun cap => decide (wire.http.body.length ≤ cap)) then
      extractHeader label wire
    else none
  | .body => extractBody codec bodyHash maxBodyBytes label wire

/-- Extract a signed request accepting either carrier mode, dispatching on the declared
`params.carrier` of `label` (which is itself bound inside `SignatureBase`) and enforcing
`maxBodyBytes` on `wire.http.body.length` in both modes. -/
def extractAny [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) (label : String)
    (wire : WireRequest Origin D Proof) :
    Option (HttpRequest Origin D × SignatureParams × Proof) :=
  match wire.sigInputs.lookup label with
  | none => none
  | some params => extractSigned codec bodyHash maxBodyBytes params.carrier label wire

/-- Header-carried round-trip: `extractHeader` recovers `(rInner, params, pf)` from `wrapHeader`. -/
theorem extractHeader_wrapHeader {rInner : HttpRequest Origin D} {label : String}
    {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapHeader rInner label params pf = some wire) :
    extractHeader label wire = some (rInner, params, pf) := by
  unfold wrapHeader at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  simp [extractHeader, labelBijectionOk, h.1, h.2, List.lookup]

/-- **Body-carried round-trip and zero-circularity.** Whenever `wrapBody` produces `wire` within
`maxBodyBytes`, `extractBody` recovers the exact `rInner` (not `rWire`), `params`, and `pf`. -/
theorem extractBody_wrapBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {rInner : HttpRequest Origin D}
    {label : String} {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapBody codec bodyHash rInner label params pf = some wire)
    (hcap : maxBodyBytes.all (fun cap => decide (wire.http.body.length ≤ cap)) = true) :
    extractBody codec bodyHash maxBodyBytes label wire = some (rInner, params, pf) := by
  unfold wrapBody at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  have hdec := codec.decode_encode _ (mkBodyEnvelope_canonical rInner label pf)
  have hrec : reconstructInner bodyHash
      { rInner with
        contentType := some signedBodyMediaType
        contentDigest := some (bodyHash (codec.encode (mkBodyEnvelope rInner label pf)))
        body := codec.encode (mkBodyEnvelope rInner label pf) }
      (mkBodyEnvelope rInner label pf) = rInner := by
    rcases h.2 with ⟨hct, hcd⟩ | ⟨hct, hcd, hb⟩
    · obtain ⟨ct, hct'⟩ := Option.isSome_iff_exists.mp hct
      cases rInner
      simp_all [reconstructInner, mkBodyEnvelope]
    · cases rInner
      simp_all [reconstructInner, mkBodyEnvelope]
  dsimp only at hcap
  have hbij : labelBijectionOk [(label, params)] ([] : List (String × Proof))
      (mkBodyEnvelope rInner label pf).signatures = true := by
    simp [labelBijectionOk, mkBodyEnvelope, h.1, List.lookup]
  have hlookup : (mkBodyEnvelope rInner label pf).signatures.lookup label = some pf := by
    simp [mkBodyEnvelope]
  simp only [extractBody, hcap, decide_true, Option.all_some, List.map_cons, List.map_nil,
    List.nodup_singleton, List.nodup_nil, Bool.and_self, ↓reduceIte, hdec, hbij, List.lookup,
    beq_self_eq_true, hlookup, h.1, hrec]

/-- **Zero-circularity for body-carried signing.** Assuming `params.carrier = .body` and
`rInner.BodyWellFormed bodyHash`, with `maxBodyBytes = none` (no envelope-size cap; under
`some cap`, variable-length proofs could differ on `some` vs. `none`), wrapping the same `rInner`
with two arbitrary proofs `pf₀` and `pf₁` yields wire requests whose extracted inner request is
identical and whose extracted `SignatureBase` equals `sigBase rInner params`, independent of the
proof and of the wire envelope's `Content-Digest`. -/
theorem wrapBody_zero_circularity [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (rInner : HttpRequest Origin D) (label : String)
    (params : SignatureParams) (hcar : params.carrier = .body)
    (hwf : rInner.BodyWellFormed bodyHash) (pf₀ pf₁ : Proof) :
    (wrapBody codec bodyHash rInner label params pf₀).bind
        (fun w => (extractBody codec bodyHash none label w).bind fun x => sigBase x.1 x.2.1) =
      sigBase rInner params ∧
    (wrapBody codec bodyHash rInner label params pf₀).bind
        (fun w => (extractBody codec bodyHash none label w).map Prod.fst) =
      (wrapBody codec bodyHash rInner label params pf₁).bind
        (fun w => (extractBody codec bodyHash none label w).map Prod.fst) := by
  have hwrap (pf : Proof) : ∃ w, wrapBody codec bodyHash rInner label params pf = some w := by
    simp [wrapBody, hcar, hwf]
  obtain ⟨w₀, hw₀⟩ := hwrap pf₀
  obtain ⟨w₁, hw₁⟩ := hwrap pf₁
  have he₀ := extractBody_wrapBody codec bodyHash none hw₀ rfl
  have he₁ := extractBody_wrapBody codec bodyHash none hw₁ rfl
  simp [hw₀, hw₁, he₀, he₁]

/-- **Zero-circularity for header-carried signing.** Wrapping `rInner` with any proof leaves the
extracted request and its `SignatureBase` equal to `sigBase rInner params`. -/
theorem wrapHeader_zero_circularity (rInner : HttpRequest Origin D) (label : String)
    (params : SignatureParams) (hcar : params.carrier = .header)
    (hct : rInner.contentType ≠ some signedBodyMediaType) (pf : Proof) :
    (wrapHeader rInner label params pf).bind
        (fun w => (extractHeader label w).bind fun x => sigBase x.1 x.2.1) =
      sigBase rInner params := by
  have hw : wrapHeader rInner label params pf = some ⟨rInner, [(label, params)], [(label, pf)]⟩ :=
    by simp [wrapHeader, hcar, hct]
  simp [hw, extractHeader_wrapHeader hw]

/-- `extractAny` round-trips `wrapHeader` within `maxBodyBytes`. -/
theorem extractAny_wrapHeader [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {rInner : HttpRequest Origin D}
    {label : String} {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapHeader rInner label params pf = some wire)
    (hcap : maxBodyBytes.all (fun cap => decide (wire.http.body.length ≤ cap)) = true) :
    extractAny codec bodyHash maxBodyBytes label wire = some (rInner, params, pf) := by
  have he := extractHeader_wrapHeader hw
  unfold wrapHeader at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  dsimp only at hcap
  simp [extractAny, extractSigned, List.lookup, h.1, hcap, he]

/-- `extractAny` round-trips `wrapBody` within `maxBodyBytes`. -/
theorem extractAny_wrapBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {rInner : HttpRequest Origin D}
    {label : String} {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapBody codec bodyHash rInner label params pf = some wire)
    (hcap : maxBodyBytes.all (fun cap => decide (wire.http.body.length ≤ cap)) = true) :
    extractAny codec bodyHash maxBodyBytes label wire = some (rInner, params, pf) := by
  have he := extractBody_wrapBody codec bodyHash maxBodyBytes hw hcap
  unfold wrapBody at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  simp [extractAny, extractSigned, List.lookup, h.1, he]

/-- Every inner request reconstructed by `extractBody` is `BodyWellFormed`. -/
theorem bodyWellFormed_of_extractBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {label : String}
    {wire : WireRequest Origin D Proof} {rInner : HttpRequest Origin D}
    {params : SignatureParams} {pf : Proof}
    (h : extractBody codec bodyHash maxBodyBytes label wire = some (rInner, params, pf)) :
    rInner.BodyWellFormed bodyHash := by
  unfold extractBody at h
  split_ifs at h
  cases hdec : codec.decode wire.http.body with
  | none => simp [hdec] at h
  | some env =>
    simp only [hdec] at h
    split_ifs at h
    cases hsi : wire.sigInputs.lookup label <;> cases hbs : env.signatures.lookup label <;>
      simp only [hsi, hbs, reduceCtorEq] at h
    split_ifs at h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Option.some.inj h)
    unfold reconstructInner HttpRequest.BodyWellFormed
    cases env.contentType <;> cases env.payload <;> simp

/-- **Downgrade rejection (body → header).** `extractHeader` rejects any label whose
`Signature-Input` declares `;body`, even when a proof is placed in the `Signature` header. -/
theorem extractHeader_rejects_body_params {label : String} {wire : WireRequest Origin D Proof}
    {params : SignatureParams} (hl : wire.sigInputs.lookup label = some params)
    (hb : params.carrier = .body) : extractHeader label wire = none := by
  unfold extractHeader
  split_ifs
  · cases hs : wire.headerSigs.lookup label <;> simp [hl, hb]
  · rfl

/-- **Downgrade rejection (header → body).** `extractBody` rejects any label whose
`Signature-Input` declares `.header`, even when a proof is placed inside a canonical envelope. -/
theorem extractBody_rejects_header_params [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {label : String}
    {wire : WireRequest Origin D Proof} {params : SignatureParams}
    (hl : wire.sigInputs.lookup label = some params) (hh : params.carrier = .header) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  unfold extractBody
  split_ifs
  · cases hdec : codec.decode wire.http.body with
    | none => rfl
    | some env =>
      dsimp only
      split_ifs
      · cases hbs : env.signatures.lookup label <;> simp [hl, hh]
      · rfl
  · rfl

/-- `extractBody` rejects every header-carried request built by `wrapHeader`. -/
theorem extractBody_rejects_wrapHeader [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) {rInner : HttpRequest Origin D}
    {label : String} {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapHeader rInner label params pf = some wire) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  unfold wrapHeader at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  exact extractBody_rejects_header_params codec bodyHash maxBodyBytes (by simp [List.lookup]) h.1

/-- `extractHeader` rejects every body-carried request built by `wrapBody`. -/
theorem extractHeader_rejects_wrapBody [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) {rInner : HttpRequest Origin D} {label : String}
    {params : SignatureParams} {pf : Proof} {wire : WireRequest Origin D Proof}
    (hw : wrapBody codec bodyHash rInner label params pf = some wire) :
    extractHeader label wire = none := by
  unfold wrapBody at hw
  split_ifs at hw with h
  obtain rfl := Option.some.inj hw
  exact extractHeader_rejects_body_params (by simp [List.lookup]) h.1

/-- **Dual-carrier rejection.** `extractBody` rejects any request in which some label appears in
both the `Signature` header and the CBOR envelope's `signatures` map. -/
theorem extractBody_rejects_dual_carrier [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) (label : String)
    {wire : WireRequest Origin D Proof} {env : SignedBodyEnvelope Proof} {lbl : String}
    (hdec : codec.decode wire.http.body = some env)
    (hinH : (wire.headerSigs.lookup lbl).isSome = true)
    (hinB : (env.signatures.lookup lbl).isSome = true) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  have hbad : labelBijectionOk wire.sigInputs wire.headerSigs env.signatures = false := by
    rw [Bool.eq_false_iff]
    intro hok
    obtain ⟨⟨hsiAll, -⟩, hbsAll⟩ := by
      simpa only [labelBijectionOk, Bool.and_eq_true] using hok
    obtain ⟨pf, hpf⟩ := Option.isSome_iff_exists.mp hinB
    have hb := List.all_eq_true.mp hbsAll (lbl, pf) (mem_of_lookup_eq_some hpf)
    cases hl : wire.sigInputs.lookup lbl with
    | none => simp [hl] at hb
    | some p =>
      have hall := List.all_eq_true.mp hsiAll (lbl, p) (mem_of_lookup_eq_some hl)
      cases hc : p.carrier <;> simp [hc, hinH, hinB] at hall
  unfold extractBody
  split_ifs
  · simp [hdec, hbad]
  · rfl

/-- **Unlisted body-label rejection.** `extractBody` rejects any envelope containing a signature
label that is not declared in `Signature-Input` with `carrier = .body`. -/
theorem extractBody_rejects_unlisted_body_label [DecidableEq D]
    (codec : DeterministicEnvelopeCodec Proof) (bodyHash : OctetString → D)
    (maxBodyBytes : Option ℕ) (label : String) {wire : WireRequest Origin D Proof}
    {env : SignedBodyEnvelope Proof} {lbl : String} {pf : Proof}
    (hdec : codec.decode wire.http.body = some env) (hmem : (lbl, pf) ∈ env.signatures)
    (hnot : ∀ p, wire.sigInputs.lookup lbl = some p → p.carrier ≠ .body) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  have hbad : labelBijectionOk wire.sigInputs wire.headerSigs env.signatures = false := by
    rw [Bool.eq_false_iff]
    intro hok
    have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hok).2 (lbl, pf) hmem
    cases hl : wire.sigInputs.lookup lbl with
    | none => simp [hl] at hall
    | some p => simp [hl, hnot p hl] at hall
  unfold extractBody
  split_ifs
  · simp [hdec, hbad]
  · rfl

/-- **Non-canonical envelope rejection.** `extractBody` rejects any wire body rejected by the
strict deterministic codec. -/
theorem extractBody_rejects_noncanonical [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) (label : String)
    {wire : WireRequest Origin D Proof} (hdec : codec.decode wire.http.body = none) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  unfold extractBody
  split_ifs <;> simp [hdec]

/-- **Wire `Content-Digest` mismatch rejection.** `extractBody` rejects any wire request whose
present `Content-Digest` header disagrees with `bodyHash wire.http.body`. -/
theorem extractBody_rejects_wire_digest_mismatch [DecidableEq D]
    (codec : DeterministicEnvelopeCodec Proof) (bodyHash : OctetString → D)
    (maxBodyBytes : Option ℕ) (label : String) {wire : WireRequest Origin D Proof} {d : D}
    (hcd : wire.http.contentDigest = some d) (hne : d ≠ bodyHash wire.http.body) :
    extractBody codec bodyHash maxBodyBytes label wire = none := by
  simp [extractBody, hcd, hne]

/-- **Oversized-body rejection.** `extractBody` rejects any wire body exceeding `cap`. -/
theorem extractBody_rejects_oversized [DecidableEq D] (codec : DeterministicEnvelopeCodec Proof)
    (bodyHash : OctetString → D) (cap : ℕ) (label : String)
    {wire : WireRequest Origin D Proof} (hlt : cap < wire.http.body.length) :
    extractBody codec bodyHash (some cap) label wire = none := by
  simp [extractBody, Nat.not_le.mpr hlt]

end Transport

/-! ### RFC 9421 Section 2.5 text formatting and canonical bit-string encoding -/

section Formatting

/-- Escape `\` and `"` inside an RFC 8941 / RFC 9651 Section 3.3.3 `sf-string`. Does not reject
characters outside printable ASCII (`0x20`–`0x7E`). -/
def escapeSfString (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    if c == '\\' || c == '"' then ['\\', c] else [c]

/-- Serialize a `ComponentId` as an RFC 9421 quoted component identifier, escaping `\` and `"` in
`ComponentId.header` via `escapeSfString` (the identity on valid lowercase `tchar+` names). -/
def ComponentId.serialize : ComponentId → String
  | .method => "\"@method\""
  | .authority => "\"@authority\""
  | .targetUri => "\"@target-uri\""
  | .contentType => "\"content-type\""
  | .contentDigest => "\"content-digest\""
  | .header name => "\"" ++ escapeSfString name ++ "\""

/-- Serialize `SignatureParams` as a fixed-order, mandatory-field RFC 9421 Section 2.3 inner list,
escaping `\` and `"` in `alg`, `keyid`, `tag`, and `nonce` via `escapeSfString` (RFC 8941 Section
3.3.3), emitting `;tag` before `;nonce`, and appending `;body` iff `carrier = .body`. Unlike full
RFC 9421 Section 2.3, `created`, `expires`, `alg`, `keyid`, and `tag` are always emitted in this
fixed order (not preserving incoming `Signature-Input` order), timestamps are unbounded `ℕ` (not
15-digit signed `sf-integer`s), and `body=?0` / non-boolean `body=` are not modeled. -/
def SignatureParams.serialize (p : SignatureParams) : String :=
  "(" ++ String.intercalate " " (p.components.map ComponentId.serialize) ++ ")" ++
    ";created=" ++ toString p.created ++
    ";expires=" ++ toString p.expires ++
    ";alg=\"" ++ escapeSfString p.alg ++ "\"" ++
    ";keyid=\"" ++ escapeSfString p.keyid ++ "\"" ++
    ";tag=\"" ++ escapeSfString p.tag ++ "\"" ++
    (match p.nonce with | none => "" | some n => ";nonce=\"" ++ escapeSfString n ++ "\"") ++
    (match p.carrier with | .header => "" | .body => ";body")

/-- Render a `SignatureBase String String` in RFC 9421 Section 2.5 line format (no trailing
newline), using the fixed-order `SignatureParams.serialize`. Expects `Origin` to be a schemeless
`host[:port]` authority (RFC 9421 Section 2.2.3). Does not reject CR/LF in rendered values or
non-printable-ASCII `sf-string` characters, and erases `ComponentValue` tags (`.text`, `.origin`,
`.digest`), so it is not globally injective; see `SignatureBase.formatRfc9421_inj_on_valid` for
injectivity on `SignatureBase.ValidRfc9421`. -/
def SignatureBase.formatRfc9421 (sb : SignatureBase String String) : String :=
  let renderVal : ComponentValue String String → String
    | .text v => v
    | .origin v => v
    | .digest v => v
  let compLines := sb.lines.map fun cv => cv.1.serialize ++ ": " ++ renderVal cv.2
  String.intercalate "\n" (compLines ++ ["\"@signature-params\": " ++ sb.params.serialize])

/-- The last character of the fixed-order `SignatureParams.serialize` output is `'"'` for `.header`
and `'y'` for `.body`, so `serialize` assigns distinct strings to `.header` and `.body` parameters.
(Because `escapeSfString` escapes `\` and `"`, string-valued parameters cannot close a quoted
`sf-string` to inject `;body`; `body=?0`, non-boolean `body=`, and arbitrary incoming parameter
orders are outside this serializer.) -/
theorem SignatureParams.serialize_carrier_ne {p₀ p₁ : SignatureParams}
    (h : p₀.carrier ≠ p₁.carrier) : p₀.serialize ≠ p₁.serialize := by
  have hget (s t : String) (c : Char) (ht : t.toList.getLast? = some c) :
      (s ++ t).toList.getLast? = some c := by
    have hne : t.toList ≠ [] := fun hnil => by simp [hnil] at ht
    rw [String.toList_append, List.getLast?_append_of_ne_nil _ hne, ht]
  have hchar (p : SignatureParams) :
      p.serialize.toList.getLast? =
        some (match p.carrier with | .header => '"' | .body => 'y') := by
    cases hc : p.carrier with
    | body =>
      simp only [SignatureParams.serialize, hc]
      exact hget _ ";body" 'y' (by decide)
    | header =>
      cases hn : p.nonce with
      | none =>
        simp only [SignatureParams.serialize, hc, hn, String.append_empty]
        exact hget _ "\"" '"' (by decide)
      | some n =>
        simp only [SignatureParams.serialize, hc, hn, String.append_empty, ← String.append_assoc]
        exact hget _ "\"" '"' (by decide)
  intro heq
  have hlast := (hchar p₀).symm.trans ((congrArg (fun s : String => s.toList.getLast?) heq).trans
    (hchar p₁))
  cases hc₀ : p₀.carrier <;> cases hc₁ : p₁.carrier <;>
    simp [hc₀, hc₁] at hlast h

/-! #### Validity and injectivity of `SignatureBase.formatRfc9421` -/

/-- Whether every character of `s` is printable ASCII (`0x20..0x7E`), matching RFC 8941 Section
3.3.3 `sf-string` characters (and a strict subset of RFC 9110 field-value text, excluding CR, LF,
and other control characters). -/
def PrintableAscii (s : String) : Prop :=
  ∀ c ∈ s.toList, 0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7E

/-- Decidability of `PrintableAscii`. -/
instance instDecidablePrintableAscii (s : String) : Decidable (PrintableAscii s) :=
  List.decidableBAll (fun c : Char => 0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7E) s.toList

/-- Every `PrintableAscii` string is free of LF (`'\n'`, `0x0A`). -/
theorem PrintableAscii.not_mem_lf {s : String} (h : PrintableAscii s) : '\n' ∉ s.toList := by
  intro hm
  have hle := (h '\n' hm).1
  exact absurd hle (by decide)

/-- Every `PrintableAscii` string is free of CR (`'\r'`, `0x0D`). -/
theorem PrintableAscii.not_mem_cr {s : String} (h : PrintableAscii s) : '\r' ∉ s.toList := by
  intro hm
  have hle := (h '\r' hm).1
  exact absurd hle (by decide)

/-- Validity of a `ComponentId` for RFC 9421 text serialization: `.header name` must satisfy
`isReservedHeader name = false` (non-empty lowercase RFC 9110 `tchar+`, excluding `@`-prefixed
derived components and the four reserved headers). -/
def ComponentId.Valid : ComponentId → Prop
  | .header name => isReservedHeader name = false
  | _ => True

/-- Decidability of `ComponentId.Valid`. -/
instance instDecidableComponentIdValid (c : ComponentId) : Decidable c.Valid :=
  match c with
  | .method | .authority | .targetUri | .contentType | .contentDigest => isTrue trivial
  | .header name => inferInstanceAs (Decidable (isReservedHeader name = false))

/-- Render a `ComponentValue String String` to its underlying text (erasing the constructor tag),
matching the local helper inside `SignatureBase.formatRfc9421`. -/
def ComponentValue.renderText : ComponentValue String String → String
  | .text v => v
  | .origin v => v
  | .digest v => v

/-- The `sigBase`-consistent constructor-tag invariant tying a `ComponentValue` to its
`ComponentId`: `.authority` carries `.origin`, `.contentDigest` carries `.digest`, and all other
components carry `.text`. -/
def ComponentValue.MatchesId {Origin D : Type} (c : ComponentId)
    (v : ComponentValue Origin D) : Prop :=
  match c with
  | .authority => ∃ x, v = .origin x
  | .contentDigest => ∃ x, v = .digest x
  | .method | .targetUri | .contentType | .header _ => ∃ x, v = .text x

/-- Decidability of `ComponentValue.MatchesId`. -/
instance instDecidableComponentValueMatchesId {Origin D : Type} (c : ComponentId)
    (v : ComponentValue Origin D) : Decidable (ComponentValue.MatchesId c v) :=
  match c, v with
  | .authority, .origin x => isTrue ⟨x, rfl⟩
  | .authority, .text _ => isFalse fun ⟨_, h⟩ => by cases h
  | .authority, .digest _ => isFalse fun ⟨_, h⟩ => by cases h
  | .contentDigest, .digest x => isTrue ⟨x, rfl⟩
  | .contentDigest, .text _ => isFalse fun ⟨_, h⟩ => by cases h
  | .contentDigest, .origin _ => isFalse fun ⟨_, h⟩ => by cases h
  | .method, .text x => isTrue ⟨x, rfl⟩
  | .method, .origin _ => isFalse fun ⟨_, h⟩ => by cases h
  | .method, .digest _ => isFalse fun ⟨_, h⟩ => by cases h
  | .targetUri, .text x => isTrue ⟨x, rfl⟩
  | .targetUri, .origin _ => isFalse fun ⟨_, h⟩ => by cases h
  | .targetUri, .digest _ => isFalse fun ⟨_, h⟩ => by cases h
  | .contentType, .text x => isTrue ⟨x, rfl⟩
  | .contentType, .origin _ => isFalse fun ⟨_, h⟩ => by cases h
  | .contentType, .digest _ => isFalse fun ⟨_, h⟩ => by cases h
  | .header _, .text x => isTrue ⟨x, rfl⟩
  | .header _, .origin _ => isFalse fun ⟨_, h⟩ => by cases h
  | .header _, .digest _ => isFalse fun ⟨_, h⟩ => by cases h

/-- Two `ComponentValue String String`s matching the same `ComponentId` are equal whenever their
rendered texts agree. -/
theorem ComponentValue.renderText_inj_of_matchesId {c : ComponentId}
    {v₀ v₁ : ComponentValue String String}
    (h₀ : ComponentValue.MatchesId c v₀) (h₁ : ComponentValue.MatchesId c v₁)
    (h : v₀.renderText = v₁.renderText) : v₀ = v₁ := by
  cases c <;>
    · obtain ⟨x₀, rfl⟩ := h₀
      obtain ⟨x₁, rfl⟩ := h₁
      simp only [ComponentValue.renderText] at h
      subst h
      rfl

/-- All string-valued parameters of `SignatureParams` (`alg`, `keyid`, `tag`, and any `some n` in
`nonce`) are free of LF (`'\n'`). -/
def SignatureParams.LfFreeStrings (p : SignatureParams) : Prop :=
  '\n' ∉ p.alg.toList ∧ '\n' ∉ p.keyid.toList ∧ '\n' ∉ p.tag.toList ∧
    ∀ n ∈ p.nonce, '\n' ∉ n.toList

/-- Decidability of `SignatureParams.LfFreeStrings`. -/
instance instDecidableSignatureParamsLfFreeStrings (p : SignatureParams) :
    Decidable p.LfFreeStrings :=
  have : Decidable (∀ n ∈ p.nonce, '\n' ∉ n.toList) :=
    match p.nonce with
    | none => isTrue fun _ h => by cases h
    | some n =>
      if hn : '\n' ∉ n.toList then
        isTrue fun _ h => by cases Option.mem_def.mp h; exact hn
      else
        isFalse fun h => hn (h n (Option.mem_def.mpr rfl))
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- All string-valued parameters of `SignatureParams` are RFC 8941 Section 3.3.3 printable ASCII
(`0x20..0x7E`). -/
def SignatureParams.PrintableAsciiStrings (p : SignatureParams) : Prop :=
  PrintableAscii p.alg ∧ PrintableAscii p.keyid ∧ PrintableAscii p.tag ∧
    ∀ n ∈ p.nonce, PrintableAscii n

/-- Decidability of `SignatureParams.PrintableAsciiStrings`. -/
instance instDecidableSignatureParamsPrintableAsciiStrings (p : SignatureParams) :
    Decidable p.PrintableAsciiStrings :=
  have : Decidable (∀ n ∈ p.nonce, PrintableAscii n) :=
    match p.nonce with
    | none => isTrue fun _ h => by cases h
    | some n =>
      if hn : PrintableAscii n then
        isTrue fun _ h => by cases Option.mem_def.mp h; exact hn
      else
        isFalse fun h => hn (h n (Option.mem_def.mpr rfl))
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- RFC 8941 printable-ASCII signature parameters are LF-free. -/
theorem SignatureParams.PrintableAsciiStrings.lfFreeStrings {p : SignatureParams}
    (h : p.PrintableAsciiStrings) : p.LfFreeStrings :=
  ⟨h.1.not_mem_lf, h.2.1.not_mem_lf, h.2.2.1.not_mem_lf, fun n hn => (h.2.2.2 n hn).not_mem_lf⟩

/-- Validity of `SignatureParams` for RFC 9421 text serialization: every covered component
identifier satisfies `ComponentId.Valid` and every string-valued parameter is LF-free. -/
def SignatureParams.ValidRfc9421 (p : SignatureParams) : Prop :=
  (∀ c ∈ p.components, c.Valid) ∧ p.LfFreeStrings

/-- Decidability of `SignatureParams.ValidRfc9421`. -/
instance instDecidableSignatureParamsValidRfc9421 (p : SignatureParams) :
    Decidable p.ValidRfc9421 :=
  inferInstanceAs (Decidable ((∀ c ∈ p.components, c.Valid) ∧ p.LfFreeStrings))

/-- Every textual component value of an `HttpRequest String String` is free of LF (`'\n'`). -/
def HttpRequest.LfFreeValues (req : HttpRequest String String) : Prop :=
  '\n' ∉ req.method.toList ∧ '\n' ∉ req.origin.toList ∧ '\n' ∉ req.targetUri.toList ∧
    (∀ ct ∈ req.contentType, '\n' ∉ ct.toList) ∧
    (∀ cd ∈ req.contentDigest, '\n' ∉ cd.toList) ∧
    ∀ h ∈ req.headers, '\n' ∉ h.2.toList

/-- Decidability of `HttpRequest.LfFreeValues`. -/
instance instDecidableHttpRequestLfFreeValues (req : HttpRequest String String) :
    Decidable req.LfFreeValues :=
  have : Decidable (∀ ct ∈ req.contentType, '\n' ∉ ct.toList) :=
    match req.contentType with
    | none => isTrue fun _ h => by cases h
    | some s =>
      if hs : '\n' ∉ s.toList then isTrue fun _ h => by cases Option.mem_def.mp h; exact hs
      else isFalse fun h => hs (h s (Option.mem_def.mpr rfl))
  have : Decidable (∀ cd ∈ req.contentDigest, '\n' ∉ cd.toList) :=
    match req.contentDigest with
    | none => isTrue fun _ h => by cases h
    | some s =>
      if hs : '\n' ∉ s.toList then isTrue fun _ h => by cases Option.mem_def.mp h; exact hs
      else isFalse fun h => hs (h s (Option.mem_def.mpr rfl))
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ h ∈ req.headers, _))

/-- Every textual component value of an `HttpRequest String String` is printable ASCII
(`0x20..0x7E`). -/
def HttpRequest.PrintableAsciiValues (req : HttpRequest String String) : Prop :=
  PrintableAscii req.method ∧ PrintableAscii req.origin ∧ PrintableAscii req.targetUri ∧
    (∀ ct ∈ req.contentType, PrintableAscii ct) ∧
    (∀ cd ∈ req.contentDigest, PrintableAscii cd) ∧
    ∀ h ∈ req.headers, PrintableAscii h.2

/-- Decidability of `HttpRequest.PrintableAsciiValues`. -/
instance instDecidableHttpRequestPrintableAsciiValues (req : HttpRequest String String) :
    Decidable req.PrintableAsciiValues :=
  have : Decidable (∀ ct ∈ req.contentType, PrintableAscii ct) :=
    match req.contentType with
    | none => isTrue fun _ h => by cases h
    | some s =>
      if hs : PrintableAscii s then isTrue fun _ h => by cases Option.mem_def.mp h; exact hs
      else isFalse fun h => hs (h s (Option.mem_def.mpr rfl))
  have : Decidable (∀ cd ∈ req.contentDigest, PrintableAscii cd) :=
    match req.contentDigest with
    | none => isTrue fun _ h => by cases h
    | some s =>
      if hs : PrintableAscii s then isTrue fun _ h => by cases Option.mem_def.mp h; exact hs
      else isFalse fun h => hs (h s (Option.mem_def.mpr rfl))
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ h ∈ req.headers, _))

/-- Printable-ASCII HTTP request component values are LF-free. -/
theorem HttpRequest.PrintableAsciiValues.lfFreeValues {req : HttpRequest String String}
    (h : req.PrintableAsciiValues) : req.LfFreeValues :=
  ⟨h.1.not_mem_lf, h.2.1.not_mem_lf, h.2.2.1.not_mem_lf,
    fun ct hct => (h.2.2.2.1 ct hct).not_mem_lf,
    fun cd hcd => (h.2.2.2.2.1 cd hcd).not_mem_lf,
    fun kv hkv => (h.2.2.2.2.2 kv hkv).not_mem_lf⟩

/-- Explicit, decidable validity predicate for `SignatureBase.formatRfc9421` injectivity:
1. every `(c, v) ∈ sb.lines` has `c.Valid` (non-reserved lowercase RFC 9110 `tchar+` header names),
   `ComponentValue.MatchesId c v` (the `sigBase` constructor-tag invariant), and an LF-free rendered
   value (`'\n' ∉ v.renderText.toList`);
2. every `c ∈ sb.params.components` satisfies `c.Valid`; and
3. every string-valued parameter in `sb.params` (`alg`, `keyid`, `tag`, and any `some n` in `nonce`)
   is LF-free.

Duplicate-freeness (`Nodup`) and `sb.lines.map Prod.fst = sb.params.components` (enforced by
`sigBase`) are not required for `formatRfc9421` injectivity, nor is CR-freeness (real RFC 9110 /
RFC 9421 / RFC 8941 profiles additionally forbid CR and non-printable ASCII; see `PrintableAscii`).
-/
def SignatureBase.ValidRfc9421 (sb : SignatureBase String String) : Prop :=
  (∀ cv ∈ sb.lines, cv.1.Valid ∧ ComponentValue.MatchesId cv.1 cv.2 ∧
      '\n' ∉ cv.2.renderText.toList) ∧
    sb.params.ValidRfc9421

/-- Decidability of `SignatureBase.ValidRfc9421`. -/
instance instDecidableSignatureBaseValidRfc9421 (sb : SignatureBase String String) :
    Decidable sb.ValidRfc9421 :=
  inferInstanceAs (Decidable ((∀ cv ∈ sb.lines, _) ∧ sb.params.ValidRfc9421))

private theorem resolveLine_valid {req : HttpRequest String String} (hreq : req.LfFreeValues)
    {c : ComponentId} {cv : ComponentId × ComponentValue String String}
    (h : resolveLine req c = some cv) :
    c.Valid ∧ cv.1.Valid ∧ ComponentValue.MatchesId cv.1 cv.2 ∧
      '\n' ∉ cv.2.renderText.toList := by
  simp only [resolveLine, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨hm, ho, hu, hct, hcd, hhd⟩ := hreq
  cases c with
  | method =>
    simp only [resolveComponent, Option.some.injEq] at hv
    subst hv
    exact ⟨trivial, trivial, ⟨_, rfl⟩, hm⟩
  | authority =>
    simp only [resolveComponent, Option.some.injEq] at hv
    subst hv
    exact ⟨trivial, trivial, ⟨_, rfl⟩, ho⟩
  | targetUri =>
    simp only [resolveComponent, Option.some.injEq] at hv
    subst hv
    exact ⟨trivial, trivial, ⟨_, rfl⟩, hu⟩
  | contentType =>
    simp only [resolveComponent, Option.map_eq_some_iff] at hv
    obtain ⟨ct, hct', rfl⟩ := hv
    exact ⟨trivial, trivial, ⟨_, rfl⟩, hct ct (Option.mem_def.mpr hct')⟩
  | contentDigest =>
    simp only [resolveComponent, Option.map_eq_some_iff] at hv
    obtain ⟨cd, hcd', rfl⟩ := hv
    exact ⟨trivial, trivial, ⟨_, rfl⟩, hcd cd (Option.mem_def.mpr hcd')⟩
  | header name =>
    simp only [resolveComponent] at hv
    split_ifs at hv with hres
    have hresf : isReservedHeader name = false := Bool.eq_false_iff.mpr hres
    simp only [Option.map_eq_some_iff] at hv
    obtain ⟨val, hlk, rfl⟩ := hv
    exact ⟨hresf, hresf, ⟨_, rfl⟩, hhd (name, val) (mem_of_lookup_eq_some hlk)⟩

private theorem mapM_resolveLine_valid {req : HttpRequest String String} (hreq : req.LfFreeValues) :
    ∀ {cs : List ComponentId} {lines : List (ComponentId × ComponentValue String String)},
      cs.mapM (resolveLine req) = some lines →
      (∀ c ∈ cs, c.Valid) ∧
        ∀ cv ∈ lines, cv.1.Valid ∧ ComponentValue.MatchesId cv.1 cv.2 ∧
          '\n' ∉ cv.2.renderText.toList
  | [], lines, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hc => (by cases hc), fun _ hcv => (by cases hcv)⟩
  | c :: cs, lines, h => by
    simp only [List.mapM_cons, Option.pure_def] at h
    cases hl : resolveLine req c with
    | none => simp [hl] at h
    | some cv =>
      cases hls : cs.mapM (resolveLine req) with
      | none => simp [hl, hls] at h
      | some rest =>
        rw [hl, hls] at h
        obtain rfl := Option.some.inj h
        obtain ⟨hcv, hline⟩ := resolveLine_valid hreq hl
        obtain ⟨hcs, hrest⟩ := mapM_resolveLine_valid hreq hls
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hcv
          · exact hcs x hx
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hline
          · exact hrest y hy

/-- **Every `sigBase` output on LF-free inputs satisfies `ValidRfc9421`.** Non-reserved header-name
validity of `params.components` and `sb.lines` (and the `ComponentValue.MatchesId` tag invariant)
are already enforced by `sigBase` via `resolveComponent`. -/
theorem sigBase_validRfc9421 {req : HttpRequest String String} {params : SignatureParams}
    {sb : SignatureBase String String} (hsb : sigBase req params = some sb)
    (hreq : req.LfFreeValues) (hparams : params.LfFreeStrings) : sb.ValidRfc9421 := by
  obtain ⟨-, hp, hmap⟩ := sigBase_eq_some_iff.mp hsb
  obtain ⟨hcs, hlines⟩ := mapM_resolveLine_valid hreq hmap
  exact ⟨hlines, hp ▸ hcs, hp ▸ hparams⟩

/-- Corollary of `sigBase_validRfc9421` for RFC 9110 / RFC 8941 printable-ASCII (`0x20..0x7E`)
request values and signature parameters. -/
theorem sigBase_validRfc9421_of_printableAscii {req : HttpRequest String String}
    {params : SignatureParams} {sb : SignatureBase String String}
    (hsb : sigBase req params = some sb)
    (hreq : req.PrintableAsciiValues) (hparams : params.PrintableAsciiStrings) :
    sb.ValidRfc9421 :=
  sigBase_validRfc9421 hsb hreq.lfFreeValues hparams.lfFreeStrings

private def escChars (cs : List Char) : List Char :=
  cs.flatMap fun c => if c == '\\' || c == '"' then ['\\', c] else [c]

private theorem toList_escapeSfString (s : String) :
    (escapeSfString s).toList = escChars s.toList := by
  simp [escapeSfString, escChars]

private theorem lf_not_mem_escapeSfString {s : String} (h : '\n' ∉ s.toList) :
    '\n' ∉ (escapeSfString s).toList := by
  rw [toList_escapeSfString, escChars, List.mem_flatMap]
  rintro ⟨c, hc, hmem⟩
  split_ifs at hmem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · exact absurd heq (by decide)
    · exact h (heq ▸ hc)
  · simp only [List.mem_singleton] at hmem
    exact h (hmem ▸ hc)

private theorem escChars_append_quote_inj :
    ∀ {xs ys r₀ r₁ : List Char},
      escChars xs ++ '"' :: r₀ = escChars ys ++ '"' :: r₁ → xs = ys ∧ r₀ = r₁
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: ys, _, _, h => by
    simp only [escChars, List.flatMap_nil, List.nil_append, List.flatMap_cons] at h
    split_ifs at h with hy
    · exact absurd (List.cons.inj h).1 (by decide)
    · have hyq : y = '"' := (List.cons.inj h).1.symm
      simp [hyq] at hy
  | x :: xs, [], _, _, h => by
    simp only [escChars, List.flatMap_nil, List.nil_append, List.flatMap_cons] at h
    split_ifs at h with hx
    · exact absurd (List.cons.inj h).1 (by decide)
    · have hxq : x = '"' := (List.cons.inj h).1
      simp [hxq] at hx
  | x :: xs, y :: ys, _, _, h => by
    simp only [escChars, List.flatMap_cons] at h
    split_ifs at h with hx hy hy
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := escChars_append_quote_inj htail
      exact ⟨rfl, rfl⟩
    · have hys : y = '\\' := (List.cons.inj h).1.symm
      simp [hys] at hy
    · have hxs : x = '\\' := (List.cons.inj h).1
      simp [hxs] at hx
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := escChars_append_quote_inj htail
      exact ⟨rfl, rfl⟩

/-- **Prefix-freeness of quoted `escapeSfString` (globally on all Lean `String`s).** Because `\` and
`"` are both backslash-escaped, a closing `"` uniquely terminates `escapeSfString s` and separates
`s` from any trailing string `t`. -/
theorem escapeSfString_append_quote_inj {s₀ s₁ t₀ t₁ : String}
    (h : escapeSfString s₀ ++ "\"" ++ t₀ = escapeSfString s₁ ++ "\"" ++ t₁) :
    s₀ = s₁ ∧ t₀ = t₁ := by
  have hl := congrArg String.toList h
  have hq : "\"".toList = ['"'] := by decide
  simp only [String.toList_append, toList_escapeSfString, hq, List.append_assoc,
    List.cons_append, List.nil_append] at hl
  obtain ⟨hs, ht⟩ := escChars_append_quote_inj hl
  exact ⟨String.toList_inj.mp hs, String.toList_inj.mp ht⟩

private theorem append_sep_inj {sep : Char} :
    ∀ {a₀ a₁ r₀ r₁ : List Char},
      sep ∉ a₀ → sep ∉ a₁ → a₀ ++ sep :: r₀ = a₁ ++ sep :: r₁ → a₀ = a₁ ∧ r₀ = r₁
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, _, h₁, h =>
    absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) h₁
  | _ :: _, [], _, _, h₀, _, h =>
    absurd ((List.cons.inj h).1.symm ▸ List.mem_cons_self) h₀
  | x :: xs, y :: ys, _, _, h₀, h₁, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, htail⟩ := h
    obtain ⟨rfl, rfl⟩ := append_sep_inj
      (fun hm => h₀ (List.mem_cons_of_mem _ hm))
      (fun hm => h₁ (List.mem_cons_of_mem _ hm)) htail
    exact ⟨rfl, rfl⟩

private def ComponentId.rawName : ComponentId → String
  | .method => "@method"
  | .authority => "@authority"
  | .targetUri => "@target-uri"
  | .contentType => "content-type"
  | .contentDigest => "content-digest"
  | .header name => name

private theorem ComponentId.serialize_eq_quoted (c : ComponentId) :
    c.serialize = "\"" ++ escapeSfString c.rawName ++ "\"" := by
  cases c <;> rfl

private theorem ComponentId.toList_serialize (c : ComponentId) :
    c.serialize.toList = '"' :: (escChars c.rawName.toList ++ ['"']) := by
  have hq : "\"".toList = ['"'] := by decide
  rw [c.serialize_eq_quoted]
  simp only [String.toList_append, toList_escapeSfString, hq, List.cons_append, List.nil_append]

private theorem ComponentId.rawName_inj_on_valid {c₀ c₁ : ComponentId}
    (h₀ : c₀.Valid) (h₁ : c₁.Valid) (h : c₀.rawName = c₁.rawName) : c₀ = c₁ := by
  cases c₀ <;> cases c₁ <;> simp only [ComponentId.rawName] at h
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | (subst h; exact absurd h₀ (by decide))
    | (subst h; exact absurd h₁ (by decide))
    | exact congrArg ComponentId.header h

private theorem ComponentId.serialize_toList_append_inj {c₀ c₁ : ComponentId}
    {r₀ r₁ : List Char} (h₀ : c₀.Valid) (h₁ : c₁.Valid)
    (h : c₀.serialize.toList ++ r₀ = c₁.serialize.toList ++ r₁) :
    c₀ = c₁ ∧ r₀ = r₁ := by
  simp only [ComponentId.toList_serialize, List.cons_append, List.append_assoc,
    List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨hn, hr⟩ := escChars_append_quote_inj h
  exact ⟨ComponentId.rawName_inj_on_valid h₀ h₁ (String.toList_inj.mp hn), hr⟩

/-- **`ComponentId.serialize` is injective on valid component identifiers.** -/
theorem ComponentId.serialize_inj_on_valid {c₀ c₁ : ComponentId}
    (h₀ : c₀.Valid) (h₁ : c₁.Valid) (h : c₀.serialize = c₁.serialize) : c₀ = c₁ := by
  have hl : c₀.serialize.toList ++ [] = c₁.serialize.toList ++ [] := by
    simp [h]
  exact (ComponentId.serialize_toList_append_inj h₀ h₁ hl).1

private theorem ComponentId.lf_not_mem_serialize {c : ComponentId} (hc : c.Valid) :
    '\n' ∉ c.serialize.toList := by
  cases c with
  | method | authority | targetUri | contentType | contentDigest => decide
  | header name =>
    have hvalid : isValidHeaderName name = true := by
      simp only [ComponentId.Valid, isReservedHeader, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hc
      exact hc.1.1.1.1
    have hall : ∀ ch ∈ name.toList, isLowerTchar ch = true := by
      simp only [isValidHeaderName, Bool.and_eq_true, List.all_eq_true] at hvalid
      exact hvalid.2
    have hnlf : '\n' ∉ name.toList := fun hm =>
      absurd (hall '\n' hm) (by decide)
    have hq : '\n' ∉ "\"".toList := by decide
    simp only [ComponentId.serialize, String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hq, lf_not_mem_escapeSfString hnlf⟩, hq⟩

private theorem lf_not_mem_intercalate_space :
    ∀ {ls : List String}, (∀ s ∈ ls, '\n' ∉ s.toList) →
      '\n' ∉ (String.intercalate " " ls).toList
  | [], _ => by simp [String.intercalate_nil]
  | [s], h => by
    rw [String.intercalate_singleton]
    exact h s List.mem_cons_self
  | s :: t :: rest, h => by
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append,
      List.mem_append, List.mem_append, not_or, not_or]
    exact ⟨⟨h s List.mem_cons_self, by decide⟩,
      lf_not_mem_intercalate_space fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem intercalate_components_append_rparen_inj :
    ∀ {cs₀ cs₁ : List ComponentId} {r₀ r₁ : List Char},
      (∀ c ∈ cs₀, c.Valid) → (∀ c ∈ cs₁, c.Valid) →
      (String.intercalate " " (cs₀.map ComponentId.serialize)).toList ++ ')' :: r₀ =
        (String.intercalate " " (cs₁.map ComponentId.serialize)).toList ++ ')' :: r₁ →
      cs₀ = cs₁ ∧ r₀ = r₁
  | [], [], _, _, _, _, h => by
    simp only [List.map_nil, String.intercalate_nil, String.toList_empty, List.nil_append,
      List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], [c₁], _, _, _, _, h => by
    simp only [List.map_nil, List.map_cons, String.intercalate_nil, String.intercalate_singleton,
      String.toList_empty, List.nil_append, ComponentId.toList_serialize, List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | [], c₁ :: c₁' :: rest₁, _, _, _, _, h => by
    simp only [List.map_nil, List.map_cons, String.intercalate_nil, String.intercalate_cons_cons,
      String.toList_empty, String.toList_append, List.nil_append, ComponentId.toList_serialize,
      List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | [c₀], [], _, _, _, _, h => by
    simp only [List.map_nil, List.map_cons, String.intercalate_nil, String.intercalate_singleton,
      String.toList_empty, List.nil_append, ComponentId.toList_serialize, List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | c₀ :: c₀' :: rest₀, [], _, _, _, _, h => by
    simp only [List.map_nil, List.map_cons, String.intercalate_nil, String.intercalate_cons_cons,
      String.toList_empty, String.toList_append, List.nil_append, ComponentId.toList_serialize,
      List.cons_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | [c₀], [c₁], _, _, h₀, h₁, h => by
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    obtain ⟨rfl, hr⟩ := ComponentId.serialize_toList_append_inj
      (h₀ c₀ List.mem_cons_self) (h₁ c₁ List.mem_cons_self) h
    exact ⟨rfl, (List.cons.inj hr).2⟩
  | [c₀], c₁ :: c₁' :: rest₁, _, _, h₀, h₁, h => by
    have hsp : " ".toList = [' '] := by decide
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton,
      String.intercalate_cons_cons, String.toList_append, hsp, List.append_assoc,
      List.cons_append, List.nil_append] at h
    obtain ⟨-, hr⟩ := ComponentId.serialize_toList_append_inj
      (h₀ c₀ List.mem_cons_self) (h₁ c₁ List.mem_cons_self) h
    exact absurd (List.cons.inj hr).1 (by decide)
  | c₀ :: c₀' :: rest₀, [c₁], _, _, h₀, h₁, h => by
    have hsp : " ".toList = [' '] := by decide
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton,
      String.intercalate_cons_cons, String.toList_append, hsp, List.append_assoc,
      List.cons_append, List.nil_append] at h
    obtain ⟨-, hr⟩ := ComponentId.serialize_toList_append_inj
      (h₀ c₀ List.mem_cons_self) (h₁ c₁ List.mem_cons_self) h
    exact absurd (List.cons.inj hr).1 (by decide)
  | c₀ :: c₀' :: rest₀, c₁ :: c₁' :: rest₁, _, _, h₀, h₁, h => by
    have hsp : " ".toList = [' '] := by decide
    simp only [List.map_cons, String.intercalate_cons_cons, String.toList_append, hsp,
      List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨rfl, hr⟩ := ComponentId.serialize_toList_append_inj
      (h₀ c₀ List.mem_cons_self) (h₁ c₁ List.mem_cons_self) h
    have hr' := (List.cons.inj hr).2
    have ih := intercalate_components_append_rparen_inj
      (cs₀ := c₀' :: rest₀) (cs₁ := c₁' :: rest₁)
      (fun x hx => h₀ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (by simpa only [List.map_cons] using hr')
    exact ⟨congrArg (c₀ :: ·) ih.1, ih.2⟩

private theorem not_mem_toList_nat_toString {c : Char} (hc : c.isDigit = false) (n : ℕ) :
    c ∉ (toString n).toList := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  intro hm
  have hd := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) hm
  rw [hc] at hd
  exact Bool.false_ne_true hd

private theorem nat_toString_append_semi_inj {n₀ n₁ : ℕ} {r₀ r₁ : List Char}
    (h : (toString n₀).toList ++ ';' :: r₀ = (toString n₁).toList ++ ';' :: r₁) :
    n₀ = n₁ ∧ r₀ = r₁ := by
  obtain ⟨hd, hr⟩ := append_sep_inj
    (not_mem_toList_nat_toString (by decide) n₀)
    (not_mem_toList_nat_toString (by decide) n₁) h
  simp only [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hd
  have hn := congrArg (fun l => Nat.ofDigitChars 10 l 0) hd
  simp only [Nat.ofDigitChars_ten_toDigits] at hn
  exact ⟨hn, hr⟩

private theorem SignatureParams.lf_not_mem_serialize {p : SignatureParams}
    (hp : p.ValidRfc9421) : '\n' ∉ p.serialize.toList := by
  obtain ⟨hcs, halg, hkey, htag, hnonce⟩ := hp
  have hcomp : '\n' ∉ (String.intercalate " " (p.components.map ComponentId.serialize)).toList := by
    refine lf_not_mem_intercalate_space fun s hs => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact ComponentId.lf_not_mem_serialize (hcs c hc)
  have hcr : '\n' ∉ (toString p.created).toList :=
    not_mem_toList_nat_toString (by decide) p.created
  have hex : '\n' ∉ (toString p.expires).toList :=
    not_mem_toList_nat_toString (by decide) p.expires
  have hn : '\n' ∉ (match p.nonce with
      | none => "" | some n => ";nonce=\"" ++ escapeSfString n ++ "\"").toList := by
    cases hpn : p.nonce with
    | none => decide
    | some n =>
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨by decide, lf_not_mem_escapeSfString (hnonce n (Option.mem_def.mpr hpn))⟩, by decide⟩
  have hcar : '\n' ∉ (match p.carrier with | .header => "" | .body => ";body").toList := by
    cases p.carrier <;> decide
  simp only [SignatureParams.serialize, String.toList_append, List.append_assoc,
    List.mem_append, not_or]
  exact ⟨by decide, hcomp, by decide, by decide, hcr, by decide, hex, by decide,
    lf_not_mem_escapeSfString halg, by decide, by decide, lf_not_mem_escapeSfString hkey,
    by decide, by decide, lf_not_mem_escapeSfString htag, by decide, hn, hcar⟩

/-- **`SignatureParams.serialize` is injective on `SignatureParams.ValidRfc9421`.** (In fact only
`ComponentId.Valid` on `components` is used here; LF-freeness of string parameters is used when
splitting lines in `SignatureBase.formatRfc9421_inj_on_valid`.) -/
theorem SignatureParams.serialize_inj_on_valid {p₀ p₁ : SignatureParams}
    (h₀ : p₀.ValidRfc9421) (h₁ : p₁.ValidRfc9421) (h : p₀.serialize = p₁.serialize) :
    p₀ = p₁ := by
  have hlp : "(".toList = ['('] := by decide
  have hrp : ")".toList = [')'] := by decide
  have hq : "\"".toList = ['"'] := by decide
  have hsemiEx : ";expires=".toList = ';' :: "expires=".toList := by decide
  have hsemiAlg : ";alg=\"".toList = ';' :: "alg=\"".toList := by decide
  have hl := congrArg String.toList h
  simp only [SignatureParams.serialize, String.toList_append, List.append_assoc,
    hlp, hrp, hq, hsemiEx, hsemiAlg, toList_escapeSfString,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at hl
  obtain ⟨hcomp, hl⟩ := intercalate_components_append_rparen_inj h₀.1 h₁.1 hl
  simp only [List.append_cancel_left_eq] at hl
  obtain ⟨hcr, hl⟩ := nat_toString_append_semi_inj hl
  simp only [List.append_cancel_left_eq] at hl
  obtain ⟨hex, hl⟩ := nat_toString_append_semi_inj hl
  simp only [List.append_cancel_left_eq] at hl
  obtain ⟨halg, hl⟩ := escChars_append_quote_inj hl
  simp only [List.append_cancel_left_eq] at hl
  obtain ⟨hkey, hl⟩ := escChars_append_quote_inj hl
  simp only [List.append_cancel_left_eq] at hl
  obtain ⟨htag, hl⟩ := escChars_append_quote_inj hl
  have hnc : p₀.nonce = p₁.nonce ∧ p₀.carrier = p₁.carrier := by
    have hns : ";nonce=\"".toList = [';', 'n', 'o', 'n', 'c', 'e', '=', '"'] := by decide
    have hbs : ";body".toList = [';', 'b', 'o', 'd', 'y'] := by decide
    cases hn₀ : p₀.nonce with
    | none =>
      cases hn₁ : p₁.nonce with
      | none =>
        cases hc₀ : p₀.carrier <;> cases hc₁ : p₁.carrier <;>
          simp [hn₀, hn₁, hc₀, hc₁, hbs] at hl ⊢
      | some n₁ =>
        cases hc₀ : p₀.carrier <;>
          simp [hn₀, hn₁, hc₀, hns, hbs, String.toList_append] at hl
    | some n₀ =>
      cases hn₁ : p₁.nonce with
      | none =>
        cases hc₁ : p₁.carrier <;>
          simp [hn₀, hn₁, hc₁, hns, hbs, String.toList_append] at hl
      | some n₁ =>
        simp only [hn₀, hn₁, String.toList_append, toList_escapeSfString, hq, List.append_assoc,
          List.cons_append, List.nil_append, List.append_cancel_left_eq] at hl
        obtain ⟨hn, hcar⟩ := escChars_append_quote_inj hl
        refine ⟨congrArg some (String.toList_inj.mp hn), ?_⟩
        cases hc₀ : p₀.carrier <;> cases hc₁ : p₁.carrier <;>
          simp [hc₀, hc₁, hbs] at hcar ⊢
  exact SignatureParams.ext hcomp hcr hex (String.toList_inj.mp halg)
    (String.toList_inj.mp hkey) (String.toList_inj.mp htag) hnc.1 hnc.2

private theorem intercalate_lf_inj :
    ∀ {l₀ l₁ : List String}, l₀ ≠ [] → l₁ ≠ [] →
      (∀ s ∈ l₀, '\n' ∉ s.toList) → (∀ s ∈ l₁, '\n' ∉ s.toList) →
      String.intercalate "\n" l₀ = String.intercalate "\n" l₁ → l₀ = l₁
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | _, [], _, hne, _, _, _ => absurd rfl hne
  | [a₀], [a₁], _, _, _, _, h => by
    simp only [String.intercalate_singleton] at h
    exact congrArg (· :: []) h
  | [a₀], a₁ :: b₁ :: rest₁, _, _, h₀, _, h => by
    have hlf : "\n".toList = ['\n'] := by decide
    have hl := congrArg String.toList h
    simp only [String.intercalate_singleton, String.intercalate_cons_cons, String.toList_append,
      hlf, List.append_assoc, List.cons_append, List.nil_append] at hl
    have hmem : '\n' ∈ a₀.toList := by
      rw [hl]
      exact List.mem_append_right _ List.mem_cons_self
    exact absurd hmem (h₀ a₀ List.mem_cons_self)
  | a₀ :: b₀ :: rest₀, [a₁], _, _, _, h₁, h => by
    have hlf : "\n".toList = ['\n'] := by decide
    have hl := congrArg String.toList h
    simp only [String.intercalate_singleton, String.intercalate_cons_cons, String.toList_append,
      hlf, List.append_assoc, List.cons_append, List.nil_append] at hl
    have hmem : '\n' ∈ a₁.toList := by
      rw [← hl]
      exact List.mem_append_right _ List.mem_cons_self
    exact absurd hmem (h₁ a₁ List.mem_cons_self)
  | a₀ :: b₀ :: rest₀, a₁ :: b₁ :: rest₁, _, _, h₀, h₁, h => by
    have hlf : "\n".toList = ['\n'] := by decide
    have hl := congrArg String.toList h
    simp only [String.intercalate_cons_cons, String.toList_append, hlf, List.append_assoc,
      List.cons_append, List.nil_append] at hl
    obtain ⟨ha, htail⟩ := append_sep_inj (h₀ a₀ List.mem_cons_self) (h₁ a₁ List.mem_cons_self) hl
    have ih := intercalate_lf_inj (List.cons_ne_nil b₀ rest₀) (List.cons_ne_nil b₁ rest₁)
      (fun s hs => h₀ s (List.mem_cons_of_mem _ hs))
      (fun s hs => h₁ s (List.mem_cons_of_mem _ hs))
      (String.toList_inj.mp htail)
    exact congrArg₂ List.cons (String.toList_inj.mp ha) ih

private theorem compLines_inj_on_valid :
    ∀ {ls₀ ls₁ : List (ComponentId × ComponentValue String String)},
      (∀ cv ∈ ls₀, cv.1.Valid ∧ ComponentValue.MatchesId cv.1 cv.2) →
      (∀ cv ∈ ls₁, cv.1.Valid ∧ ComponentValue.MatchesId cv.1 cv.2) →
      ls₀.map (fun cv => cv.1.serialize ++ ": " ++ cv.2.renderText) =
        ls₁.map (fun cv => cv.1.serialize ++ ": " ++ cv.2.renderText) →
      ls₀ = ls₁
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (c₀, v₀) :: r₀, (c₁, v₁) :: r₁, h₀, h₁, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hhead, htail⟩ := h
    have hl := congrArg String.toList hhead
    simp only [String.toList_append, List.append_assoc] at hl
    obtain ⟨hc₀, hm₀⟩ := h₀ (c₀, v₀) List.mem_cons_self
    obtain ⟨hc₁, hm₁⟩ := h₁ (c₁, v₁) List.mem_cons_self
    obtain ⟨rfl, hval⟩ := ComponentId.serialize_toList_append_inj hc₀ hc₁ hl
    simp only [List.append_cancel_left_eq] at hval
    have hv : v₀ = v₁ :=
      ComponentValue.renderText_inj_of_matchesId hm₀ hm₁ (String.toList_inj.mp hval)
    subst hv
    exact congrArg ((c₀, v₀) :: ·) (compLines_inj_on_valid
      (fun cv hcv => h₀ cv (List.mem_cons_of_mem _ hcv))
      (fun cv hcv => h₁ cv (List.mem_cons_of_mem _ hcv)) htail)

private theorem formatRfc9421_eq_renderText (sb : SignatureBase String String) :
    sb.formatRfc9421 =
      String.intercalate "\n"
        (sb.lines.map (fun cv => cv.1.serialize ++ ": " ++ cv.2.renderText) ++
          ["\"@signature-params\": " ++ sb.params.serialize]) := by
  unfold SignatureBase.formatRfc9421
  congr 2

private theorem formatRfc9421_lines_lf_free {sb : SignatureBase String String}
    (hsb : sb.ValidRfc9421) :
    ∀ s ∈ sb.lines.map (fun cv => cv.1.serialize ++ ": " ++ cv.2.renderText) ++
        ["\"@signature-params\": " ++ sb.params.serialize],
      '\n' ∉ s.toList := by
  intro s hs
  rcases List.mem_append.mp hs with hcomp | hpar
  · obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hcomp
    obtain ⟨hc, -, hv⟩ := hsb.1 cv hcv
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨ComponentId.lf_not_mem_serialize hc, by decide⟩, hv⟩
  · obtain rfl := List.mem_singleton.mp hpar
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨by decide, SignatureParams.lf_not_mem_serialize hsb.2⟩

/-- **Injectivity of RFC 9421 Section 2.5 text formatting on valid signature bases.** For any two
`SignatureBase String String` values satisfying `SignatureBase.ValidRfc9421`, equal
`formatRfc9421` outputs force equal signature bases. -/
theorem SignatureBase.formatRfc9421_inj_on_valid {sb₀ sb₁ : SignatureBase String String}
    (h₀ : sb₀.ValidRfc9421) (h₁ : sb₁.ValidRfc9421)
    (h : sb₀.formatRfc9421 = sb₁.formatRfc9421) : sb₀ = sb₁ := by
  rw [formatRfc9421_eq_renderText, formatRfc9421_eq_renderText] at h
  have hlines := intercalate_lf_inj (by simp) (by simp)
    (formatRfc9421_lines_lf_free h₀) (formatRfc9421_lines_lf_free h₁) h
  obtain ⟨hcomp, hpar⟩ := List.append_inj' hlines (by simp)
  have hpar' := congrArg String.toList (List.cons.inj hpar).1
  simp only [String.toList_append, List.append_cancel_left_eq] at hpar'
  have hp : sb₀.params = sb₁.params :=
    SignatureParams.serialize_inj_on_valid h₀.2 h₁.2 (String.toList_inj.mp hpar')
  have hl : sb₀.lines = sb₁.lines :=
    compLines_inj_on_valid
      (fun cv hcv => ⟨(h₀.1 cv hcv).1, (h₀.1 cv hcv).2.1⟩)
      (fun cv hcv => ⟨(h₁.1 cv hcv).1, (h₁.1 cv hcv).2.1⟩) hcomp
  exact SignatureBase.ext hl hp

/-- **`utf8Octets ∘ SignatureBase.formatRfc9421` is injective on `ValidRfc9421`.** -/
theorem utf8Octets_formatRfc9421_inj_on_valid {sb₀ sb₁ : SignatureBase String String}
    (h₀ : sb₀.ValidRfc9421) (h₁ : sb₁.ValidRfc9421)
    (h : utf8Octets sb₀.formatRfc9421 = utf8Octets sb₁.formatRfc9421) : sb₀ = sb₁ :=
  SignatureBase.formatRfc9421_inj_on_valid h₀ h₁ (utf8Octets_injective h)

/-- **`bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421` is injective on `ValidRfc9421`.**
-/
theorem bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid
    {sb₀ sb₁ : SignatureBase String String}
    (h₀ : sb₀.ValidRfc9421) (h₁ : sb₁.ValidRfc9421)
    (h : bytesToBitsBE (utf8Octets sb₀.formatRfc9421) =
      bytesToBitsBE (utf8Octets sb₁.formatRfc9421)) : sb₀ = sb₁ :=
  utf8Octets_formatRfc9421_inj_on_valid h₀ h₁ (bytesToBitsBE_injective h)

/-- **Necessity of LF-freeness in `ValidRfc9421`.** An embedded `'\n'` inside a header value forges
an extra component line and collides with a valid two-line `SignatureBase`. -/
theorem formatRfc9421_collision_lf :
    let sb₀ : SignatureBase String String :=
      ⟨[(.header "x-a", .text "1\n\"x-b\": 2")], default⟩
    let sb₁ : SignatureBase String String :=
      ⟨[(.header "x-a", .text "1"), (.header "x-b", .text "2")], default⟩
    ¬ sb₀.ValidRfc9421 ∧ sb₁.ValidRfc9421 ∧ sb₀ ≠ sb₁ ∧
      sb₀.formatRfc9421 = sb₁.formatRfc9421 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have ha : escapeSfString "x-a" = "x-a" := by decide
  have hb : escapeSfString "x-b" = "x-b" := by decide
  simp [SignatureBase.formatRfc9421, ComponentId.serialize, ha, hb, ← String.append_assoc]

/-- **Necessity of LF-freeness even for `sigBase` outputs with identical `params`.** Two distinct
requests covering `("x-a" "x-b")` whose header values embed `'\n'` produce distinct `SignatureBase`s
via `sigBase` that render to the exact same `formatRfc9421` string. -/
theorem formatRfc9421_collision_lf_sigBase :
    let p : SignatureParams := { (default : SignatureParams) with
      components := [.header "x-a", .header "x-b"] }
    let req₀ : HttpRequest String String :=
      ⟨"GET", "rp.example", "https://rp.example/", none, none,
        [("x-a", "1\n\"x-b\": 2"), ("x-b", "3")], []⟩
    let req₁ : HttpRequest String String :=
      ⟨"GET", "rp.example", "https://rp.example/", none, none,
        [("x-a", "1"), ("x-b", "2\n\"x-b\": 3")], []⟩
    let sb₀ : SignatureBase String String :=
      ⟨[(.header "x-a", .text "1\n\"x-b\": 2"), (.header "x-b", .text "3")], p⟩
    let sb₁ : SignatureBase String String :=
      ⟨[(.header "x-a", .text "1"), (.header "x-b", .text "2\n\"x-b\": 3")], p⟩
    sigBase req₀ p = some sb₀ ∧ sigBase req₁ p = some sb₁ ∧
      sb₀ ≠ sb₁ ∧ sb₀.formatRfc9421 = sb₁.formatRfc9421 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have ha : escapeSfString "x-a" = "x-a" := by decide
  have hb : escapeSfString "x-b" = "x-b" := by decide
  simp [SignatureBase.formatRfc9421, ComponentId.serialize, ha, hb, ← String.append_assoc]

/-- **Necessity of `ComponentValue.MatchesId` in `ValidRfc9421`.** Without the `sigBase`
constructor-tag invariant, `(.authority, .text "rp.example")` collides with the valid
`(.authority, .origin "rp.example")` because `formatRfc9421` erases `ComponentValue` tags. -/
theorem formatRfc9421_collision_tag_erasure :
    let sb₀ : SignatureBase String String := ⟨[(.authority, .text "rp.example")], default⟩
    let sb₁ : SignatureBase String String := ⟨[(.authority, .origin "rp.example")], default⟩
    ¬ sb₀.ValidRfc9421 ∧ sb₁.ValidRfc9421 ∧ sb₀ ≠ sb₁ ∧
      sb₀.formatRfc9421 = sb₁.formatRfc9421 :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- **Necessity of `ComponentId.Valid` in `ValidRfc9421`.** An unguarded `.header "@method"`
collides with the derived component `.method` under `formatRfc9421`. -/
theorem formatRfc9421_collision_reserved_header :
    let sb₀ : SignatureBase String String := ⟨[(.header "@method", .text "GET")], default⟩
    let sb₁ : SignatureBase String String := ⟨[(.method, .text "GET")], default⟩
    ¬ sb₀.ValidRfc9421 ∧ sb₁.ValidRfc9421 ∧ sb₀ ≠ sb₁ ∧
      sb₀.formatRfc9421 = sb₁.formatRfc9421 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hm : escapeSfString "@method" = "@method" := by decide
  simp [SignatureBase.formatRfc9421, ComponentId.serialize, hm]

/-- Prefix-free bit-string delimiter: each bit `b` becomes `[true, b]`, terminated by `false`. -/
def delimitBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: delimitBits bs

/-- `delimitBits` is prefix-free: equal concatenations force equal payloads and equal tails. -/
theorem delimitBits_append_inj :
    ∀ {xs ys r₀ r₁ : List Bool},
      delimitBits xs ++ r₀ = delimitBits ys ++ r₁ → xs = ys ∧ r₀ = r₁
  | [], [], _, _, h => ⟨rfl, List.cons.inj h |>.2⟩
  | [], _ :: _, _, _, h => by simp [delimitBits] at h
  | _ :: _, [], _, _, h => by simp [delimitBits] at h
  | x :: xs, y :: ys, r₀, r₁, h => by
    simp only [delimitBits, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, htail⟩ := h
    obtain ⟨rfl, rfl⟩ := delimitBits_append_inj htail
    exact ⟨rfl, rfl⟩

/-- Injectively combine two bit strings. -/
def pairBits (a b : List Bool) : List Bool := delimitBits a ++ b

/-- `pairBits` is injective in both arguments. -/
theorem pairBits_inj {a₀ b₀ a₁ b₁ : List Bool} (h : pairBits a₀ b₀ = pairBits a₁ b₁) :
    a₀ = a₁ ∧ b₀ = b₁ :=
  delimitBits_append_inj h

/-- Injectively encode a list of bit strings. -/
def listBits : List (List Bool) → List Bool
  | [] => [false]
  | x :: xs => true :: pairBits x (listBits xs)

/-- `listBits` is injective. -/
theorem listBits_injective : Function.Injective listBits := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp [listBits] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [listBits] at h
    | cons y ys =>
      simp only [listBits, List.cons.injEq, true_and] at h
      obtain ⟨rfl, htail⟩ := pairBits_inj h
      exact congrArg (List.cons x) (ih htail)

/-- Injectively encode an optional bit string. -/
def optionBits : Option (List Bool) → List Bool
  | none => [false]
  | some x => true :: x

/-- `optionBits` is injective. -/
theorem optionBits_injective : Function.Injective optionBits := by
  rintro (_ | x) (_ | y) h <;> simp_all [optionBits]

/-- Encode `n` in little-endian binary using at most `fuel` bits. -/
def natBitsAux : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else decide (n % 2 = 1) :: natBitsAux fuel (n / 2)

/-- Helper: decode a little-endian binary bit list back to `ℕ`. -/
private def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

private theorem natOfBits_natBitsAux : ∀ (fuel n : ℕ), n < fuel →
    natOfBits (natBitsAux fuel n) = n
  | 0, _, h => by omega
  | fuel + 1, n, h => by
    unfold natBitsAux
    split_ifs with hn
    · exact hn.symm
    · have ih := natOfBits_natBitsAux fuel (n / 2) (by omega)
      simp only [natOfBits, ih]
      split_ifs with hm
      · have := of_decide_eq_true hm; omega
      · have := of_decide_eq_false (Bool.eq_false_iff.mpr hm); omega

/-- Computable, injective little-endian binary encoding of a natural number (no leading zeros). -/
def natBits (n : ℕ) : List Bool := natBitsAux (n + 1) n

/-- `natBits` is injective. -/
theorem natBits_injective : Function.Injective natBits := fun a b h => by
  have ha := natOfBits_natBitsAux (a + 1) a (Nat.lt_succ_self a)
  have hb := natOfBits_natBitsAux (b + 1) b (Nat.lt_succ_self b)
  exact ha.symm.trans ((congrArg natOfBits h).trans hb)

/-- Computable, injective bit-string encoding of a `String` via Unicode scalar values. -/
def stringBits (s : String) : List Bool :=
  listBits (s.toList.map fun c => natBits c.toNat)

/-- `stringBits` is injective. -/
theorem stringBits_injective : Function.Injective stringBits := by
  intro a b h
  have hmap := listBits_injective h
  have hchar : Function.Injective (fun c : Char => natBits c.toNat) := fun c₁ c₂ hc => by
    rw [← Char.ofNat_toNat c₁, ← Char.ofNat_toNat c₂, natBits_injective hc]
  exact String.toList_inj.mp (List.map_injective_iff.mpr hchar hmap)

/-- Computable, injective bit-string encoding of a `CarrierMode`. -/
def CarrierMode.encodeBits : CarrierMode → List Bool
  | .header => [false]
  | .body => [true]

/-- `CarrierMode.encodeBits` is injective. -/
theorem CarrierMode.encodeBits_injective : Function.Injective CarrierMode.encodeBits := by
  rintro (_ | _) (_ | _) h <;> simp_all [CarrierMode.encodeBits]

/-- Computable, injective bit-string encoding of a `ComponentId`. -/
def ComponentId.encodeBits : ComponentId → List Bool
  | .method => [false, false, false]
  | .authority => [false, false, true]
  | .targetUri => [false, true, false]
  | .contentType => [false, true, true]
  | .contentDigest => [true, false, false]
  | .header name => true :: true :: stringBits name

/-- `ComponentId.encodeBits` is injective. -/
theorem ComponentId.encodeBits_injective : Function.Injective ComponentId.encodeBits := by
  rintro (_ | _ | _ | _ | _ | a) (_ | _ | _ | _ | _ | b) h <;>
    simp only [ComponentId.encodeBits, List.cons.injEq, true_and, reduceCtorEq, false_and,
      and_false] at h
  all_goals first | rfl | exact congrArg ComponentId.header (stringBits_injective h)

/-- Computable, injective bit-string encoding of a `ComponentValue`. -/
def ComponentValue.encodeBits {Origin D : Type} (encO : Origin → List Bool) (encD : D → List Bool) :
    ComponentValue Origin D → List Bool
  | .text v => false :: false :: stringBits v
  | .origin o => false :: true :: encO o
  | .digest d => true :: false :: encD d

/-- `ComponentValue.encodeBits` is injective whenever `encO` and `encD` are injective. -/
theorem ComponentValue.encodeBits_injective {Origin D : Type} {encO : Origin → List Bool}
    {encD : D → List Bool} (hO : Function.Injective encO) (hD : Function.Injective encD) :
    Function.Injective (ComponentValue.encodeBits encO encD) := by
  rintro (_ | _ | _) (_ | _ | _) h <;>
    simp only [ComponentValue.encodeBits, List.cons.injEq, true_and, reduceCtorEq, false_and] at h
  · exact congrArg ComponentValue.text (stringBits_injective h)
  · exact congrArg ComponentValue.origin (hO h)
  · exact congrArg ComponentValue.digest (hD h)

/-- Computable, injective bit-string encoding of `SignatureParams`. -/
def SignatureParams.encodeBits (p : SignatureParams) : List Bool :=
  pairBits (listBits (p.components.map ComponentId.encodeBits)) <|
    pairBits (natBits p.created) <|
      pairBits (natBits p.expires) <|
        pairBits (stringBits p.alg) <|
          pairBits (stringBits p.keyid) <|
            pairBits (stringBits p.tag) <|
              pairBits (optionBits (p.nonce.map stringBits)) p.carrier.encodeBits

/-- `SignatureParams.encodeBits` is injective. -/
theorem SignatureParams.encodeBits_injective : Function.Injective SignatureParams.encodeBits := by
  rintro ⟨c₀, cr₀, ex₀, a₀, k₀, t₀, n₀, m₀⟩ ⟨c₁, cr₁, ex₁, a₁, k₁, t₁, n₁, m₁⟩ h
  obtain ⟨hc, h⟩ := pairBits_inj h
  obtain ⟨hcr, h⟩ := pairBits_inj h
  obtain ⟨hex, h⟩ := pairBits_inj h
  obtain ⟨ha, h⟩ := pairBits_inj h
  obtain ⟨hk, h⟩ := pairBits_inj h
  obtain ⟨ht, h⟩ := pairBits_inj h
  obtain ⟨hn, hm⟩ := pairBits_inj h
  have hc' := List.map_injective_iff.mpr ComponentId.encodeBits_injective (listBits_injective hc)
  have hn' := Option.map_injective stringBits_injective (optionBits_injective hn)
  exact SignatureParams.ext hc' (natBits_injective hcr) (natBits_injective hex)
    (stringBits_injective ha) (stringBits_injective hk) (stringBits_injective ht) hn'
    (CarrierMode.encodeBits_injective hm)

/-- Computable, globally injective bit-string encoding of `SignatureBase Origin D` from injective
encodings of `Origin` and `D`. Used as a canonical embedding into `List Bool` for `HashCR` (which
requires global injectivity). Deployments hashing RFC 9421 Section 2.5 ASCII text such as
`SignatureBase.formatRfc9421` cannot wrap it in `HashCR` directly on all of
`SignatureBase String String` (it is only injective on `SignatureBase.ValidRfc9421`); instead use
`digestCollAdv_formatRfc9421_le_collisionExperiment_on` (or `Presentation.rfc9421TextProfile` over
`Presentation.ValidRfc9421Base`). -/
def SignatureBase.encodeBits {Origin D : Type} (encO : Origin → List Bool) (encD : D → List Bool)
    (sb : SignatureBase Origin D) : List Bool :=
  pairBits
    (listBits (sb.lines.map fun cv =>
      pairBits cv.1.encodeBits (cv.2.encodeBits encO encD)))
    sb.params.encodeBits

/-- `SignatureBase.encodeBits` is injective whenever `encO` and `encD` are injective. -/
theorem SignatureBase.encodeBits_injective {Origin D : Type} {encO : Origin → List Bool}
    {encD : D → List Bool} (hO : Function.Injective encO) (hD : Function.Injective encD) :
    Function.Injective (SignatureBase.encodeBits encO encD) := by
  rintro ⟨l₀, p₀⟩ ⟨l₁, p₁⟩ h
  obtain ⟨hl, hp⟩ := pairBits_inj h
  have hline : Function.Injective (fun cv : ComponentId × ComponentValue Origin D =>
      pairBits cv.1.encodeBits (cv.2.encodeBits encO encD)) := by
    rintro ⟨c₀, v₀⟩ ⟨c₁, v₁⟩ hcv
    obtain ⟨hc, hv⟩ := pairBits_inj hcv
    exact Prod.ext (ComponentId.encodeBits_injective hc)
      (ComponentValue.encodeBits_injective hO hD hv)
  exact SignatureBase.ext (List.map_injective_iff.mpr hline (listBits_injective hl))
    (SignatureParams.encodeBits_injective hp)

end Formatting

/-! ### Collision resistance (`HashCR` and `digestCollAdv`) -/

section CollisionResistance

/-- Concrete collision-finding experiment for a fixed function `h : α → β` and explicit finder
`B : ProbComp (α × α)`. -/
def collExperiment {α β : Type} [DecidableEq α] [DecidableEq β] (h : α → β)
    (B : ProbComp (α × α)) : Experiment :=
  (fun x => decide (x.1 ≠ x.2 ∧ h x.1 = h x.2)) <$> B

/-- Concrete collision-finding advantage of an explicit finder `B` against `h : α → β`. For a fixed
unkeyed compressing function (such as SHA-256), this is a reduction target for the explicit `B`,
not a bound over unbounded finders (which may hardcode a collision); see `HashCR` for the bridge to
keyed `cslib-frontier` collision games. -/
noncomputable def digestCollAdv {α β : Type} [DecidableEq α] [DecidableEq β] (h : α → β)
    (B : ProbComp (α × α)) : ℝ≥0 :=
  Experiment.succProbability (collExperiment h B)

/-- As a real number, `digestCollAdv` is `Pr[collExperiment h B]`. -/
@[simp] theorem coe_digestCollAdv {α β : Type} [DecidableEq α] [DecidableEq β] (h : α → β)
    (B : ProbComp (α × α)) : ((digestCollAdv h B : ℝ≥0) : ℝ) = Pr[collExperiment h B] :=
  rfl

/-- An injective function has collision advantage zero against every finder. -/
theorem digestCollAdv_eq_zero_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {h : α → β} (hinj : Function.Injective h) (B : ProbComp (α × α)) :
    digestCollAdv h B = 0 := by
  have heval : (collExperiment h B).eval = PMF.pure false := by
    have hf : (fun x : α × α => decide (x.1 ≠ x.2 ∧ h x.1 = h x.2)) =
        Function.const (α × α) false := by
      funext x
      exact decide_eq_false fun ⟨hne, heq⟩ => hne (hinj heq)
    rw [collExperiment, ProbComp.eval_map, hf, PMF.map_const]
  simp [digestCollAdv, Experiment.succProbability, Game.succProbability, heval]

/-- Pre-composing `h` with an injective encoding `f` preserves `digestCollAdv` by pushing the
finder's output pair through `Prod.map f f`. -/
theorem digestCollAdv_comp_eq {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h : β → γ) {f : α → β} (hf : Function.Injective f) (B : ProbComp (α × α)) :
    digestCollAdv (h ∘ f) B = digestCollAdv h (Prod.map f f <$> B) := by
  unfold digestCollAdv collExperiment
  rw [Functor.map_map]
  congr 2
  funext x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, ne_eq, hf.eq_iff]

/-- A parameterized hash family over a typed domain `α`, packaged with a **globally** injective
bit-string encoding so that `digestCollAdv` bridges directly to `Cslib.Crypto.collisionExperiment`,
`Cslib.Crypto.collisionGameFor`, and `Cslib.Crypto.collisionGame` (the games underlying
`Cslib.Crypto.CollisionResistantFor` and `Cslib.Crypto.CollisionResistant`). Because
`encode_injective` is global, `HashCR` cannot directly wrap `SignatureBase.formatRfc9421` on all
of `SignatureBase String String`; see `digestCollAdv_formatRfc9421_le_collisionExperiment_on` and
`digestCollAdv_le_collisionExperiment_on` for domain-restricted encodings. Its bridges also fix
`valid := fun _ _ _ => true` (no `< 2^64`-bit input-length limit) and a non-dependent `Digest` (for
fixed finite `Digest` such as `Octets 32`, asymptotic `CollisionResistantFor` is false, so keyed
bounds are meaningful only at a concrete `n` unless `Digest` is infinite). -/
structure HashCR (Param α Digest : Type) where
  /-- Underlying parameterized bit-string hash family. -/
  evalBits : Param → List Bool → Digest
  /-- Canonical bit-string encoding of domain elements. -/
  encode : α → List Bool
  /-- Injectivity of `encode`. -/
  encode_injective : Function.Injective encode

namespace HashCR

/-- Evaluate a `HashCR` family at public parameter `d` and typed input `x`. -/
def eval {Param α Digest : Type} (H : HashCR Param α Digest) (d : Param) (x : α) : Digest :=
  H.evalBits d (H.encode x)

/-- Build a `HashCR` over `OctetString` using `Cslib.Crypto.bytesToBitsBE`. -/
def ofOctets {Param Digest : Type} (evalBits : Param → List Bool → Digest) :
    HashCR Param OctetString Digest where
  evalBits := evalBits
  encode := bytesToBitsBE
  encode_injective := bytesToBitsBE_injective

/-- Pull a `HashCR` back along an injective map `f : α → β`. -/
def comap {Param α β Digest : Type} (H : HashCR Param β Digest) (f : α → β)
    (hf : Function.Injective f) : HashCR Param α Digest where
  evalBits := H.evalBits
  encode := H.encode ∘ f
  encode_injective := H.encode_injective.comp hf

/-- Build a `HashCR` over `SignatureBase Origin D` from injective encodings of `Origin` and `D`. -/
def ofSignatureBase {Param Origin D Digest : Type} (evalBits : Param → List Bool → Digest)
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD) :
    HashCR Param (SignatureBase Origin D) Digest where
  evalBits := evalBits
  encode := SignatureBase.encodeBits encO encD
  encode_injective := SignatureBase.encodeBits_injective hO hD

/-- Build a `HashCR` over pairs `α × β` using the injective, prefix-free-first-component pairing
`pairBits`. (This separates `α` from `β` inside a pair; it does not add a domain-separation tag
against `ofSignatureBase` or `ofOctets` sharing the same `evalBits`.) -/
def ofProd {Param α β Digest : Type} (evalBits : Param → List Bool → Digest)
    (encA : α → List Bool) (hA : Function.Injective encA)
    (encB : β → List Bool) (hB : Function.Injective encB) :
    HashCR Param (α × β) Digest where
  evalBits := evalBits
  encode p := pairBits (encA p.1) (encB p.2)
  encode_injective := by
    rintro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ h
    obtain ⟨ha, hb⟩ := pairBits_inj h
    exact Prod.ext (hA ha) (hB hb)

/-- Wrap a bit-string-valued `HashCR` into a fixed `m`-octet digest (such as `m = 32` for
`ChallengeDigest`) via `Cslib.Crypto.bitsToFixedBytesBE`. Silently truncates or zero-pads outputs
whose length is not `8 * m`; see `digestCollAdv_toFixedBytes_eq` for the exact-length condition. -/
def toFixedBytes {Param α : Type} (m : ℕ) (H : HashCR Param α (List Bool)) :
    HashCR Param α (Octets m) where
  evalBits d bs := bitsToFixedBytesBE m (H.evalBits d bs)
  encode := H.encode
  encode_injective := H.encode_injective

/-- Lift a typed, parameter-indexed finder family into a `Cslib.Crypto.CollisionFinderFor`. -/
def toFinder {Param α Digest : Type} (H : HashCR Param α Digest)
    (B : ℕ → Param → ProbComp (α × α)) : CollisionFinderFor Param :=
  fun n d => (fun x => (H.encode x.1, H.encode x.2)) <$> B n d

/-- Lift a single fixed-parameter typed finder into a `Cslib.Crypto.CollisionFinderFor`. -/
def toConstFinder {Param α Digest : Type} (H : HashCR Param α Digest)
    (B : ProbComp (α × α)) : CollisionFinderFor Param :=
  H.toFinder fun _ _ => B

/-- **Exact bridge to `Cslib.Crypto.collisionExperiment`.** At any security parameter `n` and
public parameter `d`, `collExperiment (H.eval d)` has the exact same distribution as
`collisionExperiment` against `H.toFinder B`. -/
theorem eval_collExperiment_eq {Param α Digest : Type} [DecidableEq α] [DecidableEq Digest]
    (H : HashCR Param α Digest) (B : ℕ → Param → ProbComp (α × α)) (n : ℕ) (d : Param) :
    ProbComp.eval (collExperiment (H.eval d) (B n d)) =
      ProbComp.eval (collisionExperiment (Digest := fun _ => Digest) H.evalBits
        (fun _ _ _ => true) (H.toFinder B) n d) := by
  simp only [collExperiment, collisionExperiment, toFinder, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  change (ProbComp.eval (B n d)).bind (fun x => PMF.pure _) = _
  refine congrArg _ (funext fun x => congrArg PMF.pure ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, isCollisionFor_eq_true_iff]
  simp [eval, H.encode_injective.eq_iff]

/-- **Concrete fixed-parameter bridge to `Cslib.Crypto.collisionExperiment`** at a single fixed
`d : Param` (via `toConstFinder`, with `valid := fun _ _ _ => true` and non-dependent `Digest`; `n`
is unused by `toConstFinder`). -/
theorem digestCollAdv_eq_collisionExperiment {Param α Digest : Type} [DecidableEq α]
    [DecidableEq Digest] (H : HashCR Param α Digest) (B : ProbComp (α × α)) (n : ℕ) (d : Param) :
    digestCollAdv (H.eval d) B =
      Experiment.succProbability (collisionExperiment (Digest := fun _ => Digest) H.evalBits
        (fun _ _ _ => true) (H.toConstFinder B) n d) := by
  unfold digestCollAdv Experiment.succProbability toConstFinder
  rw [H.eval_collExperiment_eq (fun _ _ => B) n d]

/-- **Setup-parameterized bridge to `Cslib.Crypto.collisionGameFor`** (the game of
`Cslib.Crypto.CollisionResistantFor`, specialized to `valid := fun _ _ _ => true` and non-dependent
`Digest := fun _ => Digest`; for a fixed finite `Digest` such as `Octets 32`, asymptotic
`CollisionResistantFor` is false, so this is meaningful only as a concrete single-`n` bound unless
`Digest` is infinite and grows with `d`). -/
theorem keyedCollAdv_eq_collisionGameFor {Param α Digest : Type} [DecidableEq α]
    [DecidableEq Digest] (H : HashCR Param α Digest) (setup : ℕ → PMF Param)
    (B : ℕ → Param → ProbComp (α × α)) (n : ℕ) :
    Game.succProbability (Game.withSetup (setup n) fun d => collExperiment (H.eval d) (B n d)) =
      Game.succProbability (collisionGameFor (Digest := fun _ => Digest) setup H.evalBits
        (fun _ _ _ => true) (H.toFinder B) n) := by
  simp only [collisionGameFor, Game.withSetup]
  refine congrArg Game.succProbability (congrArg _ (funext fun d => ?_))
  exact H.eval_collExperiment_eq B n d

/-- **Uniform-keyed bridge to `Cslib.Crypto.collisionGame`** (the game of
`Cslib.Crypto.CollisionResistant`, specialized to `valid := fun _ _ => true`, with no input-length
bound such as `< 2^64` bits). -/
theorem keyedCollAdv_eq_collisionGame {α : Type} [DecidableEq α]
    (H : HashCR (List Bool) α (List Bool)) (B : ℕ → List Bool → ProbComp (α × α)) (n : ℕ) :
    Experiment.succProbability
        (BitString.sampleList n >>= fun k => collExperiment (H.eval k) (B n k)) =
      Experiment.succProbability (collisionGame H.evalBits (fun _ _ => true) (H.toFinder B) n) := by
  have h := H.keyedCollAdv_eq_collisionGameFor (fun m => ProbComp.eval (BitString.sampleList m))
    B n
  rw [collisionGameFor_sampleList_eq] at h
  simpa only [Experiment.succProbability, Game.withSetup, ProbComp.eval_bind] using h

/-- When `H.eval d x` has length `8 * m` for every `x : α` (for example `256` bits for
`ChallengeDigest = Octets 32`), converting its output with `toFixedBytes m` introduces no new
collisions at parameter `d`. -/
theorem digestCollAdv_toFixedBytes_eq {Param α : Type} [DecidableEq α] (m : ℕ)
    (H : HashCR Param α (List Bool)) (d : Param)
    (hlen : ∀ x, (H.eval d x).length = 8 * m) (B : ProbComp (α × α)) :
    digestCollAdv ((H.toFixedBytes m).eval d) B = digestCollAdv (H.eval d) B := by
  unfold digestCollAdv collExperiment
  congr 2
  funext x
  refine decide_eq_decide.mpr (and_congr_right fun _ => ⟨fun heq => ?_, fun heq => ?_⟩)
  · have hbits := congrArg (fun y : Octets m => bytesToBitsBE y.toList) heq
    have h1 : (H.evalBits d (H.encode x.1)).length = 8 * m := hlen x.1
    have h2 : (H.evalBits d (H.encode x.2)).length = 8 * m := hlen x.2
    simpa only [eval, toFixedBytes, bytesToBitsBE_bitsToFixedBytesBE m _ h1,
      bytesToBitsBE_bitsToFixedBytesBE m _ h2] using hbits
  · simp only [eval, toFixedBytes] at heq ⊢
    rw [heq]

end HashCR

/-- **Domain-restricted bridge to `Cslib.Crypto.collisionExperiment`** (fixed `d : Param`; no keyed
`collisionGameFor` counterpart is provided). When `h x = H d (enc x)`, every pair `x` in
`B.eval.support` has both encodings accepted by `valid n d` (`hvalid`, e.g. a `< 2^64`-bit length
bound), and `enc` is injective on every supported pair (`hinj`), `digestCollAdv h B` is bounded by
`collisionExperiment` on `H`. See `digestCollAdv_formatRfc9421_le_collisionExperiment_on` for the
instantiation to `bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421` on
`SignatureBase.ValidRfc9421` (note that `VerifyPolicy.checkReq` alone does not enforce
LF-freeness). -/
theorem digestCollAdv_le_collisionExperiment_on {Param α Digest : Type}
    [DecidableEq α] [DecidableEq Digest]
    (H : Param → List Bool → Digest) (valid : ℕ → Param → List Bool → Bool)
    (enc : α → List Bool) (n : ℕ) (d : Param) (B : ProbComp (α × α))
    (hvalid : ∀ x ∈ B.eval.support,
      valid n d (enc x.1) = true ∧ valid n d (enc x.2) = true)
    (hinj : ∀ x ∈ B.eval.support, enc x.1 = enc x.2 → x.1 = x.2) :
    digestCollAdv (fun a => H d (enc a)) B ≤
      Experiment.succProbability (collisionExperiment (Digest := fun _ => Digest) H valid
        (fun _ _ => (fun x => (enc x.1, enc x.2)) <$> B) n d) := by
  apply Game.succProbability_mono
  simp only [collExperiment, collisionExperiment, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  change (B.eval.map _ ) true ≤ (B.eval.map _) true
  refine PMF.map_true_mono _ fun x hx hcol => ?_
  obtain ⟨hne, heq⟩ := of_decide_eq_true hcol
  obtain ⟨hv₁, hv₂⟩ := hvalid x hx
  exact isCollisionFor_eq_true_iff.mpr ⟨hv₁, hv₂, fun he => hne (hinj x hx he), heq⟩

/-- **RFC 9421 text-form bridge to `Cslib.Crypto.collisionExperiment`.** Instantiates
`digestCollAdv_le_collisionExperiment_on` for
`bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421` whenever every pair produced by `B`
satisfies `SignatureBase.ValidRfc9421` (and `valid n d`, e.g. a `< 2^64`-bit length bound). -/
theorem digestCollAdv_formatRfc9421_le_collisionExperiment_on {Param Digest : Type}
    [DecidableEq Digest]
    (H : Param → List Bool → Digest) (valid : ℕ → Param → List Bool → Bool)
    (n : ℕ) (d : Param)
    (B : ProbComp (SignatureBase String String × SignatureBase String String))
    (hsb : ∀ x ∈ B.eval.support, x.1.ValidRfc9421 ∧ x.2.ValidRfc9421)
    (hvalid : ∀ x ∈ B.eval.support,
      valid n d ((bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421) x.1) = true ∧
        valid n d ((bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421) x.2) = true) :
    let enc := bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421
    digestCollAdv (fun sb => H d (enc sb)) B ≤
      Experiment.succProbability (collisionExperiment (Digest := fun _ => Digest) H valid
        (fun _ _ => (fun x => (enc x.1, enc x.2)) <$> B) n d) :=
  digestCollAdv_le_collisionExperiment_on H valid
    (bytesToBitsBE ∘ utf8Octets ∘ SignatureBase.formatRfc9421) n d B hvalid
    fun x hx heq =>
      bytesToBitsBE_utf8Octets_formatRfc9421_inj_on_valid (hsb x hx).1 (hsb x hx).2 heq

end CollisionResistance

end MoleSpec.RequestBinding.MoleOnly
