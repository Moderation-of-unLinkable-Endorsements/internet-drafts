---
title: "The MOLE Anchor Protocol"
abbrev: "The MOLE Anchor Protocol"
category: info

docname: draft-authors-mole-anchor-protocol-latest
submissiontype: IETF
number:
date:
consensus: true
v: 3
keyword:
 - moderation
 - endorsement
 - unlinkability
 - privacy
venue:
  github: "Moderation-of-unLinkable-Endorsements/internet-drafts"
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-anchor-protocol.html"

author:
 -
    fullname: Thibault Meunier
    organization: Cloudflare
    email: ot-ietf@thibault.uk
 -
    fullname: Dennis Jackson
    organization: Mozilla
    email: ietf@dennis-jackson.uk
 -
    fullname: Erica Kovac
    organization: Google LLC
    email: ekovac-ietf@binaryden.net
 -
    fullname: Christopher A. Wood
    organization: Cloudflare
    email: caw@heapingbits.net

normative:
  ARCHITECTURE: I-D.draft-jms-mole-architecture
  MODERATOR:
    title: "The MOLE Moderator Protocol"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-moderator-protocol.html
  VOLE-IHAT:
    title: "VOLE-IHAT"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html
  HTTP: RFC9110
  HTTP-CACHING: RFC9111
  TLS13: RFC8446
  PRIVACYPASS-AUTH: RFC9577
  PRIVACYPASS-PROTOCOLS: RFC9578
  SHS: RFC6234
  I2OSP: RFC8017
  IANA: RFC8126
  FIPS202:
    title: "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions"
    target: https://doi.org/10.6028/NIST.FIPS.202
    date: 2015-08
    seriesinfo:
      "FIPS PUB": "202"
    author:
      -
        org: National Institute of Standards and Technology (NIST)
  PoMFRIT:
    title: "Concretely Efficient Blind Signatures Based on VOLE-in-the-Head Proofs and the MAYO Trapdoor"
    target: https://eprint.iacr.org/2026/109
    date: 2026
    seriesinfo:
      "Cryptology ePrint Archive": "Paper 2026/109"
    author:
      -
        ins: C. Baum
        name: Carsten Baum
      -
        ins: M. Beckmann
        name: Marvin Beckmann
      -
        ins: W. Beullens
        name: Ward Beullens
      -
        ins: S. Mukherjee
        name: Shibam Mukherjee
      -
        ins: C. Rechberger
        name: Christian Rechberger

informative:
  PRIVACYPASS-ARCH: RFC9576
  HTTP2: RFC9113
  HTTP3: RFC9114
  BINARY-SF: I-D.nottingham-binary-structured-headers
  ARC: I-D.draft-ietf-privacypass-arc-protocol
  REVERSE-FLOW: I-D.draft-meunier-privacypass-reverse-flow
  PROTOCOLS: I-D.draft-jms-mole-protocols

...

--- abstract

This document defines an HTTP transport for the MOLE Anchor protocol and
specifies two post-quantum Privacy Pass token types: `VOLE-AT`, a single-issuer
publicly verifiable Privacy Pass token, and `VOLE-IHAT`, an issuer-hiding MOLE
Endorsement. For MOLE, it refines the Privacy Pass architecture by separating
Endorsement finalization at the Client from subsequent non-interactive,
issuer-hiding presentation to a Moderator.

--- middle

# Introduction {#introduction}

In MOLE ({{ARCHITECTURE}}), a Client obtains an Endorsement from an Anchor and
presents it to a Moderator to bootstrap a Credential ({{MODERATOR}}), which the
Client subsequently uses when accessing a Relying Party ({{fig-mole-roles}}).
Anchors and Moderators never communicate directly.

~~~ aasvg
+--------+                +--------+                  +---------+
| Anchor |  Endorsement   | Client |   Challenge &    | Relying |
|        |--------------->|        |<---------------->|  Party  |
+--------+                +---+----+     Receipt      +---------+
                              ^
                              | Endorsement &
                              | Credential
                              v
                        +-----------+
                        | Moderator |
                        +-----------+
~~~
{: #fig-mole-roles title="MOLE System Roles"}

This document specifies how Clients obtain Endorsements from Anchors and present
them to Moderators over HTTP, adapting vocabulary from Reverse Flow Privacy Pass
({{REVERSE-FLOW}}) and refining the Privacy Pass architecture
({{PRIVACYPASS-ARCH}}). Rather than a single finalization step that yields a
one-time token for a fixed context, the Client first **finalizes** the Anchor's
issuance response into a stored Endorsement, and later **presents** that
Endorsement—hiding which Anchor in the Moderator's Anchor Set issued it—under a
presentation context derived locally for the target Moderator.

This document also registers two post-quantum token types in the Privacy Pass
"Token Types" registry ({{iana-considerations}}), extending that registry with
an `Issuer-Hiding` boolean attribute:

* `VOLE-AT` (`0x7013`, {{vole-at}}): A new publicly verifiable Privacy Pass
  issuance protocol (`Issuer-Hiding: N`) based on PoMFRIT ({{PoMFRIT}}) for
  standard single-issuer Privacy Pass presentation ({{PRIVACYPASS-AUTH}}).
* `VOLE-IHAT` (`0x7014`, {{vole-ihat}}): An issuer-hiding protocol
  (`Issuer-Hiding: Y`) supporting late context binding and bounded multishow
  ({{VOLE-IHAT}}). Because MOLE Endorsements MUST be issuer-hiding, only
  `VOLE-IHAT` serves as a MOLE Endorsement among the types defined here.

# Conventions and Definitions {#conventions-and-definitions}

{::boilerplate bcp14-tagged}

Protocol messages use the TLS presentation language ({{Section 3 of TLS13}}),
with all integer constants in network byte order.

The roles Client, Anchor, and Moderator, as well as the terms Endorsement,
Anchor Set, and Credential, are defined in {{ARCHITECTURE}}. The term Relying
Party is defined in {{MODERATOR}}.

In Privacy Pass ({{PRIVACYPASS-ARCH}}, {{PRIVACYPASS-AUTH}}), a Client obtains a
"token" (or "credential" in {{REVERSE-FLOW}}) from an Issuer and presents it to
an Origin. In MOLE, an "Endorsement" is an Anchor-issued object whose
presentation MUST hide the issuing Anchor across a Moderator's Anchor Set
(`Issuer-Hiding: Y`), distinguishing it both from single-issuer Privacy Pass
tokens (such as `VOLE-AT`) and from the Moderator-issued Credential in
{{MODERATOR}}.

# Protocol Overview {#overview}

{{fig-protocol-flow}} illustrates Endorsement issuance from an Anchor followed
by non-interactive Endorsement presentation to a Moderator to obtain a
Credential ({{MODERATOR}}).

~~~ aasvg
+-----------+                  +--------+                  +--------+
| Moderator |                  | Client |                  | Anchor |
+-----+-----+                  +---+----+                  +---+----+
      |                            |                           |
      |                            |<== Trust Establishment ==>|
      |                            +------ TokenRequest ------>|
      |                            |<----- TokenResponse ------+
      |                            | Finalize Endorsement      |
      |                            |                           |
      |       Present Endorsement  |                           |
      |<-- Token+IssuanceRequest --+                           |
      +---- IssuanceResponse ----->|                           |
      |       Finalize Credential  |                           |
~~~
{: #fig-protocol-flow title="Endorsement Issuance and Presentation Flow"}

When a Client receives a `Mole-Spend-Challenge` ({{MODERATOR}}) and needs a new
Moderator Credential, it inspects the Moderator's configuration, which
advertises accepted Endorsement policies alongside `issue_url`:

~~~ json
{
  "issue_url": "https://moderator.example/issue",
  "endorsements": [{
    "type": "0x7014",
    "anchors": ["https://anchor.example", "..."],
    "issuance_context": "...",
    "presentation_limit": 1
  }]
}
~~~

Endorsement `type` values come from the Privacy Pass "Token Types" registry
({{iana-token-types}}). Because MOLE Endorsements MUST be issuer-hiding
({{ARCHITECTURE}}), `type` MUST have `Issuer-Hiding: Y` in that registry (such
as `VOLE-IHAT`), and MOLE Clients MUST reject types with `Issuer-Hiding: N`
(such as `VOLE-AT`).

MOLE does not use an interactive challenge from the Moderator for Endorsement
presentation. Instead, late binding lets the Client derive the presentation
context locally and present a matching stored Endorsement directly
({{presentation}}), obtaining one from an accepted Anchor first only if needed
({{issuance}}).

# Anchor Configuration {#anchor-configuration}

Anchors publish their issuance endpoint (`issuer-request-uri`) and public keys
(`token-keys`) using the Privacy Pass Issuer Directory resource
(`/.well-known/private-token-issuer-directory`, media type
`application/private-token-issuer-directory`) defined in
{{Section 4 of PRIVACYPASS-PROTOCOLS}}.

For `VOLE-AT` (`0x7013`) and `VOLE-IHAT` (`0x7014`), each `token-key` is the
46,591-octet compressed UOV (`uov-Ip-pkc`) public key `pk` ({{PoMFRIT}},
{{VOLE-IHAT}}). Keys MUST NOT be reused across token types or other protocols.
The 32-octet key identifier is `token_key_id = SHA-256(pk)` ({{SHS}}), and
`truncated_token_key_id` is its least-significant octet
({{Section 6.5 of PRIVACYPASS-PROTOCOLS}}).

# VOLE-AT Issuance Protocol {#vole-at}

Token type `0x7013` (`VOLE-AT`) defines a new Privacy Pass issuance protocol
based on the PoMFRIT blind signature scheme ({{PoMFRIT}}) over `uov-Ip-pkc`. It
produces publicly verifiable tokens (`Publicly Verifiable: Y`) using the default
`TokenChallenge` and `Token` structures from
{{Sections 2.1 and 2.2 of PRIVACYPASS-AUTH}} with `Nk = 5643` and `Nid = 32`.
Because verification requires the single issuing key (`Issuer-Hiding: N`),
`VOLE-AT` tokens are redeemed via standard Privacy Pass presentation
({{PRIVACYPASS-AUTH}}) and MUST NOT be used as MOLE Endorsements.

## Client-to-Issuer Request {#vole-at-request}

Given `challenge` (`TokenChallenge`) and the Issuer public key `pk` with key
identifier `token_key_id`, the Client samples a 32-octet random `nonce`, forms
`token_input`, and generates the blinded request. In Privacy Pass
({{PRIVACYPASS-AUTH}}), `nonce` serves as the double-spend prevention
identifier—the same role played by the `nullifier` in `VOLE-IHAT`
({{vole-ihat}}) and MOLE Credentials ({{MODERATOR}}).

~~~
nonce = random(32)
challenge_digest = SHA-256(challenge)
token_input = concat(0x7013, nonce, challenge_digest, token_key_id)
~~~

~~~ rust
let (pending, blinded_msg) =
    blind_sign::issue_request(&pk, &token_input, rng);
~~~

The Client retains `nonce` and `pending`, and constructs a `TokenRequest`:

~~~ tls-presentation
struct {
    uint16_t token_type = 0x7013; /* Type VOLE-AT */
    uint8_t truncated_token_key_id;
    uint8_t blinded_msg[45];
} TokenRequest;
~~~

The Client sends `TokenRequest` via HTTP `POST` ({{HTTP}}) to the Issuer's
`issuer-request-uri` with `Content-Type: application/private-token-request` and
`Accept: application/private-token-response`.

## Issuer-to-Client Response {#vole-at-response}

The Issuer validates that `Content-Type` is `application/private-token-request`,
`token_type` is `0x7013`, `truncated_token_key_id` matches an active key pair
`(sk, pk)`, and `blinded_msg` is 45 octets. Otherwise, or if signing fails, it
MUST return HTTP `422 (Unprocessable Content)` (or `415 (Unsupported Media
Type)` for an unsupported media type). If willing to issue, the Issuer computes:

~~~ rust
let blind_sig = blind_sign::issue_response(&sk, &blinded_msg);
~~~

and returns `TokenResponse` in a `200 OK` response with
`Content-Type: application/private-token-response` and `Cache-Control: no-store`
({{HTTP-CACHING}}):

~~~ tls-presentation
struct {
    uint8_t blind_sig[119];
} TokenResponse;
~~~

## Finalization and Verification {#vole-at-finalization}

Upon receiving a `2xx` `application/private-token-response`, the Client
finalizes the 5,643-octet PoMFRIT signature:

~~~ rust
let authenticator = pending.finalize_issue(&pk, &blind_sig);
~~~

On failure, the Client discards `pending` and aborts. Otherwise, it constructs
the {{Section 2.2 of PRIVACYPASS-AUTH}} `Token` (`token_type = 0x7013`, `nonce`,
`challenge_digest`, `token_key_id`, `authenticator`).

To verify a presented `Token` ({{PRIVACYPASS-AUTH}}), the verifier looks up `pk`
for `Token.token_key_id`, checks that `Token.nonce` has not been spent, forms
`token_authenticator_input = concat(Token.token_type, Token.nonce,
Token.challenge_digest, Token.token_key_id)`, and verifies the signature:

~~~ rust
blind_sign::verify(
    &pk, &token_authenticator_input, &authenticator);
~~~

If verification succeeds, the verifier atomically records `Token.nonce`.

# VOLE-IHAT Endorsement Protocol {#vole-ihat}

Token type `0x7014` (`VOLE-IHAT`, {{VOLE-IHAT}}) defines a publicly verifiable,
issuer-hiding (`Issuer-Hiding: Y`) MOLE Endorsement protocol over `uov-Ip-pkc`.
Only the 16-octet issuance context `ctx_iss` is bound at issuance; the Anchor
Set, presentation context `ctx_red`, `challenge_digest`, and `show_index` are
bound at presentation time. Because `ctx_iss` is known to both the Anchor and
the Moderator, it MUST be a coarse-grained value shared across Clients and
Anchors (such as a global issuance epoch) so colluding Anchors and Moderators
cannot link presentations.

## Endorsement Issuance {#issuance}

### Client-to-Anchor Request {#vole-ihat-request}

Given `ctx_iss` (16 octets) and the Anchor's `pk`, the Client generates a
blinded issuance request and retains `pending`:

~~~ rust
let (pending, blinded_request) = ihat::issue_request(&ctx_iss, rng);
~~~

The Client constructs `TokenRequest` and sends it via HTTP `POST` ({{HTTP}}) to
the Anchor's `issuer-request-uri`:

~~~ tls-presentation
struct {
    uint16_t token_type = 0x7014; /* Type VOLE-IHAT */
    uint8_t truncated_token_key_id;
    uint8_t blinded_request[6909];
} TokenRequest;
~~~

~~~ http
POST /request HTTP/1.1
Host: anchor.example
Accept: application/private-token-response
Content-Type: application/private-token-request
Content-Length: <Length of TokenRequest>

<Bytes containing TokenRequest>
~~~

### Anchor-to-Client Response {#vole-ihat-response}

The Anchor validates `Content-Type`, `token_type == 0x7014`,
`truncated_token_key_id`, and `blinded_request` length (6,909 octets), then
verifies the issuance proof and signs:

~~~ rust
let encoded_response =
    ihat::issue_response(&sk, &blinded_request, &ctx_iss);
~~~

If validation, proof verification, or signing fails, the Anchor MUST return HTTP
`422 (Unprocessable Content)`. Otherwise, it returns `TokenResponse` with
`Cache-Control: no-store` ({{HTTP-CACHING}}):

~~~ tls-presentation
struct {
    uint8_t encoded_response[119];
} TokenResponse;
~~~

~~~ http
HTTP/1.1 200 OK
Cache-Control: no-store
Content-Type: application/private-token-response
Content-Length: <Length of TokenResponse>

<Bytes containing TokenResponse>
~~~

### Finalization {#vole-ihat-finalization}

Upon receiving a `2xx` `application/private-token-response`, the Client
finalizes and stores the reusable `endorsement` associated with `(pk, ctx_iss)`
(discarding `pending` whether finalization succeeds or fails):

~~~ rust
let endorsement = pending.finalize_issue(&pk, &encoded_response);
~~~

## Endorsement Presentation {#presentation}

MOLE Endorsement presentation MUST be issuer-hiding across the Moderator's
Anchor Set ({{ARCHITECTURE}}): the Client proves in zero knowledge that one of
the Anchors in `anchor_pks` issued `endorsement` for `ctx_iss` without revealing
which Anchor issued it or linking the presentation to issuance. Before
presenting, the Client MUST verify that the policy's token type has
`Issuer-Hiding: Y` ({{iana-token-types}}) and that the issuing Anchor's `pk` is
contained in `anchor_pks`.

### Presentation Creation {#presentation-creation}

The Client derives the 16-octet redemption context `ctx_red` locally from the
Moderator's origin using `SHAKE256` ({{FIPS202}}) so colluding Moderators cannot
share a context to link presentations:

~~~
ctx_red = SHAKE256("mole-ctx-red" || moderator_origin)[0..16]
~~~

When paired with a Moderator Credential `IssuanceRequest` ({{MODERATOR}}), both
Client and Moderator compute the 32-octet `challenge_digest` using `SHA-256`
({{SHS}}) over the exact encoded `issuance_request` bytes (Clients MUST reject
requests whose length cannot be encoded in four bytes via `I2OSP` ({{I2OSP}})):

~~~
challenge_digest = SHA-256(
    "MOLE-Redemption-Issuance-v1" || 0x00 ||
    redemption_challenge ||
    I2OSP(len(issuance_request), 4) || issuance_request)
~~~

Here the quoted label denotes ASCII bytes, `0x00` is a single zero octet, and
`redemption_challenge` is empty for non-interactive presentation (or the
32-octet `RedemptionChallenge` when an interactive challenge is used as in
{{MODERATOR}}). In a standard Privacy Pass challenge flow
({{PRIVACYPASS-AUTH}}), `challenge_digest` is `SHA-256(TokenChallenge)`.

Given the ordered list of distinct Anchor public keys `anchor_pks`, `ctx_iss`,
and `presentation_limit` (`>= 1`) from the Moderator's configuration, plus the
next unused `show_index` (`0 <= show_index < presentation_limit`) for
`(endorsement, ctx_red)`, the Client computes:

~~~ rust
let anchors = ihat::AnchorSet::new(&anchor_pks);
let redeem_config = ihat::RedeemConfig::new(
    &anchors, ctx_iss, ctx_red, presentation_limit);

let presentation = endorsement.redeem_request(
    &redeem_config, &challenge_digest, show_index, rng);
~~~

`anchor_pks` MUST preserve the exact key order in the Moderator's configuration.
The Client MUST atomically increment and persist `show_index` for
`(endorsement, ctx_red)` before sending the request.

The `VOLE-IHAT` `Token` omits `token_key_id` so the issuing Anchor is hidden:

~~~ tls-presentation
struct {
    uint16_t token_type = 0x7014; /* Type VOLE-IHAT */
    uint8_t challenge_digest[32];
    uint8_t presentation[Npresentation];
} Token;
~~~

`Npresentation` depends on `|anchor_pks|` (12,498 octets for 64 Anchors). The
Client sends the base64url-encoded `Token` ({{Section 2.2.2 of
PRIVACYPASS-AUTH}}) with its Moderator `IssuanceRequest` ({{MODERATOR}}) to
`issue_url`:

~~~ http
POST /issue HTTP/1.1
Host: moderator.example
Authorization: PrivateToken token=<base64url-encoded Token>

<bytes of IssuanceRequest>
~~~

### Presentation Verification {#presentation-verification}

The Moderator decodes `Token`, checks `Token.token_type == 0x7014`, recomputes
`challenge_digest` over the received `issuance_request` bytes, verifies
`Token.challenge_digest == challenge_digest`, and verifies `Token.presentation`
against `anchor_pks` without learning which Anchor issued the Endorsement:

~~~ rust
let anchors = ihat::AnchorSet::new(&anchor_pks);
let redeem_config = ihat::RedeemConfig::new(
    &anchors, ctx_iss, ctx_red, presentation_limit);

let nullifier = ihat::finalize_redeem(
    &redeem_config, &presentation, &challenge_digest);
atomically_record_if_absent(nullifier);
~~~

If verification fails or `nullifier` is already recorded, the Moderator MUST
return HTTP `422 (Unprocessable Content)`. Otherwise, it MUST atomically record
`nullifier`—scoped to `(ctx_iss, ctx_red)` across all accepted Anchor Sets for
as long as those contexts remain active—before returning the Moderator
`IssuanceResponse` ({{MODERATOR}}). As an implementation optimization, a
Moderator MAY inspect the unverified nullifier prefix of `Token.presentation` to
perform a read-only replay lookup before proof verification, provided it does
not record the nullifier until verification succeeds (see
{{security-considerations}}).

# Longfellow Endorsement Protocol {#longfellow}

TODO: Migrate the Longfellow Endorsement protocol from
{{Section 4.5 of PROTOCOLS}}.

# Presentation within POST HTTP Content {#post-content-presentation}

Post-quantum `Token` values are large (`VOLE-AT` is approximately 5.7 KB and
`VOLE-IHAT` is approximately 12.5 KB for 64 Anchors before base64url encoding).
Over HTTP/2 ({{HTTP2}}) and HTTP/3 ({{HTTP3}}), deployments can negotiate
higher field-section size limits (`SETTINGS_MAX_HEADER_LIST_SIZE` and
`SETTINGS_MAX_FIELD_SECTION_SIZE`), and Binary Structured HTTP Field Values
({{BINARY-SF}}) can avoid base64url size overhead when carrying binary tokens in
HTTP fields. However, when HTTP/1.1 endpoints, intermediaries, or default
field-size limits do not support `Authorization` headers of that size
({{PRIVACYPASS-AUTH}}), the presentation needs to be carried directly in the
HTTP `POST` content rather than in a header.

TODO: specify how body-carried presentation is framed and paired with Moderator
Credential issuance, which URL the presentation is sent to, what response is
returned, and how subsequent interactions proceed.

# Privacy Considerations {#privacy-considerations}

* Configuration consistency and on-demand discovery: Fetching Moderator
  configurations dynamically during a navigation allows a malicious Moderator
  to serve distinct keys, Anchor sets, contexts, or presentation limits to
  specific Clients (split-view partitioning and state probing that destroy
  unlinkability or leak which Anchor issued an Endorsement or how many shows
  remain) and leaks visit timing to the Moderator even when the Client aborts.
  Client implementations SHOULD obtain or verify Moderator configurations in a
  globally consistent manner (see the "Configuration Consistency and
  Partitioning Attacks" section of {{ARCHITECTURE}}) rather than fetching them
  directly on demand.
* Timing correlation between issuance and presentation: Clients SHOULD NOT
  request an Endorsement from an Anchor on demand while handling a spend
  challenge, as a colluding Anchor and Moderator can correlate issuance and
  presentation timestamps.
* Uncredentialed Moderator requests (sidecar isolation): Background protocol
  requests from the Client to the Moderator (`issue_url`, `present_url`, and
  `finalize_url`) MUST omit ambient credentials (such as cookies, HTTP
  authentication headers, and client TLS certificates) and bypass shared HTTP
  caches so the Moderator cannot link an anonymous operation to a logged-in
  session or cached identifier on the Moderator's origin.
* Connection and transport isolation (cross-site connection pooling): Clients
  MUST NOT reuse TCP connections, HTTP/2 or HTTP/3 streams, or TLS session
  tickets between normal traffic (to a Relying Party, Anchor, or Moderator
  origin) and background MOLE protocol requests to the Moderator.

# Security Considerations {#security-considerations}

* Transport security: All exchanges defined in this document MUST be carried
  over HTTPS.
* Request binding: `VOLE-IHAT` binds `challenge_digest` (covering
  `issuance_request`) into the presentation proof so an intermediary cannot
  substitute its own `IssuanceRequest` onto a Client's Endorsement presentation.
* Nullifier store integrity: Verifiers that inspect the unverified nullifier in
  a presentation to reject replays before proof verification MUST perform a
  read-only lookup and MUST NOT record a nullifier until proof verification
  succeeds, preventing unauthenticated requests from poisoning valid nullifiers
  or exhausting storage.
* Atomic Client persistence: Clients MUST atomically persist the incremented
  `show_index` before transmitting a `VOLE-IHAT` presentation so retries or
  crash recovery never reuse a `(ctx_red, show_index)` pair.

# IANA Considerations {#iana-considerations}

Rather than establishing a separate MOLE Endorsement registry, this document
registers both Privacy Pass tokens (`VOLE-AT`) and MOLE Endorsements
(`VOLE-IHAT`) in the IANA "Privacy Pass Token Types" registry under the "Privacy
Pass" registry group ({{Section 6.2 of PRIVACYPASS-AUTH}}), extending that
registry with an `Issuer-Hiding` boolean attribute that MOLE Endorsements MUST
satisfy (`Issuer-Hiding: Y`).

## Privacy Pass Token Types Registry Update {#iana-token-types-update}

IANA is requested to add the following attribute (column) to the "Privacy Pass
Token Types" registry ({{Section 6.2 of PRIVACYPASS-AUTH}}) and to add this
document as a reference for the registry:

Issuer-Hiding:
: A `Y`/`N` boolean value indicating whether token presentation hides the
  issuing Issuer (Anchor) among a verifier-chosen set of multiple public keys
  (see {{ARCHITECTURE}}), or `N/A` for reserved entries.

IANA is requested to populate `Issuer-Hiding` for all entries registered prior
to this document as follows:

* `RESERVED` entries (`0x0000`, `0x02AA`, `0x1132`, `0x2E96`, `0x3CD3`,
  `0x4473`, `0x5A63`, `0x6D32`, `0x7F3F`, `0x8D07`, `0x916B`, `0xA6A4`,
  `0xBEAB`, `0xC3F3`, `0xDA42`, `0xE944`, `0xF057`): `N/A`.
* All other previously registered entries (including `0x0001`
  `VOPRF(P-384, SHA-384)` and `0x0002` `Blind RSA (2048-bit)`): `N`.

In addition to the Designated Expert instructions in
{{Section 6.2 of PRIVACYPASS-AUTH}} ({{IANA}}), designated experts MUST verify
that every new registration specifies `Issuer-Hiding` (`Y`, `N`, or `N/A` for
reserved entries) and that any registration specifying `Issuer-Hiding: Y`
defines verification against a set of multiple public keys and satisfies the
issuer-hiding property across that set.

## Privacy Pass Token Types Registrations {#iana-token-types}

IANA is requested to register the following entries in the "Privacy Pass Token
Types" registry ({{Section 6.2 of PRIVACYPASS-AUTH}}):

| Value | Name | Publicly Verifiable | Issuer-Hiding | Reference |
| :--- | :--- | :--- | :--- | :--- |
| `0x7013` | `VOLE-AT` | Y | N | This document ({{vole-at}}), {{PoMFRIT}} |
| `0x7014` | `VOLE-IHAT` | Y | Y | This document ({{vole-ihat}}), {{VOLE-IHAT}} |
{: #tab-token-types title="Privacy Pass Token Type Registrations"}

### Token Type VOLE-AT {#iana-vole-at}

* Value: `0x7013`
* Name: `VOLE-AT`
* Token Structure: As defined in {{Section 2.2 of PRIVACYPASS-AUTH}}
* Token Key Encoding: Compressed UOV (`uov-Ip-pkc`) public key (46,591 octets;
  {{PoMFRIT}})
* TokenChallenge Structure: As defined in {{Section 2.1 of PRIVACYPASS-AUTH}}
* Publicly Verifiable: Y
* Public Metadata: N
* Private Metadata: N
* Issuer-Hiding: N
* Nk: 5643
* Nid: 32
* Change Controller: IETF
* Reference: This document ({{vole-at}}), {{PoMFRIT}}
* Notes: None

### Token Type VOLE-IHAT {#iana-vole-ihat}

* Value: `0x7014`
* Name: `VOLE-IHAT`
* Token Structure: As defined in {{presentation-creation}} of this document
  (omits `token_key_id` to preserve issuer hiding)
* Token Key Encoding: Compressed UOV (`uov-Ip-pkc`) public key (46,591 octets;
  {{VOLE-IHAT}})
* TokenChallenge Structure: As defined in {{Section 2.1 of PRIVACYPASS-AUTH}}
  (or Moderator Endorsement policy in {{overview}})
* Publicly Verifiable: Y
* Public Metadata: N
* Private Metadata: N
* Issuer-Hiding: Y
* Nk: 0 (variable-length `presentation`; 12,498 octets for 64 Anchors)
* Nid: 32 (used during issuance; omitted in `Token`)
* Change Controller: IETF
* Reference: This document ({{vole-ihat}}), {{VOLE-IHAT}}
* Notes: Supports late binding of redemption context and bounded multishow
  across an Anchor Set.

--- back

# Acknowledgments
{:numbered="false"}

TODO acknowledge.
