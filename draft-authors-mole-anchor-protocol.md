---
title: "The MOLE Endorsement Protocol"
abbrev: "The MOLE Endorsement Protocol"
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
  VOLE-IHAT:
    title: "VOLE-IHAT"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html
  HTTP: RFC9110
  HTTP-CACHING: RFC9111
  TLS13: RFC8446
  PRIVACYPASS-AUTH: RFC9577
  PRIVACYPASS-PROTOCOLS: RFC9578
  SHS: RFC6234
  IANA: RFC8126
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
  MODERATOR:
    title: "The MOLE Moderator Protocol"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-moderator-protocol.html

...

--- abstract

This document defines the MOLE Endorsement Protocol, an HTTP-based protocol by
which Clients obtain unlinkable Endorsements from Anchors. Clients exchange
Endorsements for Credentials in the MOLE Moderator Protocol. This document
specifies the Client and Anchor flows for producing Endorsements, as well as
the cryptographic rules for presenting and verifying them. It also registers
two post-quantum Privacy Pass token types.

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

The Client first finalizes the Anchor's issuance response into a stored
Endorsement, and later presents it to a Moderator under a locally derived
presentation context. The presentation hides which Anchor in the Moderator's
Anchor Set issued the Endorsement.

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

When a Client needs a new Moderator Credential, it consults the Moderator
configuration ({{MODERATOR}}) for an accepted Endorsement policy, including
the ordered Anchor Set, issuance context, and presentation limit. The
Moderator's `issue_url` is for Credential issuance; the Anchor's `grant_url`
is for obtaining an Endorsement.

Endorsement `type` values come from the Privacy Pass "Token Types" registry
({{iana-token-types}}). Because MOLE Endorsements MUST be issuer-hiding
({{ARCHITECTURE}}), `type` MUST have `Issuer-Hiding: Y` in that registry (such
as `VOLE-IHAT`), and MOLE Clients MUST reject types with `Issuer-Hiding: N`
(such as `VOLE-AT`).

MOLE does not use an interactive challenge from the Moderator for Endorsement
presentation. Instead, late binding lets the Client derive the presentation
context locally and present a matching stored Endorsement directly
({{endorsement-presentation}}), obtaining one from an accepted Anchor first only if
needed ({{issuance}}).

# Endorsement Presentation {#endorsement-presentation}

An Endorsement presentation takes a stored `endorsement`, an accepted
Endorsement `policy`, a `redemption_context`, a `challenge_digest`, a fresh
`show_index`, and randomness `rng`. The caller supplies the context and digest
after the Endorsement has been issued. For Moderator Credential issuance, the
Moderator Protocol defines how the Client and Moderator derive these inputs
from the Moderator origin and the encoded Credential issuance request
({{MODERATOR}}). This specification does not derive them.

An Endorsement type used by MOLE MUST support late binding to the 16-octet
`redemption_context` and 32-octet `challenge_digest` supplied by the caller.
Its presentation operation MUST bind both into the Token's proof,
and its verification operation MUST reject a Token bound to different values.
Each type specifies its own Anchor Set construction, presentation encoding,
verification, and nullifier derivation. It MUST hide the issuing Anchor
within the accepted Anchor Set, support the configured presentation limit
and a `show_index` for each presentation, and provide a nullifier suitable
for the Moderator's replay check ({{MODERATOR}}).

Conceptually, a Client presents a stored Endorsement using the accepted
policy, a fresh show index, and these MOLE-layer values:

~~~
token = PresentEndorsement(
    endorsement, policy, redemption_context, challenge_digest, show_index, rng)
~~~

The Moderator dispatches Token verification to the selected Endorsement type
using the same policy and values. `PresentEndorsement` denotes this abstract
operation; the Token type specifies the cryptographic API and wire encoding.
The concrete token types below are profiles of this interface; they do not
restrict which registered issuer-hiding Endorsement types MOLE can use.

# Anchor Configuration {#anchor-configuration}

Anchors publish their Endorsement grant endpoint (`grant_url`, the
`issuer-request-uri` in the Privacy Pass directory) and public keys
(`token-keys`) using the Privacy Pass Issuer Directory resource
(`/.well-known/private-token-issuer-directory`, media type
`application/private-token-issuer-directory`) defined in
{{Section 4 of PRIVACYPASS-PROTOCOLS}}. A Moderator publishes each accepted
Anchor's `grant_url` and public key in its Endorsement policy ({{MODERATOR}}).
Clients MUST use a `grant_url` associated with the selected Anchor key.

For `VOLE-AT` (`0x7013`) and `VOLE-IHAT` (`0x7014`), each `token-key` is the
46,591-octet compressed UOV (`uov-Ip-pkc`) public key `pk` ({{PoMFRIT}},
{{VOLE-IHAT}}). Keys MUST NOT be reused across token types or other protocols.
The 32-octet key identifier is `token_key_id = SHA-256(pk)` ({{SHS}}), and
`truncated_token_key_id` is its least-significant octet
({{Section 6.5 of PRIVACYPASS-PROTOCOLS}}).

# VOLE-AT Token Type {#vole-at}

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

Including `challenge_digest` in `token_input` binds the resulting signature
to the `TokenChallenge` used by the Client. This `VOLE-AT` challenge is part of
standard Privacy Pass issuance and is unrelated to MOLE Endorsement
presentation.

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
`grant_url` with `Content-Type: application/private-token-request` and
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

# VOLE-IHAT Token Type {#vole-ihat}

Token type `0x7014` (`VOLE-IHAT`, {{VOLE-IHAT}}) defines a publicly verifiable,
issuer-hiding (`Issuer-Hiding: Y`) MOLE Endorsement protocol over `uov-Ip-pkc`.
Only the 16-octet `issuance_context` is bound at issuance; the Anchor
Set, `redemption_context`, `challenge_digest`, and `show_index` are bound at
presentation time. Because `issuance_context` is known to both the Anchor and
the Moderator, it MUST be a coarse-grained value shared across Clients and
Anchors (such as a global issuance epoch) so colluding Anchors and Moderators
cannot link presentations.

> Editor note. The VOLE-IHAT draft cited above still describes an earlier
> construction in which the redemption context is fixed at issuance. The
> late-binding construction described here matches the `vole-mole-rs` API;
> the VOLE-IHAT draft needs to be updated before these specifications are
> finalized.

## Endorsement Issuance {#issuance}

### Client-to-Anchor Request {#vole-ihat-request}

Given `issuance_context` (16 octets) and the Anchor's `pk`, the Client
generates a blinded issuance request and retains `pending`:

~~~ rust
let (pending, blinded_request) = ihat::issue_request(&issuance_context, rng);
~~~

The Client constructs `TokenRequest` and sends it via HTTP `POST` ({{HTTP}}) to
the Anchor's `grant_url`:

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
    ihat::issue_response(&sk, &blinded_request, &issuance_context);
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
finalizes and stores the reusable `endorsement` associated with
`(pk, issuance_context)` (discarding `pending` whether finalization succeeds
or fails):

~~~ rust
let endorsement = pending.finalize_issue(&pk, &encoded_response);
~~~

## Presentation {#vole-ihat-presentation}

VOLE-IHAT Endorsement presentation MUST be issuer-hiding across the Moderator's
Anchor Set ({{ARCHITECTURE}}): the Client proves in zero knowledge that one of
the Anchors in `anchor_pks` issued `endorsement` for `issuance_context`
without revealing which Anchor issued it or linking the presentation to
issuance. Before presenting, the Client MUST verify that the policy's token
type has `Issuer-Hiding: Y` ({{iana-token-types}}) and that the issuing Anchor's `pk` is
contained in `anchor_pks`.

### Presentation Creation {#presentation-creation}

The Client receives `redemption_context` and `challenge_digest` from the
calling flow ({{endorsement-presentation}}). For Moderator Credential issuance,
they are computed as specified in {{MODERATOR}}. The `challenge_digest`
parameter of the IHAT API does not require an interactive Moderator challenge.

Given the ordered list of distinct Anchor public keys `anchor_pks`,
`issuance_context`, and `presentation_limit` (`>= 1`) from the Moderator's
configuration, plus the next unused `show_index`
(`0 <= show_index < presentation_limit`) for
`(endorsement, redemption_context)`, the Client computes:

~~~ rust
let anchors = ihat::AnchorSet::new(&anchor_pks).expect("valid Anchor Set");
let redeem_config = ihat::RedeemConfig::new(
    &anchors, issuance_context, redemption_context, presentation_limit)
    .expect("valid policy");

let presentation = endorsement.redeem_request(
    &redeem_config, &challenge_digest, show_index, rng).expect("valid Endorsement");
~~~

`anchor_pks` MUST preserve the exact key order in the Moderator's configuration.
The Client MUST atomically increment and persist `show_index` for
`(endorsement, redemption_context)` before sending the request.

The `VOLE-IHAT` `Token` omits `token_key_id` so the issuing Anchor is hidden:

~~~ tls-presentation
struct {
    uint16_t token_type = 0x7014; /* Type VOLE-IHAT */
    uint8_t challenge_digest[32];
    uint8_t presentation[Npresentation];
} Token;
~~~

`Npresentation` depends on `|anchor_pks|` (12,498 octets for 64 Anchors).
The `token` field of the Moderator's issuance request ({{MODERATOR}})
contains the base64url encoding of this `Token`. The Moderator Protocol
specifies how the Token and Credential `IssuanceRequest` are transported
together and how a verified Endorsement is used to issue a Credential.

### Presentation Verification {#presentation-verification}

The verifier receives `redemption_context` and `challenge_digest` from the
calling flow ({{endorsement-presentation}}). It decodes `Token`, checks
`Token.token_type == 0x7014`, and MUST reject a mismatched
`Token.challenge_digest`. It then verifies `Token.presentation`
against the ordered `anchor_pks` without learning which Anchor issued the
Endorsement:

~~~ rust
let anchors = ihat::AnchorSet::new(&anchor_pks).expect("valid Anchor Set");
let redeem_config = ihat::RedeemConfig::new(
    &anchors, issuance_context, redemption_context, presentation_limit)
    .expect("valid policy");

let nullifier = ihat::finalize_redeem(
    &redeem_config, &presentation, &challenge_digest);
~~~

Verification fails if `finalize_redeem` returns no nullifier. On success it
returns a nullifier that is identical on repeated presentations of the same
Endorsement with the same `(issuance_context, redemption_context, show_index)`,
regardless of the Anchor Set or `challenge_digest`. Nullifiers for different
Moderator contexts or show indices are unlinkable. The Moderator's atomic
replay check and Credential issuance are specified in {{MODERATOR}}.

> Implementation note. A verifier can perform a read-only replay lookup
> on the unverified nullifier prefix of `Token.presentation` before verifying
> the proof. It must not record that nullifier until verification succeeds.

# Longfellow Endorsement Protocol {#longfellow}

TODO: Specify the Longfellow Endorsement protocol, including its presentation
proof and nullifier verification.

> Previous work includes https://datatracker.ietf.org/doc/html/draft-jms-mole-protocols-01#name-longfellow and `longfellow-by-cjpatton`.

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
* Moderator-side transport isolation: The Moderator Protocol defines the
  isolation requirements for background Credential issuance requests
  ({{MODERATOR}}).

# Security Considerations {#security-considerations}

* Transport security: All exchanges defined in this document MUST be carried
  over HTTPS.
* Request binding: Every MOLE Endorsement type binds the caller-supplied
  `redemption_context` and `challenge_digest` into the presentation proof.
  The Moderator Protocol defines these inputs to prevent an intermediary from
  substituting its own Credential `IssuanceRequest` or changing the Moderator
  context ({{MODERATOR}}).
* Nullifier store integrity: Verifiers that inspect the unverified nullifier in
  a presentation to reject replays before proof verification MUST perform a
  read-only lookup and MUST NOT record a nullifier until proof verification
  succeeds, preventing unauthenticated requests from poisoning valid nullifiers
  or exhausting storage.
* Atomic Client persistence: Clients MUST atomically persist the incremented
  `show_index` before transmitting a `VOLE-IHAT` presentation so retries or
  crash recovery never reuse a `(redemption_context, show_index)` pair.

## Formal Verification Summary (Non-Normative) {#formal-verification-summary}

This subsection is non-normative and indexes the work-in-progress,
machine-checked Lean 4 (Verso) specification and concrete, query-bounded
game-based proof suite under `lean/`; independent human cryptographic review
has not yet occurred. Book-page paths below are relative to the rendered Verso
output directory `lean/_site/` (built by `lake exe mole-spec-book` or published
as the `mole-spec-book` CI artifact); see
`Assumptions-and-Axiom-Ledger/index.html` for the full assumption and axiom
ledger.

The suite currently formalizes the salted, proof-free, late-binding variant of
`VOLE-IHAT` (whereas this document describes unsalted, proof-bearing,
late-binding issuance; `VOLE-AT` and `Longfellow` are not modeled). It uses a
plain-model stateless extractor and simulator, with no running-time bound on
extractors or reductions (so computational meaning requires efficient
extractors), and without a Fiat-Shamir VOLEitH random-oracle or UOV
hash-and-sign bridge.

{: newline="true"}
Zero-grant unforgeability and bounded multishow:
: Theorems: `MoleSpec.Endorsement.S1`, `MoleSpec.Endorsement.S2`.
  Module: `lean/MoleSpec/Endorsement/Security.lean`.
  Book: `Endorsements/index.html`.
  Scope: Single fixed policy and all-honest Anchor Set.

One-more unforgeability reduction:
: Theorem: `MoleSpec.Endorsement.ihatOneMoreAdv_le`.
  Module: `lean/MoleSpec/Endorsement/Discharge.lean`.
  Book: `Endorsements/index.html`.
  Scope: Plain-model stateless extractor with no running-time bound on the
  extractor or reduction; single fixed policy and all-honest Anchor Set.

Request and origin binding (single target):
: Theorems: `MoleSpec.Endorsement.S3a`, `MoleSpec.Endorsement.S3b`,
  `MoleSpec.Endorsement.bindingTrace_scheme_advantage_le`.
  Module: `lean/MoleSpec/Endorsement/Binding.lean`.
  Book: `Endorsements/index.html`.
  Scope: Single-target, single-show, same-nullifier, with unkeyed `Binding`;
  `bindingTrace_scheme_advantage_le` pays the later-verifier probability (up to
  `1` for colluding malicious Anchors).

Binding malleability discharge:
: Theorem: `MoleSpec.Endorsement.malleability_discharge`.
  Module: `lean/MoleSpec/Endorsement/Target.lean`.
  Book: `Endorsements/index.html`.
  Scope: Single-target, single-show, same-nullifier reduction with no
  running-time bound on the extractor or reduction.

Grant, cross-Moderator, and multishow unlinkability:
: Theorems: `MoleSpec.Endorsement.P_GRANT`, `MoleSpec.Endorsement.P_CROSS`,
  `MoleSpec.Endorsement.P_MULTI`, `MoleSpec.Endorsement.ihatSimAdv_le`.
  Module: `lean/MoleSpec/Endorsement/Privacy.lean`.
  Book: `Endorsements/index.html`.
  Scope: Fixed admissible batch schedules.

Scheme-level request and view bridges:
: Theorems: `MoleSpec.Endorsement.IhatScheme.issueReq_eval`,
  `MoleSpec.Endorsement.IhatScheme.redeemReq_eq`,
  `MoleSpec.Endorsement.realView_scheme_advantage_le`.
  Modules: `lean/MoleSpec/Endorsement/Defs.lean`,
  `lean/MoleSpec/Endorsement/Hybrid.lean`.
  Book: `Endorsements/index.html`.
  Scope: `redeemReq_eq` assumes per-signature `NoLaterVerifier`;
  `realView_scheme_advantage_le` pays the later-verifier probability (up to `1`
  for colluding malicious Anchors).

Nullifier-key secrecy:
: Theorems: `MoleSpec.Endorsement.H1`, `MoleSpec.Endorsement.H1_discharge`.
  Module: `lean/MoleSpec/Endorsement/KeySecrecy.lean`.
  Book: `Endorsements/index.html`.
  Scope: Baseline `1 / |Nullifier|`; assumes PRF security over all of
  `Context x Fin 65536` (including index `65535`).

Cross-Moderator linking without distinct context:
: Theorems: `MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS`,
  `MoleSpec.Endorsement.fixedCtxRed_planAdv_ge`,
  `MoleSpec.Endorsement.CrossPlan.collision_le`.
  Module: `lean/MoleSpec/Endorsement/Necessity.lean`.
  Book: `Endorsements/index.html`,
  `Counterexamples-and-Sharpness/index.html`.
  Scope: `MoleSpec.Endorsement.CrossPlan.collision_le` is documented on
  `Endorsements/index.html`; the linking counterexamples are also cataloged on
  `Counterexamples-and-Sharpness/index.html`.

Replay and binding necessity:
: Theorems: `MoleSpec.Endorsement.unboundDigest_S3a_prob_one`,
  `MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one`,
  `MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3`.
  Module: `lean/MoleSpec/Endorsement/Necessity.lean`.
  Book: `Endorsements/index.html`,
  `Counterexamples-and-Sharpness/index.html`.
  Scope: Probability-1 replay counterexamples when the request digest,
  redemption context, or proof challenge binding is omitted.

Issuance-context tag and salt ablations:
: Theorems: `MoleSpec.Endorsement.ctxFreeTag_breaks_S1`,
  `MoleSpec.Endorsement.ctxFreeTag_breaks_S2`,
  `MoleSpec.Endorsement.tag_and_salt_ablation`.
  Module: `lean/MoleSpec/Endorsement/Necessity.lean`.
  Book: `Endorsements/index.html`,
  `Counterexamples-and-Sharpness/index.html`.
  Scope: The salt conjunct of `tag_and_salt_ablation` shows ignored-salt
  signature malleability only, not an unsalted-tag or `S1`/`S2` break.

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
