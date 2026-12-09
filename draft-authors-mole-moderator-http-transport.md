---
title: "MOLE Moderator HTTP Transport"
abbrev: "MOLE Moderator HTTP Transport"
category: info

docname: draft-authors-mole-moderator-http-transport-latest
submissiontype: IETF
number:
date:
consensus: true
v: 1
keyword:
 - moderation
 - endorsement
 - unlinkability
 - privacy
venue:
#  group: "Anti-Fraud Community Group"
#  type: "Community Group"
#  mail: "public-antifraud@w3.org"
#  arch: "https://lists.w3.org/Archives/Public/public-antifraud/"
  github: "Moderation-of-unLinkable-Endorsements/internet-drafts"
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-moderator-http-transport.html"

author:
 -
    fullname: Chris Wood
    organization: Cloudflare
    email: caw@heapingbits.net
 -
    fullname: Erica Kovac
    organization: Google LLC
    email: ekovac-ietf@binaryden.net
 -
    fullname: Dennis Jackson
    organization: Mozilla
    email: ietf@dennis-jackson.uk
 -
    fullname: Thibault Meunier
    organization: Cloudflare
    email: ot-ietf@thibault.uk

normative:
  ARCHITECTURE: I-D.draft-jms-mole-architecture
  CDDL: RFC8610
  HTTP: RFC9110
  HTTP-CACHING: RFC9111
  PROTOCOLS: I-D.draft-jms-mole-protocols
  WELL-KNOWN: RFC8615

informative:
  BASE64: RFC4648

...

--- abstract

MOLE targets various web user agents, such as web browsers, AI agents, and traditional automated HTTP clients. Because these all communicate using HTTP, Clients, Anchors, Moderators, and Relying Parties need an HTTP transport for the protocol flows defined by the architecture.

This document defines how Clients, Moderators, and Relying Parties coordinate use of MOLE Credentials over HTTP. This covers a Relying Party requesting a spend operation from a client, a Client initiating a spend transaction with a Moderator, and a Client resolving the spend transaction with a Moderator. It also addresses how a Client should indicate, in its application requests, that a spend has been performed with the requested moderator. The underlying abstract protocol is described in further detail in {{PROTOCOLS}}.

--- middle

# Introduction {#introduction}

{{PROTOCOLS}} defines the MOLE messages. This document carries them over
HTTP. Spend challenges are initiated via a response header when the client requests a protected resource from the Relying Party. The client responds by issuing
additional requests to the Moderator specified in the Spend solicitation. After the challenge is completed, the Client issues subsequent requests to the Relying Party with a header that the Relying Party can verify with the Moderator to establish that the spend challenge was completed successfully.

# Conventions and Definitions {#conventions-and-definitions}

{::boilerplate bcp14-tagged}

The roles Client, Anchor, and Moderator, as well as the terms Endorsement and
Credential, are defined in {{ARCHITECTURE}}. Underlying protocol messages and
operations are defined in {{PROTOCOLS}}.

This document defines the following additional term:

Relying Party:
: An HTTP origin or service hosting a protected resource that solicits MOLE
  spend operations from Clients and verifies the resulting spend proofs with a
  Moderator.

# Moderator Configuration Discovery {#moderator-configuration-discovery}

## Configuration Resource {#moderator-configuration-resource}

Each Moderator publishes its configuration at the well-known URI
({{WELL-KNOWN}}) `/.well-known/mole-moderator-configuration` on its origin
(`https://<moderator-origin>/.well-known/mole-moderator-configuration`). The
resource is retrieved via HTTP `GET` over HTTPS and MUST be returned with a
`200 OK` response and the `application/mole-moderator-configuration+json` media
type (see {{#iana-well-known}} and {{#iana-media-type}}).

Because Moderators are identified by origin, an operator hosting multiple
independent Moderator configurations MUST serve each on a distinct origin (for
example, using distinct subdomains). The configuration resource MUST NOT
require ambient credentials (such as cookies or HTTP authentication). The
endpoints referenced in the configuration (`issue_url`, `present_url`, and
`finalize_url`) SHOULD share the same origin as the configuration resource.

Moderators SHOULD include HTTP caching directives ({{HTTP-CACHING}}), such as
`Cache-Control: max-age=86400`, aligned with their key rotation cadence.
Consumers (such as consistency mirrors, distribution services, or Clients in
deployments that fetch configurations locally) SHOULD follow standard HTTP
caching semantics ({{HTTP-CACHING}}) while enforcing minimum update cadences as
described in {{#moderator-configuration-retrieval}}.

## Configuration Format {#moderator-configuration-format}

TODO: Reconcile this configuration schema with the Moderator configuration
defined in {{PROTOCOLS}}, including: field names and casing (for example,
snake_case issue_url/public_key versus kebab-case
issuance-uri/credential-key), additional fields such as `result_retention` and
`endorsements`, and whether `ciphersuite` identifiers use per-protocol
registries or are folded into `credential_type`.

A Moderator configuration is a JSON object described in CDDL {{CDDL}}:

~~~ cddl
moderator-configuration = {
  "issue_url": tstr,
  "present_url": tstr,
  ? "finalize_url": tstr,
  "credential_keys": [+ credential-key],
  * tstr => any
}

credential-key = {
  "credential_type": uint .size 2, ; MOLE Credential Type (e.g., 1 for EC-ACT)
  "ciphersuite": tstr,             ; e.g., "P256-SHA256"
  "public_key": tstr,              ; unpadded base64url serialized public key
  "credential_context": tstr,      ; unpadded base64url opaque bytes
  "balance_width": 1..64,          ; L
  "issuance": bool,                ; true for the key used for new Issuance
  * tstr => any
}
~~~

Moderator configuration SHOULD be retrieved by the client at any point before the Issuance or Presentation steps.

* `issue_url`, `present_url`, and optional `finalize_url` (present when
  {{#deferred-update}} is supported): MUST be HTTPS URLs without userinfo,
  query strings, or fragments.
* `credential_keys`: MUST be a non-empty array of active credential key
  entries. Each entry contains:
  * `credential_type`: Two-byte unsigned integer identifying the MOLE
    Credential Type registered in {{PROTOCOLS}} (for example, `1` for EC-ACT).
  * `ciphersuite`: String identifying the cryptographic parameter set and key
    format, scoped to `credential_type`, and defined by the corresponding
    credential specification (for example, `"P256-SHA256"` for EC-ACT in
    {{PROTOCOLS}}).
  * `public_key`: The Moderator's serialized public key for the specified
    `credential_type` and `ciphersuite` (for example, `SerializeElement(pkM)`
    for EC-ACT in {{PROTOCOLS}}), encoded using unpadded base64url (Section 5
    of {{BASE64}}, without padding).
  * `credential_context`: Opaque byte string identifying the epoch or policy
    for Credentials under the key, encoded using unpadded base64url (Section 5
    of {{BASE64}}, without padding). Clients MUST reject entries whose decoded
    `credential_context` exceeds the maximum length allowed by the credential
    specification (for example, 65534 bytes for EC-ACT in {{PROTOCOLS}}).
  * `balance_width`: Integer `L` in `1..64`, fixed for the lifetime of the key
    and credential context.
  * `issuance`: Boolean indicating whether the entry is used for new Issuance.
* A Moderator MUST NOT publish more than one entry with `"issuance": true`
  (an issuance key) for the same `(credential_type, ciphersuite)` pair, and
  Clients MUST reject configurations that violate this. Moderators SHOULD
  normally publish a single issuance key overall and publish multiple issuance
  keys only during a bounded protocol or ciphersuite migration. When initiating
  a new Issuance flow ({{#issuance}}), Clients MUST use an issuance key for a
  supported `(credential_type, ciphersuite)` (selecting by client preference if
  multiple supported issuance keys are present). Entries with
  `"issuance": false` are retiring keys that remain active for Presentation and
  updates of existing Credentials and MUST NOT be used for new Issuance.
* Clients MUST ignore unknown members in the configuration object and in
  `credential_keys` entries, and skip `credential_keys` entries with an
  unsupported `credential_type` or `ciphersuite`, for forward compatibility.
* Clients MUST reject configurations that violate protocol-specific key
  invariants for a supported `(credential_type, ciphersuite)` (for example,
  colliding `truncated_key_id` values across active EC-ACT entries in
  {{PROTOCOLS}}).
* To rotate keys or credential contexts without immediately invalidating
  in-flight or stored Credentials during configuration rollout, a Moderator MAY
  publish both the retiring entry (`"issuance": false`) and the new issuance
  entry (`"issuance": true`) in `credential_keys` during a transition period
  and remove the old entry once the transition completes. Moderators SHOULD
  keep the number of active entries small (typically one in steady state and
  two during rotation), and Clients SHOULD enforce a small upper bound on the
  number of entries in `credential_keys` and reject configurations that exceed
  it, to avoid splitting the client anonymity set (see
  {{privacy-considerations}}).

For example (non-normative):

~~~ http
GET /.well-known/mole-moderator-configuration HTTP/1.1
Host: moderator.example
~~~

~~~ http
HTTP/1.1 200 OK
Content-Type: application/mole-moderator-configuration+json
Cache-Control: max-age=86400

{
  "issue_url": "https://moderator.example/issue",
  "present_url": "https://moderator.example/present",
  "finalize_url": "https://moderator.example/finalize",
  "credential_keys": [
    {
      "credential_type": 1,
      "ciphersuite": "P256-SHA256",
      "public_key": "AjRx...",
      "credential_context": "bW9kZXJhdG9yLXYx",
      "balance_width": 16,
      "issuance": true
    }
  ]
}
~~~

## Configuration Retrieval and Consistency {#moderator-configuration-retrieval}

Clients SHOULD obtain or verify Moderator configurations through a mechanism that provides configuration consistency across Clients (see the "Configuration Consistency and Partitioning Attacks" section of {{ARCHITECTURE}}) and SHOULD NOT fetch configurations directly from the Moderator on demand during a challenge. Avoiding on-demand fetches during a challenge also eliminates an extra synchronous round trip before completing a spend, in addition to the privacy protections in {{#privacy-considerations}}.

A configuration distribution or consistency mechanism (such as a consistency
mirror, transparency log, or vendor-distributed bundle) that retrieves
configurations from a Moderator for delivery to Clients MUST:

* Fetch the Moderator configuration over HTTPS with strict TLS certificate
  validation.
* Validate the configuration schema and bounds, including requiring HTTPS
  endpoint URLs, enforcing a small upper bound on `credential_keys`, and
  verifying protocol-specific invariants (such as non-colliding
  `truncated_key_id` values in {{PROTOCOLS}}).
* Enforce a minimum update or caching cadence (rate-limiting how frequently
  updates from a Moderator are accepted and published) so a Moderator cannot
  rapidly churn keys or contexts to partition Clients.
* Distribute a single globally consistent snapshot to Clients (for example,
  via a consistency mirror, transparency log such as Key Transparency or
  SCITT, or a signed out-of-band bundle; see {{ARCHITECTURE}}).

# Relying Party Spend Solicitation

A Client's initial request to a Relying Party MUST NOT carry any MOLE-specific headers.

## Asynchronous MOLE Challenge {#async-mole-challenge}

~~~
GET /protected-content HTTP/1.1
Host: origin.example
~~~

In response to an initial Client request for a MOLE-protected resource, a Relying Party SHOULD return a response with the status code and content corresponding to the requested operation as defined in {{HTTP}}. In addition to this, it MUST specify a `Mole-Spend-Challenge` header.

~~~
HTTP/1.1 200
Mole-Spend-Challenge:
  moderator_url="https://moderator.example/moderator_api/"
  response_url="https://origin.example/challenge-response/"
  spend=2
  max-top-up=1,
  spend_context="abc..."

PROTECTED CONTENT
~~~

## Synchronous MOLE Challenge {#sync-mole-challenge}

The Relying Party MAY, instead, return a response with a `401 Unauthorized` and a `WWW-Authenticate: Mole 0` header (required on `401` responses by Section 15.5.2 of {{HTTP}}), in addition to the `Mole-Spend-Challenge` described above. In this case, the Relying Party MUST NOT grant access to the protected resource or perform the requested action.

TODO: Define the syntax and semantics of the `0` parameter in
`WWW-Authenticate: Mole 0` (for example, whether it is a version token or a
minimal {{HTTP}} Section 11.3 `token68`/`auth-param` placeholder) and
reconcile it with `draft-jms-mole-http-transport`.

~~~
HTTP/1.1 401
WWW-Authenticate: Mole 0
Mole-Spend-Challenge:
  moderator_url="https://moderator.example/moderator_api/"
  response_url="https://origin.example/challenge-response/"
  spend=2
  max-top-up=1,
  spend_context="abc..."

FALLBACK CONTENT
~~~

If the Relying Party opts to return a 401 in this manner, it SHOULD include content in the body of the response that directs the user or host process to an alternative means by which the client can access the underlying resource.

The Client, upon receipt of a `WWW-Authenticate: Mole 0` and `Mole-Spend-Challenge`-bearing response with a 401 status code, SHOULD defer use of the content until the operation has been retried after completing the Presentation flow.

A "Suitable Credential" is defined as a Credential with the following properties:

 * Not currently "in use" by another spend transaction.
 * The issuer matches the `moderator_url`'s origin.
 * Its `credential_type`, `ciphersuite`, key, and `credential_context` match an active entry in the Moderator's `credential_keys` configuration (whether its `issuance` flag is `true` or `false`).
 * The current balance equals or exceeds `spend`.
 * The current balance has sufficient headroom to accommodate `max-top-up`.

Client implementations may have additional criteria in place to mitigate privacy risks.  A Client MUST NOT proceed with a Credential which does not conform to these properties.

If the Client does not have access to Suitable Credential, the Client SHOULD begin the Issuance flow.

If the Client does have access to a Suitable Credential, the Client SHOULD select a Suitable Credential with which to begin the Presentation flow.

# Issuance {#issuance}

A "Suitable Endorsement" is defined as an Endorsement with the following properties:

* Accepted by the Moderator that the Client is interacting with.
* Not marked as "used" or "in use" for the current Moderator.

Client implementations may have additional criteria in place to mitigate privacy risks. A Client MUST NOT proceed with an Endorsement which does not conform to these properties.

If the Client does not have a Suitable Endorsement and has deferred handling of the content as described in {{sync-mole-challenge}}, the Client MUST render or return the content as usual.

To begin issuance of a new Credential, the Client selects a supported issuance key (`"issuance": true`) from the Moderator's `credential_keys` configuration (see {{#moderator-configuration-discovery}}) and issues an empty POST request to the `issue_url` defined in the moderator's configuration.

TODO(caw): Serialization in this section.
TODO(ekovac): Keep track of what state the Client and Server need to preserve to complete the exchange.

~~~
POST /issue HTTP/1.1
Host: moderator.example
~~~

The Moderator then MUST respond with a Redemption Challenge:

~~~
HTTP/1.1 200
Cache-Control: no-store

<bytes of RedemptionChallenge>
~~~

The Client then MUST respond with a Redemption Challenge and IssuanceRequest, serialized as follows:

TODO: SERIALIZATION

~~~
POST /issue HTTP/1.1
Host: moderator.example

<bytes of Redemption and IssuanceRequest>
~~~

The Moderator then verifies the supplied Redemption as defined in VOLE-IHAT. If this verification succeeds, the Moderator MUST respond with an IssuanceRespone, serialized as follows:

TODO: SERIALIZATION

~~~
HTTP/1.1 200 OK
Cache-Control: no-store

<bytes of IssuanceResponse>
~~~

The Client finalizes the response as defined in VOLE-ACT and stores the result as a Credential.

If the Redemption and IssuanceRequest are an incorrect size or otherwise malformed, the Moderator MUST respond with a `400 Bad Request` status code; if the Redemption fails to verify, the Moderator MUST respond with a `403 Forbidden` status code.

TODO(ekovac): Provide some optional debugging states? "If the Redemption corresponds to an Endorsement already seen by this Moderator, the Moderator MAY return 409 Conflict instead."

If issuance is accepted, the Client SHOULD select the new Credential and begin the Presentation flow.

If issuance fails, the Client MUST render or return the content of the initial response from the Relying Party if it had been deferred as described in {{sync-mole-challenge}}.

# Presentation {#client-presentation-request}

The Client MUST atomically mark the selected Credential as in-use.

The Client constructs a PresentationAndUpdate bytestring from the selected Credential as well as the parameters from the `Mole-Spend-Challenge` provided by the Relying Party. This is then sent by the Client to the Moderator in a POST request.

TODO: SERIALIZATION

~~~
POST /present HTTP/1.1
Host: moderator.example
Content-Type: application/json

{
  "origin": "origin.example",
  "spend": 2,
  "max_top_up": 1,
  "spend_context": "abc..."
  "presentation": "<base64url-encoded PresentationAndUpdate>"
}
~~~

The Moderator uses the supplied parameters to verify the Presentation. If the verification succeeds, the Moderator MUST respond with a spend proof. The Moderator response MAY also include an update.

~~~
HTTP/1.1 200
Content-Type: application/json
Cache-Control: no-store
{
  "update": <b64 bytes of Update>
  "spend_proof": <b64 bytes of SpendProof>
}
~~~

If the JSON or presentation bytestring offered by the client is incomplete or malformed, the Moderator MUST send a `400 Bad Request` response. If the presentation offered by the client fails to verify, the Moderator MUST send a `403 Forbidden` response.

TODO(ekovac): Provide some optional debugging states? "If the Redemption corresponds to a Credential already seen by this Moderator, the Moderator MAY return 409 Conflict instead."

## Presentation Response Handling {#client-presentation-response-handling}

If the Client receives a successful response with a `spend_proof` and an `update`, the Client finalizes and updates the Credential, storing it as a new Credential and removing the presented Credential from storage, then proceeds to {{response-to-relying-party}}.

If the Client receives a successful response with a `spend_proof` but no `update`, the Client proceeds to Deferred Update ({{deferred-update}}).

If the Client receives a 400-range error response, it MUST remove the presented Credential. If handling of the content from the initiating Relying Party response has been deferred as described in {{sync-mole-challenge}}, the client MUST render or return it.

# Responding to Relying Party Spend Solicitation {#response-to-relying-party}

Once the Client has a `spend_proof`, the Client issues a request to the `response_url` specified in the `Mole-Spend-Challenge` header sent by the Relying Party.

TODO(ekovac): This request should be able to set cookies for origin.example, and potentially should also send existing ones? In browser parlance, an authenticated request. Does that belong here?

~~~
POST /challenge-response HTTP/1.1
Host: origin.example

<bytes of spend_proof>
~~~

The Relying Party verifies the `spend_proof` using an implementation-defined mechanism. If the `spend_proof` is successfully verified, the Relying Party MUST send a successful response.

~~~
HTTP/1.1 2xx
Cache-Control: no-store
~~~

ASIDE: The Relying Party will likely set a cookie or mark some properties of the client in its own application state in order to permit the Client access to protected content.

If the handling of the content from the initiating Relying Party response has been deferred as described in {{sync-mole-challenge}}, the Client MUST retry that request and handle the content as usual.

# Deferred Update {#deferred-update}

If the Client did not receive an `update` in response to completing the Presentation flow, the Client MUST send the `spend_proof` as a header on subsequent requests to the Relying Party origin:

~~~
GET /another-protected-page HTTP/1.1
Host: origin.example
Mole-Spend-Proof: proof=<b64 bytes of spend_proof>
~~~

If the Client had deferred handling of the content as described in {{sync-mole-challenge}}, the Client MUST retry the request with the `Mole-Spend-Proof` header set as above and handle the response as usual.

## Relying Party Initiated Update

In order to allow the Client to receive the updated Credential, The Relying Party SHOULD respond to a subsequent request from the Client with a `Mole-Update` header:

~~~
HTTP/1.1 200 OK
Mole-Update: spend_proof=<b64 bytes of spend_proof>; close_context=<b64 bytes of close context>

REQUESTED CONTENT
~~~

If the Client receives a response from the Relying Party that contains this header, the Client MUST send a POST request to the Moderator at the URL specified by the `finalize_url` in its configuration using the `close_context` supplied by the relying party and the `spend_proof` used during this transaction.

~~~
POST /finalize HTTP/1.1
Host: moderator.example
{
  "spend_proof": <b64 bytes of SpendProof>,
  "close_context": <b64 encoding of close_context from server>
}
~~~

If the `spend_proof` and `close_context` are valid, the moderator MUST respond with an update:

~~~
HTTP/1.1 200 OK
Cache-Control: no-store

<bytes of update>
~~~

TODO(ekovac): Expand this out a bit, probably these all have to be Bad Request with some optional debugging behavior.
If the `spend_proof` or `close_context` are not valid, the moderator MUST respond with a 400-series code.

On success, the Client finalizes the update into a new Credential and MUST replace the presented Credential in storage. On an error, the Client MUST discard the presented Credential.

## Client Initiated Update

The Client may request an early update of the presented Credential by making a request to the Moderator's `finalize_url` with only the spend-proof:

~~~
POST /finalize HTTP/1.1
Content-Type: application/json

{
  "spend_proof": <b64 bytes of SpendProof>
}
~~~

If the `spend_proof` is valid, the moderator SHOULD respond with an update:

~~~
HTTP/1.1 200 OK
Cache-Control: no-store

<bytes of update>
~~~

On success, the Client finalizes the update into a new Credential and MUST replace the presented Credential in storage. On an error, the Client MUST discard the presented Credential.

# Privacy Considerations {#privacy-considerations}

* **Configuration consistency and on-demand discovery:** Fetching Moderator
  configurations dynamically during a navigation allows a malicious Moderator to
  serve distinct `public_key` or `credential_context` values to specific
  Clients (split-view partitioning that destroys unlinkability) and leaks visit
  timing to the Moderator even when the Client aborts. Client implementations
  SHOULD obtain or verify Moderator configurations in a globally consistent
  manner (see the "Key Rotation and Discovery" and "Privacy Considerations"
  sections of {{PROTOCOLS}}, and the "Configuration Consistency and
  Partitioning Attacks" section of {{ARCHITECTURE}}) rather than fetching them
  directly on demand. (Non-browser deployments with weaker consistency
  requirements may manage configurations locally with strict update rate limits,
  as noted in the same section of {{ARCHITECTURE}}.)
* **Key and context rotation:** Every active `(credential_type, ciphersuite,
  public_key, credential_context)` entry in `credential_keys` partitions the
  anonymity set of Clients holding Credentials under it (see the "Privacy
  Considerations" section of {{PROTOCOLS}}). An
  adversarial Moderator could publish many distinct entries to isolate small
  subsets of Clients. Moderators SHOULD publish multiple entries only during
  bounded key, context, or algorithm migration windows (typically at most two),
  and Clients SHOULD enforce a small upper bound on the number of active
  entries (for example, rejecting configurations with more than a handful of
  keys).
* **Uncredentialed Moderator requests (sidecar isolation):** Background
  protocol requests from the Client to the Moderator (`issue_url`,
  `present_url`, and `finalize_url`) MUST omit ambient credentials (such as
  cookies, HTTP authentication headers, and client TLS certificates) and bypass
  shared HTTP caches so the Moderator cannot link an anonymous Credential
  operation to a logged-in session or cached identifier on the Moderator's
  origin.
* **Connection and transport isolation (cross-site connection pooling):**
  Clients MUST NOT reuse TCP connections, HTTP/2 or HTTP/3 streams, or TLS
  session tickets between normal traffic (to a Relying Party or to the
  Moderator's origin) and background MOLE protocol requests to the Moderator.
  Sharing transport-layer state across these contexts allows the Moderator to
  link anonymous Credential operations to identifying traffic.
* **Protocol header isolation:** Clients that host untrusted application code
  (such as web browsers executing page scripts) SHOULD NOT expose MOLE protocol
  headers (`Mole-Spend-Challenge`, `Mole-Update`, and `Mole-Spend-Proof`) to
  untrusted application code, to prevent script-level credential harvesting,
  tracking, or replay.

# Security Considerations {#security-considerations}

All exchanges defined in this document MUST be carried over HTTPS.

# IANA Considerations {#iana-considerations}

## Well-Known "mole-moderator-configuration" URI {#iana-well-known}

This document requests IANA to register the following entry in the "Well-Known
URIs" registry ({{WELL-KNOWN}}):

URI Suffix:
: `mole-moderator-configuration`

Change Controller:
: IETF

Specification Document(s):
: This document ({{#moderator-configuration-discovery}})

Status:
: permanent

Related Information:
: None

## Media Type: application/mole-moderator-configuration+json {#iana-media-type}

This document requests IANA to register the following media type in the "Media
Types" registry:

Type name:
: application

Subtype name:
: mole-moderator-configuration+json

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary (UTF-8 encoded JSON)

Security considerations:
: See {{#security-considerations}} and {{#privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document

Applications that use this media type:
: Services implementing the MOLE Moderator role, configuration consistency or
  distribution services, and MOLE Clients.

Fragment identifier considerations:
: N/A

Additional information:
: * Deprecated alias names for this type: N/A
  * Magic number(s): N/A
  * File extension(s): N/A
  * Macintosh file type code(s): N/A

Person & email address to contact for further information:
: See the Authors' Addresses section of this document.

Intended usage:
: COMMON

Restrictions on usage:
: N/A

Author:
: See the Authors' Addresses section of this document.

Change controller:
: IETF

## Authentication Scheme

This document registers the `Mole` authentication scheme, as defined in
{{sync-mole-challenge}}, in the "HTTP Authentication Schemes"
registry.

## HTTP Field Names

This document registers the `Mole-Spend-Challenge`, `Mole-Spend-Proof`, and
`Mole-Update` field names in the "Hypertext Transfer Protocol (HTTP) Field Name
Registry".

--- back

# Acknowledgments
{:numbered="false"}

TODO acknowledge.
