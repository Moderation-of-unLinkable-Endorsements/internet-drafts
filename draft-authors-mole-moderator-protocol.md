---
title: "The MOLE Moderator Protocol"
abbrev: "The MOLE Moderator Protocol"
category: info

docname: draft-authors-mole-moderator-protocol-latest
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
  github: "Moderation-of-unLinkable-Endorsements/internet-drafts"
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-moderator-protocol.html"

author:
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
 -
    fullname: Benjamin VanderSloot
    organization: Mozilla
    email: ietf@benvds.com
 -
    fullname: Christopher A. Wood
    organization: Cloudflare
    email: caw@heapingbits.net

normative:
  ARCHITECTURE: I-D.draft-jms-mole-architecture
  BASE64: RFC4648
  CBOR: RFC8949
  CDDL: RFC8610
  COSE: RFC9052
  COSE-ALG: RFC9053
  COSE-THUMBPRINT: RFC9679
  ENDORSEMENT:
    title: "The MOLE Endorsement Protocol"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-anchor-protocol.html
  HTTP: RFC9110
  HTTP-CACHING: RFC9111
  HTTP-IMMUTABLE: RFC8246
  I2OSP: RFC8017
  ORIGIN: RFC6454
  SHS: RFC6234

informative:
  COSE-AKP: RFC9964
  IANA: RFC8126
  VOLE-ACT:
    title: "VOLE-ACT"
    author:
      - ins: T. Zhang
        name: Tianyu Zhang
      - ins: C. Patton
        name: Christopher Patton
      - ins: S. Schlesinger
        name: Samuel Schlesinger
    seriesinfo:
      Internet-Draft: draft-authors-mole-vole-act-latest
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html

...

--- abstract

This document defines an HTTP transport for the MOLE moderation protocol. It
describes how Clients, Moderators, and Relying Parties coordinate the issuance,
presentation, and update of MOLE Credentials over HTTP. The document also
discusses privacy and security considerations specific to the HTTP binding.

--- middle

# Introduction {#introduction}

MOLE enables privacy-preserving access control in which a Moderator issues
Credentials to Clients, allowing them to demonstrate spend capacity without
revealing long-term identifiers. A Client bootstraps a relationship with a
Moderator, managed through a Credential, by redeeming an Endorsement obtained
from an Anchor, and then uses its Credential to prove that it can cover a
request.

This document specifies how those interactions are carried over HTTP. A Relying
Party solicits a spend operation from a Client, the Client interacts with the
Moderator to issue or present a Credential, and the Client subsequently proves
completion of the spend to the Relying Party. Moderator configuration, spend
challenges, receipts, and Credential updates are all expressed as HTTP
resources, fields, and media types.

The remainder of this document describes Moderator configuration, the moderation
protocol overview and spend challenge, credential issuance and presentation, and
the credential update flows, followed by privacy, security, and IANA
considerations.

# Conventions and Definitions {#conventions-and-definitions}

{::boilerplate bcp14-tagged}

The roles Client, Anchor, and Moderator, as well as the terms Endorsement and
Credential, are defined in {{ARCHITECTURE}}.

This document defines the following additional term:

Relying Party:
: An HTTP origin or service hosting a protected resource that solicits MOLE
  spend operations from Clients and verifies the resulting spend proofs with a
  Moderator.

# Moderator Configuration {#moderator-configuration}

Each Moderator publishes its service endpoints, protocol parameters, and public
key references at a designated `https` URI (`moderator_url`), which Relying
Parties reference in `Mole-Spend-Challenge` ({{spend-challenge}}) and
distribution services use to retrieve and index configurations
({{moderator-configuration-retrieval}}).

## Configuration Resource {#moderator-configuration-resource}

The configuration resource is retrieved over HTTPS. When
a response returns a configuration representation, it MUST carry the
`application/mole-moderator-configuration+json` media type
({{iana-media-type}}). Consumers MUST NOT follow HTTP redirects when fetching
`moderator_url`.

Because Moderators are identified by origin, an operator hosting multiple
independent Moderator configurations MUST serve each on a distinct origin (for
example, using distinct subdomains). The configuration resource MUST NOT require
ambient credentials (such as cookies or HTTP authentication). The endpoints
referenced in the configuration (`issue_url`, `present_url`, and `finalize_url`)
SHOULD share the same origin as the configuration resource.

Moderators SHOULD include HTTP caching directives ({{HTTP-CACHING}}), using a
short cache lifetime aligned with their key rotation and revocation
requirements. For instance, a Moderator might include
`Cache-Control: public, max-age=3600` together with an `ETag`
({{Section 8.8.3 of HTTP}}) or `Last-Modified` validator. Consumers (such as consistency mirrors,
distribution services, or Clients) SHOULD follow standard HTTP caching semantics
({{HTTP-CACHING}}) without sharing cache state with normal web traffic (see
{{privacy-considerations}}), while enforcing a minimum update interval as
described in {{moderator-configuration-retrieval}}.

### Public Key Resource {#moderator-public-key-resource}

Moderator configurations reference each Credential public key by its `COSE_Key`
Thumbprint (`key_thumbprint`, {{COSE-THUMBPRINT}}) and a separate `https` URI
(`key_url`) rather than inlining raw key material in JSON.

Each `key_url` resource is retrieved over HTTPS. When a
response returns a key representation, it MUST carry the `application/cose-key`
media type ({{COSE}}). Consumers MUST NOT follow HTTP redirects when fetching
`key_url`. The response body MUST be a single valid, deterministically encoded
CBOR map
({{Section 4.2.1 of CBOR}}, {{Section 5.3 of CBOR}}) with no trailing bytes,
containing only the key type's required public parameters ({{COSE-THUMBPRINT}})
and `alg` (`3`) as a CBOR integer identifying the MOLE credential protocol and
parameter set (e.g., an `AKP` key, {{COSE-AKP}}, for {{VOLE-ACT}}). Private key
parameters and optional parameters MUST NOT be included.

Moderators MUST serve each distinct public key at a unique `key_url` (e.g., by
incorporating `key_thumbprint` in the path) and MUST NOT modify or reuse a
`key_url` for different key material. The public key resource MUST NOT require
ambient credentials, and `key_url` SHOULD share the same origin as
`moderator_url`.

Moderators SHOULD serve `key_url` with long-lived immutable caching directives
(e.g., `Cache-Control: public, max-age=31536000, immutable`, {{HTTP-CACHING}},
{{HTTP-IMMUTABLE}}). Caching a public key resource does not extend its validity:
key activation, retirement, and revocation are governed solely by
`credential_keys` in the Moderator configuration.

Clients MUST inspect each entry's `alg` field before fetching `key_url` and skip
entries whose `alg` is not supported ({{moderator-configuration-format}}).
Before storing or using a retrieved `COSE_Key`, consumers MUST:

* Verify a successful response carrying media type `application/cose-key`
  ({{Section 8.3.1 of HTTP}}) within an implementation-defined maximum size
  limit.
* Validate the response body as a single valid, deterministically encoded CBOR
  map ({{Section 4.2.1 of CBOR}}, {{Section 5.3 of CBOR}}) with no trailing
  bytes, containing only the key type's required public parameters and `alg`
  (`3`) as a CBOR integer (rejecting any private or optional parameters).
* Verify that `alg` (`3`) matches the referencing entry's `alg` and that `kty`
  (`1`) and the key parameters conform to the requirements defined for `alg`.
* Compute the 32-octet SHA-256 `COSE_Key` Thumbprint ({{COSE-THUMBPRINT}}) and
  verify that it matches the entry's decoded `key_thumbprint`.

Failure to fetch a supported `key_url` or any verification failure MUST reject
the configuration. The `COSE_Key` Thumbprint is used solely for HTTP
configuration referencing and distribution; Clients extract the public key
material from the verified `COSE_Key` for the underlying credential protocol
(e.g., {{VOLE-ACT}} computes `PKDigest(P)` internally).

## Configuration Format {#moderator-configuration-format}

A Moderator configuration is a JSON object described in CDDL {{CDDL}}:

~~~ cddl
moderator-configuration = {
  "moderator_url": tstr,           ; self-identifying configuration https URI
  "issue_url": tstr,               ; issuance endpoint https URI
  "present_url": tstr,             ; presentation endpoint https URI
  "finalize_url": tstr,            ; finalization endpoint https URI
  "credential_keys": [+ credential-key], ; ordered by preference for Issuance
  "endorsement_policies": [+ endorsement-policy],
  * tstr => any
}

credential-key = {
  "alg": int,                      ; COSE Algorithm identifier
  "key_thumbprint": tstr,          ; unpadded base64url COSE_Key Thumbprint
  "key_url": tstr,                 ; immutable COSE_Key https URI
  * tstr => any
}

endorsement-policy = {
  "type": uint .size 2,          ; registered issuer-hiding token type
  "issuance_context": tstr,      ; unpadded base64url opaque bytes
  "presentation_limit": 1..65535,
  "anchors": [+ anchor-entry],   ; ordered Anchor Set
  * tstr => any
}

anchor-entry = {
  "public_key": tstr,            ; unpadded base64url Anchor public key
  "grant_url": tstr,             ; Anchor's Endorsement grant endpoint
  * tstr => any
}
~~~
{: #configuration-cddl title="Moderator Configuration CDDL"}

Moderator configuration SHOULD be retrieved by the client at any point before the Issuance or Presentation steps.

[[TODO: Update the `endorsement_policies` / `anchor-entry` format in a follow-up PR to align with the `COSE_Key` representation used for `credential_keys`.]]

All endpoint and resource URLs in the configuration (`moderator_url`,
`issue_url`, `present_url`, `finalize_url`, and `key_url`) MUST be `https` URIs
({{Section 4.2.2 of HTTP}}) consisting solely of an `https` origin (`scheme`,
`host`, and optional `port`; {{Section 4.3.1 of HTTP}}) and a path component
(omitting userinfo, query, and fragment).

* `moderator_url`: Identifies this configuration resource itself. Consumers
  fetching a configuration directly over HTTP MUST verify exact string equality
  against the requested URI and reject any mismatch. Including `moderator_url`
  makes each configuration self-identifying when copied verbatim into
  consistency mirrors, logs, or snapshots, and binds it to its URI if hashed or
  signed.
* `issue_url`, `present_url`, and `finalize_url`: Endpoint URLs for Credential
  issuance, presentation, and finalization.
* `endorsement_policies`: MUST be a non-empty array of accepted Endorsement policies.
  Each policy's `type` is a Privacy Pass token type registered with
  `Issuer-Hiding: Y` ({{ENDORSEMENT}}). Clients MUST ignore policies of
  unsupported types.
  `issuance_context` is the Endorsement issuance context encoded as unpadded
  base64url and MUST satisfy the selected Endorsement type's requirements.
  `presentation_limit` is the maximum number of shows of one Endorsement per
  Moderator context and MUST satisfy the selected type's show-count bounds.
  `anchors` is the non-empty, ordered Anchor Set for the policy. Its
  `public_key` values are unpadded base64url encodings of distinct keys of
  the specified type, and each `grant_url` is the HTTPS Endorsement grant
  endpoint for that key, without userinfo, query, or fragment
  ({{ENDORSEMENT}}). Clients and Moderators MUST preserve this order when
  constructing the Anchor Set. A Client MUST reject a supported policy with
  duplicate or malformed keys or invalid fields. Moderators SHOULD keep
  Anchor Sets stable across Clients, and Clients SHOULD limit the number of
  entries they will process, to prevent privacy partitioning and resource
  exhaustion.
* `credential_keys`: MUST be a non-empty array of active credential key entries,
  ordered by the Moderator's preference for new Issuance (with preferred keys
  earlier in the array). Each entry contains:
  * `alg`: Integer COSE Algorithm identifier ({{COSE-ALG}},
    {{iana-cose-algorithms}}) identifying the MOLE credential protocol and
    cryptographic parameter set; it MUST match `alg` (`3`) in the `COSE_Key` at
    `key_url` ({{moderator-public-key-resource}}).
  * `key_thumbprint`: Strict unpadded base64url encoding
    ({{Section 5 of BASE64}}, rejecting padding and non-zero trailing bits per
    {{Section 3.5 of BASE64}}) of the `COSE_Key` Thumbprint defined in
    {{moderator-public-key-resource}}.
  * `key_url`: Points to the unique, immutable `application/cose-key` resource
    for this entry ({{moderator-public-key-resource}}).
* For each supported `alg`, the first entry in `credential_keys` with that `alg`
  is the active issuance key; any subsequent entries for the same `alg` are
  retiring keys that remain active for Presentation and updates of existing
  Credentials. When initiating a new Issuance flow ({{issuance}}), Clients MUST
  select the first entry in `credential_keys` for their chosen supported `alg`
  (selecting the first supported entry in array order, or by client preference
  if multiple supported algorithms are present) and MUST NOT initiate new
  Issuance with a retiring key. Moderators SHOULD normally publish a single
  `alg` and publish multiple algorithms only during a bounded algorithm
  migration.
* Clients MUST ignore unknown members in the configuration object and in
  `credential_keys` entries, and MUST skip `credential_keys` entries with an
  unsupported `alg` before fetching `key_url`, for forward compatibility.
* Clients MUST reject the entire configuration if any required top-level member
  is missing or malformed (including invalid endpoint URIs or `moderator_url`
  mismatch), if `credential_keys` contains duplicate `(alg, key_thumbprint)` or
  duplicate `key_url` entries, or if any entry with a supported `alg` is
  malformed or violates protocol-specific key invariants (including
  `key_thumbprint`, `key_url`, or `COSE_Key` verification).
* To rotate keys without immediately invalidating
  in-flight or stored Credentials during configuration rollout, a Moderator MAY
  prepend the new key ahead of the retiring key in `credential_keys` during a
  transition period and remove the retiring entry once the transition completes.
  Moderators SHOULD keep the number of active entries small (typically one in
  steady state and two during rotation), and Clients SHOULD enforce a small
  upper bound on the number of entries in `credential_keys` and reject
  configurations that exceed it, to avoid splitting the client anonymity set
  (see {{privacy-considerations}}).

For example (non-normative):

~~~ http
GET /mole-moderator-configuration HTTP/1.1
Host: moderator.example
~~~

~~~ http
HTTP/1.1 200 OK
Content-Type: application/mole-moderator-configuration+json
Cache-Control: public, max-age=3600
ETag: "v1-2026-12"

{
  "moderator_url": "https://moderator.example/mole-moderator-configuration",
  "issue_url": "https://moderator.example/issue",
  "present_url": "https://moderator.example/present",
  "finalize_url": "https://moderator.example/finalize",
  "endorsement_policies": [
    {
      "type": <registered issuer-hiding token type>,
      "issuance_context": "ZXBvY2ggMjAyNi0xMC0wNg",
      "presentation_limit": 1,
      "anchors": [
        {
          "public_key": "<base64url Anchor key>",
          "grant_url": "https://anchor.example/request"
        }
      ]
    }
  ],
  "credential_keys": [
    {
      "alg": -1297042502,
      "key_thumbprint": "u18berUVbMqsUz2COy4xA0h3OsWCTkBl7I_xb2zAy-Q",
      "key_url": "https://moderator.example/keys/u18berUVbMqsUz2COy4xA0h3OsWCTkBl7I_xb2zAy-Q"
    }
  ]
}
~~~

And the referenced `COSE_Key` public key resource:

~~~ http
GET /keys/u18berUVbMqsUz2COy4xA0h3OsWCTkBl7I_xb2zAy-Q HTTP/1.1
Host: moderator.example
~~~

~~~ http
HTTP/1.1 200 OK
Content-Type: application/cose-key
Cache-Control: public, max-age=31536000, immutable
Content-Length: 46604

<46604 binary CBOR octets>
~~~

Decoded in CBOR diagnostic notation ({{Section 8 of CBOR}}, `pub` truncated):

~~~ cbor-diag
{
   1: 7,                    / kty = AKP (RFC 9964) /
   3: -1297042502,          / alg = Private Use placeholder /
  -1: h'5bb75b444b2d541c'   / pub = public key /
}
~~~

## Configuration Retrieval and Consistency {#moderator-configuration-retrieval}

Clients SHOULD obtain or verify Moderator configurations and their referenced
public keys through a mechanism that provides configuration consistency across
Clients (see the "Configuration Consistency and Partitioning Attacks" section of
{{ARCHITECTURE}}) and SHOULD NOT fetch configurations or `key_url` resources
directly from the Moderator on demand during a challenge. Avoiding on-demand
fetches during a challenge also eliminates extra synchronous round trips before
completing a spend, in addition to the privacy protections in
{{privacy-considerations}}.

A configuration distribution or consistency mechanism (such as a consistency
mirror, transparency log like Key Transparency or SCITT, or signed out-of-band
bundle; see {{ARCHITECTURE}}) that retrieves configurations from a Moderator for
delivery to Clients MUST:

* Fetch the Moderator configuration from `moderator_url` and each `key_url` for
  a supported `alg` (when not already cached and verified under
  `key_thumbprint`) over HTTPS with strict TLS certificate validation and
  without following HTTP redirects. Entries with an unsupported `alg` SHOULD be
  skipped rather than rejecting the configuration.
* Validate the configuration and its retrieved `COSE_Key` resources per
  {{moderator-configuration-resource}}, {{moderator-public-key-resource}}, and
  {{moderator-configuration-format}}, enforce at most one configuration per
  origin, and enforce a small upper bound on `credential_keys`.
* Enforce a minimum update interval (rate-limiting how frequently updates from a
  Moderator are accepted and published) so a Moderator cannot rapidly churn keys
  to partition Clients.
* Distribute a single globally consistent snapshot containing both the Moderator
  configurations and their verified `COSE_Key` representations, indexed by
  `key_thumbprint`.

Clients consuming such a snapshot look up `COSE_Key` bytes by `key_thumbprint`
rather than fetching `key_url` at runtime.

# Moderation Protocol Overview

The moderation protocol is an interaction between Client, Moderator, and Relying
Party for the purposes of issuing and managing credential state to prove that
the Client's credential has enough spend to cover a request.

The moderator protocol begins with a spend challenge. This identifies the
parameters of the spend request, such as how much capacity is required for a
given challenge.

There are then three flows that follow from a spend challenge. The first,
credential issuance, is an interaction used to exchange an
Anchor endorsement (see {{ARCHITECTURE}}) for a Moderator credential. This flow is
shown below.

~~~ aasvg
+--------+                             +-----------+
| Client |                             | Moderator |
+---+----+                             +-----+-----+
    |                                        |
    +--- Token + IssuanceRequest ----------->|
    |<---------- IssuanceResponse -----------+
Finalize                                     |
~~~
{: #fig-issuance-flow title="Issuance flow"}

The second, credential presentation, is used to prove spend capacity in response
to a spend challenge. This flow runs after the client has obtained a Moderator
credential. The flow is shown below (the spend challenge is omitted).

~~~ aasvg
+--------+                             +-----------+
| Client |                             | Moderator |
+---+----+                             +-----+-----+
    |                                        |
    +--- POST /<present_url> --------------->|
    |<------ Receipt ------------------------+
~~~
{: #fig-presentation-flow title="Presentation flow"}

The third, credential update, is used to update the credential state based on a
preceding receipt.

~~~ aasvg
+--------+                             +-----------+
| Client |                             | Moderator |
+---+----+                             +-----+-----+
    |                                        |
    +--- POST /<finalize_url> -------------->|
    |<------- Update ------------------------+
Finalize                                     |
~~~
{: #fig-update-flow title="Update flow"}

The client uses its receipt subsequently to demonstrate that it has proven
spend capacity.

The following sections detail each of the steps in the moderation protocol,
starting with the spend challenge in {{spend-challenge}}, the issuance and
presentation flows in {{issuance}} and {{presentation}}, respectively, and
post-spend state management in {{update}}.

# Spend Challenge

The presentation flow uses as input a spend challenge. A spend challenge is an
HTTP header which contains information about the presentation request, e.g., how
much capacity the Client needs to prove, as well information needed to
authenticate the spend challenge, called the spend context. The challenge is
represented in a `Mole-Spend-Challenge` header, which is a structured field
{{!RFC9651}} dictionary with the following key-value pairs:

- `moderator_url`: A URL pointing to the Moderator configuration from
  {{moderator-configuration}}, a string.
- `response_url`: A URL on the Relying Party pointing to the location used for
  establishing a session after spend completion, a string. It MUST share the
  same origin as the Relying Party that issued the spend challenge.
- `spend`: The spend amount, an integer.
- `max_top_up`: The max_top_up amount, an integer.
- `spend_context`: The context used to authenticate the spend challenge
  information, a byte string.

The spend context is an implementation and deployment specific field that is
used to authenticate the spend challenge parameters; see {{spend-context}} for
more information.

Clients obtain a spend challenge through normal interactions with the relying
party. For example, the client may request some protected content like so:

~~~
GET /protected-content HTTP/1.1
Host: origin.example
~~~

In response, the relying party returns a response with the status code and
content corresponding to the requested operation as defined in {{HTTP}}, along
with a `Mole-Spend-Challenge` header.

~~~
HTTP/1.1 200
Mole-Spend-Challenge:
  moderator_url="https://moderator.example/mole-moderator-configuration",
  response_url="https://origin.example/challenge-response",
  spend=2,
  max_top_up=1,
  spend_context=:YWJj...:

<bytes of /protected-content resource>
~~~

A relying party might also want to challenge the client for a spend proof and
have them retry a request after one is completed. In this case, they would use
the normal 401 (Unauthorized) and WWW-Authenticate header with a `Mole` type to
do this, like so:

~~~
HTTP/1.1 401
WWW-Authenticate: Mole 0
Mole-Spend-Challenge:
  moderator_url="https://moderator.example/mole-moderator-configuration",
  response_url="https://origin.example/challenge-response",
  spend=2,
  max_top_up=1,
  spend_context=:YWJj...:

<bytes of fallback content>
~~~

[[TODO: check that "empty" WWW-authenticate is acceptable per the RFC]]

If the Relying Party opts to return a 401 in this manner, it SHOULD include
content in the body of the response that directs the client to an alternative
means by which the client can access the underlying resource. Upon receipt of a
`WWW-Authenticate: Mole 0` and `Mole-Spend-Challenge`-bearing response, a client
SHOULD defer use of the content until the operation has been retried after
completing the presentation flow.

Clients use the spend challenge to determine next steps. The first possible
branch depends on whether the client has a suitable credential for the spend
challenge at all. In this context, a suitable credential is defined as a
credential with the following properties:

 * Not currently "in use" by another spend transaction.
 * The issuer matches the `moderator_url`'s origin.
 * Its `alg` and `key_thumbprint` match an active entry in the Moderator's
   `credential_keys` configuration.
 * The current balance equals or exceeds `spend`.
 * The current balance has sufficient headroom to accommodate `max_top_up`.

Client implementations may have additional criteria in place to mitigate privacy
risks. A Client MUST NOT proceed with a Credential which does not conform to
these properties.

If the Client does not have access to a suitable Credential, the Client begins the
issuance flow in {{issuance}} to obtain one. Otherwise, the client
probabilistically begins the presentation flow in {{presentation}} to satisfy
the spend challenge. Probabilistically here means that, with some probability,
the client SHOULD ignore the spend challenge and proceed as though it does not
have a suitable credential. This is discussed in {{holdbacks}}.

<!-- A Client's initial request to a Relying Party MUST NOT carry any
MOLE-specific headers. -->

[[OPEN ISSUE: having RPs set spend context opens a channel between RP and
moderator; we can possibly avoid this by having the client opportunistically
offer a handle for spend to be relayed between parties, rather than having the
server choose it.]]

## Spend Context {#spend-context}

The spend context is a deployment-specific value that is used by the Relying
Party and Moderator to authenticate the spend challenge parameters. Without such
a mechanism, Clients could tamper with the spend parameters and cause the Relying
Party to accept receipt for a different amount.

The spend context MUST authenticate the spend parameters, including the
`moderator_url`, `spend`, and `max_top_up`, the origin of the Relying Party
that issued the spend challenge, and a fresh value that is unique to this
challenge, such as a random nonce. Without the fresh value, every challenge
with the same parameters has the same spend context, and one receipt can be
used to establish any number of Relying Party sessions. Without the origin,
Relying Parties that share a key with the Moderator accept each other's
receipts. This specification imposes no other constraints on its construction.

In the case where the Moderator and Relying Party are co-located, i.e., operated
on the same host or same platform, one way to construct it is by producing a
MAC that covers the spend parameters. For example:

~~~
nonce = random(32)
input = I2OSP(spend, 4) || I2OSP(max_top_up, 4) ||
        len(moderator_url) || moderator_url ||
        len(origin) || origin || nonce
spend_context = nonce || HMAC(k, input)
~~~

Here `origin` is the ASCII serialization of the Relying Party's origin
({{ORIGIN}}). The Moderator, having the same shared key, can verify this spend
context as needed before processing more information, using the `origin` from
the presentation request. The Relying Party keeps each nonce it issues until
the challenge is answered or expires.

If the Moderator and Relying Party are not co-located, they could replace the
MAC with a suitable digital signature. Alternatively, if key management is
an issue, it is also possible for Moderator and Relying Party to use an
out-of-band mechanism to verify the spend parameters. For instance, the Relying
Party could request spend parameters from the Moderator, and the Moderator could
return a UUID for the parameters. The spend context could then be the UUID, which
the Moderator uses to locate and identify the previously committed spend parameters
for verification.

# Issuance

Completing the issuance flow requires a suitable endorsement that the moderator
would accept. In this context, a suitable endorsement is defined as an
Endorsement with the following properties:

* Its type, issuance context, and issuing Anchor key match a supported
  Endorsement policy in the Moderator's configuration.
* It has an unused show index below that policy's `presentation_limit` for
  the Moderator's redemption context, and is not already in use for this
  issuance attempt.

Client implementations may have additional criteria in place to mitigate privacy
risks. A Client MUST NOT proceed with an Endorsement which does not conform to
these properties.

If the Client does not have a suitable Endorsement and has deferred handling of
the content, the Client MUST render or return the content as usual.

Let `moderator_origin` be the ASCII serialization of the origin of the
Moderator configuration resource ({{ORIGIN}}). Both the Client and Moderator
MUST obtain this origin from a consistent Moderator configuration, not from a
request header or another value supplied by the peer. The Client and Moderator
derive the 16-octet `redemption_context` for Endorsement presentation as follows:

~~~
redemption_context = SHA-256(
    "MOLE-Endorsement-Redemption-Context-v1" || 0x00 ||
    I2OSP(len(moderator_origin), 2) || moderator_origin)[0:16]
~~~

This construction is called the `DeriveRedemptionContext` procedure.
The Client selects `redemption_context` after the Endorsement has been issued.
The Moderator derives the same context when verifying the Token. Both parties
MUST use the same accepted Endorsement policy, including its ordered Anchor
Set, issuance context, and presentation limit. These policy values MUST NOT
be selected adaptively per Client.

To begin issuance of a new Credential, the Client selects the first entry in
the Moderator's `credential_keys` configuration for its chosen supported `alg`
({{moderator-configuration-format}}), and a supported policy from
`endorsement_policies`. No preliminary request to the Moderator is needed. The Client
creates an encoded Credential `IssuanceRequest` for the selected `alg` before
presenting a matching Endorsement as a Token. Let `issuance_request` be the
exact encoded `IssuanceRequest` bytes, before base64url encoding into the
issuance POST. Both parties compute the 32-octet `challenge_digest` from
`redemption_context` and those bytes, as shown below.

~~~
challenge_digest = SHA-256(
    "MOLE-Redemption-Issuance-v1" || 0x00 ||
    redemption_context ||
    I2OSP(len(issuance_request), 4) || issuance_request)
~~~

This construction is called the `DeriveChallengeDigest` procedure.
The quoted labels are fixed ASCII bytes; `0x00` is one zero octet, and
`I2OSP` ({{I2OSP}}) encodes lengths in network byte order. The Client MUST
reject lengths that cannot be encoded at the indicated widths. SHA-256 is
defined in {{SHS}}. Both parties MUST NOT substitute a reserialized request or
the surrounding JSON for the exact `issuance_request` bytes. The Client MUST
send the same encoded bytes in the POST below.

The Client then creates the Token with the selected Endorsement type using the
derived values (omitting configuration lookup):

~~~
token = PresentEndorsement(
    endorsement, policy, redemption_context, challenge_digest, show_index, rng)
~~~

`PresentEndorsement` is an abstract operation dispatched to the Endorsement
type, not a cryptographic API. The type specifies how it consumes the common
`redemption_context` and `challenge_digest` and encodes the resulting Token
({{ENDORSEMENT}}). It MUST bind both values into its proof, so a Token for a
different Moderator or issuance request cannot verify.

If the Client is unable to produce a Token and IssuanceRequest, it aborts
and drops the corresponding spend challenge that led to this issuance flow.
Otherwise, it provides these to the moderator in the issuance request, like so:

~~~
POST /issue HTTP/1.1
Host: moderator.example
Content-Type: application/json

{
  "key_thumbprint": <key_thumbprint of selected credential key>,
  "token": <base64url-encoded Token>,
  "issuance_request": <base64url-encoded of IssuanceRequest>
}
~~~

The `key_thumbprint` member carries the exact unpadded base64url
`key_thumbprint` of the credential key selected by the Client from
`credential_keys` ({{moderator-configuration-format}}). The Moderator decodes
`token` and `issuance_request`, looks up the signing key and credential
algorithm corresponding to `key_thumbprint`, and identifies an accepted
Endorsement policy for the Token's type. It MUST reject requests where
`key_thumbprint` is missing or does not identify a key for which the Moderator
accepts issuance (which MAY include a recently rotated key during
configuration rollout), unknown or unsupported Token types, or a Token that
fails verification under every accepted policy of its type. The Endorsement
type defines the Token encoding, proof verification, and nullifier computation
({{ENDORSEMENT}}). The Moderator MUST derive the same `redemption_context` and
recompute `challenge_digest` from its configured origin and the decoded
`issuance_request`. It MUST reject a Token whose binding does not verify under
those values. The same decoded request bytes MUST be used for Credential
issuance. Conceptually, its processing is:

~~~
policies = AcceptedPoliciesForTokenType(token, configuration.endorsement_policies)
if policies is empty: reject

redemption_context = DeriveRedemptionContext(moderator_origin)
challenge_digest = DeriveChallengeDigest(redemption_context, issuance_request)

nullifier, replay_scope = VerifyEndorsement(
    token, policies, redemption_context, challenge_digest)
if verification fails: reject

issuance_key = SelectIssuanceKey(key_thumbprint, configuration.credential_keys)
if issuance_key is None: reject

issuance_response = IssueCredential(issuance_key, issuance_request)
if issuance_response is Error: reject

atomically_record_if_absent(replay_scope, nullifier)

return issuance_response
~~~

These operations dispatch to the selected Endorsement and Credential types;
they do not specify a new cryptographic API. `DeriveRedemptionContext` and
`DeriveChallengeDigest` denote the two MOLE-layer computations above.
`AcceptedPoliciesForTokenType` matches the Token's type against the configured
policies; `VerifyEndorsement` validates the Token and its binding under one of
those policies, and returns the type-defined nullifier and replay scope.
`SelectIssuanceKey` looks up the signing key and credential algorithm matching
`key_thumbprint` (which MAY include a recently rotated key during
configuration rollout), and `IssueCredential` issues the Credential under that
key. The Moderator MUST NOT choose an adaptive balance for an individual
issuance.

The Moderator MUST reject a request if Credential issuance or Endorsement
verification fails, or the nullifier is already recorded in its replay scope.
The nullifier store MUST cover every accepted policy sharing that replay scope,
including policies with different Anchor Sets, and retain each nullifier while
the Endorsement can still be redeemed. The Moderator MUST atomically record a
verified nullifier only when it can issue the Credential, and MUST NOT release
`issuance_response` until the nullifier has been recorded successfully. An
implementation MAY validate a Credential issuance request before verifying an
Endorsement, so that a malformed request does not consume an Endorsement.
Replacing the Credential issuance request without generating a new, valid Token
for it makes Endorsement verification fail.

If verification fails, the Moderator MUST return an HTTP 422 (Unprocessable
Content) error to the Client. Otherwise, if the Moderator is willing to produce
a credential for the Client, it returns the `issuance_response` computed above.

The Moderator generates an HTTP response with status code 200 whose content
consists of IssuanceResponse, with the content type set as
"application/mole-issuance-response".

~~~
HTTP/1.1 200
Cache-Control: no-store
Content-Type: application/mole-issuance-response
Content-Length: <Length of IssuanceResponse>

<bytes of IssuanceResponse>
~~~

If issuance fails, the Client MUST render or return the content of the initial
response from the Relying Party if it had been deferred. Otherwise, the Client
finalizes the `IssuanceResponse` according to the selected `alg` using the
public key corresponding to the `key_thumbprint` it sent. If finalization
succeeds, the Client stores the new Credential and begins the presentation flow
as described in {{presentation}}. On failure, the Client discards the pending
state and the resulting Credential, if any.

# Presentation

Presentation begins by the Client selecting a Credential and atomically marking
it as in-use. The Client then constructs a PresentationAndUpdate from
the selected Credential and spend challenge, as follows:

[[TODO: PresentationAndUpdate construction]]

The Client then generates an HTTP POST request to send to the Moderator
Presentation URL, with the PresentationAndUpdate as the content. The media type
for this request is "application/mole-presentation-and-update+json".

An example request for the Moderator Presentation URL
"https://moderator.example/present" is shown below.

~~~
POST /present HTTP/1.1
Host: moderator.example
Content-Type: application/mole-presentation-and-update+json

{
  "origin": "https://origin.example",
  "spend": 2,
  "max_top_up": 1,
  "spend_context": "<base64url-encoded spend_context>",
  "presentation": "<base64url-encoded PresentationAndUpdate>"
}
~~~

The `origin` member is the ASCII serialization ({{ORIGIN}}) of the origin of
the Relying Party that issued the spend challenge, which is also the origin of
its `response_url`. The Moderator first verifies the spend parameters, including
`origin`, using the spend context, and MUST reject the request if the spend
context does not cover this origin; see {{spend-context}} for more
information. If this succeeds, the Moderator uses the
supplied parameters to verify the Presentation, like so:

[[TODO: describe how PresentationAndUpdate is verified and processed]]

If verification fails, the Moderator MUST return an HTTP 422 (Unprocessable
Content) error to the Client. If the request content is incomplete or malformed,
the Moderator MUST return an HTTP 422 (Unprocessable Content) error to the
Client.

Otherwise, if the request is valid and the Moderator is willing to accept the
presentation, it creates a Receipt and returns it to the Client. The Receipt
is used by the Relying Party as proof that the presentation corresponding
to the spend challenge was valid. See {{receipts}} for more information.

The Moderator MAY also include an Update for the client to immediately finalize
and update its Credential locally. The content type of this value is
"application/mole-receipt-and-update+json". An example response with this value
is shown below.

~~~
HTTP/1.1 200
Content-Type: application/mole-receipt-and-update+json
Cache-Control: no-store

{
  "update": "<base64url-encoded Update>",
  "receipt": "<base64url-encoded Receipt>"
}
~~~

[[OPEN ISSUE: do we want to keep update here, or move it to purely delayed?]]

If the Client receives a 400-range error response, it MUST remove the presented
Credential. If handling of the content from the initiating Relying Party
response has been deferred, the client MUST render or return it.

If the Client receives an update, it finalizes and updates its Credential
locally like so:

[[TODO: show how to apply the update]]

The Client then atomically unmarks the Credential as in-use.

Otherwise, the Client uses the update flow ({{update}}) to turn this receipt
into a Credential update.

Once the Client has obtained a Receipt, it delivers the Receipt to the Relying
Party by sending an HTTP POST request to the `response_url` specified in the
`Mole-Spend-Challenge` header, carrying the Receipt in the request body with the
media type "application/mole-receipt":

~~~
POST /challenge-response HTTP/1.1
Host: origin.example
Content-Type: application/mole-receipt
Content-Length: <length of Receipt>

<bytes of Receipt>
~~~

The Relying Party verifies the Receipt using an implementation-defined
mechanism; see {{receipts}}. It MUST accept a Receipt only for a spend
challenge that it issued and that has not already been answered, and MUST
mark that challenge as answered when it accepts the Receipt, so that one
Receipt establishes at most one session. If the Receipt verifies successfully,
the Relying Party MUST send a successful (`2xx`) response with `Cache-Control: no-store`,
and MAY establish session state (for example, by setting a cookie) so that
subsequent requests from the Client are authorized without re-presenting the
Receipt:

~~~
HTTP/1.1 200 OK
Cache-Control: no-store
Set-Cookie: session=...; Secure; HttpOnly
~~~

If the initiating Relying Party response was a `401` challenge whose handling
was deferred (see {{spend-challenge}}), the Client MUST retry that request
after completing the `response_url` exchange and handle the response as usual.

If the Moderator did not include an immediate update, the selected Credential
remains marked as in-use until the update flow ({{update}}) completes, and the
Client MUST attach the `Mole-Spend-Receipt` header (a structured field
{{!RFC9651}} dictionary containing a `receipt` byte sequence member) to
subsequent Relying Party interactions until the Credential is updated or
abandoned, like so:

~~~
GET /another-protected-page HTTP/1.1
Host: origin.example
Mole-Spend-Receipt: receipt=:<base64-encoded Receipt>:
~~~

The `Mole-Spend-Receipt` header only tells the Relying Party which update is
outstanding, so that it can respond with `Mole-Update`. The Relying Party MUST NOT treat the presence of this header as a new presentation. The Receipt is sent to the Relying Party's response_url as proof of spend, at which point the Relying Party can install state that stores this fact. The Relying Party MUST NOT establish a new session from a Receipt in the header, and MUST authorize the request from existing session state instead.

## Receipts {#receipts}

Similar to the spend context, a receipt is a deployment-specific value that is
used by the Moderator and Relying Party to demonstrate that the Client's
presentation was accepted for the spend challenge. Its exact construction
is not specified.

The receipt MUST authenticate the spend challenge and presentation, including
the spend context and presentation nullifier, and MUST let the Relying Party
identify the spend challenge it answers

[[TODO: extract nullifier from the presentation]]

In the case where the Moderator and Relying Party are co-located, i.e., operated
on the same host or same platform, one way to construct it is by producing a
MAC that covers the spend parameters. For example:

~~~
input = len(spend_context) || spend_context || len(nullifier) || nullifier
receipt = input || HMAC(k, input)
~~~

The Relying Party finds the corresponding spend challenge from the nonce in `spend_context`.

The Relying Party, having the same shared key, can verify this receipt as
needed before processing more information. Alternatives such as digital
signatures or an out-of-band mechanism are also possible.

# Update

The purpose of the update flow is to turn a receipt into a Credential update.
Either the Relying Party can initiate an update or the Client can initiate an
update. This section describes both, starting with the Relying Party initiated
flow.

## Relying Party Initiated {#rp-initiated-update}

When the Relying Party initiates update, it does so in response to a Client
request with a `Mole-Update` header, which is a structured field {{!RFC9651}}
dictionary with the following key-value entries:

- `receipt`: The receipt to which the update applies, a byte string.
- `refund_context`: Context for the update's refund, a byte string.

The refund context is an implementation and deployment specific field that is
used to convey the update information; see {{refund-context}} for more
information.

An example response that carries this header is as follows.

~~~
HTTP/1.1 200 OK
Mole-Update: receipt=:<base64-encoded Receipt>:, refund_context=:<base64-encoded refund_context>:

<bytes of requested content>
~~~

If the Client receives a response from the Relying Party that contains this
header, the Client completes the update flow by constructing and sending a POST
request to the Moderator Finalize URL, with the update parameters and refund
context as request content. The media type for this request is
"application/mole-finalize+json".

An example request for the Moderator Finalize URL
"https://moderator.example/finalize" is shown below.

~~~
POST /finalize HTTP/1.1
Host: moderator.example
Content-Type: application/mole-finalize+json
Content-Length: <length of content>

{
  "receipt": "<base64url-encoded Receipt>",
  "refund_context": "<base64url-encoded refund_context from server>"
}
~~~

If the `receipt` and `refund_context` are valid, the moderator responds with an
update. The content type of this value is "application/mole-update". An example
response with this value is shown below.

~~~
HTTP/1.1 200 OK
Cache-Control: no-store
Content-Type: application/mole-update
Content-Length: <length of update>

<bytes of update>
~~~

[[OPEN ISSUE: content type for updates]]

<!-- TODO(ekovac): Expand this out a bit, probably these all have to be Bad
Request with some optional debugging behavior. If the `receipt` or
`refund_context` are not valid, the moderator MUST respond with a 400-series
code. -->

On success, the Client finalizes the update into a new Credential, replaces the
presented Credential in storage, and unmarks the Credential as in-use. On an
error, the Client MUST discard the presented Credential.

## Client Initiated

If the Client is finished with its task, it can request an early update of the
presented Credential by making a request to the Moderator Finalize URL as
described in {{rp-initiated-update}}, except that it omits the refund context.

<!-- In this case, they hit the finalize API directly, and the moderator, and
the moderator will know if the credential has been closed with a determined
refund. It can then reply with the default refund value, or it can ask the
origin for the refund using some arrangement-specific mechanism, and respond
accordingly.  -->

An example request for the Moderator Finalize URL
"https://moderator.example/finalize" is shown below.

~~~
POST /finalize HTTP/1.1
Host: moderator.example
Content-Type: application/mole-finalize+json

{
  "receipt": "<base64url-encoded Receipt>"
}
~~~

The moderator will know if the Credential has been updated with a determined
refund. If the Credential update is still outstanding, the moderator can reply
with a default update value, or it can adjust the refund by coordinating with
the origin. See {{receipts}} for more details.

Once the refund amount is known, and if the `receipt` is valid, the moderator
responds with an update:

~~~
HTTP/1.1 200 OK
Cache-Control: no-store
Content-Type: application/mole-update

<bytes of update>
~~~

The Client processes the update just as it does in {{rp-initiated-update}}.

## Refund Context {#refund-context}

Similar to the spend context and receipt, the refund context is a
deployment-specific value that is used by the Moderator and Relying Party
to agree on the refund for the Credential update. Its exact construction
is not specified.

The only requirement for the refund context is that it authenticates the
refund details (the refund amount) and the receipt, binding the two together.

In the case where the Moderator and Relying Party are co-located, i.e., operated
on the same host or same platform, one way to construct it is by producing a
MAC that covers the refund details. For example:

~~~
input = I2OSP(refund_amount, 4) || len(receipt) || receipt
refund_context = HMAC(k, input)
~~~

The Moderator, having the same shared key, can verify this refund context as
needed before processing more information. Alternatives such as digital
signatures or an out-of-band mechanism are also possible.

# Holdbacks

MOLE is intended to improve abuse protection without making access to an otherwise
open service contingent on obtaining an Endorsement. Holdbacks help limit harm to
users without a suitable Anchor. In this context, a holdback is when the Client,
with some probability, refuses to use its Credential when otherwise it could.

Specifically, where a spend is optional, a Client that could obtain or present a
suitable Credential SHOULD instead decline to satisfy a spend challenge with some
non-trivial probability. This holdback gives Clients with usable Credentials the
same default path as Clients that cannot obtain an Endorsement. It makes the
absence of a spend proof an unreliable indication of whether a Client has an
eligible Anchor and helps keep that default path in regular use.

A Client SHOULD make its holdback decision before initiating issuance or presentation,
including any on-demand request to the Moderator for that challenge. On the holdback
path, it does not consume a Credential, obtain one solely to satisfy the challenge,
or send a new spend proof to the Relying Party. It handles an otherwise successful
response normally. For example, if the Relying Party supplied fallback content or
another means of access with a challenge, the Client makes that alternative available
instead of retrying with a proof. The Client SHOULD retain its decision for the same
access attempt, so that a retry or repeated challenge does not turn a holdback into
an automatic spend.

The holdback probability is a matter of Client policy. Clients SHOULD make fresh,
unpredictable decisions for distinct access attempts, rather than permanently
assigning some users to a holdback group or varying the probability according to
identifying information, Anchor choice, or Credential metadata. Relying Parties
SHOULD provide the same useful default treatment whenever no proof is supplied
and, where spending is optional, occasionally omit challenges to exercise that
treatment.

# Privacy Considerations {#privacy-considerations}

* Configuration consistency and on-demand discovery: Fetching Moderator
  configurations or `key_url` resources dynamically during a navigation allows a
  malicious Moderator to serve distinct configurations (`key_thumbprint` or
  `key_url`) to specific Clients (split-view partitioning that destroys
  unlinkability) and leaks visit timing to the Moderator even when the Client
  aborts. Client implementations SHOULD obtain or verify Moderator
  configurations together with their verified `COSE_Key` material in a globally
  consistent manner (see the "Configuration Consistency and Partitioning
  Attacks" section of {{ARCHITECTURE}}) rather than fetching them directly on
  demand. (Non-browser deployments with weaker consistency
  requirements may manage configurations and public keys locally with strict
  update rate limits, as noted in the same section of {{ARCHITECTURE}}.)
* Key rotation: Every active `(alg, key_thumbprint)` entry in `credential_keys`
  partitions the anonymity set of Clients holding Credentials under it. An
  adversarial Moderator could publish many distinct entries to isolate small
  subsets of Clients. Moderators SHOULD publish multiple entries only during
  bounded key or algorithm migration windows (typically at most two), and
  Clients SHOULD enforce a small upper bound on the number of active entries
  (for example, rejecting configurations with more than a handful of keys).
* Uncredentialed Moderator requests (sidecar isolation): Background protocol
  requests from the Client to the Moderator (`moderator_url`, `issue_url`,
  `present_url`, `finalize_url`, and any `key_url` fetch) MUST omit ambient
  credentials (such as cookies, HTTP authentication headers, and client TLS
  certificates) and MUST NOT share HTTP cache state with normal web traffic so
  the Moderator cannot link an anonymous Credential operation to a logged-in
  session or cached identifier on the Moderator's origin.
* Connection and transport isolation (cross-site connection pooling): Clients
  MUST NOT reuse TCP connections, HTTP/2 or HTTP/3 streams, or TLS session
  tickets between normal traffic (to a Relying Party or to the Moderator's
  origin) and background MOLE protocol requests to the Moderator. Sharing
  transport-layer state across these contexts allows the Moderator to link
  anonymous Credential operations to identifying traffic.
* Protocol header isolation: Clients that host untrusted application code (such
  as web browsers executing page scripts) SHOULD NOT expose MOLE protocol
  headers (`Mole-Spend-Challenge`, `Mole-Update`, and `Mole-Spend-Receipt`) to
  untrusted application code, to prevent script-level credential harvesting,
  tracking, or replay.

# Security Considerations {#security-considerations}

All exchanges defined in this document MUST be carried over HTTPS.

* Cross-origin `key_url` fetches: Because `key_url` is only RECOMMENDED to share
  the origin of `moderator_url`, configuration distribution services and Clients
  fetching `key_url` resources SHOULD enforce SSRF protections (such as blocking
  private or link-local IP ranges), strict TLS validation, and no HTTP
  redirects, so a malicious Moderator cannot redirect fetchers to internal or
  unrelated third-party endpoints.
* Untrusted CBOR parsing: Consumers fetching `key_url` resources parse untrusted
  binary CBOR input. Implementations MUST enforce an upper bound on response
  size, validate strict deterministic CBOR encoding without trailing bytes
  ({{Section 4.2.1 of CBOR}}, {{Section 5.3 of CBOR}}), and reject unexpected
  nesting or unknown parameters to mitigate parser denial-of-service attacks.
* Private key exposure: Because `COSE_Key` Thumbprints ({{COSE-THUMBPRINT}})
  exclude private key parameters, consumers MUST reject any `COSE_Key`
  containing private or optional parameters ({{moderator-public-key-resource}})
  so misconfigured Moderators cannot silently distribute private key material
  under a valid `key_thumbprint`.

# IANA Considerations {#iana-considerations}

## Media Types {#iana-media-types}

This document requests IANA to register the following media types in the "Media
Types" registry:

### application/mole-moderator-configuration+json {#iana-media-type}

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
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{moderator-configuration}})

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

### application/mole-issuance-response

Type name:
: application

Subtype name:
: mole-issuance-response

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{issuance}})

Applications that use this media type:
: Services implementing the MOLE Moderator role and MOLE Clients.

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

### application/mole-presentation-and-update+json

Type name:
: application

Subtype name:
: mole-presentation-and-update+json

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary (UTF-8 encoded JSON)

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{presentation}})

Applications that use this media type:
: Services implementing the MOLE Moderator role and MOLE Clients.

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

### application/mole-receipt-and-update+json

Type name:
: application

Subtype name:
: mole-receipt-and-update+json

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary (UTF-8 encoded JSON)

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{presentation}})

Applications that use this media type:
: Services implementing the MOLE Moderator role and MOLE Clients.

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

### application/mole-receipt

Type name:
: application

Subtype name:
: mole-receipt

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{presentation}})

Applications that use this media type:
: Services implementing the MOLE Moderator and Relying Party roles, and MOLE
  Clients.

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

### application/mole-finalize+json

Type name:
: application

Subtype name:
: mole-finalize+json

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary (UTF-8 encoded JSON)

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{update}})

Applications that use this media type:
: Services implementing the MOLE Moderator role and MOLE Clients.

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

### application/mole-update

Type name:
: application

Subtype name:
: mole-update

Required parameters:
: N/A

Optional parameters:
: N/A

Encoding considerations:
: binary

Security considerations:
: See {{security-considerations}} and {{privacy-considerations}} of this
  document.

Interoperability considerations:
: N/A

Published specification:
: This document ({{update}})

Applications that use this media type:
: Services implementing the MOLE Moderator role and MOLE Clients.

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

This document requests IANA to register the following entry in the "HTTP
Authentication Schemes" registry ({{HTTP}}):

| Authentication Scheme Name | Reference | Notes |
|:---------------------------|:----------|:------|
| Mole | {{spend-challenge}} | |
{: #iana-auth-scheme-table title="HTTP Authentication Scheme Registration"}

## HTTP Field Names

This document requests IANA to register the following entries in the "Hypertext
Transfer Protocol (HTTP) Field Name Registry" ({{HTTP}}):

| Field Name | Status | Structured Type | Reference |
|:-----------|:-------|:----------------|:----------|
| Mole-Spend-Challenge | permanent | Dictionary | {{spend-challenge}} |
| Mole-Spend-Receipt | permanent | Dictionary | {{presentation}} |
| Mole-Update | permanent | Dictionary | {{rp-initiated-update}} |
{: #iana-http-fields-table title="HTTP Field Name Registrations"}

## COSE Algorithms {#iana-cose-algorithms}

[[OPEN ISSUE: Determine whether the concrete {{VOLE-ACT}} COSE Algorithm
registration and normative `COSE_Key` parameter profile should live in
{{VOLE-ACT}} or in this document once {{VOLE-ACT}} finalizes its parameter sets
and wire formats.]]

IANA is requested to register the following entry in the "COSE Algorithms"
registry ({{COSE-ALG}}) under the Expert Review policy ({{IANA}}, in the
`> 65535` range):

| Name | Value | Description | Capabilities | Change Controller | Reference | Recommended |
|:-----|:------|:------------|:-------------|:------------------|:----------|:------------|
| TBD | TBD | MOLE {{VOLE-ACT}} (TODO: finalize parameter set and `COSE_Key` profile) | `[kty]` | IETF | {{VOLE-ACT}}, this document | No |
{: #iana-cose-algorithms-table title="COSE Algorithms Registration"}

Prior to IANA assignment, implementations and non-normative examples in this
document use `-1297042502` from the COSE Algorithms Private Use range
(`< -65536`, {{COSE-ALG}}).

--- back

# Acknowledgments
{:numbered="false"}

TODO acknowledge.
