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
  HTTP: RFC9110
  PROTOCOLS: I-D.draft-jms-mole-protocols

informative:
  BASE64: RFC4648

...

--- abstract

MOLE targets various web user agents, such as web browsers, AI agents, and traditional automated HTTP clients. Because these all communicate using HTTP, Clients, Anchors, Moderators, and Relying Parties need an HTTP transport for the protocol flows defined by the architecture.

This document defines how Clients, Moderators, and Relying Parties coordinate use of MOLE Credentials over HTTP. This covers a Relying Party requesting a spend operation from a client, a Client initiating a spend transaction with a Moderator, and a Client resolving the spend transaction with a Moderator. It also addresses how a Client should indicate, in its application requests, that a spend has been performed with the requested moderator. The underlying abstract protocol is described in further detail in {{PROTOCOLS}}.

--- middle

# Introduction {#introduction}

{{PROTOCOLS}} defines the MOLE messages. This document carries them over
HTTP. Spend challenges are initiated via a response header when the client requests protected resource from the Relying Party. The client responds by issuing
additional requests to the Moderator specified in the Spend solicitation. After the challenge is completed, the Client issues subsequent requests to the Relying Party with a header that the Relying Party can verify with the Moderator to establish that the spend challenge was completed successfully.

# Moderator Configuration Discovery {#moderator-configuration-discovery}

TODO(ekovac) Should we define a .well-known here?

~~~
{
   "issue_url": "https://moderator.example/issue",
   "present_url": "https://moderator.example/present",
   "finalize_url": https://moderator.example/finalize",
   "credential_context": ...,
   "...": "...",
}
~~~

Moderator configuration SHOULD be retrieved by the client at any point before the Issuance or Presentation steps.

ASIDE:
Specific client implementations may decide, for privacy reasons, to not request moderator configurations on-the-fly to reduce round trip count and establish certain privacy guarantees, as outlined in Privacy Considerations.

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
  moderator_origin="https://moderator.example/moderator_api/"
  response_url="https://origin.example/challenge-response/"
  spend=2
  max-top-up=1,
  spend_context="abc..."

PROTECTED CONTENT
~~~

## Synchronous MOLE Challenge {#sync-mole-challenge}

The Relying Party MAY, instead, return a response with a `401 Unauthorized` and an `WWW-Authenticate: Mole 0` header, in addition to the `Mole-Spend-Challenge` described above. In this case, the Relying Party MUST NOT perform the underlying operation.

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
 * The issuer matches the moderator_url's origin.
 * The current balance equals or exceeds `spend`.
 * The current balance has sufficient headroom to accomodate `max-top-up`.

Client implementations may have additional criteria in place to mitigate privacy risks.  A Client MUST NOT proceed with a Credential which does not conform to these properties.

If the Client does not have access to Suitable Credential, the Client SHOULD begin the Issuance flow.

If the Client does have access to a Suitable Credential, the Client SHOULD select a Suitable Credential with which to begin the Presentation flow.

# Issuance {#issuance}

A "Suitable Endorsement" is defined as an Endorsement with the following properties:

* Accepted by the Moderator that the Client is interacting with.
* Not marked as "used" or "in use" for the current Moderator.

Client implementations may have additional criteria in place to mitigate privacy risks. A Client MUST NOT proceed with an Endorsement which does not conform to these properties.

If the Client does not have a Suitable Endorsement and has deferred handling of the content as described in {{sync-mole-challenge}}, the Client MUST render or return the content as usual.

To begin issuance of a new Credential, the Client issues an empty POST request to the `issue_url` defined in the moderator's configuration.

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

On success, the Client finalizes the update into a new Credential MUST replace the presented Credential in storage. On an error, the Client MUST discard the presented Credential.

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

On success, the Client finalizes the update into a new Credential MUST replace the presented Credential in storage. On an error, the Client MUST discard the presented Credential.

# Privacy Considerations

TODO

# Security Considerations

All exchanges defined in this document MUST be carried over HTTPS.

# IANA Considerations

## Authentication Scheme

This document registers the `Mole` authentication scheme, as defined in
{{sync-mole-challenge}}, in the "HTTP Authentication Schemes"
registry.

## HTTP Field Names

This document registers the `Mole-Spend-Proof` and `Mole-Spend-Challenge` field names in the
"Hypertext Transfer Protocol (HTTP) Field Name Registry".

--- back

# Acknowledgments
{:numbered="false"}

TODO acknowledge.
