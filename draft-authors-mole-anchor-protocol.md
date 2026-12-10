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
    fullname: TBD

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
  PRIVACYPASS-AUTH: RFC9577
  FIPS202:
    title: "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions"
    target: https://doi.org/10.6028/NIST.FIPS.202
    date: 2015-08
    seriesinfo:
      "FIPS PUB": "202"
    author:
      -
        org: National Institute of Standards and Technology (NIST)

informative:
  PRIVACYPASS-ARCH: RFC9576
  PRIVACYPASS-PROTOCOLS: RFC9578
  ARC: I-D.draft-ietf-privacypass-arc-protocol
  REVERSE-FLOW: I-D.draft-meunier-privacypass-reverse-flow

...

--- abstract

This document defines an HTTP transport for the MOLE Anchor protocol. It
refines the Privacy Pass architecture by separating Endorsement finalization at
the Client from subsequent non-interactive, issuer-hiding presentation to a
Moderator.

--- middle

# Introduction {#introduction}

In MOLE ({{ARCHITECTURE}}), a Client obtains an Endorsement from an Anchor and
redeems it with a Moderator to obtain a Credential ({{MODERATOR}}). This
document specifies how Clients obtain Endorsements from Anchors and present
them to Moderators over HTTP.

The protocol adapts vocabulary from Reverse Flow Privacy Pass ({{REVERSE-FLOW}})
and refines the Privacy Pass architecture ({{PRIVACYPASS-ARCH}}). Rather than a
single finalization step that yields a one-time token for a fixed context, the
Client first **finalizes** the Anchor's issuance response into a stored
Endorsement, and later **presents** that Endorsement under a presentation
context derived locally for the target Moderator.

# Conventions and Definitions {#conventions-and-definitions}

{::boilerplate bcp14-tagged}

The roles Client, Anchor, and Moderator, as well as the terms Endorsement and
Credential, are defined in {{ARCHITECTURE}}. The term Relying Party is defined
in {{MODERATOR}}.

Note that {{PRIVACYPASS-ARCH}} and {{REVERSE-FLOW}} use the term "credential"
or "token" for the object issued by an Anchor; this document uses "Endorsement"
to distinguish it from the Moderator-issued Credential in {{MODERATOR}}.

# Protocol Overview {#overview}

When a Client contacts a Relying Party and receives a `Mole-Spend-Challenge`
({{MODERATOR}}), it inspects the Moderator's configuration, which advertises
accepted Endorsement policies alongside `issue_url`:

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

MOLE does not use an interactive challenge to obtain a nonce from the Moderator
for Endorsement presentation. Instead, late binding lets the Client derive the
presentation context locally and present its Endorsement directly.

Based on the Moderator's configuration, if the Client already holds a matching
Endorsement with remaining presentations for that Moderator, it skips directly
to Presentation ({{presentation}}). Otherwise, it first obtains an Endorsement
from an accepted Anchor ({{issuance}}).

# Anchor Configuration {#anchor-configuration}

TODO.

# Endorsement Issuance {#issuance}

To obtain an Endorsement, the Client constructs an issuance request
(`CredentialRequest` in {{REVERSE-FLOW}}, `TokenRequest` in
{{PRIVACYPASS-PROTOCOLS}}) and sends it in an HTTP `POST` request ({{HTTP}}) to
the Anchor:

~~~ http
POST /issue HTTP/1.1
Host: anchor.example

<bytes of CredentialRequest>
~~~

The Anchor verifies the request and replies with the issuance response
(`CredentialResponse`), disabling caching ({{HTTP-CACHING}}):

~~~ http
HTTP/1.1 200 OK
Cache-Control: no-store

<bytes of CredentialResponse>
~~~

The Client finalizes the response locally and stores the resulting Endorsement.

An Endorsement can be presented only up to the policy limit per context. For
fixed-context tokens defined in {{PRIVACYPASS-PROTOCOLS}}, there is a single
context fixed at issuance time. For Endorsements that support late binding,
such as `VOLE-AT` or `VOLE-IHAT` ({{VOLE-IHAT}}), only `issuance_context` is
bound at issuance and the presentation context is set by the Client at
presentation time.

# Endorsement Presentation {#presentation}

For MOLE, Endorsement presentation MUST be issuer-hiding across the Moderator's
Anchor set and non-interactive (requiring no Moderator nonce). The Client
derives `presentation_context` locally from the Moderator's origin using
`SHAKE256` ({{FIPS202}}) so colluding Moderators cannot share a context to link
presentations:

~~~
# Inspired by Section 8.1 of draft-ietf-privacypass-arc-protocol

P = anchor_set
i = index of the issuing Anchor in P
ctx_iss = issuance_context_from_moderator
presentation_context = SHAKE256("mole-ctx-red" || moderator_origin)[0..16]
max_presentation = presentation_limit_from_moderator  # 1 when no multishow

state = MakePresentationState(P, i, endorsement, ctx_iss,
                              presentation_context, max_presentation)
new_state, presentation = Present(state)
~~~

The Client atomically persists `new_state`, which tracks the current
presentation counter for `presentation_context` when multishow is enabled,
before sending the request.

The Client then sends the Endorsement presentation together with its Moderator
Credential `IssuanceRequest` ({{MODERATOR}}) to the Moderator's `issue_url`:

~~~ http
POST /issue HTTP/1.1
Host: moderator.example
Authorization: PrivateToken token=<presentation>

<bytes of IssuanceRequest>
~~~

The Moderator verifies the Endorsement presentation under `(P, ctx_iss,
presentation_context, presentation_limit)` and checks that its nullifier has
not already been presented. On success, it records the nullifier and responds
with the Moderator `IssuanceResponse`, continuing the flow in {{MODERATOR}}.

## Presentation within POST HTTP Content {#post-content-presentation}

Post-quantum Endorsement presentations are large (`VOLE-AT` is approximately
5 KB and `VOLE-IHAT` is approximately 13 KB). When HTTP servers or
intermediaries do not support `Authorization` headers of that size
({{PRIVACYPASS-AUTH}}), the presentation needs to be carried directly in the
HTTP `POST` content rather than in a header.

TODO: specify how body-carried presentation is framed and paired with Moderator
Credential issuance, which URL the presentation is sent to, what response is
returned, and how subsequent interactions proceed.

# Privacy Considerations {#privacy-considerations}

* Configuration consistency and on-demand discovery: Fetching Moderator
  configurations dynamically during a navigation allows a malicious Moderator
  to serve distinct keys, Anchor sets, or contexts to specific Clients
  (split-view partitioning that destroys unlinkability) and leaks visit timing
  to the Moderator even when the Client aborts. Client implementations SHOULD
  obtain or verify Moderator configurations in a globally consistent manner
  (see the "Configuration Consistency and Partitioning Attacks" section of
  {{ARCHITECTURE}}) rather than fetching them directly on demand.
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

All exchanges defined in this document MUST be carried over HTTPS.

# IANA Considerations {#iana-considerations}

## Privacy Pass Token Type Registry {#iana-token-types}

This document proposes registering the following values in the Privacy Pass
"Token Type" registry ({{PRIVACYPASS-AUTH}}):

| Value | Name | Reference |
| :--- | :--- | :--- |
| `0x7013` | `VOLE-AT` | TBD |
| `0x7014` | `VOLE-IHAT` | {{VOLE-IHAT}} |
{: #tab-token-types title="Candidate Token Types"}

TODO: Decide whether MOLE Endorsements should be registered in the Privacy Pass
"Token Type" registry (extended to indicate whether a token type is
issuer-hiding, since MOLE Clients MUST NOT accept non-issuer-hiding types when
issuer hiding is required) or in a dedicated MOLE Endorsement registry.

--- back

# Acknowledgments
{:numbered="false"}

TODO acknowledge.
