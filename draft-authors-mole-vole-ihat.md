---
title: "VOLE-IHAT"
abbrev: "VOLE-IHAT"
category: info

docname: draft-authors-mole-vole-ihat-latest
submissiontype: IETF
number:
date:
consensus: true
v: 3
keyword:
  - moderation
  - unlinkability
  - privacy
venue:
  github: "Moderation-of-unLinkable-Endorsements/internet-drafts"
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html"

author:

  -
    fullname: Tianyu Zhang
    organization: University of Illinois at Urbana-Champaign
    email: tianyuz@illinois.edu

  -
    fullname: Christopher Patton
    organization: Cloudflare
    email: chrispatton+ietf@gmail.com

normative:
  EC-IHAT:
    title: "EC-IHAT: Issuer-Hiding Anonymous Tokens"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-ladd-mole-ec-ihat.html

  VOLE-ACT:
    title: "VOLE-ACT"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html

  FIPS202:  # TurboShortSHAKE128(M,d) = Sponge[Keccak-p[800, 12], pad10*1, 800–256](M||1111,d)
    title: "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions"
    target: https://doi.org/10.6028/NIST.FIPS.202
    date: 2015-08
    seriesinfo:
      "FIPS PUB": "202"
    author:
      -
        org: National Institute of Standards and Technology (NIST)
  FAEST:
    title: "FAEST v3: Algorithm Specifications"
    target: https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/FAEST_specifications.pdf
    date: 2026-09-01
    seriesinfo:
      "NIST PQC Additional Digital Signatures": "Round 3 Submission"
      "Version": "3.0"
    author:
      -
        ins: C. Baum
        name: Carsten Baum
      -
        ins: W. Beullens
        name: Ward Beullens
      -
        ins: L. Braun
        name: Lennart Braun
      -
        ins: C. Delpech de Saint Guilhem
        name: Cyprien Delpech de Saint Guilhem
      -
        ins: M. Klooß
        name: Michael Klooß
      -
        ins: C. Majenz
        name: Christian Majenz
      -
        ins: S. Mukherjee
        name: Shibam Mukherjee
      -
        ins: E. Orsini
        name: Emmanuela Orsini
      -
        ins: S. Ramacher
        name: Sebastian Ramacher
      -
        ins: C. Rechberger
        name: Christian Rechberger
      -
        ins: L. Roy
        name: Lawrence Roy
      -
        ins: P. Scholl
        name: Peter Scholl
  MAYO:
    title: "MAYO: Practical Post-Quantum Signatures from Oil-and-Vinegar Maps"
    target: https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/mayo_specification.pdf
    date: 2026-08-31
    seriesinfo:
      "NIST PQC Additional Digital Signatures": "Round 3 Submission"
    author:
      -
        ins: W. Beullens
        name: Ward Beullens
      -
        ins: F. Campos
        name: Fabio Campos
      -
        ins: S. Celi
        name: Sofía Celi
      -
        ins: B. Hess
        name: Basil Hess
      -
        ins: M. J. Kannwischer
        name: Matthias J. Kannwischer
  UOV:
    title: "UOV: Unbalanced Oil and Vinegar"
    target: https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV_Specification_R3.pdf
    date: 2026-08-30
    seriesinfo:
      "NIST PQC Additional Digital Signatures": "Round 3 Submission"
      "Version": "3.0"
    author:
      -
        ins: W. Beullens
        name: Ward Beullens
      -
        ins: M.-S. Chen
        name: Ming-Shing Chen
      -
        ins: J. Ding
        name: Jintai Ding
      -
        ins: B. Gong
        name: Boru Gong
      -
        ins: M. J. Kannwischer
        name: Matthias J. Kannwischer
      -
        ins: J. Patarin
        name: Jacques Patarin
      -
        ins: B.-Y. Peng
        name: Bo-Yuan Peng
      -
        ins: D. Schmidt
        name: Dieter Schmidt
      -
        ins: C.-J. Shih
        name: Cheng-Jhih Shih
      -
        ins: C. Tao
        name: Chengdong Tao
      -
        ins: B.-Y. Yang
        name: Bo-Yin Yang

informative:
  EC-ACT:
    title: "EC-ACT: Anonymous Credit Tokens"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-schlesinger-mole-ec-act.html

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


...

--- abstract

This document specifies VOLE-IHAT, a candidate post-quantum Issuer-Hiding
Anonymous Token (IHAT). VOLE-IHAT is based on the UOV digital signature scheme
and the VOLE-in-the-Head proof system (a component of the FAEST signature
scheme). The anchor issues a token by signing a commitment to the client's
state; to redeem a token, the client proves knowledge of the opening of this
commitment and a signature produced by some anchor trusted by the moderator. The
commitment is instantiated with `Keccak-p[800,12]`.

--- middle

# Introduction

> NOTE An implementation of VOLE-IHAT is available at
> [vole-mole](https://github.com/cloudflareresearch/vole-mole).

> WARNING This document specifies a cryptographic protocol that has not yet
> undergone significant security analysis. It's not yet suitable for real world
> applications. Implement at your own risk.

An Issuer-Hiding Anonymous Token (IHAT) allows a Client to redeem a token with a
Moderator without revealing which Anchor issued the token. Instead, the client
proves the token was issued by some Anchor in the Anchor Set trusted by the
Moderator. EC-IHAT is also designed to be post-issuance unlinkable, meaning
the redemption of a token cannot be linked to its issuance.

EC-IHAT meets these privacy goals unconditionally, meaning regardless of its
computational resources, no attacker can learn which Anchor issued a token or
to which Client it was issued. On the other hand, it is well known that a
quantum attacker can forge tokens by recovering the Anchor's secret key from
its public key.

This document specifies VOLE-IHAT, an Issuer-Hiding Anonymous Token that is
plausibly fully post-quantum secure. Similar to {{VOLE-ACT}}, its design
is based on the PoMFRIT blind signature scheme {{PoMFRIT}}, which combines a
post-quantum signature scheme with a suitable zero-knowledge proof system and
commitment scheme. Specifically, the signer signs a commitment to the message,
and the verifier checks a zero-knowledge proof-of-knowledge of the signature
and the opening of the commitment. VOLE-IHAT extends this paradigm in the
natural way: rather than prove knowledge of a signature under the public key of
a particular Anchor, the Client proves knowledge of a signature under some
public key in the Anchor Set.

VOLE-IHAT has significantly higher bandwidth cost compared to EC-IHAT:

1. each Anchor public key is 45.5KB (this corresponds to the uov-Ip parameter
   set {{UOV}});

1. the Client uploads 7.1KB during issuance; and

1. the Client uploads 8.6KB during redemption for an Anchor Set of up to 64
   Anchors.

> NOTE(tnyuzg) We might be able to reduce the size of both VOLEitH proofs (one
> for issuance and another for redemption) using the more invasive techniques
> from {{PoMFRIT}}, Algorithm 2.

On the other hand, VOLE-IHAT is round optimal: only two moves are required for
issuance, whereas EC-IHAT requires three.

The remainder of this document is structured as follows. {{conventions}}
defines some conventions and notation. {{overview}} provides a high-level
overview of the protocol. {{preliminaries}} defines the relevant interfaces for
the signature scheme, commitment scheme, and proof system used by VOLE-IHAT and
provides normative references for their specifications. {{protocol}} specifies
the protocol in full detail. Finally, {{security}} enumerates some security
considerations for implementers and adopters.

> TODO(cjpatton) Our pseudocode is derived from an old version of EC-ACT, but
> {{EC-ACT}} now uses Python, as does {{EC-IHAT}}. Consider transcribing
> our pseudocode into Python. (Likewise for VOLE-ACT.)

# Conventions and Definitions {#conventions}

{::boilerplate bcp14-tagged}

This document follows the same conventions and uses the same notation as
{{VOLE-ACT}}.

# Overview {#overview}

VOLE-IHAT makes use of three cryptographic primitives:

1. The Unbalanced Oil and Vinegar {{UOV}} digital signature scheme. Each Anchor
   uses a UOV secret key to issue tokens, and during redemption, the Client and
   Moderator agree on a sequence of UOV public keys to use as the Anchor Set.

1. The VOLE-in-the-Head (VOLEitH) zero-knowledge proof system, a component of
   the FAEST digital signature scheme {{FAEST}}.

1. A commitment scheme based on the Keccak permutation {{FIPS202}}.

A UOV public key is a map `P` from `F_q^n` to `F_q^m`. A UOV signature is a
solution `s` to an equation `P(s) = t`, where `t` is called the target and is
computed by hashing the message to be signed. The UOV secret key is a trapdoor
for `P` that can be used to efficiently sample signatures for a given target.

Issuance binds a token to an issuance context `ctx_iss` agreed upon by the
Client, Anchor, and Moderator, and a redemption context `ctx_red` agreed upon
by the Client and Moderator {{EC-IHAT}}. The protocol commits to both
contexts during issuance: the Anchor verifies the `ctx_iss` binding during
issuance, and the Moderator verifies both the `ctx_iss` and `ctx_red` binding
during redemption. Note that VOLE-IHAT constrains how these values are chosen
compared to {{EC-IHAT}}; see {{commitment}} for details.

The issuance protocol is as follows:

> TODO(cjpatton) Add an illustration of the issuance flow.

1. The Client constructs a commitment `t = Com(nf, ctx_iss, ctx_red, r)` to a
   nullifier `nf` and the intended issuance and redemption context, where `r`
   is the opening. It also constructs a VOLEitH proof `pf_iss` of knowledge of
   the `nf, r, ctx_red` from which `t` was computed, then sends `t, pf_iss` to
   the Anchor.

1. The Anchor verifies `pf_iss`, samples a solution `s` to `P(s) = t`, then
   sends `s` to the Client.

1. The Client finalizes issuance by checking that `P(s) = t`.

The process resembles RSA blind signature issuance {{?RFC9474}}. The key
difference is that the Anchor observes the signature `s` in plaintext. To
ensure unlinkability, the Client must hide the signature from the Moderator
during redemption.

Let `P[0], ..., P[N-1]` denote the Anchor Set. To redeem a token, the Client
presents the nullifier in plaintext along with a VOLEitH proof of knowledge of
`i, s, r` for which `P[i](s) = t` without revealing `i`. In order to prove this
statement with VOLEitH, we need to express it as a system of constraints over
`F_q`.

The idea is to extend the witness with a "selector" vector of bits `b` for
which `b[u] = 1` if `u = i` and `0` otherwise. The constraints then check that
the public key selected by `b` maps `s` to `Com(nf, ctx_iss, ctx_red, r)` and
that `b` is the indicator vector of a single Anchor. See {{redemption}} for
details.

The commitment `Com()` is instantiated with a single evaluation of the
`Keccak-p[800,12]` permutation {{FIPS202}}. Similar to TurboSHAKE {{?RFC9861}},
this parameterization of Keccak uses half as many rounds as SHA-3. However, its
state is also half the size of the state used by either SHA-3 or TurboSHAKE.
This helps reduce the size of the VOLEitH proof. See {{security}} for
justification.

> NOTE We can add multishow and late binding of redemption context by adding
> another hash evaluation to the redemption proof. Basically, we would use
> `Keccak-p[800,12]` to construct a PRF from which we derive the nullifier as
> PRF(K, red_ctx) where K is a key committed to during issuance. See [issue
> 45](https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts/issues/45).

# Preliminaries {#preliminaries}

The procedures `KP800()`, `UOV.CompactKeyGen()`, `UOV.ExpandPK()`,
`UOV.ExpandSK()`, `UOV.DerivePreimage()`, `PKDigest()`, `VOLEitH.Prove()`, and
`VOLEitH.Verify()` are defined as in {{VOLE-ACT}}. We adopt the uov-Ip
parameter set (NIST Level 1) for UOV. That is, for the remainder of this
document, let `n=119`, `m=45`, and `q=2^8`.

VOLE-IHAT also fixes the following parameters, named as in {{VOLE-ACT}}:

- `nf_len`: the nullifier length in bytes. Its value SHALL be `24`.

- `r_len`: the commitment opening length in bytes. Its value SHALL be `16`.

- `ctx_len`: the context length in bytes. Its value SHALL be `16`.

# Protocol {#protocol}

> TODO Specify wire formats for each of the messages. For now we will ignore
> how things are encoded until we're more certain of the shape of the protocol.
>
> TODO Make all of these algorithms deterministic, passing any randomness they
> would generate as input. This will make it easier to generate test vectors.

A global constant `VERSION` in `F_q` is defined. Its value SHALL be `0`. This
constant is used for domain separation and is meant to be kept in sync with
revisions to this document. The template for domain separation is the same as
{{VOLE-ACT}}.

A global constant `MAX_ANCHORS` defines the maximum size of an Anchor Set. Its
value SHALL be `64`.

## Anchor Key Generation

Each Anchor generates its public and secret key pair using the procedure below.

~~~~pseudocode
KeyGen():
  Output:
    - P: a public UOV map from F_q^n to F_q^m
    - td: a secret UOV trapdoor for P

  Steps:
    1. (cpk, csk) := UOV.CompactKeyGen()
    2. P := UOV.ExpandPK(cpk)
    3. td := UOV.ExpandSK(csk)
    4. return (P, td)
~~~~

## Commitment {#commitment}

A VOLE-IHAT token commits the Client to a nullifier, an issuance context, and a
redemption context. The commitment is generated by sampling a randomizer `r <-
F_q^r_len` and running the following procedure:

~~~~pseudocode
Com(nf, ctx_iss, ctx_red, r):
  Input:
    - nf: the nullifier, in F_q^nf_len
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len
    - r: the commitment opening, in F_q^r_len

  Output:
    - t: the commitment, in F_q^m

  Steps:
    1. state := "mous" || VERSION || "c0" || r || 0^(25 - r_len) ||
                ctx_iss || ctx_red || nf || 0^(68 - nf_len - 2*ctx_len)
    2. t := KP800(state)[0..m]
    3. return t
~~~~

The layout of `state` is chosen so that the entire commitment is computed with
a single application of the permutation. The zero padding is sized so that
`state` is always 100 bytes. This layout also constrains the lengths of the
inputs relative to {{EC-IHAT}}: `nf_len` is 24 bytes, whereas
{{EC-IHAT}} uses a 32-byte nullifier, and `ctx_len` is 16 bytes, whereas
{{EC-IHAT}} allows the contexts to be arbitrary byte strings.

> TODO(cjpatton) Consider bumping the nullifier length to `32` to match
> {{EC-IHAT}} and guidelines for choosing the context strings. Honestly,
> truncating a hash to 16 bytes is not terrible. (Likewise for VOLE-ACT.)

## Issuance

During issuance the Client proves knowledge of an opening of the commitment `t`
that binds `t` to the issuance context observed by the Anchor:

~~~~
Relation IssueRelation(t, ctx_iss):
  Instance:
    - t: commitment, in F_q^m
    - ctx_iss: issuance context, in F_q^ctx_len

  Witness:
    - nf: nullifier, in F_q^nf_len
    - r: commitment opening, in F_q^r_len
    - ctx_red: redemption context, in F_q^ctx_len

  Constraints:
    - t = Com(nf, ctx_iss, ctx_red, r)
~~~~

Let `"mous" || VERSION || "i0"` be the domain separation tag for this instance.
The encoding of the instance is defined as `t || ctx_iss`.

> TODO Expand `Com()` into a set of polynomial constraints. An optimization
> that will be important for practice is to commit intermediate states of the
> Keccak evaluation to the witness. We need to define precisely how this works.

### Issue Request

To request a VOLE-IHAT token from an Anchor, the Client runs the following
procedure.

~~~~pseudocode
IssueRequest(ctx_iss, ctx_red):
  Input:
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len

  Output:
    - pending_token: Client state
    - request: issuance request

  Steps:
    1. nf <- F_q^nf_len
    2. r  <- F_q^r_len
    3. t  := Com(nf, ctx_iss, ctx_red, r)
    4. pf_iss := VOLEitH.Prove(
         IssueRelation,     // relation
         (t, ctx_iss),      // instance
         (nf, r, ctx_red),  // witness
       )
    5. request := (t, pf_iss)
    6. pending_token := (nf, r)
    7. return (pending_token, request)
~~~~

### Issue Response

To issue a token, the Anchor runs the following procedure on the request, the
trapdoor for its public key, and the issuance context.

~~~~pseudocode
IssueResponse(td, request, ctx_iss):
  Input:
    - td: Anchor secret key
    - request: issuance request
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - s: Anchor signature, in F_q^n, or INVALID

  Steps:
    1. (t, pf_iss) := request  // commitment, issuance proof
    2. v := VOLEitH.Verify(
         IssueRelation,  // relation
         (t, ctx_iss),   // instance
         pf_iss,
       )
    3. if v = 0: return INVALID
    4. s := UOV.DerivePreimage(td, t)
    5. return s
~~~~

### Finalization

To complete token issuance, the Client runs the following procedure using the
Anchor's public key.

~~~~pseudocode
FinalizeIssue(P, pending_token, s, ctx_iss, ctx_red):
  Input:
    - P: Anchor public key
    - pending_token: Client state
    - s: Anchor signature, in F_q^n
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len

  Output:
    - token: the issued token, or INVALID

  Steps:
    1. (nf, r) := pending_token
    2. if P(s) != Com(nf, ctx_iss, ctx_red, r): return INVALID
    3. token := (nf, r, s)
    4. return token
~~~~

## Redemption {#redemption}

Before redemption, the Client and Moderator agree on an Anchor Set consisting
of a sequence of UOV public keys `P[0], ..., P[N-1]`. The Anchor Set MUST NOT
be empty and MUST NOT have more than `MAX_ANCHORS` elements, that is, `0 < N
<= MAX_ANCHORS`. They also agree on `challenge_digest`, which binds the
redemption to the challenge that triggered it. It is computed from the
Moderator's challenge as described in {{EC-IHAT}}; this document treats
it as an opaque byte string of length `32`.

Let `i` in `[N]` be the index of the issuing Anchor. The witness for the
redemption proof is the opening `r`, the signature `s`, and the selector vector
`b` in `F_2^MAX_ANCHORS`, where `b[u] = 1` if `u = i` and `0` otherwise. The
length of `b` is fixed so that the size of the witness does not depend on the
size of the Anchor Set; entries `b[N], ..., b[MAX_ANCHORS-1]` are always `0`.
The relation first selects the Anchor public key `Q` with the following
procedure:

> NOTE(cjpatton) Padding the selector vector to `MAX_ANCHORS` isn't strictly
> necessary, but is convenient for our implementation, In
> [faest-arch-opt](https://github.com/faest-sign/faest-arch-opt), the length of
> the witness must be known at compile time.

~~~~pseudocode
Select(b, P):
  Input:
    - b: selector vector, in F_2^MAX_ANCHORS
    - P: Anchor Set, a sequence of N maps from F_q^n to F_q^m

  Output:
    - Q: the selected map from F_q^n to F_q^m

  Steps:
    1. M := m * n * (n + 1) / 2
    2. Q := 0^M
    3. for u in [N]:
    4.   for j in [M]:
    5.     Q[j] += b[u] * P[u][j]
    6. return Q
~~~~

(Each `b[u]` is in `F_2`, a subfield of `F_q`, so the product `b[u] *
P[u][j]` is computed in `F_q`.)

The first constraint is that `Q(s) = Com(nf, ctx_iss, ctx_red, r)`. The
remaining constraints prove that the selector vector is well-formed, that is,
exactly one bit is set, and it is set for an Anchor in the Anchor Set. The
padding constraints `b[u] = 0` for `u` in `[N..MAX_ANCHORS]` ensure the latter.
Because `b` is a vector over `F_2`, the weight constraint `sum(b) = 1` only
tells us that the number of set bits is odd. We also need some parity
constraints, namely `sum(b[0..u+1]) * b[u+1] = 0` for all `u` in
`[MAX_ANCHORS-1]`. The redemption relation is defined as follows:

~~~~
Relation RedeemRelation(P, nf, ctx_iss, ctx_red):
  Instance:
    - P: Anchor Set of length N
    - nf: nullifier, in F_q^nf_len
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len

  Witness:
    - r: F_q^r_len
    - s: F_q^n
    - b: F_2^MAX_ANCHORS

  Where:
    - Q = Select(b, P)

  Constraints:
    - Q(s) = Com(nf, ctx_iss, ctx_red, r)
    - b[u] = 0                               for u in [N..MAX_ANCHORS]
    - sum(b[0..u+1]) * b[u+1] = 0            for u in [MAX_ANCHORS-1]
    - sum(b) = 1
~~~~

Let `"mous" || VERSION || "r0"` be the domain separation tag for this relation.
The encoding of the instance is defined as

~~~~
    <MAX_ANCHORS>_4 || <N>_4
    || PKDigest(P[0]) || ... || PKDigest(P[N-1])
    || nf || ctx_iss || ctx_red
~~~~

### Redeem Request

To redeem a token `token = (nf, r, s)` issued by Anchor `P[i]`, the Client runs
the following procedure.

~~~~pseudocode
RedeemRequest(P, i, token, ctx_iss, ctx_red, challenge_digest):
  Input:
    - P: Anchor Set of length N
    - i: index of the issuing Anchor, in [N]
    - token: the issued token
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32

  Output:
    - request: redemption request

  Steps:
    1. (nf, r, s) := token
    2. b := 0^MAX_ANCHORS  // selector vector
    3. b[i] := 1
    4. pf_red := VOLEitH.Prove(
         RedeemRelation,             // relation
         (P, nf, ctx_iss, ctx_red),  // instance
         (r, s, b),                  // witness
         challenge_digest,           // message
       )
    5. request := (nf, pf_red)
    6. return request
~~~~

### Finalization

To complete the redemption request, the Moderator runs the following procedure.

~~~~pseudocode
FinalizeRedeem(P, request, ctx_iss, ctx_red, challenge_digest):
  Input:
    - P: Anchor Set of length N
    - request: redemption request
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32

  Output:
    - nf: the nullifier of the redeemed token, in F_q^nf_len, or INVALID

  Steps:
    1. (nf, pf_red) := request
    2. v := VOLEitH.Verify(
         RedeemRelation,             // relation
         (P, nf, ctx_iss, ctx_red),  // instance
         pf_red,
         challenge_digest,           // message
       )
    3. if v = 0: return INVALID
    4. return nf
~~~~

# Security Considerations {#security}

> TODO Prove the following claims.

Issuer-hiding and post-issuance unlinkability of VOLE-IHAT reduce to the
zero-knowledge property of the VOLEitH proof system and the hiding property of
our commitment. One-more-unforgeability reduces to witness-extractability of
VOLEitH, binding of the commitment, and the one-more-UOV assumption
({{PoMFRIT}}, Definition 8). The one-more-UOV assumption is a stronger
assumption than standard UOV ({{UOV}}, Definition 2) that requires some
scrutiny before we rely on it too heavily.

> NOTE Here's a sketch of the reduction to one-more-UOV. The same idea seems to
> apply to {{VOLE-ACT}} as well.
>
> We consider a simplified version of the protocol, basically a blind signature
> built in the same framework. During redemption, the Client proves knowledge of
> `s, r` for which `P(s) = c` and `c = Com(nf, r)`.
>
> Our goal is to transform a one-more-redemption forger `B` into a one-more-UOV
> forger `A`. We simulate `B`'s RO queries using the random targets we got as
> input to our one-more-UOV instance; when `B` requests issuance, we forward
> the target to our own `DerivePreimage` oracle.
>
> On input `P, t[0], ..., t[Q-1]` and with oracle `DerivePreimage`: Run `B` with
> `P` as the issuer public key and respond to its queries as follows:
>
> * When `B` asks `Com(nf, r)`: for the `i`-th such query, counting from zero,
>   respond with `c = t[i]`.
>
> * When `B` requests issuance for `c`: respond with `s = DerivePreimage(c)`.
>
> * When `B` requests redemption for `nf, pf`: extract the witness `s, r` for
>   `pf` and let `c = Com(nf, r)`. (If this fails, then witness extractability
>   of VOLEitH implies the Moderator will reject.) If we didn't issue `s` for
>   `c`, then `B` has successfully one-more-forged. Furthermore, `c = t[i]` for
>   some `i` in `[Q]`, hence `s` is a solution to our one-more-UOV
>   instance.

> NOTE We previously looked at an alternative to the outer commitment in which
> `c` was "tagged" with issuance context `x` via either `c || x` or `c XOR x`. A
> reduction to one-more-UOV is possible, but it incurs a significant loss in
> concrete security, since the reduction has to guess `x` so that it can
> program the random oracle accordingly. Matching attack: XORing the tag
> into the image under the hash means the attacker gets to pick any prefix it
> wants. It now only needs to find a collision in the remaining bits of the
> image.

> NOTE Both VOLE-IHAT and VOLE-ACT can avoid the stronger one-more-UOV
> assumption by having the Anchor (resp. Issuer) produce a proper UOV signature
> by sampling a signing salt and using `Keccak-p[800,12]` to hash the input and
> the salt.
>
> For VOLE-IHAT, the cost of this would be an additional hash evaluation in the
> circuit. For VOLE-ACT, we would just need to add a salt to `Tag()`, which
> adds a little bit to the witness.

> NOTE Nothing ties the issuance of a token to the Anchor. We could consider
> adding the Anchor public key to the encoding of the instance, like we do for
> the redemption proof. (Likewise for VOLE-ACT.)

## Choice of `Keccak-p[800,12]`

The commitment `Com()` uses `Keccak-p[800,12]` for the same reasons as the
commitment of VOLE-ACT, namely to reduce the size of the VOLEitH
proofs. See {{VOLE-ACT}} for discussion. Likewise, `Com()` reserves at least
`128` bits of the initial state as constants in order to prevent the inversion
attack described in {{VOLE-ACT}}.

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
VOLE-IHAT (rather than this document's early-binding, proof-bearing, unsalted,
single-show construction, which commits directly to `nf` rather than a
multishow PRF key), alongside exact draft-parameter layout checks
(`MoleSpec.IhatParams.draft_commitment_state` and
`MoleSpec.IhatParams.draft_contextLen` in `lean/MoleSpec/Architecture.lean`).
Proofs use a plain-model stateless extractor and simulator, with no
running-time bound on extractors or reductions (so computational meaning
requires efficient extractors), and do not yet bridge to Fiat-Shamir VOLEitH in
the random oracle model or UOV hash-and-sign.

{: newline="true"}
Scheme-level request semantics:
: Theorems: `MoleSpec.Endorsement.IhatScheme.issueReq_eval`,
  `MoleSpec.Endorsement.IhatScheme.redeemReq_eq`.
  Module: `lean/MoleSpec/Endorsement/Defs.lean`.
  Book: `Endorsements/index.html`.
  Scope: `redeemReq_eq` assumes per-signature `NoLaterVerifier`.

Zero-grant unforgeability and bounded multishow:
: Theorems: `MoleSpec.Endorsement.S1`, `MoleSpec.Endorsement.S2`.
  Module: `lean/MoleSpec/Endorsement/Security.lean`.
  Book: `Endorsements/index.html`.
  Scope: Single fixed policy and all-honest Anchor Set.

One-more unforgeability discharge:
: Theorems: `MoleSpec.Endorsement.ihatOneMoreAdv_le`,
  `MoleSpec.Endorsement.ihatOneMoreAdv_le_of_sound`.
  Module: `lean/MoleSpec/Endorsement/Discharge.lean`.
  Book: `Endorsements/index.html`.
  Scope: No running-time bound on the extractor or reduction;
  `ihatOneMoreAdv_le_of_sound` assumes perfect extraction (every verifying
  proof yields a valid witness from `ext`).

Request and origin binding (single target):
: Theorems: `MoleSpec.Endorsement.S3a`, `MoleSpec.Endorsement.S3b`,
  `MoleSpec.Endorsement.crAdv_le`.
  Module: `lean/MoleSpec/Endorsement/Binding.lean`.
  Book: `Endorsements/index.html`.
  Scope: Single-target, single-show, same-nullifier, with unkeyed `Binding`.

Malleability discharge:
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

Nullifier-key secrecy:
: Theorems: `MoleSpec.Endorsement.H1`, `MoleSpec.Endorsement.H1_discharge`.
  Module: `lean/MoleSpec/Endorsement/KeySecrecy.lean`.
  Book: `Endorsements/index.html`.
  Scope: Baseline `1 / |Nullifier|`; assumes PRF security over all of
  `Context x Fin 65536` (including index `65535`).

Context-separation, binding, and tag/salt ablations:
: Theorems: `MoleSpec.Endorsement.CrossPlan.collision_le`,
  `MoleSpec.Endorsement.fixedCtxRed_planAdv_ge`,
  `MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3`,
  `MoleSpec.Endorsement.ctxFreeTag_breaks_S1`,
  `MoleSpec.Endorsement.tag_and_salt_ablation`.
  Module: `lean/MoleSpec/Endorsement/Necessity.lean`.
  Book: `Endorsements/index.html`,
  `Counterexamples-and-Sharpness/index.html`.
  Scope: `MoleSpec.Endorsement.CrossPlan.collision_le` is documented on
  `Endorsements/index.html`; the salt conjunct of `tag_and_salt_ablation`
  shows ignored-salt signature malleability only, not an unsalted-tag or
  `S1`/`S2` break.

Composed 16-bit VOLE rate limit:
: Theorem: `MoleSpec.Composed.e2e_rate_limit_u16_vole`.
  Module: `lean/MoleSpec/Composed/Discharge.lean`.
  Book: `Three-Layer-Composition/index.html`.
  Scope: Proved in `jointGame`; requires `Fixes` flags `zeroDefault`,
  `oneUpdate`, and `spendNonce`, plus `OriginBound` (`origin = true` or
  injective `keyOf`) and `PolicyHonest`, includes `+ corruptPresentedTopUp`
  (capped per presentation, not cumulatively, by `maxAllowedTopUp`), and leaves
  `auth.ufAdv` abstract.

# IANA Considerations

This document has no IANA actions.


--- back

# Acknowledgments
{:numbered="false"}

The use of `Keccak-p[800,12]` in this application was proposed by Bas
Westerbaan. Claude Opus 5 suggested the parity constraints for the redemption
proof.

# Changelog
{:numbered="false"}

draft-authors-mole-vole-ihat-00

* Initial version.
