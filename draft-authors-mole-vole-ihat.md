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
  PROTOCOLS: I-D.draft-jms-mole-protocols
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

1. each Anchor public key is 45.5 KiB (46,591 bytes), corresponding to the
   uov-Ip parameter set {{UOV}};

1. the Client uploads about 7.6 KB during issuance (about 7.3 KB for the
   late-binding variant in {{unbound}}) under FAEST-EM-128f; and

1. the Client uploads about 8.9 KB during redemption for an Anchor Set of up to
   64 Anchors (about 12.9 KB for the late-binding variant) under FAEST-EM-128f.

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

In addition to the early-binding flow above (where `ctx_red` and `nf` are fixed
at issuance), {{unbound}} specifies a late-binding ("unbound") variant in which
the Client commits to a secret nullifier-derivation key `nf_key` at issuance
and derives a context-specific nullifier `nf = Derive(nf_key, ctx_red)` at
redemption time. Deferring `ctx_red` until redemption lets a single token be
redeemed across multiple Moderators with distinct `ctx_red` values unlinkably
while enforcing single use per `ctx_red`, at the cost of one extra
`Keccak-p[800,12]` evaluation in the redemption proof.

# Preliminaries {#preliminaries}

The procedures `KP800()`, `UOV.CompactKeyGen()`, `UOV.ExpandPK()`,
`UOV.ExpandSK()`, `UOV.DerivePreimage()`, `PKDigest()`, `VOLEitH.Prove()`, and
`VOLEitH.Verify()` are defined as in {{VOLE-ACT}}. We adopt the uov-Ip
parameter set (NIST Level 1) for UOV. That is, for the remainder of this
document, let `n=119`, `m=45`, and `q=2^8`.

VOLE-IHAT also fixes the following parameters, named as in {{VOLE-ACT}}:

- `nf_len`: the nullifier length in bytes. Its value SHALL be `32`.

- `nf_key_len`: the nullifier-derivation key length in bytes, used by the
  late-binding variant ({{unbound}}). Its value SHALL be `32`.

- `r_len`: the commitment opening length in bytes. Its value SHALL be `24`.

- `ctx_len`: the context length in bytes. Its value SHALL be `16`.

# Protocol {#protocol}

> TODO Specify wire formats for each of the messages. For now we will ignore
> how things are encoded until we're more certain of the shape of the protocol.
>
> TODO Make all of these algorithms deterministic, passing any randomness they
> would generate as input. This will make it easier to generate test vectors.

A global constant `VERSION` in `F_q` is defined. Its value SHALL be `1` (bumped
from `0` in earlier `vole-mole` prototypes due to the wire-breaking issuance
binding and commitment changes below). This constant is used for domain
separation and is meant to be kept in sync with revisions to this document. The
template for domain separation is the same as {{VOLE-ACT}} (with protocol
identifier `"mous"` and usage indicators `"c"`, `"d"`, `"i"`, and `"r"`).

A global constant `MAX_ANCHORS` defines the maximum size of an Anchor Set. Its
value SHALL be `64`.

## Anchor Key Generation

Each Anchor generates its public and secret key pair using the procedure below.

~~~~pseudocode
KeyGen():
  Output:
    - P: a public UOV map from F_q^n to F_q^m (retaining cpk for PKDigest(P))
    - td: a secret UOV trapdoor for P

  Steps:
    1. (cpk, csk) := UOV.CompactKeyGen()
    2. P := UOV.ExpandPK(cpk)
    3. td := UOV.ExpandSK(csk)
    4. return (P, td)
~~~~

## Commitment {#commitment}

A VOLE-IHAT token commits the Client to a nullifier, an issuance context, and a
redemption context using `Keccak-p[800,12]` with truncated permutation
feed-forward (analogous to Davies-Meyer). The commitment is generated by
sampling a randomizer `r <- F_q^r_len` and running the following procedure:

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
    1. state := "mous" || VERSION || "c0" || r || 0^1 ||
                ctx_iss || ctx_red || nf || 0^4
    2. t := (KP800(state) XOR state)[0..m]
    3. return t
~~~~

For the fixed parameters above (`r_len = 24`, `ctx_len = 16`, `nf_len = 32`),
`state` is `100` bytes: `DST (7) || r (24) || 0^1 (1) || ctx_iss (16) ||
ctx_red (16) || nf (32) || 0^4 (4)`, with `0^1` aligning `ctx_iss` at byte
`32` and `0^4` padding to `100` bytes so that one evaluation of the permutation
suffices. `nf_len` is `32` bytes (matching {{EC-IHAT}}), while `ctx_len` is
fixed at `16` bytes (whereas {{EC-IHAT}} allows arbitrary byte strings; callers
with longer contexts can hash and truncate them to `16` bytes).

## Issuance

During issuance the Client proves knowledge of an opening of the commitment `t`
that binds `t` to the issuance context observed by the Anchor:

~~~~
Relation IssueRelation(P, t, ctx_iss):
  Instance:
    - P: Anchor public key
    - t: commitment, in F_q^m
    - ctx_iss: issuance context, in F_q^ctx_len

  Witness:
    - nf: nullifier, in F_q^nf_len
    - r: commitment opening, in F_q^r_len
    - ctx_red: redemption context, in F_q^ctx_len

  Constraints:
    - t = Com(nf, ctx_iss, ctx_red, r)
~~~~

Let `"mous" || VERSION || "i0"` be the domain separation tag for this relation.
The encoding of the instance is defined as `PKDigest(P) || t || ctx_iss`.
Prepending `PKDigest(P)` adds zero proof bytes and binds the issuance proof to
the intended Anchor, preventing cross-Anchor proof transferability.

> TODO Expand `Com()` into a set of polynomial constraints. An optimization
> that will be important for practice is to commit intermediate states of the
> Keccak evaluation to the witness. We need to define precisely how this works.

### Issue Request

To request a VOLE-IHAT token from an Anchor, the Client runs the following
procedure using the Anchor's public key.

~~~~pseudocode
IssueRequest(P, ctx_iss, ctx_red):
  Input:
    - P: Anchor public key
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len

  Output:
    - (pending_token, request): Client state and issuance request

  Steps:
    1. nf <- F_q^nf_len
    2. r  <- F_q^r_len
    3. t  := Com(nf, ctx_iss, ctx_red, r)
    4. pf_iss := VOLEitH.Prove(
         IssueRelation,     // relation
         (P, t, ctx_iss),   // instance
         (nf, r, ctx_red),  // witness
       )
    5. request := (t, pf_iss)
    6. pending_token := (nf, r)
    7. return (pending_token, request)
~~~~

### Issue Response

To issue a token, the Anchor runs the following procedure on its public key,
the trapdoor for its public key, the request, and the issuance context.

~~~~pseudocode
IssueResponse(P, td, request, ctx_iss):
  Input:
    - P: Anchor public key
    - td: Anchor secret key
    - request: issuance request
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - s: Anchor signature, in F_q^n, or INVALID

  Steps:
    1. (t, pf_iss) := request  // commitment, issuance proof
    2. v := VOLEitH.Verify(
         IssueRelation,    // relation
         (P, t, ctx_iss),  // instance
         pf_iss,
       )
    3. if v = 0: return INVALID
    4. s := UOV.DerivePreimage(td, t)
    5. if s = INVALID: return INVALID
    6. return s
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
<= MAX_ANCHORS`. Each `P[u]` MUST be expanded from a valid `46,591`-byte
canonical compact public key `cpk`, and all public keys in `P` MUST be
distinct, i.e., `PKDigest(P[u]) != PKDigest(P[v])` for all `u != v` in `[N]`.
Distinctness prevents duplicate-entry padding of the Anchor Set, though it
cannot prevent Sybil keys generated by a colluding party. Because the instance
encoding commits to the ordered sequence `PKDigest(P[0]) || ... ||
PKDigest(P[N-1])`, deployments MUST ensure a globally consistent canonical
ordering of `P` across Clients so that permutations of `P` cannot partition
Clients. They also agree on `challenge_digest`, which binds the
redemption to the challenge that triggered it. In MOLE, `challenge_digest` is
computed as the 32-byte SHA-256 digest of the Moderator's encoded
`RedemptionChallenge` ({{PROTOCOLS}}); this document treats it as an opaque
byte string of length `32`.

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
    - request: redemption request, or INVALID

  Steps:
    1.  if N = 0 or N > MAX_ANCHORS: return INVALID
    2.  for u in [N]:
    3.    if P[u] is not expanded from a 46,591-byte cpk: return INVALID
    4.    for v in [u + 1..N]:
    5.      if PKDigest(P[u]) = PKDigest(P[v]): return INVALID
    6.  if i not in [N]: return INVALID
    7.  (nf, r, s) := token
    8.  t := Com(nf, ctx_iss, ctx_red, r)
    9.  if P[i](s) != t: return INVALID
    10. for u in [MAX_ANCHORS]:
    11.   b[u] := 1 if u = i else 0
    12. pf_red := VOLEitH.Prove(
          RedeemRelation,             // relation
          (P, nf, ctx_iss, ctx_red),  // instance
          (r, s, b),                  // witness
          challenge_digest,           // message
        )
    13. request := (nf, pf_red)
    14. return request
~~~~

Because `i` identifies the issuing Anchor, implementations MUST handle `i` in
constant time across all three surfaces of redemption proving: (1) locating `i`
and verifying `P[i](s) = t` (step 9), which MUST evaluate `P[u](s)` across all
`u in [N]` without early exit and select the result at `u = i` via a
constant-time mask before comparing to `t` (so a degenerate key such as
`P[u] = 0` at `u != i` cannot confuse the check); (2) constructing `b` (steps
10-11), which MUST iterate over all `u in [MAX_ANCHORS]` using constant-time
masks without secret-dependent branches or memory indexing; and (3)
`VOLEitH.Prove()` (step 12), which MUST execute `Select(b, P)` and the proof
evaluation in constant time across all `P[u]`, even if malicious keys in `P`
are zero or sparse.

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
    1. if N = 0 or N > MAX_ANCHORS: return INVALID
    2. for u in [N]:
    3.   if P[u] is not expanded from a 46,591-byte cpk: return INVALID
    4.   for v in [u + 1..N]:
    5.     if PKDigest(P[u]) = PKDigest(P[v]): return INVALID
    6. (nf, pf_red) := request
    7. v := VOLEitH.Verify(
         RedeemRelation,             // relation
         (P, nf, ctx_iss, ctx_red),  // instance
         pf_red,
         challenge_digest,           // message
       )
    8. if v = 0: return INVALID
    9. return nf
~~~~

It is the caller's responsibility to enforce single-use redemption. The
Moderator MUST reject a request whose nullifier `nf` it has already recorded
for `(ctx_iss, ctx_red)`, and MUST check and record `nf` atomically before
granting any benefit (such as issuing a credential), so that concurrent
requests carrying the same `nf` cannot both be accepted. The nullifier store
for `(ctx_iss, ctx_red)` MUST span all Anchor Sets accepted by the Moderator
for those contexts, and records MUST be retained for as long as the Moderator
accepts tokens for `ctx_iss` and `ctx_red`.

## Late-Binding Variant (Unbound Tokens) {#unbound}

In the early-binding flow above, the Client fixes `ctx_red` and a single
nullifier `nf` during issuance. The late-binding variant defers `ctx_red` until
redemption: at issuance the Client commits to a random `nf_key` in
`F_q^nf_key_len` (`32` bytes) and `ctx_iss` only, and at redemption derives
`nf = Derive(nf_key, ctx_red)` and proves both equations in zero knowledge
using the shared witness `nf_key`. An Anchor MUST NOT share a UOV key pair
between early-binding and late-binding tokens.

> NOTE Earlier `vole-mole` prototypes encoded late-binding domain separation
> tags using `UNBOUND_VERSION = 1` with index `"0"`; this specification uses
> `VERSION = 1` uniformly with index `"1"` (`"c1"`, `"d1"`, `"i1"`, `"r1"`).
> Because `VERSION = 1` reuses `"mous" || 0x01 || "c0"/"i0"/"r0"` from those
> prototypes for early-binding tokens, prototype keys must not be carried over
> to this version. Whether to retain both early-binding and late-binding
> variants or standardize late-binding alone remains an open working-group
> question.

### Unbound Commitment and Nullifier Derivation {#unbound-commitment}

Both `UnboundCom()` and `Derive()` use `Keccak-p[800,12]` with truncated
permutation feed-forward (analogous to Davies-Meyer) and domain separation tags
disjoint from `Com()`:

~~~~pseudocode
UnboundCom(nf_key, ctx_iss, r):
  Input:
    - nf_key: nullifier-derivation key, in F_q^nf_key_len
    - ctx_iss: issuance context, in F_q^ctx_len
    - r: commitment opening, in F_q^r_len

  Output:
    - t: commitment, in F_q^m

  Steps:
    1. state := "mous" || VERSION || "c1" || r || 0^1 ||
                ctx_iss || nf_key || 0^20
    2. t := (KP800(state) XOR state)[0..m]
    3. return t

Derive(nf_key, ctx_red):
  Input:
    - nf_key: nullifier-derivation key, in F_q^nf_key_len
    - ctx_red: redemption context, in F_q^ctx_len

  Output:
    - nf: derived nullifier, in F_q^nf_len

  Steps:
    1. state := "mous" || VERSION || "d1" || nf_key || 0^1 ||
                ctx_red || 0^44
    2. nf := (KP800(state) XOR state)[0..nf_len]
    3. return nf
~~~~

For `r_len = 24`, `ctx_len = 16`, `nf_key_len = 32`, and `nf_len = 32`, both
states are `100` bytes: `DST (7) || r (24) || 0^1 (1) || ctx_iss (16) ||
nf_key (32) || 0^20 (20)` for `UnboundCom()` (with `0^1` aligning `ctx_iss` at
byte `32`), and `DST (7) || nf_key (32) || 0^1 (1) || ctx_red (16) || 0^44
(44)` for `Derive()` (with `0^1` aligning `ctx_red` at byte `40`, a 4-byte
`Keccak-p[800]` lane boundary).

### Unbound Issuance {#unbound-issuance}

During unbound issuance, the Client proves knowledge of an opening `(r,
nf_key)` of `t` under `ctx_iss` without binding `ctx_red`:

~~~~
Relation UnboundIssueRelation(P, t, ctx_iss):
  Instance:
    - P: Anchor public key
    - t: commitment, in F_q^m
    - ctx_iss: issuance context, in F_q^ctx_len

  Witness:
    - r: commitment opening, in F_q^r_len
    - nf_key: nullifier-derivation key, in F_q^nf_key_len

  Constraints:
    - t = UnboundCom(nf_key, ctx_iss, r)
~~~~

Let `"mous" || VERSION || "i1"` be the domain separation tag for this relation.
The encoding of the instance is defined as `PKDigest(P) || t || ctx_iss`.

~~~~pseudocode
UnboundIssueRequest(P, ctx_iss):
  Input:
    - P: Anchor public key
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - (pending_token, request): Client state and issuance request

  Steps:
    1. nf_key <- F_q^nf_key_len
    2. r      <- F_q^r_len
    3. t      := UnboundCom(nf_key, ctx_iss, r)
    4. pf_iss := VOLEitH.Prove(
         UnboundIssueRelation,  // relation
         (P, t, ctx_iss),       // instance
         (r, nf_key),           // witness
       )
    5. request := (t, pf_iss)
    6. pending_token := (nf_key, r)
    7. return (pending_token, request)

UnboundIssueResponse(P, td, request, ctx_iss):
  Input:
    - P: Anchor public key
    - td: Anchor secret key
    - request: issuance request
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - s: Anchor signature, in F_q^n, or INVALID

  Steps:
    1. (t, pf_iss) := request  // commitment, issuance proof
    2. v := VOLEitH.Verify(
         UnboundIssueRelation,  // relation
         (P, t, ctx_iss),       // instance
         pf_iss,
       )
    3. if v = 0: return INVALID
    4. s := UOV.DerivePreimage(td, t)
    5. if s = INVALID: return INVALID
    6. return s

UnboundFinalizeIssue(P, pending_token, s, ctx_iss):
  Input:
    - P: Anchor public key
    - pending_token: Client state
    - s: Anchor signature, in F_q^n
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - token: the issued unbound token, or INVALID

  Steps:
    1. (nf_key, r) := pending_token
    2. if P(s) != UnboundCom(nf_key, ctx_iss, r): return INVALID
    3. token := (nf_key, r, s)
    4. return token
~~~~

### Unbound Redemption {#unbound-redemption}

At redemption time, the Client and Moderator agree on `P`, `ctx_iss`,
`ctx_red`, and `challenge_digest`, subject to the same Anchor Set requirements
(`0 < N <= MAX_ANCHORS`, valid `46,591`-byte `cpk`, distinct public keys, and
globally consistent canonical ordering) as in {{redemption}}. Clients MUST
derive `ctx_red` deterministically from a Client-authenticated Moderator
identifier rather than trusting a Moderator-supplied value (see
{{unbound-security}}). The Client derives `nf = Derive(nf_key, ctx_red)` and
proves the following relation, where the shared witness `nf_key` links
`UnboundCom()` and `Derive()`:

~~~~
Relation UnboundRedeemRelation(P, nf, ctx_iss, ctx_red):
  Instance:
    - P: Anchor Set of length N
    - nf: derived nullifier, in F_q^nf_len
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len

  Witness:
    - r: F_q^r_len
    - nf_key: F_q^nf_key_len
    - s: F_q^n
    - b: F_2^MAX_ANCHORS

  Where:
    - Q = Select(b, P)

  Constraints:
    - Q(s) = UnboundCom(nf_key, ctx_iss, r)
    - nf = Derive(nf_key, ctx_red)
    - b[u] = 0                               for u in [N..MAX_ANCHORS]
    - sum(b[0..u+1]) * b[u+1] = 0            for u in [MAX_ANCHORS-1]
    - sum(b) = 1
~~~~

Let `"mous" || VERSION || "r1"` be the domain separation tag for this relation.
The encoding of the instance is defined as

~~~~
    <MAX_ANCHORS>_4 || <N>_4
    || PKDigest(P[0]) || ... || PKDigest(P[N-1])
    || nf || ctx_iss || ctx_red
~~~~

~~~~pseudocode
UnboundRedeemRequest(P, i, token, ctx_iss, ctx_red, challenge_digest):
  Input:
    - P: Anchor Set of length N
    - i: index of the issuing Anchor, in [N]
    - token: the issued unbound token
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32

  Output:
    - request: redemption request, or INVALID

  Steps:
    1.  if N = 0 or N > MAX_ANCHORS: return INVALID
    2.  for u in [N]:
    3.    if P[u] is not expanded from a 46,591-byte cpk: return INVALID
    4.    for v in [u + 1..N]:
    5.      if PKDigest(P[u]) = PKDigest(P[v]): return INVALID
    6.  if i not in [N]: return INVALID
    7.  (nf_key, r, s) := token
    8.  t := UnboundCom(nf_key, ctx_iss, r)
    9.  if P[i](s) != t: return INVALID
    10. for u in [MAX_ANCHORS]:
    11.   b[u] := 1 if u = i else 0
    12. nf := Derive(nf_key, ctx_red)
    13. pf_red := VOLEitH.Prove(
          UnboundRedeemRelation,       // relation
          (P, nf, ctx_iss, ctx_red),   // instance
          (r, nf_key, s, b),           // witness
          challenge_digest,            // message
        )
    14. request := (nf, pf_red)
    15. return request

UnboundFinalizeRedeem(P, request, ctx_iss, ctx_red, challenge_digest):
  Input:
    - P: Anchor Set of length N
    - request: redemption request
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_red: redemption context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32

  Output:
    - nf: the derived nullifier of the redeemed token, in F_q^nf_len,
      or INVALID

  Steps:
    1. if N = 0 or N > MAX_ANCHORS: return INVALID
    2. for u in [N]:
    3.   if P[u] is not expanded from a 46,591-byte cpk: return INVALID
    4.   for v in [u + 1..N]:
    5.     if PKDigest(P[u]) = PKDigest(P[v]): return INVALID
    6. (nf, pf_red) := request
    7. v := VOLEitH.Verify(
         UnboundRedeemRelation,       // relation
         (P, nf, ctx_iss, ctx_red),   // instance
         pf_red,
         challenge_digest,            // message
       )
    8. if v = 0: return INVALID
    9. return nf
~~~~

Unlike `RedeemRequest()`, `UnboundRedeemRequest()` does not consume `token`:
the Client retains `(nf_key, r, s)` for subsequent redemptions under other
distinct `ctx_red` values during the issuance epoch. Every call to
`UnboundRedeemRequest()` MUST use fresh, independent VOLEitH prover randomness;
reusing prover randomness across redemptions of the same token compromises zero
knowledge. As in `RedeemRequest()`, implementations MUST handle `i` in constant
time across all three surfaces: evaluating `P[u](s)` across all `u in [N]`
without early exit and selecting `u = i` via a constant-time mask before
comparing to `t` (step 9), constructing `b` (steps 10-11), and executing
`VOLEitH.Prove()` across all `P[u]` including zero or sparse malicious keys
(step 13).

As in `FinalizeRedeem()`, the Moderator MUST reject any request whose `nf` has
already been recorded for `(ctx_iss, ctx_red)` and MUST check and record `nf`
atomically before granting any benefit. The nullifier store for `(ctx_iss,
ctx_red)` MUST span all Anchor Sets accepted by the Moderator for those
contexts, so that presenting the same unbound token against two overlapping
Anchor Sets cannot succeed twice.

# Security Considerations {#security}

> TODO Prove the following claims.

Issuer-hiding and post-issuance unlinkability of VOLE-IHAT reduce to the
zero-knowledge property of the VOLEitH proof system and the hiding property of
our commitment. Both privacy properties hold even against malicious Moderators
and malicious or colluding Anchors (within the anonymity set formed by the
remaining honest Anchors in `P`). Unlike {{EC-IHAT}}, whose issuer-hiding and
post-issuance unlinkability hold unconditionally under idealized randomness
against even a CRQC, VOLE-IHAT provides computational privacy at NIST Level 1
({{FAEST}}, `lambda = 128`): Grover search over the 128-bit prover BAVC root
seed caps the quantum privacy of a recorded proof at roughly `2^64`
evaluations, and a future break of `Keccak-p[800,12]` or of the symmetric
primitives underlying Level-1 VOLEitH could retroactively deanonymize recorded
transcripts.

By contrast, one-more-unforgeability (global for early-binding tokens, and
per-`(ctx_iss, ctx_red)` for late-binding tokens; see {{unbound-security}})
requires every public key in the Moderator's Anchor Set `P[0..N-1]` to be
honestly generated and uncompromised: because `RedeemRelation` and
`UnboundRedeemRelation` hide which Anchor certified a redeemed token, a single
rogue or compromised key in `P` allows its holder to mint arbitrarily many
valid tokens without attribution. When all `N` Anchors in `P` are honest,
one-more-unforgeability in the random-oracle model for `Com()` reduces to
straight-line witness-extractability of VOLEitH, collision resistance (binding)
of `Com()`, and the random-target one-more-UOV assumption ({{PoMFRIT}},
Definition 8), with a factor-`N` (`N <= MAX_ANCHORS = 64`, at most `6` bits)
reduction loss on the one-more-UOV term. Isolating issuance epochs by `ctx_iss`
likewise relies on extracting valid `IssueRelation` witnesses during issuance
so that a Client cannot obtain a signature on a commitment formed under a
different `ctx_iss`. The one-more-UOV assumption is a stronger assumption than
standard UOV ({{UOV}}, Definition 2) that requires some scrutiny before we rely
on it too heavily.

> NOTE Here's a sketch of the reduction to one-more-UOV. The same idea seems to
> apply to {{VOLE-ACT}} as well.
>
> We first consider the single-Anchor case (`N = 1`), basically a blind
> signature built in the same framework. During redemption, the Client proves
> knowledge of `s, r` for which `P(s) = c` and `c = Com(nf, r)`.
>
> Our goal is to transform a one-more-redemption forger `B` making at most
> `Q_ro` random-oracle queries and `K` issuance queries into either a collision
> finder for `Com()` or a one-more-UOV forger `A` on `Q >= Q_ro + K + 1`
> random challenge targets. On input `P, t[0], ..., t[Q-1]` and with oracle
> `DerivePreimage`, run `B` with `P` as the Anchor public key and respond to
> its queries as follows:
>
> * When `B` asks `Com(nf, r)` on a fresh input `(nf, r)`: for the `i`-th
>   distinct query, counting from zero, record and return `c = t[i]`.
>
> * When `B` requests issuance for `c`: respond with `s = DerivePreimage(c)`.
>
> * When `B` redeems `K + 1` distinct nullifiers `(nf_j, pf_j)`: extract each
>   witness `(s_j, r_j)` (if extraction fails on an accepted proof, VOLEitH
>   soundness is broken) and evaluate `c_j = Com(nf_j, r_j)` via the same lazy
>   table, assigning fresh slots `t[i]` to any `(nf_j, r_j)` not previously
>   queried. Because the `K + 1` nullifiers `nf_j` are distinct, either two
>   pairs `(nf_j, r_j) != (nf_k, r_k)` collide to the same `c_j = c_k`
>   (breaking `Com()` binding), or the `K + 1` commitments `c_j` occupy `K + 1`
>   distinct challenge slots `t[i_j]`, yielding `K + 1` valid UOV preimages
>   after at most `K` calls to `DerivePreimage`. (Because `P` is homogeneous
>   quadratic, `P(0) = 0` holds trivially; the reduction requires every
>   challenge target `t[i] != 0`, which holds except with probability at most
>   `Q * 2^(-8*m)` for uniform targets in `F_q^m`.)
>
> For an Anchor Set of `N <= 64` honest Anchors, the reduction plants its
> challenge public key `P` at a uniformly chosen index `u* <- [N]` and samples
> `(P[u], td[u]) <- KeyGen()` for `u != u*` to answer their issuance queries
> directly. Because `RedeemRelation`'s parity constraints force each extracted
> selector `b` to pick a unique index `u in [N]`, any run with no `Com()`
> collision in which total redemptions exceed total issuances across all `N`
> Anchors must overload at least one Anchor `u`, which equals `u*` with
> probability at least `1/N`. This factor-`N` loss applies only to the
> one-more-unforgeability reduction; it does not reduce the hardness of
> recovering any individual Anchor's UOV secret key.

> NOTE We previously looked at an alternative to the outer commitment in which
> `c` was "tagged" with issuance context `x` via either `c || x` or `c XOR x`. A
> reduction to one-more-UOV is possible, but it incurs a significant loss in
> concrete security, since the reduction has to guess `x` so that it can
> program the random oracle accordingly. Matching attack: XORing the tag
> into the image under the hash means the attacker gets to pick any prefix it
> wants. It now only needs to find a collision in the remaining bits of the
> image.

> NOTE Replacing the one-more-UOV assumption with standard UOV via `salt-UOV`
> ({{UOV}}, Appendix A) remains an open design choice; see {{VOLE-ACT}} for
> details. Unlike VOLE-ACT (where the salt fits into `Tag()` with zero extra
> permutations), VOLE-IHAT has no `Tag()` and would require an extra
> `Keccak-p[800,12]` evaluation in the redemption circuit.

## Choice of `Keccak-p[800,12]` {#kp800-choice}

The commitment `Com()` uses `Keccak-p[800,12]` with truncated permutation
feed-forward (analogous to Davies-Meyer), outputting `(KP800(state) XOR
state)[0..m]`, with zero extra constraints or proof bytes in VOLEitH; see
{{VOLE-ACT}} for the general rationale, the cryptanalysis caveat on single-call
12-round `Keccak-p[800,12]`, and the FAEST v3 CRT witness-reuse note.

In the ideal-permutation model, feed-forward eliminates direct `KP800^{-1}`
inversion from a fixed `t` and gives `2^360` classical / `2^180` quantum
(Grover) preimage resistance and `2^180` classical / `2^120` quantum (BHT,
assuming QRAM) collision resistance for `m = 45` bytes. Generic random-oracle
indifferentiability is tighter, however: with `r_len = 24` and `nf_len = 32`,
only `B = 12` bytes (`96` bits: the 7-byte tag plus `0^1` and `0^4`) are fixed
constants, so generic indifferentiability degrades at `2^96` classical or
`2^48` quantum evaluations (fixing the 16-byte issuance epoch `ctx_iss` raises
valid-epoch hits to `224` bits, i.e., `2^224` classical or `2^112` quantum).

With `r_len = 24` bytes (`192` bits), searching over `r` to test whether an
issuance commitment matches a redeemed `(nf, ctx_iss, ctx_red)` takes `2^192`
classical or `2^96` quantum (Grover) evaluations of `Com()`, and each honest
token's fresh uniform nullifier `nf` prevents cross-token multi-target speedup.
As in {{VOLE-ACT}}, under Level-1 {{FAEST}} (`lambda = 128`), Grover search
over the 128-bit prover BAVC root seed caps recorded-proof quantum privacy at
roughly `2^64` evaluations, so `r_len = 24` hardens standalone commitments and
future-proofs for Level-3 VOLEitH (`lambda = 192`).

## Late-Binding and Multi-Show Unlinkability {#unbound-security}

In the late-binding variant ({{unbound}}), redeeming the same unbound token at
Moderators with distinct redemption contexts `ctx_red_1 != ctx_red_2` yields
derived nullifiers `Derive(nf_key, ctx_red_1)` and `Derive(nf_key, ctx_red_2)`
that are computationally indistinguishable from independent uniform 32-byte
strings. Multi-show redemptions across distinct Moderators therefore remain
unlinkable to one another and to issuance, even if the Moderators collude with
each other and with the issuing Anchor.

Clients MUST derive `ctx_red` deterministically from a Client-authenticated
Moderator identifier (for example, `SHAKE256("mous-ctx-red" || origin)[0..16]`
from the Moderator's canonical HTTPS origin) and MUST NOT accept an arbitrary
Moderator-supplied `ctx_red`. If a Client trusted a Moderator-chosen `ctx_red`,
colluding Moderators could serve identical `ctx_red` values and link Clients
across origins via identical derived nullifiers. Deployments SHOULD NOT fold
arbitrary Moderator-chosen policy strings into `ctx_red`: finding two free-form
policy strings that collide in a 16-byte `ctx_red` takes only `2^64` classical
or `2^42.7` quantum (BHT) evaluations.

Because `Derive(nf_key, ctx_red)` is deterministic, presenting the same unbound
token more than once under the same `ctx_red` always yields the same `nf`. For
any fixed `(ctx_iss, ctx_red)`, the late-binding variant satisfies
per-`(ctx_iss, ctx_red)` one-more-unforgeability over an honest Anchor Set
`P[0..N-1]`: given `K` issuances across `P`, an adversary cannot produce `K +
1` accepted redemptions with distinct nullifiers `nf_j` under `(ctx_iss,
ctx_red)`. In the random-oracle model for `UnboundCom()` and `Derive()`,
extracting witnesses `(r_j, nf_key_j, s_j, b_j)` from `K + 1` distinct `nf_j`
implies by determinism of `Derive()` that all `K + 1` keys `nf_key_j` are
pairwise distinct; hence either two pairs `(nf_key_j, r_j)` collide under
`UnboundCom()` or they yield `K + 1` distinct commitments with valid UOV
preimages after at most `K` issuance queries, breaking `OneMore-UOV` with the
same factor-`N` (`N <= 64`) loss as early-binding redemption. Moderator
nullifier stores for `(ctx_iss, ctx_red)` MUST therefore span all Anchor Sets
accepted for those contexts.

Multi-show tokens introduce an Anchor-Set intersection probing vector: a
malicious Moderator (or colluding Moderators) that rotates `ctx_red` and
shrinks or alters `P` across repeated redemptions of the same Client can
observe which redemptions succeed and binary-search the issuing Anchor index
`i` in at most `ceil(log_2(64)) = 6` redemptions. Deployments MUST enforce
globally consistent Anchor Sets across Clients per epoch and bound the number
of distinct `ctx_red` values accepted per Moderator per epoch (ideally one per
Moderator origin).

The two VOLE-IHAT variants support three distinct scoping modes:

1. Late-binding with Client-derived per-Moderator `ctx_red`: one Anchor grant
   is unlinkably redeemable at most once per Moderator per epoch.

1. Early-binding with a shared global `ctx_red`: one Anchor grant can be
   redeemed without knowing the Moderator at issuance, but re-exposes the same
   `nf` everywhere, linking Clients across colluding Moderators; without a
   shared global nullifier store across Moderators, it still does not cap a
   malicious Client's total redemptions across independent Moderators.

1. Early-binding with a per-Moderator `ctx_red` chosen at issuance: caps total
   redemptions across all Moderators to the Anchor's grant budget, at the cost
   of requiring the Client to fix the target Moderator before issuance.

Unlike `Com()` (which is uniquely salted per token by `nf`), `Derive(nf_key,
ctx_red)` has no per-token salt outside `nf_key`. Setting `nf_key_len = 32`
(`256` bits) provides `2^256 / K` classical and `2^128 / sqrt(K)` quantum
(Grover) resistance against multi-target key recovery across `K` tokens
redeemed under the same `ctx_red` (whereas a 16-byte key would degrade to
`2^128 / K` classical and `2^64 / sqrt(K)` quantum). Under Level-1 {{FAEST}},
each recorded redemption proof still remains subject to the `~2^64` per-proof
quantum privacy ceiling (from the single 128-bit BAVC root seed) noted in
{{kp800-choice}}. Both `UnboundCom()` (`B = 224` constant bits, `352` bits with
fixed `ctx_iss`) and `Derive()` (`B = 416` constant bits) have substantially
wider constant padding than early-binding `Com()`.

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
