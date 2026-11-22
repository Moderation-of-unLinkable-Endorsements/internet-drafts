---
title: "EC-IHAT: Issuer-Hiding Anonymous Tokens"
abbrev: "EC-IHAT"
category: info

docname: draft-ladd-mole-ec-ihat-latest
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
#  group: "Anti-Fraud Community Group"
#  type: "Community Group"
#  mail: "public-antifraud@w3.org"
#  arch: "https://lists.w3.org/Archives/Public/public-antifraud/"
  github: "Moderation-of-unLinkable-Endorsements/internet-drafts"
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-ladd-mole-ec-ihat.html"

author:
 -
    fullname: Samuel Schlesinger
    organization: Google LLC
    email: sgschlesinger@gmail.com
 -
    fullname: Watson Ladd
    organization: Akamai Technologies
    email: watsonbladd@gmail.com
 -
    fullname: Deep Inder Mohan
    organization: Georgia Institute of Technology
    email: dmohan@gatech.edu

normative:
  SIGMA: I-D.irtf-cfrg-sigma-protocols
  FIATSHAMIR: I-D.irtf-cfrg-fiat-shamir
  ARCH: I-D.draft-jms-mole-architecture
  HASH2CURVE: RFC9380
  I2OSP: RFC8017
  OPRF: RFC9497
  QUIC: RFC9000
  TLS13: RFC8446
  NISTCurves:
    title: "Digital Signature Standard (DSS)"
    target: https://doi.org/10.6028/NIST.FIPS.186-5
    date: 2023-02
    seriesinfo:
      "FIPS PUB": "186-5"
    author:
      -
        org: National Institute of Standards and Technology (NIST)
  SEC1:
    title: "SEC 1: Elliptic Curve Cryptography"
    target: https://www.secg.org/sec1-v2.pdf
    date: 2009
    author:
      -
        org: Standards for Efficient Cryptography Group (SECG)

informative:
  DETSIGS: I-D.irtf-cfrg-det-sigs-with-noise
  FFKLLS26:
    title: "Issuer-Hiding Anonymous Tokens and Credentials from Key-Randomizable Signatures"
    target: https://eprint.iacr.org/2026/870
    date: 2026-10-05
    author:
      -
        ins: A. Flamini
        name: Andrea Flamini
      -
        ins: K. Friedrichs
        name: Karla Friedrichs
      -
        ins: J. Katz
        name: Jonathan Katz
      -
        ins: W. Ladd
        name: Watson Ladd
      -
        ins: A. Lehmann
        name: Anja Lehmann
      -
        ins: M. Sefranek
        name: Marek Sefranek
  TESSZHU:
    title: "Short Pairing-Free Blind Signatures with Exponential Security"
    target: https://eprint.iacr.org/2022/047
    date: 2022
    seriesinfo:
      "EUROCRYPT": "2022"
    author:
      -
        ins: S. Tessaro
        name: Stefano Tessaro
      -
        ins: C. Zhu
        name: Chenzhi Zhu

...

--- abstract

This document specifies EC-IHAT, a cryptographic construction used to
produce and consume MOLE Endorsements. An Endorsement is an anonymous token that
an Anchor issues to a Client, and that the Client later redeems at a Moderator
without the Anchor being able to link the redemption to the issuance.

This document defines the endorsement issuance protocol, built from a
pairing-free partially blind signature scheme, together with the group,
encoding, and context-binding rules that both the Anchor and the Client follow.


--- middle

# Introduction

MOLE Endorsements have a number of constraints imposed by the architecture
{{ARCH}}. They must be unlinkable by the Anchor that issued them, they must be
publicly verifiable, and a redemption must hide which Anchor issued the
Endorsement among the set of Anchors a Moderator accepts. Existing systems do
not meet all of these needs. This document defines such a system, EC-IHAT,
an Issuer-Hiding Anonymous Token (IHAT).

Anyone can verify an Endorsement with the issuing Anchor's public key
({{verify}}). The Moderator verifies redemption with its secret policy key
({{verify-redemption}}) and can publish a receipt attesting to its acceptance
({{receipts}}).

Issuance follows Section 3.4 of {{FFKLLS26}}, based on the partially blind
signature of {{TESSZHU}}. At redemption, the Client proves that the Moderator
certified the issuing Anchor's key ({{redemption}}). In three moves, the
Anchor issues a signature on a Client-chosen message it never sees. Each
Endorsement is also bound at issuance time to two contexts. These may be used to
limit the validity scope of each Endorsement, i.e., when and for whom it may
later be used:

* The issuance context `ctx_iss` is agreed out of band among the Client, the
  Anchor, and the Moderator. `ctx_iss` can encode, for instance, the time
  period in which the Endorsement is issued, ensuring Endorsements expire.

* The redemption context `ctx_red` is agreed out of band between the Client
  and the Moderator. For example, it may be a long-term identity of the target
  Moderator. This may be used to prevent Endorsement reuse across Moderators
  without requiring a synchronized state between them.

The remainder of this document is organized as follows. After defining
conventions and cryptographic preliminaries ({{preliminaries}}), we given an
overview of issuance and specify some functionalities common to issuance and
redemption {{scheme}}. {{issuance}} specifies the issuance flow, including
message encodings and session handling. {{redemption}} specifies issuer-hiding
redemption, including the Moderator's certification of its Anchor Set and the
proof that the issuing Anchor's key is certified. {{ciphersuites}} defines
the supported
ciphersuites, and {{security-considerations}} discusses the construction's
security and deployment considerations. {{iana}} covers IANA considerations, and
{{test-vectors}} provides test vectors for the ciphersuites defined here.

# Conventions and Definitions

{::boilerplate bcp14-tagged}

The terms Client, Anchor, Moderator, Endorsement, Credential, and Anchor Set
are used as defined in {{ARCH}}.

Unless otherwise specified, this document encodes protocol messages in TLS
notation ({{Section 3 of TLS13}}). Moreover, all constants are in network byte
order. For variable-size vectors written `<V>`, the length prefix is a
variable-length integer ({{Section 16 of QUIC}}), whose width depends on the
length of the contents it carries. The minimum-size encoding is recommended.

Algorithms are specified in Python and use the following functions, types, and
notation.

Type `bytes` is used for byte strings, `int` for integers, and `Sequence` for a
read-only sequence.

For any byte string `x`, `len(x)` denotes its length in bytes.

For two byte strings `x` and `y`, `x + y` denotes their concatenation.

For a byte string `x`, `x[i:j]` denotes the substring of `x` that begins at
its byte with index `i` and ends just before its byte with index `j`, where
indices start at zero. Its length is `j - i` bytes.

For a list `x`, `x[i]` denotes its element at index `i`, counting from zero,
`x[i:j]` denotes the sublist from index `i` up to but not including index `j`,
and `len(x)` denotes the number of elements it holds.

`I2OSP(value, length)` converts a nonnegative integer into a byte string of the
requested length in big-endian byte order, as described in {{I2OSP}}. We write
`U16Prefixed(value)` for the concatenation of `I2OSP(len(value), 2)` and
byte string `value`.

`random(n)` returns `n` uniformly random bytes. Implementations MUST generate
them with a cryptographically secure random number generator. It is the only
source of randomness in this document: every other value that has to be
unpredictable is derived from its output ({{derive-scalar}}).

`Seed(x, k)` denotes the `k`-th seed in a byte string of concatenated seeds,
that is `x[k * Nseed:(k + 1) * Nseed]`, with `k` counted from zero.
{{ciphersuites}} fixes the seed length `Nseed`. This function is defined as
follows:

~~~python
def Seed(value: bytes, index: int) -> bytes:
    return value[index * Nseed : (index + 1) * Nseed]
~~~

Byte strings such as `b"Challenge"` contain the corresponding ASCII bytes and
do not include a terminating NUL byte.

The definitions of the record types named in function signatures are implicit.
Parameters become constant values once the ciphersuite is fixed. An algorithm
that can fail raises an error; the errors used in this document are listed in
{{errors}}.

# Preliminaries {#preliminaries}

The construction uses:

Group:
: A prime-order group implementing the interface in {{group}}. {{ciphersuites}}
  gives concrete instances.

Hash:
: A cryptographic hash function whose output length is `Nh` bytes.

## Prime-Order Group {#group}

This document uses an additive, prime-order group, denoted `G`, of order `p`,
as described in {{Section 2.1 of OPRF}}. The types `Element` and `Scalar`
denote elements of the group and of its scalar field respectively. Group
elements are added with `+` and subtracted with `-`; scalar multiplication of
an `Element` `A` by a `Scalar` `r` is written `r * A`. Scalars are added,
subtracted, and multiplied modulo `p`. In the Python snippets, `G.scalar(x)`
converts an integer `x` in `[0, p)` to a `Scalar`.

The group also provides `G.DeriveScalars`, `G.ExpandScalars`,
`G.DeriveNonces`, `G.DeriveKeyPair`, and `G.GenerateKeyPair`, defined in
{{derive-scalar}}, {{derive-nonce}}, and {{keygen}}.

The following member functions are used. Except where noted, they are as
defined in {{Section 2.1 of OPRF}}.

Order():
: Outputs the order `p` of the group.

Identity():
: Outputs the identity element of the group.

Generator():
: Outputs the generator element `B` of the group.

ScalarMultGen(r):
: Outputs `r * B`, where `B` is the group generator.

HashToGroup(x, DST):
: Deterministically maps a byte string `x` to an `Element`, using the byte
  string `DST` as the domain separation tag. The map is specified in
  {{ciphersuites}}.

HashToGroup(x):
: Equivalent to `HashToGroup(x, DST=b"HashToGroup-" + ctx_proto)` where
  `ctx_proto` is as defined in {{config}}.

HashToScalar(x, DST):
: Deterministically maps a byte string `x` to a `Scalar`, using the byte
  string `DST` as the domain separation tag. The map is specified in
  {{ciphersuites}}.

HashToScalar(x):
: Equivalent to `HashToScalar(x, DST=b"HashToScalar-" + ctx_proto)` where
  `ctx_proto` is as defined in {{config}}.

ScalarInverse(s):
: Outputs the multiplicative inverse of the nonzero `Scalar` `s` modulo `p`.

SerializeElement(A):
: Maps an `Element` `A` other than the identity element to a canonical byte
  string of fixed length `Ne`. Raises a `ValueError` if `A` is the identity
  element, which has no such encoding.

DeserializeElement(buf):
: Attempts to map a byte string `buf` to an `Element`. Raises a
  `DeserializeError` if `buf` is not the canonical encoding of a group element,
  or if it encodes the identity element.

SerializeScalar(s):
: Maps a `Scalar` `s` to a canonical byte string of fixed length `Ns`.

DeserializeScalar(buf):
: Attempts to map a byte string `buf` to a `Scalar`. Raises a
  `DeserializeError` if `buf` does not encode a `Scalar` in the range
  `[0, p-1]`.

`ScalarRng(p, random)` provides `random_scalar()`, which samples uniformly
from `[0, p-1]`. Each attempt reads `ceil(log2(p) / 8)` bytes, interprets them
as a big-endian integer, and rejects values outside that range. The byte
source MUST be a CSPRNG. Other unpredictable scalars are derived with `G.DeriveScalars`,
`G.DeriveNonces`, or `G.DeriveKeyPair`. The test vectors fix the random bytes
consumed by each algorithm.

## Errors {#errors}

The following errors are used.

DeserializeError:
: A byte string is not a canonical encoding of the expected type.

VerifyError:
: A received value failed a verification check.

DeriveError:
: A deterministic derivation failed to produce a usable scalar. See
  {{derive-scalar}}.

ValueError:
: An input has an invalid length or is outside its permitted range.

An implementation that raises an error MUST abort the protocol run. Errors are
fatal to the affected session; see {{sessions}}.

# The Endorsement Scheme {#scheme}

Issuance is a three-move protocol between a Client and an Anchor, followed by a
local finalization step at the Client. The Anchor moves first and holds
per-session state between its two moves, as shown in
{{fig-issuance}}.

The Anchor speaks first. This document does not prescribe how the three
messages are carried, nor how a Client that wants an Endorsement reaches an
Anchor in the first place; both are the business of the transport, and a Client
will in general have to signal its intent by some means that carries no
protocol data. For example, over HTTP a Client might ask for issuance in a
request that names how many Endorsements it wants, receive the commitments in
the response, send the challenges in a second request, and receive the
responses in the reply to that. {{wire}} specifies the encoding of the three
messages.

Neither context is carried in these messages. Both parties already hold the
issuance context, having agreed on it out of band; the redemption context is
known only to the Client and Moderator.

The Client's output is an Endorsement that is publicly verifiable under the
Anchor's public key `pkA` ({{verify}}). The Anchor learns neither the nullifier
nor the redemption context bound into it, and cannot link the Endorsement to
the session that produced it.

## Configuration and Protocol Context {#config}

A ciphersuite ({{ciphersuites}}) is identified by an ASCII string
`identifier`. Both parties MUST agree on the ciphersuite before running the
protocol.

The protocol context, written `ctx_proto`, is the domain separation tag that
this document derives from that identifier:

~~~python
def CreateProtocolContext(identifier: bytes) -> bytes:
    return b"EC-IHATv1-" + identifier
~~~

Throughout the remainder of this document, `ctx_proto` denotes the output of
`CreateProtocolContext` for the ciphersuite in use. It is distinct from the
issuance and redemption contexts of {{context-binding}}: those are inputs to
the protocol, chosen by its participants, whereas `ctx_proto` is fixed by the
ciphersuite.

`ctx_proto` separates `HashToGroup`, `HashToScalar`, and the scalar and key
derivations through their DSTs. The proofs of {{redemption}} include it in
their tags ({{proofs}}). The Python group instance stores the context
as `G.ctx_proto`; group methods use `self` for that instance.

## Deriving Scalars {#derive-scalar}

`G.DeriveScalars` expands `Nseed` random bytes into `count` scalars under
the algorithm's `info` label:

~~~python
def DeriveScalars(
    self, rand: bytes, info: bytes, count: int
) -> list[Scalar]:
    if len(rand) != Nseed:
        raise ValueError(f"rand must be exactly {Nseed} bytes")
    key = expand_message_xmd(
        rand + U16Prefixed(info),
        b"DeriveScalars-" + self.ctx_proto,
        Nh,
    )
    return self.ExpandScalars(key, count)
~~~

The group method `G.ExpandScalars` hashes the key and an index to each scalar
in turn:

~~~python
def ExpandScalars(self, key: bytes, count: int) -> list[Scalar]:
    scalars = []
    for i in range(count):
        s = self.HashToScalar(
            key + I2OSP(i, 4), DST=b"ExpandScalars-" + self.ctx_proto
        )
        if s.isZero():
            raise DeriveError
        scalars.append(s)
    return scalars
~~~

`expand_message_xmd` is that of {{Section 5.3.1 of HASH2CURVE}}, over the hash
function of the ciphersuite. `rand` MUST be `Nseed` bytes of output of `random`
and MUST NOT be used for more than one derivation. A derived scalar is zero, and
`DeriveError` raised, with negligible probability; implementations might choose
to panic rather than handle the exception.

The two-stage derivation used here and in {{derive-nonce}} avoids the
output-length limit of a single `hash_to_field` call using `expand_message_xmd`.
XMD produces at most `255 * Nh` bytes per call, which allows at most 170 scalars
with SHA-256 and `L = 48` (see `EC-IHAT(P-256, SHA-256)` {{ciphersuites}}).
Protocols sharing these methods can require larger scalar vectors.

## Deriving Nonces {#derive-nonce}

The nonces of a proof of knowledge, and the other secret values of its first
move, must not be reused under a different challenge. The group method
`G.DeriveNonces` derives them together from `rand`, a secret the party holds,
and a public description of the operation, as the hedged signatures of
{{DETSIGS}} derive theirs:

~~~python
def DeriveNonces(
    self,
    secret: bytes,
    label: bytes,
    instance: bytes,
    rand: bytes,
    count: int,
) -> list[Scalar]:
    if len(rand) != Nseed:
        raise ValueError(f"rand must be exactly {Nseed} bytes")
    derive_nonce_input = (
        PadToBlock(rand)
        + PadToBlock(I2OSP(len(secret), 4) + secret)
        + U16Prefixed(label)
        + I2OSP(len(instance), 4)
        + instance
    )
    key = expand_message_xmd(
        derive_nonce_input, b"DeriveNonces-" + self.ctx_proto, Nh
    )
    return self.ExpandScalars(key, count)
~~~

`PadToBlock` appends zero bytes up to a multiple of `s_in_bytes`, the input
block size of the hash function ({{Section 5.3.1 of HASH2CURVE}}):

~~~python
def PadToBlock(value: bytes) -> bytes:
    return value + bytes(-len(value) % s_in_bytes)
~~~

`expand_message_xmd` starts its input with a block of zeros, so the hash
function absorbs `rand` in a block of its own and then `secret` in blocks of
its own, before any public input, as {{DETSIGS}} recommends against
side-channel and fault attacks. When `rand` is uniformly random, the nonces
are distributed as derived scalars ({{derive-scalar}}). If the random source
fails in a way that does not depend on `secret`, the nonces are still hash
outputs on an input that contains `secret`, so to an adversary that does not
know `secret` a change to any part of `rand` or `instance` changes every
nonce unpredictably, except with negligible probability, and no nonce is
reused under a different challenge. Repeating all of `rand` for the same
operation reproduces the same proof. Every `instance` in this document is an
unambiguous encoding, with its variable-length parts length-prefixed.
Implementations MUST wipe `secret`, `derive_nonce_input`, `key`, and the
returned values once they have been used.

## Key Generation {#keygen}

An Anchor holds a key pair `(skA, pkA)`. It is derived from a seed, which is
what allows the test vectors in {{test-vectors}} to fix a key. The procedure is
the key generation of {{Section 3.2 of OPRF}}. The secrecy of `skA` rests on
that of `seed`; `info` is usually public.

~~~python
def DeriveKeyPair(
    self, seed: bytes, info: bytes
) -> tuple[Scalar, Element]:
    if len(seed) != Nseed:
        raise ValueError(f"seed must be exactly {Nseed} bytes")
    derive_input = seed + U16Prefixed(info)
    for counter in range(256):
        skA = self.HashToScalar(
            derive_input + I2OSP(counter, 1),
            DST=b"DeriveKeyPair-" + self.ctx_proto,
        )
        if not skA.isZero():
            return (skA, self.ScalarMultGen(skA))
    raise DeriveError
~~~

The derivation differs from that of {{Section 3.2 of OPRF}} only in its domain
separation tag, which comes from the protocol context of this document rather
than from an OPRF context string, and in the length of the seed. The loop
terminates after one iteration except with probability about `1/p`.

A fresh key pair is generated by deriving one from a random seed.

~~~python
def GenerateKeyPair(self) -> tuple[Scalar, Element]:
    seed = random(Nseed)
    return self.DeriveKeyPair(seed, b"GenerateKeyPair")
~~~

The Anchor publishes `SerializeElement(pkA)` in its configuration.

## Context Binding {#context-binding}

Each Endorsement is bound at issuance to two contexts, the issuance context and
the redemption context, and a redemption succeeds only if the Client and the
Moderator agree on both values. Both are opaque byte strings. `ctx_iss` is at
most `2^16 - 1` bytes. Because the encoded message is itself passed to
`U16Prefixed`, `ctx_red` is at most `2^16 - 1 - Nn - 4` bytes. These bounds are
enforced by `U16Prefixed`. The two contexts are bound by deliberately different
means, reflecting who is trusted to choose each.

The examples below illustrate their cryptographic roles.

The issuance context, written `ctx_iss`, restricts when, and potentially where,
an Endorsement may be redeemed; it might for example name the epoch the
Endorsement was issued in. Both parties hold it. It is bound by deriving the
second commitment base from it:

~~~python
def CreateContextBase(ctx_iss: bytes) -> Element:
    context_base_input = U16Prefixed(ctx_iss) + b"ContextBase"
    return G.HashToGroup(context_base_input)
~~~

The Anchor forms its commitment under this base, and the base is recomputed at
verification time. The Client and the Anchor MUST agree on the issuance context.
Disagreement causes issuance to fail: a Client that uses any other value fails
the commitment-opening check in `Finalize`. The binding is therefore enforced by
the construction rather than by an explicit check, and a Client cannot bind an
Endorsement to an issuance context of its own choosing.

The redemption context, written `ctx_red`, restricts where an Endorsement
may be redeemed: a redemption succeeds only under the value the Endorsement was
issued under. It might for example identify the Moderator the Client intends to
redeem at, in which case the Endorsement is redeemable at that Moderator and at
no other. It is chosen by the Client and is hidden from the Anchor. It is bound
by placing it, together with a fresh Client-chosen nullifier `nf` of `Nn = 32`
bytes, in the signed message:

~~~python
def Message(nf: bytes, ctx_red: bytes) -> bytes:
    if len(nf) != Nn:
        raise ValueError(f"nullifier must be exactly {Nn} bytes")
    return U16Prefixed(nf) + U16Prefixed(ctx_red)
~~~

A redemption under a different redemption context recomputes a different
message, for which the Client holds no valid signature. Two consequences
follow. A Client has to fix `ctx_red` before it runs `Challenge`, that is,
before the Endorsement exists; and an Endorsement cannot afterwards be re-bound
to another value, so a Client that needs to redeem under several redemption
contexts needs a separate Endorsement, and so a separate issuance, for each.
Anchors bound how many Endorsements they grant a given Client in order to keep
Endorsements scarce ({{ARCH}}), so that budget is consumed per redemption
context rather than per Client.

The nullifier `nf` MUST be a fresh string of `Nn` uniformly random bytes,
generated by the Client, and MUST NOT be reused across Endorsements. It is
revealed during redemption, so the Moderator ensures each Endorsement is
redeemed at most once.

The values the two contexts take determine the anonymity set a Client redeems
in, and a deployment can destroy the unlinkability the construction provides
without breaking any of its cryptographic properties; see
{{security-considerations}}.

# Endorsement Issuance {#issuance}

Issuance produces a signature on the message `Message(nf, ctx_red)` relative to
the public input `ctx_iss`. It consists of four algorithms, run in the order
shown in {{fig-issuance}}.

~~~ aasvg
+--------+                           +--------+
| Client |                           | Anchor |
+---+----+                           +---+----+
    |                                    |
    |                                 Commit
    |                                    |
    |<-------- commitment (A, C) --------+
    |                                    |
Challenge                                |
    |                                    |
    +------------- challenge ----------->|
    |                                    |
    |                                 Respond
    |                                    |
    |<-------- response (s, y, t) -------+
    |                                    |
Finalize                                 |
    |                                    |
endorsement                              |
~~~
{: #fig-issuance title="Endorsement issuance overview"}

`Commit` and `Respond` are run by the Anchor; `Challenge` and `Finalize` are
run by the Client. Both parties input the issuance context `ctx_iss`; only the
Client inputs the redemption context `ctx_red`.

Each of the first three algorithms outputs one protocol message, and the next
algorithm takes that message as a single input. The messages are the commitment,
a pair of points `(A, C)`; the challenge, a single scalar; and the response, a
triple of scalars `(s, y, t)`. The types `Commitment` and `Response` denote the
first and the last of these. The wire format of each message is defined in
{{wire}}. All four algorithms treat `G`, `ctx_proto`, `Nn`, and `Nseed` as
global variables.

## Anchor Commitment {#commit}

The Anchor opens a session by committing to the values it will later reveal.

~~~python
def Commit(ctx_iss: bytes) -> tuple[AnchorState, Commitment]:
    Z = CreateContextBase(ctx_iss)

    rand = random(Nseed)
    (a, t, y) = G.DeriveScalars(rand, b"Commit", 3)

    A = G.ScalarMultGen(a)
    C = G.ScalarMultGen(t) + y * Z

    state = AnchorState(a, y, t)
    commitment = Commitment(A, C)
    return (state, commitment)
~~~

The Anchor stores `state` for the duration of the session and sends `commitment`
to the Client in a `CommitMessage` ({{wire}}). The signing key is not needed
until `Respond`.

## Client Challenge {#challenge}

The Client blinds the Anchor's commitment, derives the challenge over the
blinded values, and returns the challenge in blinded form.

~~~python
def Challenge(
    pkA: Element,
    ctx_iss: bytes,
    ctx_red: bytes,
    commitment: Commitment,
) -> tuple[ClientState, Scalar]:
    if pkA.isIdentity():
        raise VerifyError

    (A, C) = commitment

    rand = random(Nn + Nseed)
    nf = rand[:Nn]
    (r1, r2, gamma1, gamma2) = G.DeriveScalars(
        rand[Nn:], b"Challenge", 4
    )

    m = Message(nf, ctx_red)
    gamma = gamma1 * G.ScalarInverse(gamma2)

    blinded_A = G.ScalarMultGen(r1) + gamma * A
    blinded_C = gamma1 * C + G.ScalarMultGen(r2)
    blinded_commitment = Commitment(blinded_A, blinded_C)

    c = ComputeChallenge(ctx_iss, blinded_commitment, m)
    if c.isZero():
        raise VerifyError

    challenge = c * gamma2
    state = ClientState(
        nf,
        ctx_iss,
        commitment,
        r1,
        r2,
        gamma1,
        gamma2,
        challenge,
        c,
    )
    return (state, challenge)
~~~

`ComputeChallenge` is as follows:

~~~python
def ComputeChallenge(ctx_iss: bytes, commitment: Commitment, m: bytes) -> Scalar:
    (A, C) = commitment

    Am = G.SerializeElement(A)
    Cm = G.SerializeElement(C)

    challenge_transcript = (
        U16Prefixed(ctx_iss)
        + U16Prefixed(Am)
        + U16Prefixed(Cm)
        + U16Prefixed(m)
        + b"Challenge"
    )

    c = G.HashToScalar(challenge_transcript)

    return c
~~~

Two challenge values appear here: `c` is computed over the blinded commitment
and is the value that ends up in the Endorsement ({{finalize}}); it never
leaves the Client. The `challenge` message the Anchor receives is its blinded
form `c * gamma2`, and the Anchor cannot recover `c` from it because `gamma2`
is uniform and secret.

`HashToScalar` can return zero, and the construction requires a nonzero
challenge. `Challenge` aborts in that case, which keeps the challenge a
deterministic function of the transcript; this happens with probability about
`1/p` ({{derive-scalar}}).

The Client sends `challenge` to the Anchor encoded as a `ChallengeMessage`
({{wire}}) and retains `state` for the next step.

## Anchor Response {#respond}

The Anchor answers the challenge and closes the session.

~~~python
def Respond(skA: Scalar, state: AnchorState, challenge: Scalar) -> Response:
    (a, y, t) = state

    if challenge.isZero():
        raise VerifyError

    s = a + challenge * y * skA
    response = Response(s, y, t)

    return response
~~~

The resulting `Response` is encoded as a `ResponseMessage` ({{wire}}) and sent
to the Client.

An Anchor MUST call `Respond` at most once per session state produced by
`Commit`, and MUST destroy that state immediately afterwards. Answering two
distinct challenges on the same state discloses the signing key: from
`s1 = a + c1 * y * skA` and `s2 = a + c2 * y * skA` with `c1 != c2`, and `y`
revealed in the response, an attacker recovers
`skA = (s1 - s2) * ScalarInverse((c1 - c2) * y)`. An Anchor MUST NOT run
`Respond` on a state it has already used or discarded.

## Client Finalization {#finalize}

The Client checks the Anchor's response and unblinds it into an Endorsement.

~~~python
def Finalize(pkA: Element, state: ClientState, response: Response) -> Endorsement:
    if pkA.isIdentity():
        raise VerifyError

    (nf, ctx_iss, (A, C), r1, r2, gamma1, gamma2, challenge, c) = state
    (s, y, t) = response

    Z = CreateContextBase(ctx_iss)

    if y.isZero():
        raise VerifyError
    if C != G.ScalarMultGen(t) + y * Z:
        raise VerifyError
    if G.ScalarMultGen(s) != A + (challenge * y) * pkA:
        raise VerifyError

    gamma = gamma1 * G.ScalarInverse(gamma2)

    s_final = gamma * s + r1
    y_final = gamma1 * y
    t_final = gamma1 * t + r2

    return Endorsement(c, s_final, y_final, t_final, nf)
~~~

The three checks verify that the Anchor opened its commitment honestly and
answered the challenge under its published key. A Client whose `Finalize`
raises an error MUST discard the session state and MUST NOT retry the exchange
with the same state.

An Endorsement consists of the signature `(c, s, y, t)` together with the
nullifier; its encoding is given in {{endorsement-encoding}}.

## Endorsement Verification {#verify}

An Endorsement is publicly verifiable under the issuing Anchor's public key.

The two contexts are inputs to `Verify` in addition to the Endorsement. A
verifier therefore states the pair it is willing to accept and learns whether
the Endorsement was issued under it.

~~~python
def Verify(
    pkA: Element,
    endorsement: Endorsement,
    ctx_iss: bytes,
    ctx_red: bytes,
) -> bool:
    if pkA.isIdentity():
        return False

    (c, s, y, t, nf) = endorsement

    if len(nf) != Nn or c.isZero() or y.isZero():
        return False

    Z = CreateContextBase(ctx_iss)
    m = Message(nf, ctx_red)

    C = G.ScalarMultGen(t) + y * Z
    A = G.ScalarMultGen(s) - (c * y) * pkA
    if A.isIdentity() or C.isIdentity():
        return False
    commitment = Commitment(A, C)

    return c == ComputeChallenge(ctx_iss, commitment, m)
~~~

A Moderator never runs `Verify`: a redemption does not reveal which Anchor
issued the Endorsement, so the Moderator checks the challenge on a commitment
the Client supplies, together with a proof that the commitment opens under a
certified key ({{redemption}}).
The Client MUST NOT reveal the Anchor's public key to the Moderator.

`Verify` rejects a reconstructed `A` or `C` equal to the identity element, which
`SerializeElement` cannot encode. Under an Anchor's key this happens with
negligible probability.

An honestly produced Endorsement always verifies. Writing `gamma` for
`gamma1 * ScalarInverse(gamma2)`, and `A_anchor` and `C_anchor` for the two
elements of the Anchor's commitment, the commitment reconstructed by `Verify` is
exactly the blinded commitment the Client hashed in `Challenge`:

~~~
  C = t_final * B + y_final * Z
    = gamma1 * (t * B + y * Z) + r2 * B
    = gamma1 * C_anchor + r2 * B
    = blinded_C

  A = s_final * B - (c * y_final) * pkA
    = (gamma * s + r1) * B - (c * gamma1 * y) * pkA
    = r1 * B + gamma * A_anchor
    = blinded_A
~~~

where the last step uses `s = a + challenge * y * skA` and
`challenge = c * gamma2`, so that the two terms in `skA` cancel.

## Encodings {#wire}

This section gives the encoding of the three messages exchanged during
issuance and of the Endorsement they produce.

`Element` and `Scalar` are the fixed-length encodings produced by
`SerializeElement` and `SerializeScalar`, of `Ne` and `Ns` bytes respectively.
A recipient MUST deserialize every received `Element` and `Scalar`, and MUST
abort the session with a `DeserializeError` if deserialization fails. In
particular, deserializing an `Element` rejects the group identity element.
Deserialization of a structure also fails if its input is truncated, if bytes
remain after it, or if a vector's length is not a multiple of the size of its
elements.

### Issuance Messages {#issuance-messages}

The Anchor opens a session with its commitment:

~~~ tls-presentation
struct {
  Element A;
  Element C;
} CommitMessage;
~~~

The Client replies with the blinded challenge:

~~~ tls-presentation
struct {
  Scalar challenge;
} ChallengeMessage;
~~~

The Anchor replies with its response, which closes the session:

~~~ tls-presentation
struct {
  Scalar s;
  Scalar y;
  Scalar t;
} ResponseMessage;
~~~

### Endorsement {#endorsement-encoding}

The output of `Finalize` is encoded as follows.

~~~ tls-presentation
struct {
  Scalar c;
  Scalar s;
  Scalar y;
  Scalar t;
  opaque nf[Nn];
} Endorsement;
~~~

This structure is never sent to an Anchor. The Client holds it until it is
redeemed, and {{redemption}} defines what is sent to a Moderator then. The
issuance and redemption contexts are not carried in it: they are inputs to
`Verify` ({{verify}}) and to redemption, held by the verifier.

## Session Handling {#sessions}

An Anchor is stateful: it holds the secret state produced by `Commit` from the
moment it sends `CommitMessage` until it answers or discards the session. That
state is single-use; see {{respond}} and {{security-considerations}}.

An Anchor SHOULD bound both the number of concurrent open sessions per Client
and the lifetime of an open session, and SHOULD discard state for sessions that
are not completed within that lifetime. Discarding state early is always safe:
it causes the Client's `Finalize` to be unreachable, but cannot produce an
invalid Endorsement.

# Endorsement Redemption {#redemption}

A Client redeems an Endorsement at a Moderator.

An Endorsement is single-use ({{context-binding}}), so redemption does not have
to hide the nullifier: the Client reveals it, and the Moderator deduplicates on
it. What redemption must hide is which Anchor issued the Endorsement. The
signature of {{issuance}} verifies under one Anchor's public key, so presenting
it against that key would name the Anchor. Instead the Moderator certifies
each key of its Anchor Set ({{policy}}), and the Client proves in zero
knowledge that its Endorsement verifies under a certified key, without
revealing the key or its certificate ({{redeem}}).

The Moderator holds a policy key and publishes a policy: its public key, the
ordered Anchor Set, and one row credential per Anchor. The Client validates
the whole policy once and locates its own Anchor in it. Redemption is then
one message from the Client, answering a challenge from the Moderator. Both
parties input the two contexts.

~~~ aasvg
+--------+                                           +-----------+
| Client |                                           | Moderator |
+---+----+                                           +-----+-----+
    |                                                      |
    |                                               CertifyAnchorSet
    |                                                      |
    |<-------------- policy, rows, challenge --------------+
    |                                                      |
VerifyPolicy                                               |
    |                                                      |
Redeem                                                     |
    |                                                      |
    +-------------------- redemption --------------------->|
    |                                                      |
    |                                               VerifyRedemption
    |                                                      |
    |                                                      nf
~~~
{: #fig-redemption title="Endorsement redemption overview"}

`policy` names the Moderator, its policy key, and the list of Anchor public
keys the Moderator accepts; `rows` holds the row credential of each of those
keys, in the same order. A proof computed under a different policy will not
verify.

`challenge_digest` binds the redemption to the challenge that triggered it.
This document treats it as an opaque byte string. The Moderator SHOULD set it
to a collision-resistant digest, such as SHA-256, of the encoded challenge, so
that a redemption produced for one challenge does not verify under another.
Note that this challenge is the Moderator's, and has nothing to do with the issuance challenge of
{{challenge}}.

In the remainder, let `index` denote the index of the issuing Anchor in the
policy's Anchor Set.

## Proofs of Knowledge {#proofs}

Every proof in this section is a non-interactive Sigma protocol for a linear
relation, in the compact form of {{SIGMA}}: the challenge, derived with the
duplex sponge of {{FIATSHAMIR}}, followed by one response per witness scalar.
A proof for a relation with `k` witness scalars is `Ns * (k + 1)` bytes.

Relations are declared in the relation notation of {{SIGMA}}, in which `G`
denotes the group generator `B`. `DL(Y)` instantiates the discrete logarithm
relation ({{key-registration}}). `RowRelation`, `ShowRelation`, and
`DleqRelation` instantiate `Row` ({{certify}}), `CredentialShow` ({{redeem}}),
and `Dleq` ({{receipts}}) as the `LinearRelation` of {{SIGMA}}.
`ProveCompact` and `VerifyCompact` ({{Section 5.5 of SIGMA}}) derive the
challenge internally and handle the compact proof encoding. `VerifyCompact`
returns `false` for a proof of the wrong length or with a non-canonical scalar.

Every proof is bound to a tag built by `Tag` from a label and a list of
bindings:

~~~python
def Tag(label: bytes, bindings: Sequence[bytes]) -> bytes:
    tag = ctx_proto + b"-" + label + b"-CMPT-with-" + SIGMA_SUITE
    for binding in bindings:
        tag += U16Prefixed(binding)
    return tag
~~~

`SIGMA_SUITE` is the ciphersuite identifier `"sigma-proofs_Shake128_P256"` of
{{SIGMA}}. The label names the proof, `CMPT` is the flavor marker of compact
proofs, and the length prefixes keep the tag unambiguous. The tag carries
what the relation does not: {{SIGMA}} absorbs the serialized relation, with
its elements and public coefficients, after the session identifier derived
from the tag.

`ProveCompact` draws one nonce per witness scalar, in witness order,
from `ScalarRng` ({{group}}).
Each proof MUST consume fresh RNG output: a nonce used under two different
challenges discloses the witness.

## Anchor Key Registration {#key-registration}

An Anchor proves knowledge of its signing key when it registers its public
key with a Moderator:

~~~
Relation DL(Y):
  Witness: delta
  Equations:
    Y = delta * G
~~~

For `pkA = skA * B` and `rng = ScalarRng(G.Order(), random)`,
`ProveKey(skA, registration)` returns
`ProveCompact(Tag(b"Key", [registration]), DL(pkA), [skA], rng)`.

~~~python
def VerifyKey(pkA: Element, registration: bytes, pok: bytes) -> bool:
    if pkA.isIdentity():
        return False
    tag = Tag(b"Key", [registration])
    return VerifyCompact(tag, DL(pkA), pok)
~~~

`registration` is a byte string of at most `2^16 - 1` bytes that identifies
the Anchor and the Moderator and carries a challenge the Moderator chose for
this registration; its encoding is out of scope for this document. An Anchor
MUST check that it names both parties before it calls `ProveKey`. A Moderator
MUST NOT place a key in a policy unless it has verified such a proof for it.
An Anchor MAY register one key with several Moderators, and one key MAY
appear in several policies. See {{security-considerations}} for what the
proof prevents.

## Anchor Policy {#policy}

A policy is the Moderator's statement of the Anchor Set it accepts. It
consists of:

moderator_id:
: A byte string of at most `2^16 - 1` bytes identifying the Moderator.

epoch:
: An integer in `[0, 2^64)` numbering the Moderator's successive policies.

start, end:
: The validity interval of the policy, as integers in `[0, 2^64)` counting
  seconds since the Unix epoch. The policy is valid at time `now` if
  `start <= now < end`.

W:
: The public key of the policy key pair `(x, W)`, with `W = x * B`.

anchor_set:
: Between 1 and `2^16 - 1` distinct Anchor public keys, in order.

The Moderator generates the policy key pair with `G.GenerateKeyPair`
({{keygen}}). It MUST generate a fresh pair for every policy and MUST NOT use
`x` for anything else.

A policy is identified by its digest:

~~~python
def PolicyDigest(policy: Policy) -> bytes:
    (moderator_id, epoch, start, end, W, anchor_set) = policy
    n = len(anchor_set)
    if not 1 <= n < 2**16:
        raise ValueError("Anchor Set must contain 1 to 65535 keys")

    anchor_set_enc = b""
    for i in range(n):
        anchor_set_enc += G.SerializeElement(anchor_set[i])

    policy_input = (
        U16Prefixed(moderator_id)
        + I2OSP(epoch, 8)
        + I2OSP(start, 8)
        + I2OSP(end, 8)
        + G.SerializeElement(W)
        + I2OSP(n, 2)
        + anchor_set_enc
    )
    return expand_message_xmd(
        policy_input, b"PolicyDigest-" + ctx_proto, Nh
    )
~~~

`expand_message_xmd` is that of {{derive-scalar}}. Two group elements are
derived from the digest once the Anchor Set is fixed, so that no party knows
their discrete logarithms relative to `B`, to each other, or to an Anchor
key:

~~~python
def PolicyParameters(policy: Policy) -> tuple[bytes, Element, Element]:
    policy_id = PolicyDigest(policy)
    J = G.HashToGroup(U16Prefixed(policy_id) + b"PolicyOffset")
    H_key = G.HashToGroup(U16Prefixed(policy_id) + b"KeyBlinder")

    if J.isIdentity() or H_key.isIdentity():
        raise VerifyError
    for (X, Y) in [(B, J), (B, H_key), (J, H_key)]:
        if (X - Y).isIdentity() or (X + Y).isIdentity():
            raise VerifyError

    seen = set()
    for pkA in policy.anchor_set:
        pkA_enc = G.SerializeElement(pkA)
        if (J + pkA).isIdentity() or pkA_enc in seen:
            raise VerifyError
        seen.add(pkA_enc)

    return (policy_id, J, H_key)
~~~

`J` offsets every Anchor key before it is certified ({{certify}}), and
`H_key` blinds the key the Client presents ({{redeem}}). `PolicyParameters`
rejects a policy with a repeated key, and one whose bases coincide up to sign
or cancel an Anchor key. For honestly generated keys these happen with
negligible probability; a Moderator whose unpublished policy is rejected
starts over with a fresh policy key. The output depends only on the policy,
and implementations will compute it once per policy.

### Certification {#certify}

The Moderator certifies each Anchor key `pkA` with a row credential `(A, e)`
such that

~~~
  (x + e) * A = J + pkA
~~~

and proves knowledge of `x` satisfying both the row equation and `W = x * G`,
with `e` public.

~~~
Relation Row(W, J, P, A, e):
  Witness: x
  Equations:
    W = x * G
    J + P - e * A = x * A
~~~

~~~python
def CertifyAnchorSet(x: Scalar, policy: Policy) -> list[Row]:
    if x.isZero() or G.ScalarMultGen(x) != policy.W:
        raise ValueError("policy key does not match the policy")
    (policy_id, J, _) = PolicyParameters(policy)
    n = len(policy.anchor_set)

    rand = random(Nseed)
    exponents = G.DeriveScalars(rand, b"CertifyAnchorSet", n)
    if len(set(exponents)) != n:
        raise DeriveError

    rng = ScalarRng(G.Order(), random)
    rows = []
    for i in range(n):
        e = exponents[i]
        if (x + e).isZero():
            raise DeriveError
        pkA = policy.anchor_set[i]
        A = G.ScalarInverse(x + e) * (J + pkA)
        tag = Tag(b"Row", [policy_id, I2OSP(i, 2)])
        relation = RowRelation(G, policy.W, J, pkA, A, e)
        pok = ProveCompact(tag, relation, [x], rng)
        rows.append(Row(A, e, pok))
    return rows
~~~

A `Row` is a triple `(A, e, pok)`. The exponents are distinct and
`x + e` is nonzero except with negligible probability, in which case
`DeriveError` is raised and the Moderator calls `CertifyAnchorSet` again.
Each row proof is bound to the policy digest and to the row's position.
In what follows `V0` denotes `J + pkA - e * A`, which is `x * A` for a
valid row.

The Moderator publishes the policy and its rows together. They are public
and reusable: every Client redeeming under the policy uses the same rows. A
Moderator MUST certify only the keys of the Anchor Set it publishes.

### Validation {#verify-policy}

A Client validates a policy before redeeming under it:

~~~python
def VerifyPolicy(policy: Policy, rows: Sequence[Row]) -> None:
    (policy_id, J, _) = PolicyParameters(policy)
    n = len(policy.anchor_set)
    if len(rows) != n:
        raise VerifyError

    seen = set()
    for i in range(n):
        (A, e, pok) = rows[i]
        pkA = policy.anchor_set[i]
        if A.isIdentity() or e in seen:
            raise VerifyError
        seen.add(e)
        tag = Tag(b"Row", [policy_id, I2OSP(i, 2)])
        if not VerifyCompact(
            tag, RowRelation(G, policy.W, J, pkA, A, e), pok
        ):
            raise VerifyError
~~~

A Client MUST obtain the policy and all of its rows over an authenticated
channel and MUST run `VerifyPolicy` on all of them before it calls `Redeem`;
it MUST also check that the policy is valid at the current time. Validating
only the Client's own row is not sufficient, and fetching only that row
reveals the Anchor: issuer hiding relies on every row having been certified
under the same policy key ({{security-considerations}}). The result depends
only on the policy and its rows, so a Client validates each policy once.

## Redemption {#redeem}

The Client holds an Endorsement `(c, s, y, t, nf)` that verifies under
`pkA`, the key at `index` in the Anchor Set, whose row is `(A, e)`. It
reveals `c`, `y`, `t`, and `nf`, and in place of `s` the commitment
`T = s * B - (c * y) * pkA` that `Verify` reconstructs ({{verify}}). It then
blinds the key and randomizes the row credential:

~~~
  K = pkA + delta * H_key
  U = r * A
  V = r * V0 = x * U
~~~

`delta` and `r` are fresh nonzero scalars. The Client sends `K` and `U`; the
Moderator computes `V` from `U` with its policy key. The Client proves that
`K` blinds a key certified by `(U, V)` and that `T` opens under that same
key, where `cy = c * y` is a public scalar:

~~~
Relation CredentialShow(J, K, V, U, H_key, T, cy):
  Witness: r, e, rd, rs
  Equations:
    V = r * (J + K) - rd * H_key - e * U
    r * (T + cy * K) = rs * G + cy * rd * H_key
~~~

with `rd = r * delta` and `rs = r * s`. The second equation has no constant
term, so its image is the identity element. The proof's tag binds the policy
digest, both contexts, the challenge digest, and the revealed part of the
Endorsement:

~~~python
def ShowTag(
    policy_id: bytes,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
    c: Scalar,
    T: Element,
    y: Scalar,
    t: Scalar,
    nf: bytes,
) -> bytes:
    token_stub = (
        G.SerializeScalar(c)
        + G.SerializeElement(T)
        + G.SerializeScalar(y)
        + G.SerializeScalar(t)
        + nf
    )
    return Tag(
        b"Show",
        [policy_id, ctx_iss, ctx_red, challenge_digest, token_stub],
    )
~~~

~~~python
def Redeem(
    policy: Policy,
    rows: Sequence[Row],
    index: int,
    endorsement: Endorsement,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> Redemption:
    (c, s, y, t, nf) = endorsement
    (policy_id, J, H_key) = PolicyParameters(policy)
    if len(rows) != len(policy.anchor_set):
        raise ValueError("policy must have one row per Anchor")
    if not 0 <= index < len(rows):
        raise ValueError("index is outside the Anchor Set")

    pkA = policy.anchor_set[index]
    (A, e, _) = rows[index]
    if not Verify(pkA, endorsement, ctx_iss, ctx_red):
        raise VerifyError

    rand = random(Nseed)
    (delta, r) = G.DeriveScalars(rand, b"Redeem", 2)

    K = pkA + delta * H_key
    if K.isIdentity():
        raise DeriveError
    U = r * A
    V = r * (J + pkA - e * A)
    T = G.ScalarMultGen(s) - (c * y) * pkA

    relation = ShowRelation(G, J, K, V, U, H_key, T, c * y)
    tag = ShowTag(
        policy_id, ctx_iss, ctx_red, challenge_digest, c, T, y, t, nf
    )
    rng = ScalarRng(G.Order(), random)
    pok = ProveCompact(tag, relation, [r, e, r * delta, r * s], rng)

    return Redemption(K, c, T, y, t, nf, U, pok)
~~~

`Redeem` first checks the Endorsement under `pkA`, so that a Client does not
spend a redemption attempt on an Endorsement that cannot verify. `K` is the
identity element with negligible probability, in which case `DeriveError` is
raised and the Client calls `Redeem` again. The stored Endorsement, `pkA`,
`delta`, and `r` MUST remain private, and the Client MUST NOT send `V`.

An honestly produced redemption is accepted. With `V0 = x * A`,

~~~
  r * (J + K) - rd * H_key - e * U
    = r * (J + pkA) - e * r * A
    = r * ((x + e) * A - e * A)
    = x * U

  r * (T + cy * K)
    = r * (s * B - cy * pkA + cy * pkA + cy * delta * H_key)
    = rs * B + cy * rd * H_key
~~~

## Redemption Verification {#verify-redemption}

The Moderator computes `V` with its policy key and checks the redemption.
The check itself needs only `V`:

~~~python
def VerifyShow(
    policy: Policy,
    V: Element,
    redemption: Redemption,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> bool:
    (K, c, T, y, t, nf, U, pok) = redemption

    if len(nf) != Nn or c.isZero() or y.isZero():
        return False
    if K.isIdentity() or T.isIdentity() or U.isIdentity():
        return False
    if V.isIdentity():
        return False

    Z = CreateContextBase(ctx_iss)
    m = Message(nf, ctx_red)

    C = G.ScalarMultGen(t) + y * Z
    if C.isIdentity():
        return False
    if c != ComputeChallenge(ctx_iss, Commitment(T, C), m):
        return False

    (policy_id, J, H_key) = PolicyParameters(policy)
    relation = ShowRelation(G, J, K, V, U, H_key, T, c * y)
    tag = ShowTag(
        policy_id, ctx_iss, ctx_red, challenge_digest, c, T, y, t, nf
    )
    return VerifyCompact(tag, relation, pok)
~~~

~~~python
def VerifyRedemption(
    x: Scalar,
    policy: Policy,
    redemption: Redemption,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> bytes:
    V = x * redemption.U

    if not VerifyShow(
        policy, V, redemption, ctx_iss, ctx_red, challenge_digest
    ):
        raise VerifyError

    return redemption.nf
~~~

`VerifyShow` recomputes the issuance challenge of {{challenge}} over the
commitment `(T, C)` exactly as `Verify` does ({{verify}}), and then checks
the proof. Together the two checks are meant to establish that the Client
holds an Endorsement issued under `ctx_iss` and `ctx_red` by an Anchor whose
key the Moderator certified in this policy, and to reveal nothing further
about which one; {{security-considerations}} states what has and has not
been shown. On success, `VerifyRedemption` returns the nullifier; a failed
check raises a `VerifyError`. A Moderator MUST also check that the policy is
the one it currently accepts for `ctx_iss` and that `challenge_digest` is
that of a fresh challenge it issued.

`VerifyRedemption` does not enforce single use. The nullifier `nf` is in the
clear in the redemption, and a Moderator that accepts a redemption MUST reject
it if it has already recorded that `nf`, and MUST record `nf` before granting
anything on the strength of it. The check and the record MUST be one atomic
operation across every replica that verifies redemptions, and a recorded
nullifier MUST stay recorded when the Moderator changes its policy or policy
key: an Endorsement can be redeemed under every policy that certifies its
Anchor. A Moderator SHOULD scope its nullifier store to the issuance
context, since an Endorsement issued under a different `ctx_iss` does not
verify anyway. A redemption carries no secret of its holder: a party that
copies one in transit can present it first.

The multiplication `x * U` MUST be constant-time in `x`. `V` is secret until
the redemption is accepted: the rest of `VerifyShow` SHOULD be constant-time
too, as {{SIGMA}} recommends for verifiers whose instance depends on a secret
key, and a Moderator MUST NOT disclose `V` for a redemption it does not
accept.

An Anchor Set of one key gives a policy with one row. The redemption has the
same form, and names its Anchor, as the Anchor Set itself does; see
{{security-considerations}}.

## Receipts {#receipts}

Only the holder of the policy key can run `VerifyRedemption`. A Moderator
MAY let others verify a redemption it has accepted by releasing a receipt:
`V`, with a proof that `V = x * U` under the policy key, an equality of
discrete logarithms:

~~~
Relation Dleq(W, A, V):
  Witness: x
  Equations:
    W = x * G
    V = x * A
~~~

~~~python
def ReceiptTag(
    policy_id: bytes,
    redemption: Redemption,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> bytes:
    (K, c, T, y, t, nf, U, pok) = redemption
    body = (
        G.SerializeElement(K)
        + G.SerializeScalar(c)
        + G.SerializeElement(T)
        + G.SerializeScalar(y)
        + G.SerializeScalar(t)
        + nf
        + G.SerializeElement(U)
        + pok
    )
    return Tag(
        b"Receipt",
        [policy_id, ctx_iss, ctx_red, challenge_digest, body],
    )
~~~

~~~python
def IssueReceipt(
    x: Scalar,
    policy: Policy,
    redemption: Redemption,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> Receipt:
    U = redemption.U
    V = x * U

    if not VerifyShow(
        policy, V, redemption, ctx_iss, ctx_red, challenge_digest
    ):
        raise VerifyError

    policy_id = PolicyDigest(policy)
    tag = ReceiptTag(
        policy_id, redemption, ctx_iss, ctx_red, challenge_digest
    )
    rng = ScalarRng(G.Order(), random)
    pok = ProveCompact(tag, DleqRelation(G, policy.W, U, V), [x], rng)

    return Receipt(V, pok)
~~~

~~~python
def VerifyReceipt(
    policy: Policy,
    redemption: Redemption,
    receipt: Receipt,
    ctx_iss: bytes,
    ctx_red: bytes,
    challenge_digest: bytes,
) -> bool:
    (V, pok) = receipt

    if not VerifyShow(
        policy, V, redemption, ctx_iss, ctx_red, challenge_digest
    ):
        return False

    policy_id = PolicyDigest(policy)
    tag = ReceiptTag(
        policy_id, redemption, ctx_iss, ctx_red, challenge_digest
    )
    return VerifyCompact(
        tag, DleqRelation(G, policy.W, redemption.U, V), pok
    )
~~~

A `Receipt` is a pair `(V, pok)`. `IssueReceipt` verifies the redemption
before it proves anything, so that it never returns `x * U` for a `U` of the
caller's choice; a Moderator MUST NOT issue a receipt for a redemption it has
not accepted. A receipt reports the Moderator's acceptance: it shows that the
redemption verifies under the policy key. It does not show that the
Moderator recorded the nullifier, and, because the holder of `x` can certify
keys of its own, it does not convince a third party that an Anchor of the
published Anchor Set issued the Endorsement.

## Encodings {#redemption-wire}

A Moderator publishes the encoded `Policy` and one encoded `Row` per Anchor
key, in the order of the Anchor Set:

~~~ tls-presentation
struct {
  opaque moderator_id<V>;
  uint64 epoch;
  uint64 start;
  uint64 end;
  Element W;
  Element anchor_set<V>;
} Policy;

struct {
  Element A;
  Scalar e;
  opaque pok[2 * Ns];
} Row;
~~~

The Anchor Set MUST contain between 1 and `2^16 - 1` keys, inclusive, and
`moderator_id` at most `2^16 - 1` bytes, matching the two-byte prefixes in
`PolicyDigest`; a recipient MUST raise a `DeserializeError` otherwise. A
`Row` is 129 bytes for the ciphersuite of {{ciphersuites}}.

A Client sends the encoded `Redemption` to the Moderator in the Redeem & Issue
flow ({{ARCH}}).

~~~ tls-presentation
struct {
  Element K;
  Scalar c;
  Element T;
  Scalar y;
  Scalar t;
  opaque nf[Nn];
  Element U;
  opaque pok[5 * Ns];
} Redemption;
~~~

A `Redemption` is 387 bytes and a `Receipt` 97 bytes for the ciphersuite of
{{ciphersuites}}, whatever the size of the Anchor Set. The Client MUST NOT
send the Endorsement it stored.

~~~ tls-presentation
struct {
  Element V;
  opaque pok[2 * Ns];
} Receipt;
~~~

These structures are deserialized as in {{wire}}. Each `pok` is a compact
proof ({{proofs}}); its scalars are checked by `VerifyCompact`.

# Ciphersuites {#ciphersuites}

A ciphersuite fixes the group, the hash function, the associated encodings,
and a ciphersuite identifier. Both parties are assumed to agree on the
ciphersuite in use ({{config}}).

For each ciphersuite, `ctx_proto` is as computed in {{config}}. The nullifier
length is `Nn = 32` bytes and the seed length, that of the random input to
every derivation, is `Nseed = 48` bytes for the ciphersuite below.

## EC-IHAT(P-256, SHA-256)

This ciphersuite uses P-256 (secp256r1) {{NISTCurves}} and SHA-256, with
`Nh = 32` and `s_in_bytes = 64`, except for the proofs of {{proofs}}, which
use the suite `sigma-proofs_Shake128_P256` of {{SIGMA}} with the SHAKE128
transcript of {{FIATSHAMIR}}. Its identifier is `"P256-SHA256"`.

The interface of {{group}} is instantiated as follows.

Order():
: Return 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551.

Identity(), Generator(), ScalarMultGen(r):
: As defined in {{NISTCurves}}.

HashToGroup(x, DST):
: Use `hash_to_curve` with suite `P256_XMD:SHA-256_SSWU_RO_` {{HASH2CURVE}} and
  input `x`, using the given `DST`.

HashToScalar(x, DST):
: Use `hash_to_field` from {{HASH2CURVE}} with `count = 1`, `m = 1`,
  `L = 48`, `expand_message_xmd` with SHA-256, input `x`, a prime modulus equal
  to `Order()`, and the given `DST`. Return the single resulting field element
  as a `Scalar`.

ScalarInverse(s):
: The multiplicative inverse of `s` modulo `Order()`.

SerializeElement(A):
: The compressed Elliptic-Curve-Point-to-Octet-String method of {{SEC1}};
  `Ne = 33`.

DeserializeElement(buf):
: Deserialize a 33-byte input using the compressed
  Octet-String-to-Elliptic-Curve-Point method of {{SEC1}}, then perform partial
  public key validation as in {{Section 4.3 of OPRF}}. This includes checking
  that the coordinates are in range, that the point is on the curve, and that
  the point is not the identity element. Raise a `DeserializeError` if any
  check fails.

SerializeScalar(s):
: The Field-Element-to-Octet-String conversion of {{SEC1}}; `Ns = 32`.

DeserializeScalar(buf):
: Deserialize a 32-byte input using Octet-String-to-Field-Element from
  {{SEC1}}. Raise a `DeserializeError` if the result is not in
  `[0, Order()-1]`.

# Security Considerations {#security-considerations}

The security of issuance is studied in {{FFKLLS26}}. The underlying blind
signature is that of Tessaro and Zhu {{TESSZHU}}, instantiated with the public
input set to the issuance context. Security is analysed in the random oracle
model, and one-more unforgeability additionally in the algebraic group model
under the discrete logarithm assumption. Redemption ({{redemption}}) does not
use the issuer-hiding proof of {{FFKLLS26}}; its analysis is less mature and
is discussed separately below.


Blindness:
: All the Anchor receives in a session is the blinded challenge `c * gamma2`.
  With uniform blinding factors, the blinded challenge is uniformly
  distributed and independent of the message and of the resulting signature,
  and the underlying scheme is perfectly blind {{FFKLLS26}}. The blinding factors
  of this document are derived by hashing, so in the random oracle model the
  scheme is statistically blind: an Anchor can link an Endorsement to the
  session that produced it only by evaluating the hash function on one of the
  secret inputs from which the Client derives its blinding factors
  ({{derive-scalar}}). Endorsement grants and redemptions are therefore
  unlinkable, as {{ARCH}} requires.

One-more unforgeability:
: A Client that completes `k` issuance sessions under a given issuance context
  cannot produce `k+1` distinct valid Endorsements under that context,
  regardless of how many sessions it has completed under other issuance
  contexts {{TESSZHU}}. This is what allows a Moderator to conclude that an
  accepted Endorsement corresponds to exactly one grant by a trusted Anchor.
  This security guarantee holds even with concurrent sessions.

Redemption soundness:
: An accepted redemption proves knowledge of scalars `r`, `e`, `rd`, and `rs`
  satisfying `CredentialShow` ({{redeem}}) for `V = x * U`. If `r` is zero,
  the second equation reads `rs * B + cy * rd * H_key = 0`, so
  `rs = rd = 0`, because `cy` is nonzero and no discrete logarithm relation
  between `B` and `H_key` is known; the first equation then reads
  `x * U = -e * U` with `U` not the identity element, so `e = -x` and the
  Client knows the discrete logarithm of `W`. Otherwise, writing
  `delta = rd / r`, `s = rs / r`, `P = K - delta * H_key`, and `A = U / r`,
  the Client knows `(A, e)` satisfying the row equation
  `(x + e) * A = J + P` and a response `s` satisfying the Endorsement
  verification equation `T = s * B - cy * P`. This argument has not
  been independently reviewed.

Unforgeability at redemption:
: The soundness argument yields a credential for some `P`, and what remains
  is that `P` is a key of the Anchor Set whose Anchor completed an issuance
  session for this Endorsement. Row credentials alone do not give this:
  from a row `(A, e)` for `pkA`, anyone computes `(k * A, e)`, a credential
  for `(k - 1) * J + k * pkA`. Using it requires an Endorsement that
  verifies under that point, whose discrete logarithm involves that of `J`;
  `J` is derived from the policy after the Anchor Set is fixed ({{policy}}).
  Unforgeability therefore rests on the certificate and the signature
  jointly. That each accepted fresh
  nullifier corresponds to a distinct completed session of an Anchor in the
  policy, under the right issuance context, has been argued in the generic
  group and random oracle models, assuming independently generated honest
  Anchor keys, an honest Moderator, and independent policy keys; that
  argument is not published. A row credential is a Boneh-Boyen style
  authenticator on a group element, so the assumption involved is of the
  strong Diffie-Hellman type in the number of rows, with the verification
  oracle described below, rather than the discrete logarithm assumption
  alone. A proof in
  the algebraic group model, such as {{FFKLLS26}} gives for its
  construction, is open, and Theorem 1 of {{FFKLLS26}} does not apply to the
  redemption of this document.

Correlated Anchor keys:
: If two keys of an Anchor Set satisfy `pk_j = pk_i + d * B` for a known `d`,
  an Endorsement `(c, s, y, t, nf)` under `pk_i` becomes one under `pk_j` by
  replacing `s` with `s + c * y * d`. This breaks the attribution of
  Endorsements to the Anchors a Moderator authorized, not issuer hiding. The
  registration proof of {{key-registration}} prevents a party from
  registering a key whose discrete logarithm it does not know, such as
  another Anchor's key shifted by a known `d`. It does not prevent colluding
  Anchors from registering related keys, and it is only as strong as the
  `registration` string: unless that string names the Moderator and the
  Anchor checks it, one Moderator can relay another's challenge.

Key commitment:
: With a uniform nonzero `delta`, `K = pkA + delta * H_key` statistically
  hides `pkA`. It binds the Client to a scalar opening under the discrete
  logarithm assumption, but not to a point: `(pkA + u * H_key, delta - u)` opens the same `K`. Unforgeability
  therefore rests on the joint proof of {{redeem}} and not on `K` alone.

Issuer hiding:
: For independent uniform nonzero `delta` and `r`, conditioned on
  `K` passing the identity check, `K` is uniform over all group elements
  except the identity and `pkA`. Its distributions for two distinct Anchor
  keys have statistical distance `1 / (p - 2)`. For every row, `U = r * A`
  is uniform over the nonidentity elements. The revealed
  `(c, T, y, t, nf)` is independent of the Anchor by the blindness of
  issuance, and the proof is zero knowledge. `V = x * U` is the same
  function of `U` for every row, because each row proof shows `V0 = x * A`
  for the `x` of the one policy key `W`. A redemption under a policy the
  Client validated in full ({{verify-policy}}) therefore hides the issuing
  Anchor up to negligible distinguishing advantage, even from a colluding
  Moderator and Anchor that chose keys and rows passing validation.
  This is a statement about uniform Client randomness.
  `delta` and `r` are instead expanded from one seed ({{derive-scalar}}),
  as the blinding factors of issuance are, which needs its own argument
  bounded by the adversary's random oracle queries; the seed length alone is
  not a privacy bound, and nothing is claimed against a party that learns
  the Client's randomness. It is not an instance of Theorem 2 of
  {{FFKLLS26}}.

: A Client that skips the validation of any row loses this property: a
  Moderator that certifies rows under different secrets recognizes, at
  redemption, the row whose secret makes the proof verify. Policies that
  differ between Clients, selective refusals, and metadata reduce the
  anonymity set without violating any cryptographic property ({{ARCH}}).

Policy key:
: Verifying a redemption requires the policy key `x`, so every replica of
  the Moderator that verifies redemptions holds it. Without a receipt
  ({{receipts}}), no other party can verify a redemption. A Moderator can
  certify keys it does not publish, and public validation of the policy
  cannot detect this. `x` MUST be generated independently for every policy.
  A Moderator that returned `x * U` for arbitrary `U` would give Clients a
  static Diffie-Hellman oracle for `x`; it computes `V` only to verify, and
  releases it only in the receipt of an accepted redemption. A party that
  obtains `x` can make that Moderator accept redemptions and can produce
  receipts under that policy; it learns nothing about which Anchor issued
  an honest Client's Endorsement.

Verification oracle:
: Whether a redemption is accepted tells its sender whether `(U / r, e)`,
  for `U`, `r`, and `e` of its choosing, is a row credential under the
  policy key for a key it can sign with; no Endorsement from an Anchor is
  needed to ask. This is inherent in
  verification with a secret key. A Moderator SHOULD limit the rate of
  rejected redemptions.

Proof nonces:
: `ProveCompact` draws its nonces from the random number generator
  ({{proofs}}) rather than deriving them with `G.DeriveNonces`
  ({{derive-nonce}}). The row, receipt, and registration proofs have the
  long-term secrets `x` and `skA` as their witnesses, and a Moderator that
  issues receipts produces one proof under `x` per redemption: a repeated
  or biased nonce in any one of them discloses the key. Implementations
  MUST use a cryptographically secure generator for these proofs and MAY
  additionally mix the witness into the nonces as {{derive-nonce}} does.

Single-use sessions:
: Implementations MUST ensure that the session state produced by `Commit` is
  never used more than once. If an Anchor answers two distinct challenges
  `c1 != c2` on one `Commit` state, then from the two responses
  `s1 = a + c1*y*skA` and `s2 = a + c2*y*skA`, with `y` revealed in both,
  anyone recovers the signing key as
  `skA = (s1 - s2) * ScalarInverse((c1 - c2) * y)`. The requirement extends to
  process restarts, to replicas sharing a signing key, and to any retry or
  replay of a `ChallengeMessage`: an Anchor MUST treat a session as closed the
  moment it emits a response, and MUST NOT recompute a response for a
  repeated challenge on that session. Anchors are stateful for this reason.

Context binding:
: The issuance context enters both the commitment base and the challenge
  transcript, and the redemption context enters the signed message, so an
  Endorsement does not verify under any other pair of contexts. Neither context
  is carried in the Endorsement; both are supplied by the verifier
  ({{verify}}), so a Client cannot assert the pair its Endorsement is checked
  against. A Client also cannot select the issuance context unilaterally: it is
  never sent from the Client to the Anchor, and using a value other than the one
  the Anchor committed under fails the opening check in `Finalize`.

Aborts on zero:
: `Challenge` aborts when the challenge hashes to zero and `Respond` aborts on
  a zero challenge. Both events occur with probability approximately `1/p` for
  honest parties, where `p` is the order of the group. A Client that observes
  such an abort learns nothing and SHOULD start a fresh session.

Context granularity:
: The unlinkability arguments above are cryptographic; the anonymity set they
  operate over is set by the contexts. Both contexts are visible at redemption,
  the issuance context directly and the redemption context through the fact
  that the Endorsement verifies under it, so each partitions Clients into the
  set that shares its value.
  A deployment
  that refines either value, for instance by using a per-request timestamp
  rather than a shared epoch, or a per-Client identifier rather than a value
  shared by every Client redeeming in the same place, reduces the anonymity set
  accordingly, down to a single Client, without violating any cryptographic
  property of the construction.

Session identifiers:
: Any identifier the transport uses to correlate the messages of {{wire}},
  such as a per-batch session identifier, is chosen by the Anchor and so is a value the Anchor recognises. It MUST be
  confined to the transport: it is not an input to any algorithm of
  {{issuance}}, nor is it included in the challenge transcript. Were it bound
  into the Endorsement, the Anchor could recognise its own identifier at
  redemption and link the redemption to the issuance session.

Anonymity sets:
: The effective privacy a Client obtains also depends on deployment properties
  beyond this document, in particular the number of Clients an Anchor serves per
  epoch and the size of a Moderator's Anchor Set; see {{ARCH}}.

# IANA Considerations {#iana}

This document has no IANA actions.


--- back

# Test Vectors {#test-vectors}

The vectors below cover the ciphersuite of {{ciphersuites}}: `G.DeriveScalars`,
the permutation `P`, a key pair, one issuance, and redemptions of the
resulting Endorsement against Anchor Sets of two keys, of five, and of
one. Byte strings are in hexadecimal, wrapped at 64 digits with the
continuation lines indented; integers are decimal.

Every algorithm is a deterministic function of the bytes it draws from
`random`. `derive.rand` is the `rand` argument of `G.DeriveScalars`; every
other `rand` entry is the concatenation of every `random` call the algorithm
makes, in the order made, and an implementation replays it by serving those
bytes in place of `random`.

For `G.GenerateKeyPair` the `rand` entry is the key seed; for `Commit`, the
`Nseed` bytes of `(a, t, y)`; for `Challenge`, the `Nn` bytes of the
nullifier and then the `Nseed` bytes of the blinding factors; and for
`Redeem`, the `Nseed` bytes of `delta` and then the `Nseed` bytes of the
issuer-hiding proof. The `commit.state` entry is the
`AnchorState` `(a, y, t)` as
`SerializeScalar(a) + SerializeScalar(y) + SerializeScalar(t)`, and the
`challenge.state` entry is `nf + SerializeScalar(r1) + SerializeScalar(r2)`
followed by `SerializeScalar(gamma1) + SerializeScalar(gamma2) +
SerializeScalar(c)`. `issue.Z` is `CreateContextBase(ctx_iss)`, and
`key.P_pkA` is `P(pkA)`. Every message and `endorsement` entry is an encoding
of {{wire}} or {{redemption-wire}}. The keys of each Anchor Set other than
`key.pkA` were generated for the vectors. Every redemption presents the same
Endorsement, which a Moderator would accept only once; each `nf` entry is the
output of `VerifyRedemption`.

## Ciphersuite {#ec-ihat-tv-suite}

~~~
suite.identifier = 503235362d534841323536
~~~

## Scalar Derivation {#ec-ihat-tv-derive}

~~~
derive.info = 45432d49484154207465737420766563746f7273
derive.rand =
    35caeadd114fe2b6e3de7d4f2218945d5c4a330e9563376f8ac44bc14775ba75
    54be242ad0e048032ff55604907693e7
derive.scalars =
    f3504696233573f8189111eb5fca015633f3ec155005d6159d367b9abd05e001
    8374a7a63cd6f59088b984ece9621d9eb279ec3b166a1dca0a4ade2703bfdb10
    6fe6ded8c73bfb6ada8a5476c6775b3f01bd498fe7dff0b4968e2bed7148d89e
~~~

## Key Pair {#ec-ihat-tv-key}

~~~
key.rand =
    fff81520add7b90fb45470d601bc701577c23a136e47bf17f25f509b28a41149
    a8e96cb8e1bb68fbcf8367a690a430ba
key.skA =
    f9e911e97a24cf3fd425ea7d11845ff75b3dad0ab58997b54e3448a2aaf60979
key.pkA =
    024d804bd96c34e6b1708374c9da148db973cc69e4920f9f6d32d3cdeec53758
    3f
key.P_pkA =
    0275d05750b95cb2dc26b3a961ce6eb7e90b19f31388dfdb5654bc504541b1d8
    b7
~~~

## Issuance {#ec-ihat-tv-issue}

~~~
issue.ctx_iss =
    45432d49484154207465737420766563746f72732069737375616e636520636f
    6e74657874
issue.ctx_red =
    45432d49484154207465737420766563746f727320726564656d7074696f6e20
    636f6e74657874
issue.Z =
    02f9a6afb059d15adcaec09ed5b5986bdbff2d2f48102a8e0d5340f32b135534
    5a
issue.commit.rand =
    0ba14197ea1f9b5f586cf5c3041288e81e9dc08fdefaf1c2aec55a90b7a2119b
    fe112f9c69b25a25ba8778044c8b8193
issue.commit.state =
    7c06761dde72d25f6271330c2a215ac13158ac77e47080592f5e34a5d143bb4b
    129b59d6269a5f982b314865ca56fc7ecf907529ff1c2c0944e23b7e915d92fe
    c34d0a3f8cd5d3e20875b244e1530bba5dbec428af00027d22039f7dda8db087
issue.commit.message =
    033f90a0d4b5e1ea3f6c18976a84012bfbcbd8507f77c064ab7bd9fb60ab7f49
    c803c38d94c9d4ff61f0e27f63099cfd7a0894f8829837b94fd7706e738f57e5
    2bf4
issue.challenge.rand =
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
    157dcf74f191746f856077f6eb58b77d46d82e07ffd44f96d5942622a779df2b
    e02a4e2cae2ba49e86d969a38cfb0f29
issue.challenge.state =
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
    f10fda352447af1471a9138cd978536c6a2ca4e1d0b8c6276d7c73295d1dc583
    fc92457347bcb123e11829df470496cf285ab9dc788aea530f63de240798a4ee
    098abe35e32374ccafd832471789a93d8b4e04c82897497528e07dc05f0d6624
    b09aa9f4e511dd6d87a9df6cbf59dc076388ae8fa79962364d4e70102bcd22ff
    f97e91e88b4fe26b2f6f80faa20499b2cc8448674d53792e386223cc1396dd19
issue.challenge.message =
    838f0e04447101fc590f5ec39c90a8be7bd45329346c6216148a1467bc325eef
issue.response.message =
    455e3d35da4bd2ce0930aacafdcbee388a9c0a753c2d35574853badb06ad7a7c
    129b59d6269a5f982b314865ca56fc7ecf907529ff1c2c0944e23b7e915d92fe
    c34d0a3f8cd5d3e20875b244e1530bba5dbec428af00027d22039f7dda8db087
issue.endorsement =
    f97e91e88b4fe26b2f6f80faa20499b2cc8448674d53792e386223cc1396dd19
    5962f7763329f82b5cc83a13fcadc9469b22d6963ccae504e01eb122b3583252
    2718a87ea08bc1c93febf220569485c963a24ef239a16f816cf6f3119b8575c1
    c966ac47b7faf614ac00a21a8f1d96fbf2688d96bb91c048141790f793721495
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
~~~

## Redemption Against 2 Anchors {#ec-ihat-tv-redeem2}

~~~
redeem2.index = 1
redeem2.anchor_set =
    02eb95f5cedca77363bcb9808b656de3082c23d67506f96c717952e8cce9d240
    a8024d804bd96c34e6b1708374c9da148db973cc69e4920f9f6d32d3cdeec537
    583f
redeem2.challenge_digest =
    45432d49484154207465737420766563746f7273206368616c6c656e67652064
    6967657374
redeem2.rand =
    bb214c063c44660b2193e4ff68f6acb3643d54257e6a03f27d7162b210794faa
    40d383b6ed9f37de84973d1232dd3ce30106ddb4ed4f130968ddc9d54066d004
    1ce24800e438f27ff3aa9c3fa1575f10cee63ab4bbac324a1a4895786f016573
redeem2.delta =
    d3aca91a849c8f30aa7a3f31842ff2bb535b6b34d676c7cd77c5a0125e72db28
redeem2.message =
    029dc60bb0c07274bb09cff84e5202354bc5116b9f56f4776ad74a6f296428c4
    7ef97e91e88b4fe26b2f6f80faa20499b2cc8448674d53792e386223cc1396dd
    19de7841f140ca998aef6a9862b3e49c5c64a22dcd1c4dc017a8e1de28238614
    192718a87ea08bc1c93febf220569485c963a24ef239a16f816cf6f3119b8575
    c1c966ac47b7faf614ac00a21a8f1d96fbf2688d96bb91c048141790f7937214
    951e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915e
    d9dcdb1bf2752d262faa01e23f63177aab005ca60ef098b466ba32c4c09b13c5
    5f68ce1afdfbc9550f9e4f6aca1b57cd42e9607f199b96f3835d986364aec9b2
    4021026202ce942dc5798ae14695d4ca00e2955493c40a0dbce1c068e8ad3e73
    345128206ff15e6c7ae1ad15f0e8419c98b5f3d8608f7997489f1aa2d3fd7e01
    6b9365c8
redeem2.nf =
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
~~~

## Redemption Against 5 Anchors {#ec-ihat-tv-redeem5}

~~~
redeem5.index = 3
redeem5.anchor_set =
    027c0c7a8f7ebc13b50e2392c122f9a66799a1e71189a86a0d30b492bfaa371a
    7802d8a8886b22bee6d1777f8c76a695d477a3c60a0962a4cd8a02cc4e6431f3
    40b7025f2dc1fe0b5573ebf4ce1f1ae0492350fdcc04d5ba2b48c8b21f73cb63
    5fa99d024d804bd96c34e6b1708374c9da148db973cc69e4920f9f6d32d3cdee
    c537583f03affc2c254d196c3effcd4e69667bc152370df56313b19c03af3f31
    0f4b6a87f2
redeem5.challenge_digest =
    45432d49484154207465737420766563746f7273206368616c6c656e67652064
    6967657374
redeem5.rand =
    558fe7711d3f49116fd154a013e42aaf828ebb19e9e2352819990100eb1c1c9a
    abf55df1e84433158c6876394920204f12fd2b344628dfc2748d70d3aa80aa23
    0608494028ab6ec5236a2bf4876c767dd834ca244fb1af8ce935c346cafa1005
redeem5.delta =
    b8efd6a9a93354b0ef988ba6add03fbb843c83f7d776c5088e80537440776855
redeem5.message =
    036e54617195473504812e14b44912097f62b6f7d72f7e88b6e571bc41a0394a
    7cf97e91e88b4fe26b2f6f80faa20499b2cc8448674d53792e386223cc1396dd
    196851575c8c96e72bc1b05cc88fe39d9f6c5df5c435aa7174be1e0d055d3df2
    662718a87ea08bc1c93febf220569485c963a24ef239a16f816cf6f3119b8575
    c1c966ac47b7faf614ac00a21a8f1d96fbf2688d96bb91c048141790f7937214
    951e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915e
    d950529d143f3c4f71f4270f4d7f84b9c3d2b1d1c5daa4c0caf8ee1d338885f1
    a4691136fa0520c546bbff2a00faf6a012faf8c281ee8385c0d6a8116e85a2c8
    704063038d292aa5b69f1dea681c1f753f5d53f9d10b45bb399cee7b1fc6531d
    72b908c1027b75353c0b05b768798410106bb01a761634cc29423c8b45e96b3a
    f1441349bb037610019efbae269ac174e983ecae9ffa9c73e225e8ba54b706d7
    c164e4392e1540609574c0a33b601e403d4fd5bbf057fd6e5d05f11fb9168629
    9a16416ae73880abd3d3ddef893007f0933b35454109117b243e8ff280c6435e
    dcf1087b97724a42a805bd91e9545402352ca0200f3bdcd0117ad57684009761
    b065ee322027e03f
redeem5.nf =
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
~~~

## Redemption Against 1 Anchor {#ec-ihat-tv-redeem1}

~~~
redeem1.index = 0
redeem1.anchor_set =
    024d804bd96c34e6b1708374c9da148db973cc69e4920f9f6d32d3cdeec53758
    3f
redeem1.challenge_digest =
    45432d49484154207465737420766563746f7273206368616c6c656e67652064
    6967657374
redeem1.rand =
    0ab3d707e39d461b2861cb6e8e6a2c6c3bf2640081448678f846db0886fd053b
    4dd223e71416f52740000183803b28f7a55ad488794504e01619d2f2600ec071
    5ff5bbe0b582a64a6f2db846184d541ab636e578683fcb9b9acc2ab1bbf1bdac
redeem1.delta =
    ff8c0a8d5403241b69df67b3ef9f16474021cb373a4715dc5426ef490e5231c3
redeem1.message =
    03300196a535ec07e6d8462cc80360e9630ca3a6d5d3a2b67fa241f6a929c816
    a5f97e91e88b4fe26b2f6f80faa20499b2cc8448674d53792e386223cc1396dd
    19128120835a8453057e46c2ecbaf20f7dd97d30a94480e62dcc26c8425ef305
    182718a87ea08bc1c93febf220569485c963a24ef239a16f816cf6f3119b8575
    c1c966ac47b7faf614ac00a21a8f1d96fbf2688d96bb91c048141790f7937214
    951e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915e
    d9c2dcc7d873582ac78015ba03d96201b2298130e72106175eff6662cf33ed95
    8daf5bb5d6a461ab7e310351640c454fbc9fb654c64c1f7b53fffd44c018a92f
    830000
redeem1.nf =
    1e431d9d3344384352c666d070c4c56c55ccb150b6765addbdb264c0c3915ed9
~~~

# Acknowledgments
{:numbered="false"}

The authors thank Christopher Patton and Thibault Meunier for review and
improvements to the protocol description.

# Changelog
{:numbered="false"}

draft-ladd-mole-ec-ihat-01

* Replace the stacked issuer-hiding proof of redemption with
  Moderator-certified Anchor keys and a single Sigma proof.

draft-ladd-mole-ec-ihat-00

* Initial version.
