---
title: "VOLE-ACT"
abbrev: "VOLE-ACT"
category: info

docname: draft-authors-mole-vole-act-latest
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
  latest: "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html"

author:
  -
    fullname: Tianyu Zhang
    organization: University of Illinois at Urbana-Champaign
    email: tianyuz@illinois.edu

  -
    fullname: Christopher Patton
    organization: Cloudflare
    email: chrispatton+ietf@gmail.com

  -
    fullname: Samuel Schlesinger
    organization: Google
    email: samschlesinger@google.com

normative:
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
  MiniSHAKE:
    title: "MiniSHAKE"
    target: https://eprint.iacr.org/2026/2363
    date: 2026
    seriesinfo:
      "Cryptology ePrint Archive": "Paper 2026/2363"
    author:
      -
        ins: G. Bertoni
        name: Guido Bertoni
      -
        ins: J. Daemen
        name: Joan Daemen
      -
        ins: S. Hoffert
        name: Seth Hoffert
      -
        ins: S. Mella
        name: Silvia Mella
      -
        ins: M. Peeters
        name: Michaël Peeters
      -
        ins: G. Van Assche
        name: Gilles Van Assche
      -
        ins: R. Van Keer
        name: Ronny Van Keer

  ARCHITECTURE: I-D.draft-jms-mole-architecture
  EC-ACT:
    title: "EC-ACT: Anonymous Credit Tokens"
    target: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-schlesinger-mole-ec-act.html
  SIGMA: I-D.draft-irtf-cfrg-sigma-protocols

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

This document specifies VOLE-ACT, a candidate post-quantum Anonymous Credit
Token (ACT). VOLE-ACT is based on the UOV digital signature scheme and the
VOLE-in-the-Head proof system (a component of the FAEST signature scheme). The
moderator issues a token by signing a commitment to the client's state; to
present a token, the client proves knowledge of this signature and the opening
of the commitment. The commitment is instantiated with `Keccak-p[800,12]`.

--- middle

# Introduction

> NOTE An implementation is available at
> [vole-mole](https://github.com/cloudflareresearch/vole-mole).

> WARNING This document specifies a cryptographic protocol that has not yet
> undergone significant security analysis. It's not yet suitable for real world
> applications. Implement at your own risk.

Modern web services face a fundamental tension between operational needs and
user privacy. Services need to implement rate limiting to prevent abuse, charge
for API usage to sustain operations, and allocate computational resources
fairly. However, traditional approaches require tracking user identities and
creating detailed logs of user behavior, raising significant privacy concerns
in an era of increasing data protection awareness and regulation.

An Anonymous Credit Token (ACT) resolves this tension by enabling credit-based
systems without user tracking: an Issuer can grant a Client a token worth some
number of credits, and the Client can later spend those credits anonymously, in
whole or in part, without the Issuer being able to link the spend to the
issuance or to any other spend by the same Client.

The elliptic-curve construction {{EC-ACT}} achieves this privacy goal
information-theoretically, meaning no attacker, regardless of its computational
resources, can link the presentation of a token to its issuance. However, it is
based on elliptic curve cryptography, which means a quantum attacker can forge a
token by recovering the Issuer's secret key from its public key.

This document specifies VOLE-ACT, an ACT that is plausibly fully
post-quantum secure. Its design is based on the PoMFRIT blind signature scheme
{{PoMFRIT}}, which combines a post-quantum signature scheme with a suitable
zero-knowledge proof system and commitment scheme. Specifically, the signer
signs a commitment to the message, and the verifier checks a zero-knowledge
proof-of-knowledge of the signature and the opening of the commitment.
VOLE-ACT generalizes this from a one-time use token to a token with
updatable state: the commitment binds a nullifier together with the remaining
credits, and each presentation additionally proves that the spend was
subtracted correctly and the balance stays in range, with the Issuer re-signing
the updated commitment so that every spend chains into the next token.

VOLE-ACT uses {{UOV}} as its signature scheme and a commitment scheme based on
the Keccak permutation {{FIPS202}}. VOLE-ACT has higher bandwidth cost than
{{EC-ACT}}:

1. the Issuer's public key is 45.5 KiB (46,591 bytes), which corresponds to the
   uov-Ip parameter set for UOV;

1. the Client uploads 6.9 KB during initial issuance; and

1. the Client uploads 17.0 KB during a spend.

In both the initial issuance and a spend, the Issuer's reply is a single UOV
signature, which is below a couple of hundred bytes.

Unlike {{EC-ACT}}, VOLE-ACT tokens are publicly verifiable, meaning they can be
presented to any party with the Issuer's public key. Of course, this has
implications for privacy, since the token necessarily reveals the identity of
the Moderator that issued it.

The remainder of this document is structured as follows. {{conventions}}
defines some conventions and notation. {{overview}} provides a high-level
overview of the protocol. {{preliminaries}} defines the relevant interfaces for
the signature scheme, commitment scheme, and proof system used by VOLE-ACT,
and provides normative references for their specifications. {{protocol}}
specifies the protocol in full detail. Finally, {{security}} enumerates some
security considerations for implementers and adopters.

# Conventions and Definitions {#conventions}

{::boilerplate bcp14-tagged}

## Notation

This document uses the following notation:

- `x <- S`: Sampling `x` uniformly at random from the finite set `S`.

- `x := y`: Assignment of the value `y` to the variable `x`.

- `x || y`: Concatenation of byte strings `x` and `y`.

- `x[i]`: The `i`-th element of byte string or vector `x`. Indexing begins at
  `0`, i.e., `x[0], ..., x[|x|-1]` are the elements of `x`.

- `x[i..j]`: The slice of byte string or vector `x` from index `i` to index
  `j-1`.

- `[a..b]`: The set of integers `{a, a+1, ..., b-1}`, i.e., the upper bound is
  exclusive, as for slices. `[n]` is shorthand for `[0..n]`, the set of integers
  `{0, 1, ..., n-1}`.

- `F_q`: The finite field with `q` elements. `F_2` is the binary field,
  i.e., `{0, 1}`. In this document, `q` is always a power of two so that `F_q`
  is an extension field of `F_2`.

- `<t>_L`: The `L`-byte little-endian encoding of a non-negative integer `t <
  2^(8*L)` as an element of `F_256^L` (equivalently `F_2^(8*L)`).

Each element of `F_256` has a natural representation as a byte. We sometimes
write `F_256^k` to denote the set of length-`k` byte strings, e.g., `r <-
F_256^k` means to choose `k` random bytes and assign them to `r`.

# Overview {#overview}

VOLE-ACT makes use of three cryptographic primitives:

1. The Unbalanced Oil and Vinegar {{UOV}} digital signature scheme. The Issuer,
   such as a MOLE Moderator {{ARCHITECTURE}}, uses a long-lived UOV secret key
   to issue tokens, and the Client uses the corresponding public key to
   generate proofs of knowledge.

1. The VOLE-in-the-Head (VOLEitH) zero-knowledge proof system, a component of
   the FAEST digital signature scheme {{FAEST}}.

1. A commitment scheme based on the Keccak permutation {{FIPS202}}.

A UOV public key is a map `P` from `F_q^n` to `F_q^m`. A UOV signature is a
solution `s` to an equation `P(s) = y`, where `y` is called the target and is
normally computed by hashing the message to be signed. The UOV secret key is a
trapdoor for `P` that can be used to efficiently sample signatures for a given
target.

A token is a tuple `(nf, t, r, x, s)` that binds a nullifier `nf` to the
Client's current state. The state is an effective balance `t + x`, where `t` is
the credit held by the Client and `x` is a refund chosen by the Issuer. `r` is
the opening of a commitment `c = Com(nf, ctx_iss, t, r)` and `s` is a signature
`P(s) = Tag(c, x)` that certifies the state committed to by `c` and binds the
refund to the state. Here `ctx_iss` is the issuance context agreed upon out of
band by the Client and Issuer.

Initially `t = T_init`, where `T_init` is a parameter agreed upon out of band
by the Client and Issuer, and `x = 0`. The initial issuance protocol is as
follows:

1. The Client samples a nullifier `nf` and an opening `r`, then constructs a
   commitment `c = Com(nf, ctx_iss, T_init, r)` and VOLEitH proof `pf_iss` of
   knowledge of the `nf, r` for which `c = Com(nf, ctx_iss, T_init, r)`. It then
   sends `c, pf_iss` to the Issuer.

1. The Issuer verifies `pf_iss`, samples a solution `s` to `P(s) = Tag(c, 0)`,
   then sends `s` to the Client.

1. The Client finalizes issuance by checking that `P(s) = Tag(c, 0)`.

To spend credits, the Client reveals the nullifier `nf` for the current state,
commits to an updated state, and proves the updated state is consistent with
the previous state and the requested spend. It must do so without revealing the
current state, as this would allow the Issuer to link the spend to the initial
issuance or to a previous spend. To spend `d` credits from a token with
effective balance `t + x`:

1. The Client samples a fresh nullifier `nf'` and opening `r'`, then constructs
   a commitment `c' = Com(nf', ctx_iss, t', r')` to the change `t' = t + x - d`.
   It then constructs a VOLEitH proof `pf_spend` of knowledge of `t, r, x, s,
   nf', t', r'` for which:

   - the current state was certified by the Issuer, i.e.,
     `P(s) = Tag(Com(nf, ctx_iss, t, r), x)`;

   - the updated state is consistent, i.e., `c' = Com(nf', ctx_iss, t', r')` and
     `t' = t + x - d`; and

   - the updated state is valid, i.e., `t'` is at least `0` but no greater than
     a maximum value specified by the parameters of the protocol.

   The proof `pf_spend` is bound to a 32-byte `challenge_digest` agreed upon
   out of band. Finally, the Client sends `nf, d, c', pf_spend` to the Issuer.

1. The Issuer checks that `nf` has not been spent and verifies `pf_spend`. It
   then chooses a refund `x'`, certifies the updated state by sampling a
   solution `s'` to `P(s') = Tag(c', x')`, then sends `x', s'` to the Client.

1. The Client finalizes the spend by checking that `P(s') = Tag(c', x')`. Its
   new token is `(nf', t', r', x', s')`.

Both the commitment `Com()` and tag `Tag()` are instantiated with a single
evaluation of the `Keccak-p[800,12]` permutation {{FIPS202}}. Similar to
TurboSHAKE {{?RFC9861}}, this parameterization of Keccak uses half as many
rounds as SHA-3. However, its state is also half the size of the state used by
either SHA-3 or TurboSHAKE. This helps reduce the size of the VOLEitH proof.
See {{security}} for justification.

> NOTE The size of the spend proof is dominated by Keccak evaluations, of which
> there are three: one `Tag()` and two `Com()`s. If we can forego the refund
> feature, then we don't need the `Tag()` at all. Refunding can be emulated at
> the protocol level by having the Client and Issuer negotiate the requested
> spend so that it accounts for the refund.

# Preliminaries {#preliminaries}

Define `KP800(state)` as the output of applying `Keccak-p[800,12]`
{{FIPS202}} to `state` in `F_q^100`. Note that this is a non-standard size for
the Keccak permutation; see {{security}} for discussion.

We write `(cpk, csk) := UOV.CompactKeyGen()` to denote execution of the compact
key generation algorithm of {{UOV}}, Figure 2. Output `cpk` is the public key
and `csk` is the secret key. The input parameters are omitted and are instead
hard-coded to the uov-Ip parameter set (see {{UOV}}, Table 4).

We write `P := UOV.ExpandPK(cpk)` to denote expansion of the public key into the
UOV map `P : F_q^n -> F_q^m` using the procedure in {{UOV}}, Figure 2.
Likewise, we write `td := UOV.ExpandSK(csk)` to denote expansion of the secret
key into the trapdoor `td` for `P`.

We write `s := UOV.DerivePreimage(td, t)` to denote deriving the preimage of
target `t` under `P`, i.e., an `s` for which `P(s) = t`. Similar to the UOV signing
procedure (Figure 2 of {{UOV}}), the preimage is derived deterministically by
hashing the target together with the secret key seed.

> TODO(cjpatton) Define preimage sampling precisely. In UOV, the target is:
> t := Hash(mu || salt)
>
> To compute the preimage, we start by computing a vector v by:
> v := Expand_v(mu || salt || seed_sk || ctr)
>
> We instead would compute v as:
> v := Expand_v(t || seed_sk || ctr)

We write `PKDigest(P)` to denote the 32-byte SHAKE256 {{FIPS202}} digest of the
compact public key `cpk` from which `P` was expanded, i.e., `SHAKE256(cpk)`
truncated to 32 bytes. It is used to bind a public key to a proof.

> NOTE The choice of `SHAKE256()` is for consistency with the XOF used with our
> VOLEitH parameters {{FAEST}}.

We consider UOV parameters over `F_256`. That is, for the remainder of this
document, we let `q = 256`.

We write `pf := VOLEitH.Prove(R, X, W, msg)` to denote proving knowledge of a
witness `W` for which the pair `(X, W)` is in the relation `R`, where `X` is the
instance, using the VOLE-in-the-Head proof system defined in {{FAEST}}. We write
`v := VOLEitH.Verify(R, X, pf, msg)` to denote verification of `pf` under the
same relation and instance, where the output `v` is a bit. The message `msg` is
a byte string agreed upon by the prover and verifier out-of-band. This parameter
is optional: if unspecified, it is implicitly defined to be the empty string.

In addition to its constraints, each relation `R` specifies a domain separation
tag and an encoding of the instance as a byte string. Internally, the prover
binds the tag, instance, and the message to the proof such that the verifier
must agree on their values in order to accept. This is analogous to how the
message to be signed is bound to the proof in FAEST (Figure 8.2 of {{FAEST}}).

> TODO(cjpatton) Define mu := H_2^0(R.encodeInstance(X) || msg || R.DST) and
> how it's used in VOLEitH (Figure 8.2, Line 1 of {{FAEST}}).

Relations are specified in the style of {{Section 3.4 of SIGMA}} as a sequence
of constraints. Each constraint is an equation of the instance and witness
variables. Unlike {{SIGMA}}, these equations need not be linear: each side of
the equation is a polynomial of arbitrary degree. However, because the degree
of the polynomial influences the size of the proof, the relation must be
designed to balance the size of the witness with the degree of the constraints.

Each witness variable is a vector over either `F_2` or `F_q`. In VOLEitH, the
witness is committed bit by bit, and the proof implicitly checks that each
committed value is in `F_2`. A variable in `F_q^k` is therefore committed as
`8*k` bits, and the relation can use either these bits or the elements of
`F_q` they encode.

> TODO(cjpatton) Figure out how to cite {{FAEST}} more precisely. Ideally it
> specifies a compiler of constraints into a proof, as in {{SIGMA}}, but this
> is currently beyond the scope of what the FAEST spec does. The degree of
> constraints is coupled tightly to the proof generation procedure, which means
> I think we'll end up pulling some details of the proof construction into this
> document.

# Protocol Specification {#protocol}

> TODO Specify wire formats for each of the messages. For now we will ignore
> how things are encoded until we're more certain of the shape of the protocol.
>
> TODO Make all of these algorithms deterministic, passing any randomness they
> would generate as input. This will make it easier to generate test vectors.
> We'll also need to plumb this through VOLEitH proving and UOV signing.

A global constant `VERSION` in `F_q` is defined. Its value SHALL be `0`. This
constant is used for domain separation and is meant to be kept in sync with
revisions to this document. The overall 7-byte template for domain separation
is as follows: the first four bytes are an ASCII protocol identifier
(`"rata"`); the fifth byte is the raw document version (`VERSION`, i.e.,
`0x00`); the sixth byte is an ASCII usage indicator (`"c"` for commit, `"t"`
for tag, `"i"` for the issuance relation, `"p"` for the spend relation); and
the seventh byte is an ASCII index digit.

The rest of this section is organized as follows: {{parameters}} specifies the
protocol parameters, commitment, and tagging functions; {{key-generation}}
specifies Issuer key generation; {{issuance}} specifies initial token issuance;
and {{spending}} specifies token spending.

## Parameters {#parameters}

VOLE-ACT uses the uov-Ip parameter set (NIST Level 1) from {{UOV}} and
`Keccak-p[800,12]` {{FIPS202}}. Its parameters are listed in
{{vole-act-parameters}}:

- `L`: The credit length in bytes. It determines the largest credit value or
  refund a token can carry, i.e., `t, x` in `[2^(8*L)]`.

- `nf_len`: The nullifier length in bytes.

- `ctx_len`: The issuance context length in bytes.

- `r_len`: The commitment opening length in bytes.

- `n, m`: The UOV signature and target lengths, in bytes (elements of `F_q`).
  The Issuer's public key is a map `P: F_q^n -> F_q^m`.

| Parameter                         | Value                   |
|:----------------------------------|:------------------------|
| `L` credit length                 | `8`                     |
| `nf_len` nullifier length         | `24`                    |
| `ctx_len` context length          | `16`                    |
| `r_len` commitment opening length | `16`                    |
| `n` UOV signature length          | `119` ({{UOV}}, uov-Ip) |
| `m` UOV target length             | `45` ({{UOV}}, uov-Ip)  |
{: #vole-act-parameters title="VOLE-ACT Parameters" }

> TODO Expand `Com()` and `Tag()` into sets of polynomial constraints for the
> issuance ({{issuance}}) and spend ({{spending}}) relations. An optimization
> that will be important for practice is to commit intermediate states of the
> Keccak evaluation to the witness. We need to define precisely how this works.

### Commitment {#commitment}

Function `Com()` commits the Client to a nullifier, the issuance context, and a
credit value:

~~~~pseudocode
Com(nf, ctx_iss, t, r):
  Input:
    - nf: nullifier, in F_q^nf_len
    - ctx_iss: issuance context, in F_q^ctx_len
    - t: credit value, in [2^(8*L)]
    - r: commitment opening, in F_q^r_len
  Output:
    - c: commitment, in F_q^32

  Steps:
    1. state := "rata" || VERSION || "c0" || r || 0^(25 - r_len) ||
                ctx_iss || <t>_L || nf || 0^(68 - nf_len - ctx_len - L)
    2. c := KP800(state)[0..32]
    3. return c
~~~~

The commitment is designed to be computationally hiding, meaning that for a
random opening `r`, no efficient attacker can distinguish commitments to
different values, and computationally binding, meaning that no efficient
attacker can open a commitment to two distinct values.

### Tag {#tag}

Function `Tag()` binds a commitment to a refund and returns a UOV target:

~~~~pseudocode
Tag(c, x):
  Input:
    - c: commitment, in F_q^32
    - x: refund, in [2^(8*L)]
  Output:
    - y: UOV target, in F_q^m

  Steps:
    1. state := "rata" || VERSION || "t0" || 0^25 ||
                c || <x>_L || 0^(36 - L)
    2. y := KP800(state)[0..m]
    3. return y
~~~~

The Issuer signs `Tag(c, x)` with its UOV trapdoor, so a single signature binds
both the contents committed by `c` and the refund `x`. The refund is an input to
`Tag` rather than `Com`, which lets the Issuer add credits at signing time
without the Client re-committing.

## Issuer Key Generation {#key-generation}

Each Issuer generates its public and secret key pair using the procedure below.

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

## Initial Issuance {#issuance}

Issuance mints a fresh token carrying an initial credit balance `T_init in
[1..2^(8*L)]` and bound to the issuance context `ctx_iss`, both agreed between
the Client and Issuer. The Client commits to its nullifier `nf`, the context,
and the credit balance `t = T_init`, and sends the commitment `c` to the Issuer.
It also sends along a zero-knowledge proof of the following relation:

~~~
Relation IssueRelation(c, T_init, ctx_iss):
  Instance:
    - c: commitment, in F_q^32
    - T_init: agreed initial credit balance, in [1..2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len

  Witness:
    - nf: nullifier, in F_q^nf_len
    - r: commitment opening, in F_q^r_len

  Constraints:
    - c = Com(nf, ctx_iss, T_init, r)
~~~

Let `"rata" || VERSION || "i0"` be the domain separation tag for this relation.
The encoding of the instance is defined as `c || <T_init>_L || ctx_iss`.

### Issue Request

To request a VOLE-ACT token from the Issuer, the Client runs the following
procedure.

~~~~pseudocode
IssueRequest(T_init, ctx_iss):
  Input:
    - T_init: initial credit balance, in [1..2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - pending_token: Client state
    - request: issuance request, or INVALID

  Steps:
    1. if T_init = 0: return INVALID
    2. nf <- F_q^nf_len
    3. r  <- F_q^r_len
    4. c  := Com(nf, ctx_iss, T_init, r)
    5. pf_iss := VOLEitH.Prove(
         IssueRelation,         // relation
         (c, T_init, ctx_iss),  // instance
         (nf, r),               // witness
       )
    6. request := (c, pf_iss)
    7. pending_token := (nf, r, T_init, c)
    8. return (pending_token, request)
~~~~

### Issue Response

To issue a token, the Issuer runs the following procedure on the request, the
trapdoor for its public key, and the agreed initial credit balance.

~~~~pseudocode
IssueResponse(td, request, T_init, ctx_iss):
  Input:
    - td: Issuer secret key
    - request: issuance request
    - T_init: initial credit balance, in [1..2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - s: Issuer signature, in F_q^n, or INVALID

  Steps:
    1. if T_init = 0: return INVALID
    2. (c, pf_iss) := request  // commitment, issuance proof
    3. v := VOLEitH.Verify(
         IssueRelation,         // relation
         (c, T_init, ctx_iss),  // instance
         pf_iss,
       )
    4. if v = 0: return INVALID
    5. s := UOV.DerivePreimage(td, Tag(c, 0))
    6. return s
~~~~

### Issue Finalization

To complete token issuance, the Client runs the following procedure using the
Issuer's public key.

~~~~pseudocode
FinalizeIssue(P, pending_token, s):
  Input:
    - P: Issuer public key
    - pending_token: Client state
    - s: Issuer signature, in F_q^n

  Output:
    - token: the issued token, or INVALID

  Steps:
    1. (nf, r, T_init, c) := pending_token
    2. if P(s) != Tag(c, 0): return INVALID
    3. token := (nf, T_init, r, 0, s)
    4. return token
~~~~

## Spending {#spending}

Spending lets the Client spend `d` credits from a token of effective balance
`t + x`, obtaining a fresh token for the change `t + x - d` in the same round
trip. The Client reveals the nullifier `nf` of the current state and commits to
the updated state, then proves in zero knowledge that the current state was
certified by the Issuer and that the updated state is consistent with the
current state and the requested spend. The Issuer checks the proof and certifies
the updated state; it is the responsibility of the caller to ensure `nf` has not
been spent. The Issuer may also grant a refund `x'`, which it binds to the
updated state via the tag ({{tag}}).

Before spending, the Client and Issuer also agree on `challenge_digest`, which
binds the spend proof to the challenge (or request) that triggered it. Passing
`challenge_digest` as the `msg` input to `VOLEitH.Prove()` and
`VOLEitH.Verify()` adds zero proof bytes ({{preliminaries}}); this document
treats `challenge_digest` as an opaque byte string of length `32`.

The witness for the spend proof is the current state, the signature that
certifies it, and the updated state. The relation checks that the current state
was certified by the Issuer (V1), that the updated state is consistent with the
current state and the requested spend (V2 and V3), and that the updated state is
valid (V4):

~~~
Relation SpendRelation(P, nf, d, c', ctx_iss):
  Instance:
    - P: Issuer public key
    - nf: nullifier of the current state, in F_q^nf_len
    - d: credits to spend, in [2^(8*L)]
    - c': commitment to the updated state, in F_q^32
    - ctx_iss: issuance context, in F_q^ctx_len

  Witness:
    - t: credit of the current state, in F_2^(8*L)
    - r: commitment opening of the current state, in F_q^r_len
    - x: refund carried by the current state, in F_2^(8*L)
    - s: Issuer signature over the current state, in F_q^n
    - nf': nullifier of the updated state, in F_q^nf_len
    - t': credit of the updated state, in F_2^(8*L)
    - r': commitment opening of the updated state, in F_q^r_len

  Constraints:
    - P(s) = Tag(Com(nf, ctx_iss, t, r), x)  // V1: current state was certified
    - c' = Com(nf', ctx_iss, t', r')         // V2: c' commits to updated state
    - t' = t + x - d                         // V3: credits are conserved
    - t', x, d in [2^(8*L)]                  // V4: credits are in range
~~~

Each credit value in the witness is the bit vector `<t>_L` (resp. `<x>_L`,
`<t'>_L`), i.e., the `8*L` bits of its encoding. Thus V4 holds by
construction. V3 is an equation over the integers, not `F_q`: it is checked
bitwise as `t + x = t' + d`, with each sum computed by a ripple-carry adder.

Note that the same `ctx_iss` appears in V1 and V2, so the updated token is
necessarily bound to the context the token was issued under.

Let `"rata" || VERSION || "p0"` be the domain separation tag for this relation.
The encoding of the instance is defined as `PKDigest(P) || nf || <d>_L || c' ||
ctx_iss`.

### Spend Request

To spend `d` credits from a token under `challenge_digest`, the Client runs the
following procedure using the Issuer's public key.

~~~~pseudocode
SpendRequest(P, token, d, ctx_iss, challenge_digest):
  Input:
    - P: Issuer public key
    - token: the token to spend
    - d: credits to spend, in [2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32

  Output:
    - pending_spend: Client state
    - request: spend request, or INVALID

  Steps:
    1.  (nf, t, r, x, s) := token
    2.  if P(s) != Tag(Com(nf, ctx_iss, t, r), x):
          return INVALID              // not issued by P for ctx_iss
    3.  if d > t + x: return INVALID  // insufficient balance
    4.  t'  := t + x - d              // credit of the updated state
    5.  if t' >= 2^(8*L): return INVALID  // change overflows
    6.  nf' <- F_q^nf_len             // nullifier of the updated state
    7.  r'  <- F_q^r_len              // opening of the updated state
    8.  c'  := Com(nf', ctx_iss, t', r')
    9.  pf_spend := VOLEitH.Prove(
          SpendRelation,              // relation
          (P, nf, d, c', ctx_iss),    // instance
          (t, r, x, s, nf', t', r'),  // witness
          challenge_digest,           // message
        )
    10. request := (nf, d, c', pf_spend)
    11. pending_spend := (nf', t', r', c')
    12. return (pending_spend, request)
~~~~

### Spend Response

To process a spend, the Issuer runs the following procedure on its public key,
the trapdoor for its public key, the request, the issuance context and
challenge digest it expects, and the refund `x'` it grants.

~~~~pseudocode
SpendResponse(P, td, request, ctx_iss, challenge_digest, x'):
  Input:
    - P: Issuer public key
    - td: Issuer secret key
    - request: spend request
    - ctx_iss: issuance context, in F_q^ctx_len
    - challenge_digest: challenge digest, in F_q^32
    - x': granted refund, in [2^(8*L)]

  Output:
    - response: spend response, or INVALID
    - nf: nullifier of the spent token, in F_q^nf_len
    - d: credits spent, in [2^(8*L)]

  Steps:
    1. (nf, d, c', pf_spend) := request
    2. if d not in [2^(8*L)]: return INVALID
    3. if x' not in [2^(8*L)]: return INVALID
    4. v := VOLEitH.Verify(
         SpendRelation,            // relation
         (P, nf, d, c', ctx_iss),  // instance
         pf_spend,
         challenge_digest,         // message
       )
    5. if v = 0: return INVALID
    6. s' := UOV.DerivePreimage(td, Tag(c', x'))
    7. response := (x', s')
    8. return (response, nf, d)
~~~~

It is the caller's responsibility to enforce double spend protection. The caller
MUST reject a request whose nullifier `nf` it has already recorded, and MUST
record `nf` before sending the response. The check and the record MUST be
performed atomically, so that concurrent requests carrying the same `nf` cannot
both be accepted. Records MUST be kept for as long as the Issuer accepts tokens
for its key and issuance context.

### Spend Finalization

To complete the spend, the Client runs the following procedure using the
Issuer's public key.

~~~~pseudocode
FinalizeSpend(P, pending_spend, response):
  Input:
    - P: Issuer public key
    - pending_spend: Client state
    - response: spend response

  Output:
    - token: the change token, or INVALID

  Steps:
    1. (nf', t', r', c') := pending_spend
    2. (x', s') := response
    3. if x' not in [2^(8*L)]: return INVALID
    4. if P(s') != Tag(c', x'): return INVALID
    5. token := (nf', t', r', x', s')
    6. return token
~~~~

# Security Considerations {#security}

## Choice of `Keccak-p[800,12]` {#kp800-choice}

VOLE-ACT uses `Keccak-p[800,12]` for hashing rather than the more
conventional 1600-bit permutation underlying SHA-3 and TurboSHAKE {{?RFC9861}}.
The reason is proof size.

The cost of a Keccak evaluation in a VOLEitH proof is roughly proportional to
the width of the permutation: each round has one non-linear layer with one AND
per state bit, and each intermediate state that the prover commits to adds one
witness bit per state bit. Halving the width therefore roughly halves the cost
of each `Com()` and `Tag()` evaluation, which dominate the size of the issuance
and spend proofs. Every input to `Com()` and `Tag()` fits in a single 100-byte
state, so one evaluation of the permutation suffices. The number of rounds, 12,
is the same as in TurboSHAKE. `Keccak-p[800,12]` is the permutation underlying
MiniSHAKE {{MiniSHAKE}}, a family of Keccak instances defined by the designers
of Keccak for applications that hash many very short messages.

`Com()` reserves at least `128` bits of the initial state as constants, namely
the domain separation tag and the zero padding. (Likewise for `Tag()`.) This
ensures the following attack on binding is not feasible. The attacker's goal is
to find a second opening of a commitment `c`, for example, a different
nullifier for the same commitment, which would allow a token to be spent twice.
Recall that `c` is the first 32 bytes of the final state, i.e., the output of
the permutation; the remaining 68 bytes of the final state are discarded. The
attacker sets the first 32 bytes of the final state to `c`, chooses the
remaining 68 bytes arbitrarily, and applies the inverse of the permutation. The
result is an initial state that maps to `c`, but it is an opening of `c` only
if its reserved bits match the expected constants.

> TODO(cjpatton) We may want to reserve more bits of the initial state as
> constants, perhaps `>= 256`.

The same reasoning applies to `Tag()`, whose output is the first `m` bytes
of the final state. There, the attacker's goal is to find a commitment and
refund `(c', x') != (c, x)` for which `Tag(c', x') = Tag(c, x)`, so that the
Issuer's signature over one also certifies the other.

## Proof status {#proof-status}

A proof of unlinkability would need to reduce to the zero-knowledge property of
the VOLEitH proof system and the hiding property of the commitment. A proof of
one-more-unforgeability would need to use witness-extractability of VOLEitH,
binding of the commitment, and a suitable unforgeability property of UOV. This
document does not provide either reduction.

> NOTE A few observations we've made so far:
>
> 1. One-more-UOV reduction likely treats `Com()` and `Tag()` as random
>    oracles.
>
> 2. If we add a randomizer to `Tag()`, then we might even be able to reduce to
>    standard UOV rather than one-more-UOV.

## Formal Verification Summary (Non-Normative) {#formal-verification-summary}

This subsection is non-normative and indexes the work-in-progress,
machine-checked Lean 4 (Verso) specification and concrete, query-bounded
game-based proof suite under `lean/`; independent human cryptographic review
has not yet occurred. Book-page paths below are relative to the rendered Verso
output directory `lean/_site/` (built by `lake exe mole-spec-book` or published
as the `mole-spec-book` CI artifact); see
`Assumptions-and-Axiom-Ledger/index.html` for the full assumption and axiom
ledger.

The suite currently formalizes the salted, proof-free variant of VOLE-ACT
(signing `(com, salt, is_init, ctx_cred, amount)` over generic balance width
`w`, with 16-bit and binary specializations, rather than this document's
unsalted, proof-bearing issuance and unsalted two-argument `Tag()`), alongside
exact draft-parameter layout checks
(`MoleSpec.ActParams.draft_commitment_state`,
`MoleSpec.ActParams.draft_tag_state`, and
`MoleSpec.ActParams.draft_credit_bits` in `lean/MoleSpec/Architecture.lean`).
The packaged signature scheme absorbs `Tag` collision resistance (with `salt`
in `TagMsg`); the model also permits `T_init = 0`, checks `t' + x' < 2^w` at
`finalizeUpdate`, and leaves `st.chal` unconstrained in `spendRel` (no
challenge freshness or non-malleability check). Proofs use straight-line
common reference string (CRS) extraction and adaptive multi-theorem
zero-knowledge, with no running-time bound on extractors or reductions (so
computational meaning requires efficient extractors), and without a
Fiat-Shamir VOLEitH random-oracle or UOV hash-and-sign bridge.

{: newline="true"}
Spend-relation bounds and correctness:
: Theorems: `MoleSpec.Credential.spendRel_bounds`,
  `MoleSpec.Credential.voleAct_correct`.
  Modules: `lean/MoleSpec/Credential/VoleAct.lean`,
  `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: `spendRel` leaves `st.chal` unconstrained; `voleAct` permits
  `T_init = 0` and checks `t' + x' < 2^w` at `finalizeUpdate`.

Credit conservation and binary specialization:
: Theorems: `MoleSpec.Credential.s4_credit_conservation`,
  `MoleSpec.Credential.s4_voleAct`, `MoleSpec.Credential.s4_voleAct_u16`,
  `MoleSpec.Credential.s4_binary_voleAct`.
  Modules: `lean/MoleSpec/Credential/Security.lean`,
  `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: Generic-width `s4_voleAct` requires `1 < 2^w` (`w >= 1`).

Binary game equivalence:
: Theorem: `MoleSpec.Credential.eval_run_binGame`.
  Module: `lean/MoleSpec/Credential/Defs.lean`.
  Book: `Credentials/index.html`.

Zero-issuance unforgeability:
: Theorems: `MoleSpec.Credential.h2_unforgeability`,
  `MoleSpec.Credential.h2_voleAct`,
  `MoleSpec.Credential.actForgeAdv_voleAct_le`.
  Modules: `lean/MoleSpec/Credential/Security.lean`,
  `lean/MoleSpec/Credential/Discharge.lean`,
  `lean/MoleSpec/Credential/Discharge/Conservation.lean`.
  Book: `Credentials/index.html`.

Conservation and revocation primitive reductions:
: Theorems: `MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma`,
  `MoleSpec.Credential.actConservationAdv_voleAct_le_ksOne`,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma`.
  Module: `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: Require `1 < 2^w` (`w >= 1`), with no running-time bound on the
  extractor or reductions; `actHonestZeroForgeAdv_voleAct_le_eufCma` applies
  to `honestGame`.

Single-use per context:
: Theorems: `MoleSpec.Credential.s5_single_use_pr`,
  `MoleSpec.Credential.s5_voleAct_prob`.
  Modules: `lean/MoleSpec/Credential/Invariant.lean`,
  `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: Probability `0` per context on the oracle-enforced nullifier ledger.

Zero-balance revocation and coverage:
: Theorems: `MoleSpec.Credential.s6_revocation_sticks`,
  `MoleSpec.Credential.s6_voleAct_u16`,
  `MoleSpec.Credential.s6_cover_voleAct`.
  Modules: `lean/MoleSpec/Credential/Security.lean`,
  `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: Proved in `honestGame`, which excludes raw malicious issuance and
  updates on `submit`; `s6_cover_voleAct` requires `1 < 2^w` (`w >= 1`).
  `SpendsRevoked` and `Covered` are evaluated against the Moderator's final
  honest `notes` log in the context, excluding nullifier collisions with
  positive-balance honest notes (no birthday term).

Credential unlinkability (joint/retire rule):
: Theorems: `MoleSpec.Credential.actSimAdv_voleAct_le_hiding`,
  `MoleSpec.Credential.pCredAdv_voleAct_le_hiding`,
  `MoleSpec.Credential.pCredAdv_voleAct_u16_le`.
  Module: `lean/MoleSpec/Credential/Discharge.lean`.
  Book: `Credentials/index.html`.
  Scope: Both `pCredAdv_*` bounds require `rule != PairRule.individual`
  (`PairRule.joint` or `PairRule.retire`); `actSimAdv_voleAct_le_hiding` is
  the per-rule simulation bound (holding for arbitrary `rule`). The two
  `*_le_hiding` bounds require `1 < 2^w` (`w >= 1`). `PairRule.joint` is a
  game-level admissibility restriction, not locally enforceable by independent
  Clients; the game also assumes honest `pp`, sequential single-pending-pair
  updates with a shared challenge (in tension with `spendNonce` and
  cross-origin spends), and no `reveal`.

Selective-failure linking (individual rule):
: Theorems: `MoleSpec.Credential.selective_failure_links_spend`,
  `MoleSpec.Credential.selective_failure_links_voleAct`.
  Modules: `lean/MoleSpec/Credential/Privacy.lean`,
  `lean/MoleSpec/Credential/Attacks.lean`.
  Book: `Credentials/index.html`, `Counterexamples-and-Sharpness/index.html`.
  Scope: Distinguishing advantage `1` under `PairRule.individual`;
  `selective_failure_links_spend` covers any `s <= c.val`, while
  `selective_failure_links_voleAct` uses `s = 0`.

Binding and range-check ablations:
: Theorems: `MoleSpec.Credential.noInit_breaks_s4`,
  `MoleSpec.Credential.noCtx_breaks_s4`,
  `MoleSpec.Credential.noCtx_double_spend`,
  `MoleSpec.Credential.noRange_breaks_s6`,
  `MoleSpec.Credential.noRange_breaks_conservation`.
  Module: `lean/MoleSpec/Credential/Attacks.lean`.
  Book: `Credentials/index.html`, `Counterexamples-and-Sharpness/index.html`.
  Scope: All five require `1 < 2^w` (`w >= 1`); `noInit_breaks_s4` targets
  the proof-free variant; `noRange_breaks_s6` starts from an initial `c = 0`
  credential.

Composed VOLE rate limit (joint game):
: Theorem: `MoleSpec.Composed.e2e_rate_limit_u16_vole`.
  Module: `lean/MoleSpec/Composed/Discharge.lean`.
  Book: `Three-Layer-Composition/index.html`.
  Scope: Proved in `jointGame`; requires `Fixes` flags `zeroDefault`,
  `oneUpdate`, and `spendNonce`, plus `OriginBound` (`origin = true` or
  injective `keyOf`) and `PolicyHonest`, includes `+ corruptPresentedTopUp`
  (capped per presentation, not cumulatively, by `maxAllowedTopUp`), and leaves
  `auth.ufAdv` abstract.

Composed VOLE-ACT revocation (separate game):
: Theorem: `MoleSpec.Composed.e2e_S6_voleAct`.
  Module: `lean/MoleSpec/Composed/Discharge.lean`.
  Book: `Three-Layer-Composition/index.html`.
  Scope: Proved in a separate honest-issuance `revGame` (not composed with
  `jointGame`), with atomic adversary-chosen refunds, no raw issuance, no
  `Fixes` hypotheses, and abstract `auth.ufAdv`; evaluated against the final
  honest `notes` log, excluding nullifier collisions with positive-balance
  honest notes (no birthday term).

# IANA Considerations

This document has no IANA actions.


--- back

# Acknowledgments
{:numbered="false"}

The use of `Keccak-p[800,12]` in this application was proposed by Bas Westerbaan.

# Changelog
{:numbered="false"}

draft-authors-mole-vole-act-00

* Initial version.
