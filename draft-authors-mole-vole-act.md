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
  PROTOCOLS: I-D.draft-jms-mole-protocols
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

1. the Client uploads about 7.3 KB during initial issuance (under
   FAEST-EM-128f); and

1. the Client uploads about 17.8 KB during a spend (under FAEST-EM-128f).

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

- `x XOR y`: Bitwise exclusive-OR of equal-length byte strings `x` and `y`
  (equivalently, addition in `F_256^k`).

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

- `<t>_L`: The `L`-byte little-endian encoding of a non-negative integer
  `t < 2^(8*L)` as an element of `F_256^L` (equivalently `F_2^(8*L)`). When
  viewed as an `8*L`-bit vector, bits are ordered least-significant bit first:
  for `i in [8*L]`, bit `i` is `((<t>_L)[floor(i/8)] >> (i mod 8)) & 1`, so
  that `t = sum_{i=0}^{8*L - 1} t_i * 2^i`.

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

   The proof `pf_spend` is bound to a 32-byte spend context `ctx_spend` agreed
   upon out of band. Finally, the Client sends `nf, d, c', pf_spend` to the
   Issuer.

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

We write `s := UOV.DerivePreimage(td, t)` to denote deriving a preimage `s` in
`F_q^n` of target `t` in `F_q^m` under `P` (i.e., `P(s) = t`), or `INVALID` if
no preimage is found within `256` attempts. Field operations over `F_256` use
the polynomial basis specified in {{UOV}}, Section 2. Let
`td = (seed_sk, O, {P_i^{(1)}, S_i}_{i in [m]})` be the expanded trapdoor
returned by `UOV.ExpandSK(csk)` ({{UOV}}, Figure 2), and let `v_len = n - m`.
`UOV.DerivePreimage(td, t)` follows `UOV.Sign` ({{UOV}}, Figure 2) directly on
caller-supplied target `t`, deriving each candidate vinegar vector
deterministically via `SHAKE256` {{FIPS202}} with domain separation string
`"pqov-derive-preimage"`:

~~~~pseudocode
UOV.DerivePreimage(td, t):
  Input:
    - td: expanded secret key (seed_sk, O, {P_i^{(1)}, S_i})
    - t: target vector, in F_q^m
  Output:
    - s: preimage in F_q^n, or INVALID

  Steps:
    1.  for ctr in [256]:
    2.    v := SHAKE256(t || seed_sk || "pqov-derive-preimage" || <ctr>_1)
               truncated to v_len bytes
    3.    A := 0^{m x m}
    4.    for i in [m]:
    5.      A[i] := v^T * S_i
    6.    if A is invertible:
    7.      y := 0^m
    8.      for i in [m]:
    9.        y[i] := v^T * P_i^{(1)} * v
    10.     solve A * x = t - y for x in F_q^m
    11.     s := (v + O * x) || x
    12.     return s
    13. return INVALID
~~~~

In step 5, `A[i]` denotes the `i`-th row of `A`; in step 10, subtraction in
`F_256` is bitwise XOR. Because `seed_sk` is secret and uniform (modeling
`SHAKE256` as a PRF), each candidate vinegar vector `v` is pseudorandom for any
target `t`, including adversarially chosen targets. For an honestly generated
key and a uniform nonzero `v`, `A` is singular with probability
`1 - prod_{k=1}^{45}(1 - 256^{-k}) < 2^{-7.99}` (about `1/255`), so returning
`INVALID` after `256` attempts occurs with probability `< 2^{-2045}`
(accounting for the `2^{-592}` probability that `v = 0`). Implementations MUST
execute all `F_256` operations in steps 4-11 (`v^T * S_i`, `v^T * P_i^{(1)} *
v`, the invertibility check, Gaussian elimination on `A`, and `O * x`) in
constant time with respect to `seed_sk`, `O`, `S_i`, `P_i^{(1)}`, and `v`
(branching only on whether `A` is singular in step 6, which is public rejection
sampling).

> NOTE The domain separation label `"pqov-derive-preimage"` matches the `pqov`
> patch used in `vole-mole` and should be coordinated with the {{UOV}} authors
> before wire formats are frozen.

A key pair used with `UOV.DerivePreimage()` MUST be single-purpose and MUST NOT
be shared across `UOV.Sign()`, VOLE-IHAT, or VOLE-ACT. A preimage of
`Hash(mu || salt)` is immediately a valid `UOV.Sign()` signature on `mu`, and
sharing a key across VOLE-IHAT and VOLE-ACT exposes a second preimage oracle
under the same trapdoor, invalidating each protocol's single-protocol
`OneMore-UOV` reduction. The `"pqov-derive-preimage"` label additionally
prevents sharing a vinegar vector across `UOV.Sign()` and
`UOV.DerivePreimage()` on distinct targets, which would leak an oil vector.

The compact public key `cpk` (`45.5 KiB`, `46,591` bytes for uov-Ip; see
{{UOV}}, Table 4) is the canonical wire representation of a public key, and
implementations retain `cpk` alongside the expanded map `P` (including in
`KeyGen()`) so that `PKDigest(P)` is always directly computable. We write
`PKDigest(P)` to denote the 32-byte SHAKE256 {{FIPS202}} digest of `cpk`, i.e.,
`SHAKE256(cpk)` truncated to 32 bytes. `PKDigest(P)` is used to bind a public
key to a proof.

> NOTE The choice of `SHAKE256()` is for consistency with {{UOV}} (uov-Ip),
> rather than Level-1 {{FAEST}} (which uses `SHAKE128()`).

We consider UOV parameters over `F_256`. That is, for the remainder of this
document, we let `q = 256`.

We write `pf := VOLEitH.Prove(R, X, W, msg)` to denote proving knowledge of a
witness `W` for which the pair `(X, W)` is in the relation `R`, where `X` is the
instance, using the VOLE-in-the-Head proof system defined in {{FAEST}}. We write
`v := VOLEitH.Verify(R, X, pf, msg)` to denote verification of `pf` under the
same relation and instance, where the output `v` is a bit. The message `msg` is
a byte string agreed upon by the prover and verifier out-of-band. This parameter
is optional: if unspecified, it is implicitly defined to be the empty string.

In addition to its constraints, each relation `R` specifies a 7-byte domain
separation tag `R.DST` and an unambiguous encoding `R.encodeInstance(X)` of the
instance as a byte string. Internally, the prover derives the Fiat-Shamir
binding digest from `R.encodeInstance(X)`, `msg`, and `R.DST` (analogous to
how `mu` binds the public key and message in Figure 8.2 of {{FAEST}}), so the
verifier must agree on all three values to accept. Every relation in this
document and in VOLE-IHAT fixes both the length of `R.DST` (`7` bytes) and the
length of `msg` (`0` bytes when omitted, or `32` bytes), and makes
`R.encodeInstance(X)` unambiguously parseable (fixed-length, or self-delimited
by `<N>_4` in VOLE-IHAT), avoiding concatenation ambiguity across
`R.encodeInstance(X) || msg || R.DST`.

> TODO(cjpatton) Define mu := H_2^0(R.encodeInstance(X) || msg || R.DST) and
> how it's used in VOLEitH (Figure 8.2, Line 1 of {{FAEST}}).

Relations are specified in the style of {{Section 3.4 of SIGMA}} as a sequence
of constraints. Each constraint is an equation of the instance and witness
variables. Unlike {{SIGMA}}, these equations need not be linear: each side of
the equation is a polynomial of arbitrary degree. However, because the degree
of the polynomial influences the size of the proof, the relation must be
designed to balance the size of the witness with the degree of the constraints.

Each witness variable is a vector over either `F_2` or `F_q`. A variable in
`F_q^k` is committed as `8*k` bit variables `w_0, ..., w_{8*k - 1}`, and the
relation can use either these bits or the elements of `F_q` they encode. In
{{FAEST}} (v3), the KOS VOLE consistency check operates over the extension
field `F_{2^lambda}` and does not enforce that committed witness values lie in
`F_2`; every relation MUST therefore include explicit binary witness
constraints `w_i * (w_i + 1) = 0` for every committed witness bit `w_i` not
already fixed to a constant in `F_2`. These binary constraints are omitted from
the relation listings below for brevity.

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

A global constant `VERSION` in `F_q` is defined. Its value SHALL be `1` (bumped
from `0` in earlier `vole-mole` prototypes due to the wire-breaking transcript
bindings and commitment changes below). This constant is used for domain
separation and is meant to be kept in sync with revisions to this document. The
overall 7-byte template for domain separation is as follows: the first four
bytes are an ASCII protocol identifier (`"rata"`); the fifth byte is the raw
document version (`VERSION`, i.e., `0x01`); the sixth byte is an ASCII usage
indicator (`"c"` for commit, `"t"` for tag, `"i"` for the issuance relation,
`"p"` for the spend relation); and the seventh byte is an ASCII index digit.

The rest of this section is organized as follows: {{parameters}} specifies the
protocol parameters, commitment, and tagging functions; {{key-generation}}
specifies Issuer key generation; {{issuance}} specifies initial token issuance;
and {{spending}} specifies token spending.

## Parameters {#parameters}

VOLE-ACT uses the uov-Ip parameter set (NIST Level 1) from {{UOV}} and
`Keccak-p[800,12]` {{FIPS202}}. Its parameters are listed in
{{vole-act-parameters}}:

- `L`: The credit length in bytes. It determines the largest credit value or
  refund a token can carry, i.e., `t, x` in `[2^(8*L)]`. (Note that {{EC-ACT}}
  uses `L` to denote the balance width in bits rather than bytes; here `L = 8`
  corresponds to 64-bit credit values.)

- `nf_len`: The nullifier length in bytes.

- `ctx_len`: The issuance context length in bytes.

- `r_len`: The commitment opening length in bytes.

- `n, m`: The UOV signature and target lengths, in bytes (elements of `F_q`).
  The Issuer's public key is a map `P: F_q^n -> F_q^m`.

| Parameter                         | Value                   |
|:----------------------------------|:------------------------|
| `L` credit length                 | `8`                     |
| `nf_len` nullifier length         | `32`                    |
| `ctx_len` context length          | `16`                    |
| `r_len` commitment opening length | `24`                    |
| `n` UOV signature length          | `119` ({{UOV}}, uov-Ip) |
| `m` UOV target length             | `45` ({{UOV}}, uov-Ip)  |
{: #vole-act-parameters title="VOLE-ACT Parameters" }

> TODO Expand `Com()` and `Tag()` into sets of polynomial constraints for the
> issuance ({{issuance}}) and spend ({{spending}}) relations. An optimization
> that will be important for practice is to commit intermediate states of the
> Keccak evaluation to the witness. We need to define precisely how this works.

### Commitment {#commitment}

Function `Com()` commits the Client to a nullifier, the issuance context, and a
credit value using `Keccak-p[800,12]` with truncated permutation feed-forward
(analogous to Davies-Meyer):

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
    1. state := "rata" || VERSION || "c0" || r || 0^1 ||
                ctx_iss || <t>_L || nf || 0^12
    2. c := (KP800(state) XOR state)[0..32]
    3. return c
~~~~

For the fixed parameters above (`r_len = 24`, `ctx_len = 16`, `L = 8`,
`nf_len = 32`), `state` is `100` bytes: `DST (7) || r (24) || 0^1 (1) ||
ctx_iss (16) || <t>_8 (8) || nf (32) || 0^12 (12)`, with `0^1` aligning
`ctx_iss` at byte `32` and `0^12` padding to `100` bytes.
The commitment is designed to be computationally hiding, meaning that for a
random opening `r`, no efficient attacker can distinguish commitments to
different values, and computationally binding, meaning that no efficient
attacker can open a commitment to two distinct values.

### Tag {#tag}

Function `Tag()` binds a commitment to a refund and returns a UOV target using
`Keccak-p[800,12]` with truncated permutation feed-forward:

~~~~pseudocode
Tag(c, x):
  Input:
    - c: commitment, in F_q^32
    - x: refund, in [2^(8*L)]
  Output:
    - y: UOV target, in F_q^m

  Steps:
    1. state := "rata" || VERSION || "t0" || 0^25 ||
                c || <x>_L || 0^28
    2. y := (KP800(state) XOR state)[0..m]
    3. return y
~~~~

For `L = 8`, `state` is `100` bytes:
`DST (7) || 0^25 (25) || c (32) || <x>_8 (8) || 0^28 (28)`.

The Issuer signs `Tag(c, x)` with its UOV trapdoor, so a single signature binds
both the contents committed by `c` and the refund `x`. The refund is an input to
`Tag` rather than `Com`, which lets the Issuer add credits at signing time
without the Client re-committing.

## Issuer Key Generation {#key-generation}

Each Issuer generates its public and secret key pair using the procedure below.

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

## Initial Issuance {#issuance}

Issuance mints a fresh token carrying an initial credit balance `T_init in
[1..2^(8*L)]` and bound to the issuance context `ctx_iss`, both agreed between
the Client and Issuer. The Client commits to its nullifier `nf`, the context,
and the credit balance `t = T_init`, and sends the commitment `c` to the Issuer.
It also sends along a zero-knowledge proof of the following relation:

~~~
Relation IssueRelation(P, c, T_init, ctx_iss):
  Instance:
    - P: Issuer public key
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
The encoding of the instance is defined as `PKDigest(P) || c || <T_init>_L ||
ctx_iss`. Prepending `PKDigest(P)` adds zero proof bytes and binds the issuance
proof to the intended Issuer, preventing cross-issuer proof transferability.

### Issue Request

To request a VOLE-ACT token from the Issuer, the Client runs the following
procedure using the Issuer's public key.

~~~~pseudocode
IssueRequest(P, T_init, ctx_iss):
  Input:
    - P: Issuer public key
    - T_init: initial credit balance, in [1..2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - (pending_token, request): Client state and issuance request, or INVALID

  Steps:
    1. if T_init not in [1..2^(8*L)]: return INVALID
    2. nf <- F_q^nf_len
    3. r  <- F_q^r_len
    4. c  := Com(nf, ctx_iss, T_init, r)
    5. pf_iss := VOLEitH.Prove(
         IssueRelation,            // relation
         (P, c, T_init, ctx_iss),  // instance
         (nf, r),                  // witness
       )
    6. request := (c, pf_iss)
    7. pending_token := (nf, r, T_init, c)
    8. return (pending_token, request)
~~~~

### Issue Response

To issue a token, the Issuer runs the following procedure on its public key,
the trapdoor for its public key, the request, and the agreed initial credit
balance.

~~~~pseudocode
IssueResponse(P, td, request, T_init, ctx_iss):
  Input:
    - P: Issuer public key
    - td: Issuer secret key
    - request: issuance request
    - T_init: initial credit balance, in [1..2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len

  Output:
    - s: Issuer signature, in F_q^n, or INVALID

  Steps:
    1. if T_init not in [1..2^(8*L)]: return INVALID
    2. (c, pf_iss) := request  // commitment, issuance proof
    3. v := VOLEitH.Verify(
         IssueRelation,            // relation
         (P, c, T_init, ctx_iss),  // instance
         pf_iss,
       )
    4. if v = 0: return INVALID
    5. s := UOV.DerivePreimage(td, Tag(c, 0))
    6. if s = INVALID: return INVALID
    7. return s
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

The Client and Issuer also agree out of band on a 32-byte spend context
`ctx_spend` in `F_q^32` (in MOLE, `SHA-256` of the encoded spend challenge;
see {{PROTOCOLS}}). Passing `ctx_spend` as the `msg` input to `VOLEitH.Prove()`
and `VOLEitH.Verify()` adds zero proof bytes; its fixed 32-byte length
(alongside fixed-length `SpendRelation` instance encoding and 7-byte `R.DST`)
avoids concatenation ambiguity ({{preliminaries}}). The resulting binding
covers only what `ctx_spend` commits to: under a policy-scoped challenge with
an empty `request_context` ({{PROTOCOLS}}), a spend remains a single-use bearer
proof within that policy, whereas a request-bound challenge ties the spend to
the specific request.

The witness for the spend proof is the current state, the signature that
certifies it, the updated state, and the carry bits for credit conservation
(`2*L` additional witness bytes). The relation checks that the current state
was certified by the Issuer (V1), that `c'` commits to the updated state (V2),
and that credits are conserved over the integers (V3), with all committed
witness bits in `F_2` ({{preliminaries}}), which guarantees that
`t, x, t' in [2^(8*L)]` (V4):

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
    - k1: carry bits for t + x, (k1_1, ..., k1_{8*L}) in F_2^(8*L)
    - k2: carry bits for t' + d, (k2_1, ..., k2_{8*L}) in F_2^(8*L)

  Where:
    - t_i, x_i, t'_i, d_i in F_2 are bit i of <t>_L, <x>_L, <t'>_L, <d>_L
      for i in [8*L]
    - k1_0 = 0, k2_0 = 0
    - s1_i = t_i + x_i + k1_i, s2_i = t'_i + d_i + k2_i   for i in [8*L]
    - s1_{8*L} = k1_{8*L}, s2_{8*L} = k2_{8*L}

  Constraints:
    - P(s) = Tag(Com(nf, ctx_iss, t, r), x)  // V1: current state was certified
    - c' = Com(nf', ctx_iss, t', r')         // V2: c' commits to updated state
    - k1_{i+1} = t_i * x_i + t_i * k1_i + x_i * k1_i   for i in [8*L]  // V3
    - k2_{i+1} = t'_i * d_i + t'_i * k2_i + d_i * k2_i for i in [8*L]  // V3
    - s1_i = s2_i                            for i in [8*L + 1]        // V3
~~~

Each credit value in the witness is the bit vector `<t>_L` (resp. `<x>_L`,
`<t'>_L`), i.e., the `8*L` LSB-first bits of its encoding ({{conventions}}),
which together with `d in [2^(8*L)]` establishes `t, x, t', d in [2^(8*L)]`
(V4). V3 enforces exact integer equality `t + x = t' + d` using two
`(8*L + 1)`-bit ripple-carry adders: for two `8*L`-bit addends `a, b` with
`k_0 = 0`, the majority constraints `k_{i+1} = a_i * b_i + a_i * k_i + b_i *
k_i` and sum bits `s_i = a_i + b_i + k_i` (`i in [8*L]`), `s_{8*L} = k_{8*L}`
compute the exact `(8*L + 1)`-bit integer sum `a + b`. Checking `s1_i = s2_i`
for all `8*L + 1` bits, including the carry-out bit `k1_{8*L} = k2_{8*L}`,
prevents wraparound credit forgery: omitting bit `8*L` checks conservation only
modulo `2^(8*L)`.

Note that the same `ctx_iss` appears in V1 and V2, so the updated token is
necessarily bound to the context the token was issued under.

Let `"rata" || VERSION || "p0"` be the domain separation tag for this relation.
The encoding of the instance is defined as `PKDigest(P) || nf || <d>_L || c' ||
ctx_iss`.

### Spend Request

To spend `d` credits from a token under spend context `ctx_spend`, the Client
runs the following procedure using the Issuer's public key.

~~~~pseudocode
SpendRequest(P, token, d, ctx_iss, ctx_spend):
  Input:
    - P: Issuer public key
    - token: the token to spend
    - d: credits to spend, in [2^(8*L)]
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_spend: spend context, in F_q^32

  Output:
    - (pending_spend, request): Client state and spend request, or INVALID

  Steps:
    1.  if d not in [2^(8*L)]: return INVALID
    2.  (nf, t, r, x, s) := token
    3.  if P(s) != Tag(Com(nf, ctx_iss, t, r), x):
          return INVALID              // not issued by P for ctx_iss
    4.  if d > t + x: return INVALID  // insufficient balance (exact integer)
    5.  t'  := t + x - d              // credit of the updated state (exact)
    6.  if t' >= 2^(8*L): return INVALID  // change overflows
    7.  nf' <- F_q^nf_len             // nullifier of the updated state
    8.  r'  <- F_q^r_len              // opening of the updated state
    9.  c'  := Com(nf', ctx_iss, t', r')
    10. compute ripple-carry vectors k1, k2 in F_2^(8*L) for t + x and t' + d
    11. pf_spend := VOLEitH.Prove(
          SpendRelation,                      // relation
          (P, nf, d, c', ctx_iss),            // instance
          (t, r, x, s, nf', t', r', k1, k2),  // witness
          ctx_spend,                          // message
        )
    12. request := (nf, d, c', pf_spend)
    13. pending_spend := (nf', t', r', c')
    14. return (pending_spend, request)
~~~~

Steps 4 and 5 MUST be evaluated using exact (widening) integer arithmetic
rather than `8*L`-bit modular arithmetic: because `t` and `x` each range up to
`2^(8*L) - 1`, their sum `t + x` can reach `2^(8*L + 1) - 2`, which overflows
an `8*L`-bit unsigned integer.

### Spend Response

To process a spend, the Issuer runs the following procedure on its public key,
the trapdoor for its public key, the request, the issuance context and spend
context it expects, and the refund `x'` it grants.

~~~~pseudocode
SpendResponse(P, td, request, ctx_iss, ctx_spend, x'):
  Input:
    - P: Issuer public key
    - td: Issuer secret key
    - request: spend request
    - ctx_iss: issuance context, in F_q^ctx_len
    - ctx_spend: spend context, in F_q^32
    - x': granted refund, in [2^(8*L)]

  Output:
    - (response, nf, d): spend response, spent nullifier in F_q^nf_len,
      and credits spent in [2^(8*L)], or INVALID

  Steps:
    1. (nf, d, c', pf_spend) := request
    2. if d not in [2^(8*L)]: return INVALID
    3. if x' not in [2^(8*L)]: return INVALID
    4. v := VOLEitH.Verify(
         SpendRelation,            // relation
         (P, nf, d, c', ctx_iss),  // instance
         pf_spend,
         ctx_spend,                // message
       )
    5. if v = 0: return INVALID
    6. s' := UOV.DerivePreimage(td, Tag(c', x'))
    7. if s' = INVALID: return INVALID
    8. response := (x', s')
    9. return (response, nf, d)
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

Deployments MUST additionally enforce a balance-independent refund cap `X_max`
in `FinalizeSpend()` before accepting `x'`; see {{refund-overflow}}.

# Security Considerations {#security}

## Public Verifiability and Privacy {#public-verifiability-and-privacy}

Unlike {{EC-ACT}}, where verifying a spend requires the Issuer's secret key,
VOLE-ACT spend proofs are publicly verifiable given only the Issuer's public
key `P`. An Issuer holding `td` can still simulate valid spend transcripts by
minting and spending tokens itself, so VOLE-ACT does not remove deniability
against the Issuer; what is lost relative to keyed-verification {{EC-ACT}} is
non-transferability: any party holding `P` can verify to a third party that
either the Issuer or a holder of a valid token under `P` produced the spend
for `(nf, d, c', ctx_iss)` under `ctx_spend`. Deployments that rely on
keyed-verification non-transferability MUST account for this difference.

VOLE-ACT also trades unconditional privacy for post-quantum unforgeability.
Under idealized randomness, {{EC-ACT}} achieves information-theoretic
unlinkability against even a computationally unbounded adversary. By contrast,
VOLE-ACT relies on the computational hiding of `Com()` and the computational
zero-knowledge of NIST Level-1 {{FAEST}} (`lambda = 128`). Under Level-1 FAEST,
Grover search over the 128-bit prover BAVC root seed caps the quantum privacy
of a recorded proof at roughly `2^64` evaluations, and a future cryptanalytic
break of `Keccak-p[800,12]` or of the symmetric primitives underlying Level-1
VOLEitH could retroactively link recorded transcripts.

## Refund Overflow and Balance Probing {#refund-overflow}

Because `SpendRequest()` rejects a spend when the updated balance
`t' = t + x - d` reaches or exceeds `2^(8*L)`, a malicious Issuer can probe a
Client's hidden balance `t'` via an oversized refund: after a spend producing
committed credit `t'`, returning `x' = 2^(8*L) - B` causes a subsequent spend
with `d = 0` to fail `t' + x' >= 2^(8*L)` if and only if `t' >= B`. (Note
that an Issuer can already probe `t + x >= B` directly by challenging for a
spend of `d = B`.)

Deployments MUST enforce a balance-independent policy cap `X_max` on refunds
such that `T_max + X_max < 2^(8*L)` (where `T_max` is the policy maximum
balance; with `L = 8`, practical caps sit far below `2^64`), and Clients MUST
reject `x' > X_max` in `FinalizeSpend()` without inspecting `t'`. A future
revision can also eliminate the overflow failure condition by changing
`SpendRelation` to support saturating change
`t' = min(t + x - d, 2^(8*L) - 1)`.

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

Both `Com()` and `Tag()` apply truncated permutation feed-forward (analogous to
Davies-Meyer), outputting `(KP800(state) XOR state)[0..out_len]` rather than
`KP800(state)[0..out_len]`. Because XORing the degree-1 input `state` into the
permutation output is linear over `F_2`, feed-forward adds zero witness bits,
zero multiplication constraints, and zero proof bytes in the QuickSilver
polynomial-check subprotocol of {{FAEST}}, while removing direct `KP800^{-1}`
inversion from a fixed output.

In the ideal-permutation model, truncated feed-forward gives preimage
resistance governed by the output width: `2^256` classical or `2^128` quantum
(Grover) evaluations for `Com()` (`32` bytes), and `2^360` classical or `2^180`
quantum evaluations for `Tag()` (`m = 45` bytes). Generic collision bounds are
`2^128` classical or `2^85.3` quantum (BHT, assuming `O(2^85.3)` QRAM, matching
NIST Level 1) for `Com()`, and `2^180` classical or `2^120` quantum (BHT) for
`Tag()`. Finding a pre-issuance `Com()` collision with `t > T_init` lets an
attacker obtain a signature on `T_init` and spend under `t`, inflating credits
without inverting UOV.

Ideal-permutation preimage and collision bounds do not imply generic
random-oracle indifferentiability up to the output length: indifferentiability
of truncated feed-forward still depends on the fixed constant bits `B` in
`state` (`B = 160` bits in `VOLE-ACT` `Com()`, rising to `288` bits for a fixed
16-byte `ctx_iss`; the margin is tighter in VOLE-IHAT where `B = 96`). In
addition, single-call truncated feed-forward over 12-round `Keccak-p[800,12]`
does not automatically inherit the sponge security analysis of {{MiniSHAKE}} --
for example, 12-round zero-sum distinguishers on `Keccak-p[800,12]` survive
linear XOR feed-forward -- and requires dedicated cryptanalysis.

With `r_len = 24` bytes (`192` bits), exhaustive search over `r` to test
whether an observed commitment matches a known `(nf, ctx_iss, t)` takes `2^192`
classical or `2^96` quantum (Grover) evaluations of `Com()`, and each honest
token's fresh uniform nullifier `nf` salts `Com()` uniquely, preventing
cross-token multi-target speedup. Under Level-1 {{FAEST}} (`lambda = 128`),
however, Grover search over the 128-bit prover BAVC root seed already caps
recorded-proof quantum privacy at roughly `2^64` evaluations
({{public-verifiability-and-privacy}}); `r_len = 24` therefore hardens
standalone commitments and future-proofs the commitment layout for Level-3
VOLEitH (`lambda = 192`) rather than yielding `2^96` end-to-end quantum privacy
under Level-1 FAEST.

> NOTE In {{FAEST}} (FAEST v3), the consistency-check (CRT) witness-reuse
> optimization requires `128` bits of secret entropy at witness offset `0`
> (note that `SpendRelation` currently lists `t` before `r`, so witness reuse
> would require placing `r` first or using separate CRT rows, which add `256`
> bytes per proof). When the normative VOLEitH instantiation section is
> specified, it must fix one choice for wire interoperability rather than
> leaving witness reuse optional.

## Proof status {#proof-status}

Modeling `Com()` and `Tag()` as random oracles, a proof of unlinkability
reduces to the zero-knowledge property of VOLEitH and the hiding property of
`Com()`, and a proof of credit soundness (one-more-unforgeability) reduces to
straight-line witness-extractability of VOLEitH, collision resistance of
`Com()` and `Tag()`, and the random-target one-more-UOV assumption
({{PoMFRIT}}, Definition 8). Because the Issuer-chosen refund `x'` enters the
input of the random oracle `Tag(c', x')` rather than modifying its output, the
reduction can program `Tag(c', x')` lazily to a fresh `OneMore-UOV` challenge
target `t[i]` after `x'` is chosen, without guessing `x'`. This document does
not include full written reductions.

> NOTE Avoiding the stronger one-more-UOV assumption in favor of standard UOV
> ({{UOV}}, Definition 2) remains an open design choice. Both VOLE-ACT and
> VOLE-IHAT can reduce to standard UOV by signing via `salt-UOV` ({{UOV}},
> Appendix A): sampling a fresh random vinegar vector `v` per issuance or spend
> and resampling an Issuer-chosen random `salt` until the linear system is
> solvable, rather than retrying a deterministic counter on a fixed target.
> The cost is asymmetric: in VOLE-ACT, `salt` fits in the spare zero bytes of
> `Tag()`, requiring zero extra `Keccak-p[800,12]` evaluations and adding only
> the salt bytes to the spend witness, whereas VOLE-IHAT has no `Tag()` and
> would require an additional `Keccak-p[800,12]` evaluation in the redemption
> circuit.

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
