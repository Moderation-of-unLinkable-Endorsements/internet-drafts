import VersoManual
import MoleSpec.Endorsement
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.MintPresent
open scoped NNReal
open MoleSpec
open MoleSpec.Endorsement

#doc (Manual) "Endorsements" =>
%%%
tag := "endorsement"
shortTitle := "Endorsements"
%%%

An Endorsement is how an Anchor vouches for a Client without learning which Moderator the Client
will later visit, and without letting the Moderator learn which Anchor vouched. The Client obtains
one Endorsement per grant in a shared issuance epoch, then presents it to Moderators in zero
knowledge to request Credentials.

This chapter presents {module}`MoleSpec.Endorsement`: the salted, proof-free, late-binding variant
of VOLE-IHAT (token type `0x7014`), its security and privacy theorems, the primitive-level
discharges that back them, and the counterexamples showing why each bound input is needed.

{endorsementFlowFigure}

:::callout (kind := "scope") (title := "Which variant of VOLE-IHAT is formalized")
The model follows the late-binding presentation interface of the Endorsement Protocol
(`draft-authors-mole-anchor-protocol`, `{#vole-ihat}` and `{#presentation-creation}`) together
with the salted-signature option discussed in VOLE-IHAT (`draft-authors-mole-vole-ihat`,
`{#security}`). It commits only to a per-Endorsement key and `issuance_context`, sends *no
issuance proof*, and lets the Anchor sample a fresh signing salt. It does _not_ transcribe the
older fixed-context `IssueRelation` in `draft-authors-mole-vole-ihat` (whose early-binding
100-octet commitment layout is recorded separately in {name}`IhatParams.draft_commitment_state`)
or the proof-bearing 6,909-octet `blinded_request` and unsalted 119-octet `encoded_response`
currently shown in `{#vole-ihat-request}` and `{#vole-ihat-response}` of
`draft-authors-mole-anchor-protocol`.
:::

::::scroll
:::table +header (align := left)
*
  * Property
  * Draft section
  * Main Lean result
  * Bound
*
  * Proof-free salted issuance & bridge
  * Anchor `{#vole-ihat}`, VOLE-IHAT `{#security}`
  * {name}`IhatScheme.issueReq_eval`, {name}`IhatScheme.issueResp`,
    {name}`IhatScheme.redeemReq_eq`, {name}`bindingTrace_scheme_advantage_le`,
    {name}`realView_scheme_advantage_le`
  * {badge "proved"}[exact / +later]
*
  * S1: zero-grant unforgeability
  * Anchor `{#presentation-verification}`
  * {name}`S1`
  * {badge "proved"}[≤ OMUF]
*
  * S2: bounded multishow
  * Anchor `{#presentation-creation}`, `{#presentation-verification}`
  * {name}`S2`, {name}`ihatOneMoreAdv_le`
  * {badge "proved"}[≤ OMUF]
*
  * S3a / S3b / joint: request & origin binding
  * Moderator `Issuance`, VOLE-IHAT `{#redemption}`
  * {name}`S3a`, {name}`S3b`, {name}`S3_joint`, {name}`malleability_discharge`
  * {badge "proved"}[≤ mal + CR]
*
  * `P_GRANT`, `P_CROSS`, `P_MULTI`
  * Anchor `{#privacy-considerations}`, Arch. `{#privacy-properties}`
  * {name}`P_GRANT`, {name}`P_CROSS`, {name}`P_MULTI`, {name}`ihatSimAdv_le`
  * {badge "proved"}[≤ 2 · sim]
*
  * H1: endorsement key secrecy
  * Anchor `{#privacy-considerations}`
  * {name}`H1`, {name}`H1_discharge`
  * {badge "proved"}[≤ 1/|Nf| + sim]
*
  * Adaptive `S1`/`S2` (all `m : M`)
  * Anchor `{#presentation-verification}`, `{#vole-ihat-finalization}`
  * {name}`adaptive_S1_le`, {name}`adaptive_S1S2_le`, {name}`adaptive_S1S2_discharge`
  * {badge "proved"}[≤ OMUF (1× in M)]
*
  * Adaptive `S3`, unlinkability, `H1`
  * Anchor `{#privacy-considerations}`, VOLE-IHAT `{#redemption}`
  * {name}`adaptive_S3_le`, {name}`adaptive_unlinkability`, {name}`adaptive_H1`
  * {badge "assumed"}[named interactive]
*
  * Necessity of bound inputs
  * Anchor `{#security-considerations}`, VOLE-IHAT `{#security}`
  * {name}`unboundDigest_S3a_prob_one`, {name}`fixedCtxRed_planAdv_ge`,
    {name}`ctxFreeTag_breaks_S1`, {name}`ctxFreeTag_breaks_S2`
  * {badge "sharp"}[sharp]
:::
::::

# The salted, proof-free scheme
%%%
tag := "endorsement-scheme"
%%%

The underlying commit-and-prove template comes from `cslib-frontier`'s
{name}`commitProveIHAT`, parameterized by a carrier bundle {name}`IhatCarriers` and a
configuration {name}`IhatConfig`. {name}`IhatScheme` specializes that template to proof-free
issuance and packages each Anchor signature as a salt paired with a signature body.

{docstring MoleSpec.Endorsement.IhatScheme}

::::scroll
:::table +header (align := left)
*
  * Field group
  * Projections
  * Role in the model
*
  * Proof-free issuance
  * {name IhatScheme.cfg}`cfg`, {name IhatScheme.proofFree}`proofFree`,
    {name IhatScheme.emptyProof}`emptyProof`, {name IhatScheme.acceptIssue}`acceptIssue`
  * Sets `proofFreeIssue = true`, makes `IssueProof` a subsingleton (so `req.proof` cannot leak
    `(nfKey, r)` to a malicious Anchor), and forces the issuance verifier to accept every request.
*
  * Salted response layout
  * {name IhatScheme.Salt}`Salt`, {name IhatScheme.Body}`Body`, {name IhatScheme.pack}`pack`
  * Identifies `C.Sig` with `Salt × Body`, so the Anchor's response carries the salt alongside the
    signature body.
*
  * Salt sampling & signing
  * {name IhatScheme.saltGen}`saltGen`, {name IhatScheme.saltUniform}`saltUniform`,
    {name IhatScheme.signBody}`signBody`, {name IhatScheme.verifyBody}`verifyBody`,
    {name IhatScheme.sign_eq}`sign_eq`, {name IhatScheme.verify_eq}`verify_eq`
  * Draws a fresh uniform salt from a finite space of size at least 2 on every call to `sign` (as
    `ProbComp.eval` equalities), and passes that salt to `verifyBody`.
:::
::::

Because {name IhatScheme.emptyProof}`emptyProof` collapses `C.IssueProof` to at most one value,
{name}`IhatScheme.issueReq_eval` shows that `S.scheme.issueReq` outputs a fixed proof `pf₀`
(inhabited whenever `C.Context` is nonempty, via {name}`IhatScheme.issueProof_nonempty`; for
`S : IhatPrivScheme C`, `S.issueProof_nonempty S.dummy.ctxIss` supplies `pf₀` even when `u = 0`)
without
consulting `issueProof.prove`. On the Anchor side, {name}`IhatScheme.issueResp` shows that the
response is distributed as a fresh salt plus a signature on the *unsalted* tag `tag(c, ctx_iss)`.
The Client never chooses the salt, and the Anchor never asks for a commitment opening.

{docstring MoleSpec.Endorsement.IhatScheme.issueReq_eval}

{docstring MoleSpec.Endorsement.IhatScheme.issueResp}

On the redemption side, `cslib-frontier`'s `commitProveIHAT.redeemReq` scans `anchorSet` with
`findLastMatchIdx?` to pick the *last* key that verifies the stored signature, whereas the
Endorsement Protocol (`{#vole-ihat-finalization}`) stores the issuing Anchor's public key `pk`
directly. {name}`IhatScheme.redeemReq_eq` proves the two agree under the inline per-signature
condition `hlast`, definitionally equal to {name}`IhatScheme.NoLaterVerifier` (no strictly later key
`j > i` also verifies that `(tag, sig)`). Universal {name}`IhatScheme.UniqueVerifier` is kept only
for optional corollaries: for VOLE-IHAT's `uov-Ip` parameters (`n = 119`, `m = 45`, `q = 2^8`,
`{#preliminaries}`), it fails whenever `|anchors| ≥ 2` and target `0` is in range (since
homogeneous quadratic maps send `s = 0 ↦ 0` under both keys), and for random key pairs matching two
keys is an underdetermined system of `2m = 90` quadratic equations in `n = 119` variables over
`F_256` with `256^29` expected solutions (though `n > 2m` alone does not guarantee solvability for
every target; Chevalley–Warning requires `n > 4m = 180`).

{docstring MoleSpec.Endorsement.IhatScheme.NoLaterVerifier}

{docstring MoleSpec.Endorsement.IhatScheme.UniqueVerifier}

{docstring MoleSpec.Endorsement.IhatScheme.redeemReq_eq}

:::callout (kind := "note") (title := "How the salt enters the security proofs")
In VOLE-IHAT `{#security}`, adding an Anchor-chosen salt turns raw UOV preimage inversion into a
salted hash-and-sign signature, avoiding the stronger one-more-UOV assumption. In this
specification, {name}`S1`, {name}`S2`, and {name}`ihatOneMoreAdv_le` assume existential
unforgeability of the packaged salted signature `cfg.mint.sig` as a single primitive; the
random-oracle bridge from raw UOV to `cfg.mint.sig` is not formalized here. Consequently, the
salt fields of {name}`IhatScheme` are exercised by {name}`IhatScheme.issueResp` and by the
signature-malleability ablation {name}`unboundSalt_response_malleable`, not by the positive
security theorems.
:::

Privacy and target-preimage reductions additionally require a uniform per-Endorsement nullifier
key and a fixed dummy commitment message (used once proofs are simulated).

{docstring MoleSpec.Endorsement.IhatPrivScheme}

Its two extra fields are {name IhatPrivScheme.uniformKeys}`uniformKeys` (a `ProbComp.eval`
equality stating that `cfg.nfKeyGen` is uniform on `C.NfKey`) and
{name IhatPrivScheme.dummy}`dummy`. Both the binding game and the batch privacy game
({name}`Plan.viewProgram` / {name}`viewProgram`) sample keys directly from `S.cfg.nfKeyGen` (via
`OracleComp.replicateFin` for `u` slots), bridged to the uniform distribution on
`Fin u → C.NfKey` by {name}`IhatPrivScheme.eval_replicateFin_nfKeyGen` during the hiding hop and
collision bound.

## Policy and late-bound inputs
%%%
tag := "endorsement-binding-inputs"
%%%

At redemption time, a Client picks a published {name}`EndorsementPolicy` (from
{ref "configuration"}[Moderator configuration]) and two values derived by the Moderator Protocol's
`Issuance` section:

* *Anchor Set* ({name}`EndorsementPolicy.anchorSet`): an ordered, non-empty, duplicate-free list
  of Anchor public keys. Order matters because both parties feed the exact list into the proof
  statement; the Client proves membership without revealing which index issued its Endorsement.
* *Presentation limit* (`presentation_limit`, written $`L`): an integer satisfying
  $`1 \le L \le 65535` ({name}`EndorsementPolicy.WellFormed`). Each presentation chooses a private
  `show_index` with $`0 \le \text{show\_index} < L`.
* *Redemption context* (`redemption_context`, written `ctx_red`): a 16-octet truncated SHA-256
  digest of the canonical `moderator_origin`, computed by `DeriveRedemptionContext` with label
  `"MOLE-Endorsement-Redemption-Context-v1"`.
* *Challenge digest* (`challenge_digest`): a 32-octet SHA-256 digest of `redemption_context` and
  the exact length-delimited `IssuanceRequest` bytes (before base64url encoding, never
  reserialized JSON), computed by `DeriveChallengeDigest` with label
  `"MOLE-Redemption-Issuance-v1"`.

{name}`Binding` abstracts these two hash functions as {name Binding.red}`red` and
{name Binding.digest}`digest` without assuming either is injective, because `red` truncates to
16 octets and `digest` compresses arbitrary-length request bytes to 32 octets.

{docstring MoleSpec.Endorsement.Binding}

{docstring MoleSpec.Endorsement.Binding.bind}

{docstring MoleSpec.Endorsement.Binding.params}

The proof system's statement, witness, and plain-model stateless straight-line extractor are
abbreviated for readability, and zero-knowledge is measured by a single multi-theorem
distinguishing game over valid statement-witness pairs ({name}`ProofInput`). Because the model has
no common reference string, programmable random oracle, or running-time bound, {name}`Extractor`
abstracts away VOLEitH's Fiat–Shamir extraction and must be instantiated with an *efficient*
extractor (an unbounded function such as `Classical.choice` would make downstream reductions
computationally vacuous).

{docstring MoleSpec.Endorsement.Statement}

{docstring MoleSpec.Endorsement.Witness}

{docstring MoleSpec.Endorsement.Extractor}

{docstring MoleSpec.Endorsement.proofGame}

{docstring MoleSpec.Endorsement.zkAdv}

The parameters recorded in {name}`IhatParams.draft` match the two binding outputs and the Anchor
Set cap:

```lean
example : IhatParams.draft.contextLen = 16 := rfl

example : IhatParams.draft.challengeDigestLen = 32 := rfl

example : IhatParams.draft.maxAnchors = 64 := rfl
```

# Zero-grant unforgeability and bounded multishow (S1 and S2)
%%%
tag := "endorsement-rate"
%%%

A Moderator wants two guarantees from its Endorsement gate: nobody can redeem an Endorsement when
no trusted Anchor issued one in the policy's epoch (*S1*), and with $`g` grants from the trusted
Anchor Set in that epoch, at most $`L \cdot g` presentations are accepted (*S2*).

## The atomic replay store
%%%
tag := "endorsement-replay"
%%%

Following `{#presentation-verification}` and `{#security-considerations}` of the Endorsement
Protocol, a Moderator checks the proof _before_ recording the nullifier. An invalid proof never
enters the spent set, so an unauthenticated request cannot poison an honest Client's nullifier.
{name}`Ledger` stores both the accepted redemptions ({name Ledger.accepted}`accepted`) and their
nullifiers ({name Ledger.spent}`spent`), and {name}`replay` folds a reverse-chronological list of
attempts from oldest to newest.

{docstring MoleSpec.Endorsement.Ledger}

{docstring MoleSpec.Endorsement.record}

{docstring MoleSpec.Endorsement.replay_invariant}

For each attempt, {name}`candidates` takes no Client-supplied digest (`IhatRedeemRequest` carries
only `nf` and `proof`) and computes `challenge_digest` from the Moderator's own origin `m` and the
raw request bytes. {name}`evidence`
packages the surviving accepted redemptions into an output for the library's `IHAT-OMUF`
experiment, and {name}`oneMore_of_overflow` proves that exceeding $`L \cdot g` on a well-formed,
all-honest Anchor Set directly wins that experiment.

{docstring MoleSpec.Endorsement.oneMore_of_overflow}

{docstring MoleSpec.Endorsement.evidence_length_le}

## The rate game, S1, and S2
%%%
tag := "endorsement-s1-s2"
%%%

A {name}`GrantAdversary` sees the public keys of `N` honest Anchors, adaptively queries their
proof-free issuance oracles ({name}`Issue`), and outputs a batch of redemption attempts
({name}`Attempts`). Because verification and replay filtering use only public data,
{name}`oneMoreReduction` evaluates them locally after issuance finishes, adding zero oracle
queries.

{docstring MoleSpec.Endorsement.GrantAdversary}

{docstring MoleSpec.Endorsement.oneMoreReduction}

{docstring MoleSpec.Endorsement.oneMoreReduction_queries}

{docstring MoleSpec.Endorsement.ihatOneMoreAdv}

Both S1 and S2 are terminal predicates ({name}`rateEvent`) on the same issuance transcript
{name}`grantTrace` (producing a {name}`GrantTrace` with fields {name GrantTrace.pks}`pks`,
{name GrantTrace.attempts}`attempts`, and {name GrantTrace.state}`state`). The event requires the
policy to be well formed and *every* key in its Anchor Set to belong to the `N` honest Anchors;
grants from other issuance contexts or from honest Anchors outside `policy.anchorSet` do not
increment the budget.

{docstring MoleSpec.Endorsement.GrantTrace}

{docstring MoleSpec.Endorsement.rateGame}

{docstring MoleSpec.Endorsement.rateGame_le}

{docstring MoleSpec.Endorsement.S1}

{docstring MoleSpec.Endorsement.S2}

:::callout (kind := "scope") (title := "Per-Moderator, per-policy scope")
Both {name}`S1` (zero-grant unforgeability, the `g = 0` special case of `S2`—not issuer-identifying
traceability for `g ≥ 1`) and {name}`S2` (bounded multishow) fix one Moderator origin `m` and one
policy selector `policy` (which may depend on the honest Anchor public keys `pks`, without
post-issuance adaptive choice of `m` or `policy`), with no adaptive Anchor corruption (every key in
`anchorSet` must be among the `N` honest Anchors). The budget $`L \cdot g` is per redemption
context, with no shared nullifier store across policies, and the bound is for each fixed Moderator
rather than a simultaneous union bound over all Moderators. For the interactive, simultaneous
`∃ m : M` formulation (with factor `1` in `M`, even when `M` is infinite), see
{ref "endorsement-adaptive"}[Adaptive, multi-Moderator, and multi-client games].
:::

## Discharging one-more unforgeability
%%%
tag := "endorsement-omuf-discharge"
%%%

{name}`ihatOneMoreAdv_le` instantiates `cslib-frontier`'s `commitProveIHAT` one-more bound with
`S.proofFree` and the constant-`none` issuance extractor. Because issuance is proof-free, there is
no issuance-extraction term; the entire advantage splits into four concrete primitive terms:

::::scroll
:::table +header (align := left)
*
  * Term
  * Loss
  * Primitive experiment
  * What it rules out
*
  * Signature forgery
  * $`N \times`
  * `eufCmaExperiment` (at most `q` signing queries)
  * Forging a salted Anchor signature on an unsigned `tag(c, ctx_iss)`; factor `N` guesses which
    of the `N` honest Anchors was forged.
*
  * Tag collision
  * $`1 \times`
  * `ihatTagCollisionExperiment`
  * Two distinct `(commitment, ctx_iss)` pairs hashing to the same signature target.
*
  * Commitment binding
  * $`1 \times`
  * `bindingExperiment`
  * Opening one signed commitment to two different `(nfKey, ctx_iss)` messages.
*
  * Redemption extraction
  * $`1 \times`
  * `multiExtractFailExperiment` (batch length `≤ r`)
  * Producing an accepted redemption proof from which `ext` fails to extract a valid witness.
:::
::::

{docstring MoleSpec.Endorsement.signing_queries}

{docstring MoleSpec.Endorsement.redeemExtract_length_le}

{docstring MoleSpec.Endorsement.ihatOneMoreAdv_le}

{docstring MoleSpec.Endorsement.ihatOneMoreAdv_le_of_sound}

Chaining {name}`S2` with {name}`ihatOneMoreAdv_le_of_sound` gives a single-step, typechecked
bound from the Moderator's replay-checked rate game to the three remaining primitives whenever
the extractor is perfectly sound (and efficient, for computational meaning):

```lean
example {C : IhatCarriers} {M R : Type} {N : ℕ}
    [DecidableEq C.PK] [DecidableEq C.Nullifier]
    [DecidableEq C.Target] [DecidableEq C.Context]
    [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Inhabited C.Target] [Inhabited C.Sig]
    [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (S : IhatScheme C) (H : Binding C M R) (m : M)
    (pol : (Fin N → C.PK) →
      EndorsementPolicy C.PK C.Context)
    (A : GrantAdversary C N R) (ext : Extractor C)
    (hs : ∀ s p, S.cfg.redeemSys.verify s p = true →
      ∃ w, ext s p = some w ∧ S.cfg.redeemSys.rel s w) :
    let B := oneMoreReduction S H m pol A
    Experiment.succProbability
      (rateGame S H m pol A fun l g a => l * g < a) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment
          (ihatOmufSingleKeyForger S.cfg N ext B)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg
          (ihatOmufTagCollider S.cfg N ext B)) +
      Experiment.succProbability
        (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder S.cfg N
            (fun _ _ => none) ext B)) :=
  (S2 S H m pol A).trans
    (ihatOneMoreAdv_le_of_sound S ext _ hs)
```

# Request and Moderator binding (S3a and S3b)
%%%
tag := "endorsement-binding"
%%%

Rate-limiting alone does not stop an intermediary—or a malicious Anchor colluding with the
network—from hijacking an honest Client's presentation, swapping in its own Credential
`IssuanceRequest` (*S3a*), or forwarding the presentation to a different Moderator origin
(*S3b*).

The binding game fixes one honest {name}`Target` presentation (with {name Target.valid}`valid`
requiring `policy.WellFormed`). Notice that the Anchor public keys in `policy` are already fixed;
the game samples a fresh Client key and commitment opening in {name}`prepare`. The adversary
{name}`Binder` plays *both* the issuing Anchor ({name Binder.issue}`issue`, which sees the blinded
commitment and returns retained state `σ` plus an `Option` carrying either a verifying signature
or `none` to abort—so `Binder` is inhabited for any nonempty `σ`, e.g., `Unit`, even for
non-surjective or always-rejecting keys) and the network ({name Binder.finish}`finish`, which sees
`σ`, the honest nullifier `nf`, and the proof, and outputs a {name}`Submission` of a new `intent`,
`policy`, and `proof`). An aborted issuance propagates `none` to `false` in {name}`bindingGame`
(and to `(T.intent, T.intent)` in {name}`collisionFinder`), leaving {name}`S3a`, {name}`S3b`, and
{name}`malleability_discharge` free of any non-aborting (`Binder.Completes`) hypothesis.

{docstring MoleSpec.Endorsement.Target}

{docstring MoleSpec.Endorsement.Submission}

{docstring MoleSpec.Endorsement.Binder}

The receiving Moderator recomputes `H.bind` on the submitted `(origin, request)`, checks that the
submitted policy is well formed, and checks the candidate proof against the *same* target nullifier
`nf` ({name}`accepts`). Other nullifiers and multi-show interactions are outside this
single-target event.

{docstring MoleSpec.Endorsement.bindingTrace}

{docstring MoleSpec.Endorsement.ihatMalleateAdv}

To confirm that {name}`bindingTrace` (which follows the draft's stored-`pk` rule) matches
`S.scheme.{issueReq, finalizeIssue, redeemReq}` when the malicious Anchor receives the *full*
`IhatIssueRequest` (including `req.proof`), {name}`SchemeBinder` and {name}`schemeBindingTrace`
provide both an exact equality under per-run {name}`IhatScheme.NoLaterVerifier` and an
unconditional advantage bound in terms of {name}`bindingLaterVerify` (avoiding universal
`UniqueVerifier`). Note that {name}`bindingTrace_scheme_advantage_le` is nontrivial only when later
Anchors `j > i` rarely verify `B`'s signature (for example, honest unforgeable later Anchors): when
`|anchors| ≥ 2`, colluding malicious Anchors controlling both `i` and some `j > i` can drive
`bindingLaterVerify` to `1`, collapsing the bridge to `≤ 1`. The core theorems `S1`–`S3b`,
`malleability_discharge`, `P_*`, and `H1*` are unaffected because `bindingTrace` and `realView`
use the draft's stored-`pk` rule directly.

{docstring MoleSpec.Endorsement.SchemeBinder}

{docstring MoleSpec.Endorsement.schemeBindingTrace}

{docstring MoleSpec.Endorsement.bindingLaterVerify}

{docstring MoleSpec.Endorsement.bindingTrace_eval_eq_scheme}

{docstring MoleSpec.Endorsement.bindingTrace_scheme_advantage_le}

## The concrete collision-resistance split
%%%
tag := "endorsement-cr"
%%%

Suppose the adversary's submission is accepted with a different request or origin. Either the
two-stage binding pair `H.bind = (ctx_red, challenge_digest)` changed—which counts toward
{name}`ihatMalleateAdv`—or it stayed equal despite distinct inputs, which hands
{name}`collisionFinder` an explicit collision of `H.bind` on the very same run.

{docstring MoleSpec.Endorsement.collisionFinder}

{docstring MoleSpec.Endorsement.crAdv}

{docstring MoleSpec.Endorsement.crAdv_le}

{name}`crAdv_le` separates the two hash domains cleanly: a collision in the 16-octet truncated
origin hash `H.red` (128 bits, so 64-bit generic birthday resistance against finding two
colliding origins) versus a collision in the 32-octet `H.digest` (256 bits) at the *same* origin
(`x.1.1 = x.2.1`) on distinct request bytes (`x.1.2 ≠ x.2.2`). Note that `H` is fixed and unkeyed,
so {name}`crAdv` is meaningful for the explicit, constructive {name}`collisionFinder` rather than
against arbitrary non-uniform functions.

{docstring MoleSpec.Endorsement.bindingGame}

{docstring MoleSpec.Endorsement.bindingGame_le}

{docstring MoleSpec.Endorsement.S3a}

{docstring MoleSpec.Endorsement.S3b}

When `H.bind` is idealized as injective, the collision term drops out completely:

{docstring MoleSpec.Endorsement.S3a_ideal}

{docstring MoleSpec.Endorsement.S3b_ideal}

Instantiating {name}`bindingGame` with `id : M × R → M × R` (in
{module}`MoleSpec.Endorsement.Adaptive`) bounds Moderator-origin and request-bytes binding
simultaneously in a single `ihatMalleateAdv + crAdv` sum, with ideal corollaries when either
`H.bind` or `fun x => H.digest (H.red x.1) x.2` is injective:

{docstring MoleSpec.Endorsement.S3_joint}

{docstring MoleSpec.Endorsement.S3_joint_ideal}

{docstring MoleSpec.Endorsement.S3_joint_of_digest_injective}

## Discharging non-malleability
%%%
tag := "endorsement-malleability"
%%%

{name}`ihatMalleateAdv` is discharged in four crisp steps across
{module}`MoleSpec.Endorsement.Extraction` and {module}`MoleSpec.Endorsement.Target`. Every oracle
reduction makes at most *one* query.

::::hops
:::hop (step := "Step 1 · Simulate the honest proof") (cost := "zkAdv (≤ 1 query)")
Replace the single honest redemption proof in {name}`bindingTrace` with `simProve` on the public
statement. The distinguisher {name}`bindingZK` makes at most 1 proof query (0 if issuance aborts;
{name}`bindingZK_queries`, {name}`bindingZK_eq`).
:::
:::hop (step := "Step 2 · Extract from the fresh statement") (cost := "simExtractFail (≤ 1 query)")
Because `H.bind` changed, the submitted statement differs from the single simulated statement,
even if the adversary copied the proof bytes verbatim. By {name}`changed_cases`, either the
straight-line extractor fails ({name}`extractReduction`, at most 1 query via
{name}`extractReduction_queries`), or it returns a witness whose `(nfKey, ctxRed, showIndex)`
satisfies `showIndex < 65535`, stays within `maxShowsCap` (`showIndex < c` when
`maxShowsCap = some c`), and maps under `deriveNf` to the target nullifier `nf`
({name}`committedTarget`). Extraction stays before Steps 3–4 so {name}`extractReduction` queries
only valid statements; as a result, when instantiated with `preimageReduction`,
{name}`targetHider`, {name}`targetPRF`, and {name}`uniformReduction` all invoke `simProve` and
`ext`.
:::
:::hop (step := "Step 3 · Hide the issuance commitment") (cost := "targetHideCost (1 challenge)")
Because the proof is now simulated, the commitment opening is unused. {name}`targetHider` swaps
the commitment to `(k, ctx_iss)` for a commitment to `S.dummy`, while keeping `nf` in its state
for the terminal preimage check.
:::
:::hop (step := "Step 4 · Replace the nullifier with uniform") (cost := "PRF.advantage (1 query)")
The key `k` now appears only in `deriveNf k (H.red m) idx`. Using `S.uniformKeys`,
{name}`targetPRF` queries the unified PRF {name}`deriveAt` on
{name Endorsement.Domain}`Domain` at the single
coordinate {name}`Target.coord` ({name}`targetPRF_queries`, {name}`targetPRF_ideal`), replacing
that evaluation with a uniform nullifier and leaving {name}`uniformTarget`: finding _any_ in-range
preimage of a uniformly random nullifier.
:::
::::

:::callout (kind := "note") (title := "Preimage resistance versus PRF security")
Ordinary PRF unpredictability asks an adversary to predict `deriveNf k x` at an unseen input `x`
under a *hidden* key `k`. In Step 2, however, the extracted witness may supply an
*adversary-chosen* key `k'`, context `ctx'`, and show index `i'` such that
`deriveNf k' ctx' i' = nf` ({name}`hits`). A PRF can be secure and still fail that test if, for
instance, a negligible-fraction family of weak keys (or a single degenerate key when
`|Context| · 65535 ≥ |Nullifier|`) lets an attacker invert every output; keeping
{name}`uniformTarget` explicit avoids
silently conflating the two assumptions.
:::

{docstring MoleSpec.Endorsement.bindingZK_queries}

{docstring MoleSpec.Endorsement.extractReduction_queries}

{docstring MoleSpec.Endorsement.ihatMalleateAdv_le}

{docstring MoleSpec.Endorsement.uniformTarget}

{docstring MoleSpec.Endorsement.targetPRF_queries}

{docstring MoleSpec.Endorsement.committedTarget_le}

{docstring MoleSpec.Endorsement.malleability_discharge}

Note that {name}`malleability_discharge` bounds {name}`ihatMalleateAdv` alone; combining it with
{name}`S3a` or {name}`S3b` adds the hash-collision term {name}`crAdv` to cover the full binding
game:

```lean
example {C : IhatCarriers} {M R σ : Type}
    [DecidableEq C.PK] [DecidableEq C.Nullifier]
    [DecidableEq C.Context] [Fintype C.Context]
    [DecidableEq C.Challenge]
    [DecidableEq C.Com] [DecidableEq M] [DecidableEq R]
    [Fintype C.NfKey] [Nonempty C.NfKey]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    [Nontrivial (IhatComMsg C.NfKey C.Context)]
    (S : IhatPrivScheme C) (H : Binding C M R)
    (T : Target S.toIhatScheme M R)
    (A : Binder S.toIhatScheme T σ) (ext : Extractor C) :
    let I := preimageReduction S.toIhatScheme H T A ext
    Experiment.succProbability
      (bindingGame S.toIhatScheme H T A Prod.snd) ≤
      (Experiment.succProbability
        (simExtractFailExperiment S.cfg.redeemSys ext
          (extractReduction S.toIhatScheme H T A)) +
      (Experiment.succProbability
        (uniformTarget S (uniformReduction S I)) +
        (targetHideCost S H T I +
          PRF.advantage (deriveAt S.toIhatScheme)
            (targetPRF S H T I))) +
      zkAdv S.toIhatScheme
        (bindingZK S.toIhatScheme H T A)) +
      crAdv H (collisionFinder S.toIhatScheme H T A) :=
  (S3a S.toIhatScheme H T A).trans
    (add_le_add (malleability_discharge S H T A ext) le_rfl)
```

# The three-hop simulation
%%%
tag := "endorsement-hybrid"
%%%

Both unlinkability (`P_GRANT`, `P_CROSS`, `P_MULTI`) and endorsement key secrecy (`H1`) flow from
one shared simulation theorem. It takes a batch of `u` issuances and `v` presentations played
against *all* Anchors and Moderators colluding, and shows that the real transcript is close to an
ideal transcript built purely from dummy commitments, fresh uniform nullifiers, and simulated
proofs.

## Admissible batch schedules
%%%
tag := "endorsement-schedule"
%%%

A {name}`Schedule` pairs two worlds (`b = false` and `b = true`) that share all *public*
metadata—the `u` Anchor keys and issuance epochs, and the `v` policies, Moderator origins, and
request bytes—while letting the *private* assignment of token slots, issuing Anchor positions, and
show indices differ between the two sides.

{docstring MoleSpec.Endorsement.Domain}

{docstring MoleSpec.Endorsement.Plan}

{docstring MoleSpec.Endorsement.Schedule}

::::scroll
:::table +header (align := left)
*
  * Kind
  * Fields
  * Meaning
*
  * Public (shared)
  * {name Plan.pk}`pk`, {name Plan.epoch}`epoch`, {name Plan.policy}`policy`,
    {name Plan.intent}`intent`
  * Fixed across both sides `b`: `u` issuance keys/epochs and `v` redemption policies and
    `(origin, request)` pairs.
*
  * Private (per side `b`)
  * {name Plan.slot}`slot`, {name Plan.issuer}`issuer`, {name Plan.index}`index`
  * Which of the `u` grants backs presentation `i`, where its Anchor sits in `anchorSet`, and
    which 16-bit `show_index` is used.
*
  * Validity
  * {name Plan.valid}`valid`, {name Plan.showCap}`showCap`,
    {name Plan.anchorCap}`anchorCap`, {name Plan.member}`member`,
    {name Plan.sameEpoch}`sameEpoch`, {name Plan.inRange}`inRange`
  * Well-formed policies within scheme caps, matching Anchor key and epoch, and
    `index < presentationLimit`.
*
  * Freshness
  * {name Schedule.fresh}`fresh`
  * On each side `b`, `i ↦ (slot b i, H.red (intent i).1, index b i)` is injective: no
    `(token, ctx_red, show_index)` is ever reused.
:::
::::

A {name}`Layout` (fields {name Layout.query}`query`, {name Layout.visible}`visible`,
{name Layout.agrees}`agrees`) embeds `w` distinct PRF coordinates and selects the `v` of them
shown to the adversary. Unlinkability uses {name}`Schedule.direct` (`w = v`); key secrecy adds
one hidden check coordinate (`w = v + 1`).

{docstring MoleSpec.Endorsement.Layout}

{docstring MoleSpec.Endorsement.Issuers}

{docstring MoleSpec.Endorsement.View}

:::callout (kind := "scope") (title := "Batch schedule and abort model")
The schedule is fixed before issuance: this game does not model an adversary that adaptively
chooses `policy` or `intent`, reschedules later presentations after inspecting earlier ones, or
selectively aborts only a subset of slots. Malicious Anchors
({name}`Issuers`) see all `u` blinded commitments at once, keep arbitrary state `σ` (including
all signing keys), and either return valid signatures on all `u` slots or trigger a public abort
(`none`), which behaves identically on both sides. A complementary interactive game with
per-client finalization abort and adaptive, repeated pair challenges is presented in
{ref "endorsement-adaptive"}[Adaptive, multi-Moderator, and multi-client games] (reduced to named,
undischarged interactive simulation assumptions).
:::

## From Game 0 to Game 3
%%%
tag := "endorsement-hops"
%%%

The three hops must happen *in this exact order*. Simulating the proofs removes the commitment
openings and Anchor signatures; only then can the commitments be replaced by dummies while the
reduction keeps the real keys to compute nullifiers; only once the commitments no longer contain
the keys can the nullifier evaluations be swapped for a random function.

::::hops
:::hop (step := "Game 0 · Real world") (cost := "start")
{name}`game0` runs {name}`realView`: sample `u` keys via
`OracleComp.replicateFin u S.cfg.nfKeyGen` and `u` openings, send `P.blind k r` to the colluding
Anchors, and (if they do not
abort) generate `v` real redemption proofs using the true witnesses
({name}`viewProgram_queries`).
:::
:::hop (step := "Hop 1 · Game 0 → Game 1 (proof_hop)") (cost := "= zkAdv (≤ v queries)")
{name}`game1` replaces each `prove` call with `simProve` on the public statement alone.
Signatures are still verified at issuance, then discarded. {name}`proof_hop` is an *exact*
equality against {name}`privacyZK` ({name}`privacyZK_queries`).
:::
:::hop (step := "Hop 2 · Game 1 → Game 2 (commitment_hop)") (cost := "= u · hidingAdv")
{name}`game2` replaces all `u` commitments to `(k j, epoch j)` with commitments to `S.dummy`.
{name}`hideReduction` makes `u` left-or-right queries ({name}`hideReduction_queries`), and
{name}`hiding_hop` reduces them to `u` times single-commitment hiding via `cslib-frontier`'s
slot-hiding hybrid—again an exact equality.
:::
:::hop (step := "Hop 3 · Game 2 → Game 3 (rf_hop)") (cost := "≤ sum of u PRF.adv (≤ w queries)")
{name}`game3` replaces `deriveAt` on the `w` distinct coordinates of `L.query` with `u`
independent random functions, then—by {name}`rf_ideal`—with `w` independent uniform nullifiers.
Because a random function need not be injective, there is *no birthday loss*. Each of the `u`
single-key PRF reductions makes at most `w` queries ({name}`rfCost_queries`).
:::
::::

{docstring MoleSpec.Endorsement.game0}

{docstring MoleSpec.Endorsement.viewProgram_queries}

Analogously to {name}`schemeBindingTrace`, {name}`SchemeIssuers` and {name}`schemeRealView` bridge
a single side `b` of stored-`pk` {name}`realView` to `S.scheme.{issueReq, finalizeIssue, redeemReq}`
(using a dummy proof `pf₀`, which exists for all `u`, including `u = 0`, via
`S.issueProof_nonempty S.dummy.ctxIss`). {name}`realView_eval_eq_scheme` gives exact equality under
per-run {name}`IhatScheme.NoLaterVerifier`, and {name}`realView_scheme_advantage_le` bounds the
single-side gap by {name}`realViewLaterVerify` (so bridging {name}`unlinkGame` applies it to _both_
`b = false` and `b = true`, summing both terms). Because this section allows all Anchors to collude,
keep the same caveat in mind: when `|anchors| ≥ 2`, colluding malicious Anchors controlling both
`i` and some `j > i` can drive `realViewLaterVerify` to `1`, collapsing the bridge to `≤ 1`,
whereas `P_GRANT`, `P_CROSS`, `P_MULTI`, and `H1*` use stored-`pk` `realView` directly.

{docstring MoleSpec.Endorsement.SchemeIssuers}

{docstring MoleSpec.Endorsement.schemeRealView}

{docstring MoleSpec.Endorsement.realViewLaterVerify}

{docstring MoleSpec.Endorsement.realView_eval_eq_scheme}

{docstring MoleSpec.Endorsement.realView_scheme_advantage_le}

{docstring MoleSpec.Endorsement.game1}

{docstring MoleSpec.Endorsement.proof_hop}

{docstring MoleSpec.Endorsement.privacyZK_queries}

{docstring MoleSpec.Endorsement.game2}

{docstring MoleSpec.Endorsement.hideReduction_queries}

{docstring MoleSpec.Endorsement.hiding_hop}

{docstring MoleSpec.Endorsement.commitment_hop}

{docstring MoleSpec.Endorsement.game3}

{docstring MoleSpec.Endorsement.rf_ideal}

{docstring MoleSpec.Endorsement.rfCost}

{docstring MoleSpec.Endorsement.rfReduction_queries}

{docstring MoleSpec.Endorsement.rfCost_queries}

{docstring MoleSpec.Endorsement.rf_hop}

Two applications of {name}`advantage_triangle` assemble the three hops into {name}`simGap_le`:

{docstring MoleSpec.Endorsement.simGap}

{docstring MoleSpec.Endorsement.primitiveCost}

{docstring MoleSpec.Endorsement.simGap_le}

# Unified unlinkability (`P_GRANT`, `P_CROSS`, `P_MULTI`)
%%%
tag := "endorsement-privacy"
%%%

In {name}`unlinkGame`, the colluding observer `D` receives only the {name}`View`—the Anchors'
retained state and the `v` anonymous `(nullifier, proof)` pairs (or `none` on abort)—never the
keys or the challenge bit `b`. In {name}`game3` with {name}`Schedule.direct`, the challenge bit
vanishes syntactically: {name}`ideal_independent` is proved by `rfl`.

{docstring MoleSpec.Endorsement.unlinkGame}

{docstring MoleSpec.Endorsement.unlinkAdv}

{docstring MoleSpec.Endorsement.ihatSimAdv}

{docstring MoleSpec.Endorsement.ideal_independent}

{docstring MoleSpec.Endorsement.unlinkability}

Walking from `b = false` to the shared ideal world and back to `b = true` costs a factor of `2`
times {name}`ihatSimAdv`—not a factor per pair of presentations. Three named specializations
cover the architecture draft's Endorsement privacy goals ({name}`PrivacyGoal`):

::::scroll
:::table +header (align := left)
*
  * Goal
  * Shows (`v`)
  * Left world (`false`)
  * Right world (`true`)
  * What stays hidden
*
  * `P_GRANT`
  * `1`
  * Any eligible grant `slot false 0`
  * Any eligible grant `slot true 0`
  * Which grant—and which Anchor in the Anchor Set—issued the Endorsement (both
    `grantRedemptionUnlinkable` and `anchorHiding`).
*
  * `P_CROSS`
  * `2` (distinct origins)
  * Same grant at both Moderators
  * Two distinct grants
  * Whether one Client reused a single Endorsement across two colluding Moderators.
*
  * `P_MULTI`
  * `v ≥ 2` (same origin)
  * One grant shown `v` times (distinct `show_index`)
  * `v` distinct grants (injective `slot true`)
  * Whether multiple redemptions at one Moderator came from one multishow grant or `v` Clients.
:::
::::

{docstring MoleSpec.Endorsement.P_GRANT}

{docstring MoleSpec.Endorsement.CrossChallenge}

{docstring MoleSpec.Endorsement.P_CROSS}

{docstring MoleSpec.Endorsement.MultiChallenge}

{docstring MoleSpec.Endorsement.P_MULTI}

{docstring MoleSpec.Endorsement.ihatSimAdv_le}

Notice that {name}`P_CROSS` and {name}`P_MULTI` carry their shape constraints as fields of
{name}`CrossChallenge` ({name CrossChallenge.distinct}`distinct`,
{name CrossChallenge.same}`same`, {name CrossChallenge.different}`different`) and
{name}`MultiChallenge` ({name MultiChallenge.multiple}`multiple`,
{name MultiChallenge.sameModerator}`sameModerator`, {name MultiChallenge.sameGrant}`sameGrant`,
{name MultiChallenge.different}`different`), while {name}`P_GRANT` applies to any
`Schedule _ _ u 1` (including two distinct slots signed by two different Anchors). Combining
{name}`P_CROSS` with {name}`ihatSimAdv_le` gives the full primitive bound directly:

```lean
example {C : IhatCarriers} {M R σ : Type} {u : ℕ}
    [DecidableEq C.PK] [DecidableEq C.Com]
    [DecidableEq C.Context] [Fintype C.Context]
    [Fintype C.NfKey] [Nonempty C.NfKey]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    [Nontrivial (IhatComMsg C.NfKey C.Context)]
    {H : Binding C M R} (S : IhatPrivScheme C)
    (Q : CrossChallenge S H u) (B : Issuers Q.plan σ)
    (E : View C 2 σ → Experiment) :
    unlinkAdv S Q.plan B E ≤
      2 * max
        (primitiveCost S Q.plan B false
          (Q.plan.direct false) (fun _ => E))
        (primitiveCost S Q.plan B true
          (Q.plan.direct true) (fun _ => E)) :=
  (P_CROSS S Q B E).trans
    (mul_le_mul_of_nonneg_left
      (ihatSimAdv_le S Q.plan B E) zero_le)
```

# Endorsement key secrecy (H1)
%%%
tag := "endorsement-h1"
%%%

Goal *H1* asks whether colluding Anchors and Moderators, after seeing `u` issuances and `v`
presentations, can recover the secret per-Endorsement key `k j` of a chosen grant `j`. Unlike a
distinguishing advantage, a guessing probability cannot vanish: even an observer with no
transcript guesses `k j` with probability $`1 / |\text{NfKey}|`.

There is a neat obstacle in reducing key guessing to a PRF game: a PRF distinguisher cannot read
the challenger's secret key to test `guess = k j`. Instead, {name}`Schedule.reserve` exploits the
wire bound `presentation_limit ≤ 65535` from {name}`EndorsementPolicy.WellFormed`. Every real
presentation satisfies `show_index < L ≤ 65535`, so the final 16-bit index `65535` in `Fin 65536`
is *always* unused—even when the Client has exhausted its entire allowance.

{docstring MoleSpec.Endorsement.Schedule.reserve}

{docstring MoleSpec.Endorsement.Schedule.reserve_slot}

Placing `(j, P.epoch j, 65535)` at position `0` of a `Layout P b (v + 1)` and the `v` visible
presentations at `Fin.succ`, {name}`keyTest` checks whether `deriveAt guess` matches the hidden
head `ys 0`. Every correct guess passes in Game 0 ({name}`keyGame_le_check`, with no injectivity
assumption on `deriveAt`). In Game 3, `ys 0` is uniform and independent of the visible tail, so
by {name}`uniform_head` the check passes with probability at most $`1 / |\text{Nullifier}|`
({name}`keyTest_ideal`).

{docstring MoleSpec.Endorsement.keyGame}

{docstring MoleSpec.Endorsement.keyGame_le_check}

{docstring MoleSpec.Endorsement.H1_ideal}

{docstring MoleSpec.Endorsement.uniform_head}

{docstring MoleSpec.Endorsement.keyTest_ideal}

{docstring MoleSpec.Endorsement.H1}

{docstring MoleSpec.Endorsement.H1_of_card_le}

{docstring MoleSpec.Endorsement.H1_discharge}

{docstring MoleSpec.Endorsement.H1_discharge_of_card_le}

:::callout (kind := "caution") (title := "Baseline, PRF domain, and query cost")
{name}`H1` and {name}`H1_discharge` give the *unconditional* baseline $`1 / |\text{Nullifier}|`
with no key-size assumption (so for a 24-octet nullifier in {name}`IhatParams.draft`, the baseline
is $`2^{-192}` even if paired with a 32-octet key). When
`Fintype.card C.NfKey ≤ Fintype.card C.Nullifier`, {name}`H1_of_card_le` and
{name}`H1_discharge_of_card_le` weaken that baseline to $`1 / |\text{NfKey}|` (when
`|NfKey| < |Nullifier|`, `simGap` absorbs the `1 / |NfKey|` guessing floor). While {name}`H1` takes
any `Layout` with `L.visible = Fin.succ`, {name}`H1_discharge` (via `Schedule.reserve`) fixes
reserved index `65535` and places `P.epoch j` in the `ctx_red` slot, assuming {name}`deriveAt` is a
PRF on the _entire_ `C.Context × Fin 65536` domain (even when `maxShowsCap = some c` with
`c ≤ 65535`, so `65535` is not `< c`; `none` is unbounded). The reserved check adds one to the
per-hybrid PRF query bound (`w = v + 1`; only hybrid `j` forwards the reserved coordinate
externally) and zero extra proof queries or commitment slots; reusing {name}`primitiveCost` retains
a factor-`u` hybrid over all
`u` slots rather than isolating slot `j` alone.
:::

# Adaptive, multi-Moderator, and multi-client games
%%%
tag := "endorsement-adaptive"
%%%

{module}`MoleSpec.Endorsement.Adaptive` complements the fixed-Moderator, single-target, and
static-batch theorems above with interactive, adaptive games—without modifying any earlier
declaration. One branch (simultaneous `S1`/`S2`) is *fully discharged* to the same four primitives
as {name}`ihatOneMoreAdv_le`; the other three (adaptive `S3`, adaptive unlinkability, and adaptive
`H1`) reduce to *named, undischarged* interactive assumptions.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Theorem
  * Bound
  * Status
  * Queries
*
  * Simultaneous `S1`/`S2`
  * {name}`adaptive_S1_le`, {name}`adaptive_S1S2_le`, {name}`adaptive_S1S2_discharge`
  * `≤ ihatOneMoreAdv` (factor `1` in `M`; `N ×` sig on discharge)
  * {badge "proved"}[Discharged]
  * `≤ q` (`≤ q` proofs)
*
  * Adaptive `S3`
  * {name}`adaptive_S3_le`, {name}`adaptive_S3_ideal`, {name}`adaptive_S3_of_digest_injective`
  * `≤ adaptiveMalleateAdv + crAdv`
  * {badge "assumed"}[Undischarged]
  * — (trace)
*
  * Adaptive unlinkability
  * {name}`adaptive_unlinkability`
  * `≤ adaptiveSimAdv(F) + adaptiveSimAdv(T)`
  * {badge "assumed"}[Undischarged]
  * `≤ 4 * q` each
*
  * Adaptive `H1`
  * {name}`adaptive_H1` (cf. {name}`adaptive_H1_ideal_uniform_le`)
  * `≤ adaptiveSimKeyAdv` (exact `=`)
  * {badge "assumed"}[Undischarged]
  * `≤ 4 * q + 1` (`≤ 1` `checkKey`)
:::
::::

## Simultaneous multi-Moderator `S1`/`S2` and adaptive `S3`
%%%
tag := "endorsement-adaptive-sec"
%%%

{name}`AdaptiveQuery` exposes four interactive actions against `N` honest Anchors: `grant` (raw
Anchor issuance as a corrupt Client), `enroll` (honest Client issuance from an honest Anchor in
`Fin N`), `clientRedeem` (honest Client multishow redemption using the stored-`pk` rule of
`{#vole-ihat-finalization}`), and `redeem` (Moderator verification with per-Moderator nullifier
deduplication). {name}`AdaptiveInv` tracks that the handler's mirrored issuance log matches the
`IHAT-OMUF` challenger, every accepted redemption is valid, and `(moderator, nf)` pairs are
duplicate-free.

Because {name}`adaptiveOmufRed` scans the final local state for an overflowing Moderator `m` (with
`WellFormed` policy and `allHonestAnchors`) and outputs its accepted batch, {name}`adaptive_S1S2_le`
and {name}`adaptive_S1_le` quantify over *all* `m : M` simultaneously with *factor `1`*—no union
bound over `M`, even when `M` is infinite—requiring `[Inhabited C.Context]` only for the fallback
output. {name}`adaptive_S1S2_discharge` chains {name}`ihatOneMoreAdv_le` (paying factor `N` in the
honest Anchors, with a stateless `Extractor` and no running-time bound on `ext` or the reductions).

{docstring MoleSpec.Endorsement.AdaptiveQuery}

{docstring MoleSpec.Endorsement.AdaptiveInv}

{docstring MoleSpec.Endorsement.adaptiveInv_of_mem_support}

{docstring MoleSpec.Endorsement.adaptiveOmufRed}

{docstring MoleSpec.Endorsement.isQueryBounded_adaptiveOmufRed}

{docstring MoleSpec.Endorsement.isQueryBounded_ihatSingleKeyForger_adaptiveOmufRed}

{docstring MoleSpec.Endorsement.length_le_adaptiveOmufRed}

{docstring MoleSpec.Endorsement.adaptiveRateGame}

{docstring MoleSpec.Endorsement.adaptive_S1S2_le}

{docstring MoleSpec.Endorsement.adaptive_S1_le}

{docstring MoleSpec.Endorsement.adaptive_S1S2_discharge}

On the same interactive trace, {name}`adaptive_S3_le` (requiring `[Inhabited M] [Inhabited R]` for
{name}`adaptiveCollisionFinder`'s fallback) bounds simultaneous multi-client, multi-show
same-nullifier `(m, req)` mismatches by {name}`adaptiveMalleateAdv` plus {name}`crAdv`. When
`H.bind` is injective, the `adaptiveS3Event` and `adaptiveMalleateEvent` predicates coincide, so
{name}`adaptive_S3_ideal` (stated with `≤`) is in fact an exact equality.

{docstring MoleSpec.Endorsement.adaptiveS3Game}

{docstring MoleSpec.Endorsement.adaptiveMalleateAdv}

{docstring MoleSpec.Endorsement.adaptiveCollisionFinder}

{docstring MoleSpec.Endorsement.adaptive_S3_le}

{docstring MoleSpec.Endorsement.adaptive_S3_ideal}

{docstring MoleSpec.Endorsement.adaptive_S3_of_digest_injective}

## Adaptive unlinkability and key secrecy (`H1`)
%%%
tag := "endorsement-adaptive-priv"
%%%

{name}`AdaptivePrivQuery` lets a malicious Anchor/Moderator adversary dynamically create Clients
(`newClient`), deliver a possibly malicious `(apk, sig)` with *per-client* abort (`finalize`
aborts only the rejected slot, not the batch), trigger `redeem`, and issue repeated left-or-right
`challenge j₀ j₁ pol m req₁ req₂` queries for any distinct eligible Clients `j₀ ≠ j₁` whose
per-`H.red m` show counts satisfy `n₀ < L ∧ n₁ < L` (generalizing `n₀ = n₁`, since both Clients
advance their count by `1` regardless of `b`). In the ideal world,
{name}`eval_adaptiveIdeal_indep` proves the `b = false` and `b = true` distributions are identical,
so {name}`adaptive_unlinkability` sums {name}`adaptiveSimAdv` on the `false` and `true` branches of
{name}`adaptivePrivRed` over the `checkKey`-free oracle {name}`AdaptiveOQ` (at most `4 * q` queries
each).

For key secrecy, the adversary adaptively outputs `(j, g) : ℕ × C.NfKey` and {name}`adaptiveH1Dist`
appends one `checkKey j g` query to {name}`AdaptiveKeyOQ`. It makes at most `4 * q + 1` _total_
queries ({name}`isQueryBounded_adaptiveH1Dist`), and at most `1` `checkKey` query even for an
_unbounded_ adversary ({name}`isCostBounded_checkKey_adaptiveH1Dist`, measured by
{name}`checkKeyCost`). Because `adaptiveKeyIdealOracle` always answers `checkKey` with `false`,
{name}`adaptive_H1_ideal_eq_zero` gives `0`, making {name}`adaptive_H1` (stated with `≤`) an exact
equality with {name}`adaptiveSimKeyAdv`. Separately, {name}`adaptive_H1_ideal_uniform_le` records
the standalone `1 / |C.NfKey|` baseline against an independent uniform key in the `checkKey`-free
ideal game.

{docstring MoleSpec.Endorsement.AdaptiveOQ}

{docstring MoleSpec.Endorsement.AdaptiveKeyOQ}

{docstring MoleSpec.Endorsement.AdaptivePrivQuery}

{docstring MoleSpec.Endorsement.adaptiveSimAdv}

{docstring MoleSpec.Endorsement.adaptivePrivRed}

{docstring MoleSpec.Endorsement.isQueryBounded_adaptivePrivRed}

{docstring MoleSpec.Endorsement.adaptiveUnlinkAdv}

{docstring MoleSpec.Endorsement.eval_adaptiveIdeal_indep}

{docstring MoleSpec.Endorsement.adaptive_unlinkability}

{docstring MoleSpec.Endorsement.adaptiveSimKeyAdv}

{docstring MoleSpec.Endorsement.adaptiveH1Dist}

{docstring MoleSpec.Endorsement.isQueryBounded_adaptiveH1Dist}

{docstring MoleSpec.Endorsement.checkKeyCost}

{docstring MoleSpec.Endorsement.isCostBounded_checkKey_adaptiveH1Dist}

{docstring MoleSpec.Endorsement.adaptiveH1Game}

{docstring MoleSpec.Endorsement.adaptive_H1_ideal_eq_zero}

{docstring MoleSpec.Endorsement.adaptive_H1}

{docstring MoleSpec.Endorsement.adaptive_H1_ideal_uniform_le}

:::callout (kind := "caution") (title := "Scope of the three undischarged adaptive assumptions")
* *`adaptiveMalleateAdv` vs. `malleability_discharge`:* unlike single-target
  {name}`ihatMalleateAdv` (discharged by {name}`malleability_discharge` in
  {module}`MoleSpec.Endorsement.Target` via {name}`ihatMalleateAdv_le` in
  {module}`MoleSpec.Endorsement.Extraction`), {name}`adaptiveMalleateAdv` is a named, undischarged
  interactive assumption. It covers same-nullifier mismatches only, uses unkeyed `H.bind`, restricts
  `.enroll` to honest Anchors in `Fin N`, and absorbs `deriveNf` collision and preimage resistance
  including `grant`-issued tokens and external keys in `policy m pks` (there is no
  `allHonestAnchors` filter in `adaptiveS3Event`).
* *`adaptiveSimAdv` and stored-`pk` rule:* {name}`adaptiveSimAdv` is undischarged (unlike
  static-batch {name}`ihatSimAdv_le`). `adaptiveRealOracle` selects the issuer index via
  `pol.anchorSet.idxOf apk` (the stored-`pk` rule), with no `S.scheme.redeemReq` bridge, and counts
  shows per `H.red m`.
* *`adaptiveSimKeyAdv` is separate and absorbs guessing:* {name}`adaptiveSimKeyAdv` is distinct
  from {name}`adaptiveSimAdv` and is undischarged (unlike {name}`H1_discharge`). Because
  `adaptiveKeyIdealOracle` always returns `false` on `checkKey`, a general distinguisher making
  `q_ck` `checkKey` queries incurs up to `q_ck / |C.NfKey|` inside `adaptiveSimKeyAdv` (up to `1`
  once `q_ck ≥ |C.NfKey|`; `1 / |C.NfKey|` for `adaptiveH1Dist`, which has `checkKeyCost ≤ 1`).
  {name}`adaptive_H1_ideal_uniform_le` is standalone and is _not_ chained to {name}`adaptiveH1Game`
  or {name}`adaptiveSimAdv`.
:::

# Necessity and sharpness
%%%
tag := "endorsement-necessity"
%%%

{module}`MoleSpec.Endorsement.Necessity` removes each bound input one at a time and exhibits an
explicit counterexample. Every attack on binding uses only perfect completeness of the redemption
proof system (`S.cfg.redeemSys.Complete`) and a non-aborting issuer ({name}`Binder.Completes`),
making no assumption about how the Anchor signs.

## Challenge digest and origin (S3a and S3b)
%%%
tag := "endorsement-necessity-s3"
%%%

{name}`Binder.replay` runs the issuance phase of any adversary `A` and forwards the honest proof
unchanged, relabelled with a different `(origin, request)` pair `x`. Whenever `x` is
{name}`Replayable`—either because `H.bind x = H.bind T.intent` or because verification is
{name}`ChallengeFree` and `H.red` matches—the replay wins with probability 1.

{docstring MoleSpec.Endorsement.Binder.Completes}

{docstring MoleSpec.Endorsement.Binder.replay}

{docstring MoleSpec.Endorsement.ChallengeFree}

{docstring MoleSpec.Endorsement.unboundDigest_S3a_prob_one}

{docstring MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one}

{docstring MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3}

Together, these also show that *both* summands of {name}`bindingGame_le` are tight. On a
colliding `(origin, request)`, {name}`replay_malleate_eq_zero` gives `0` while
{name}`replay_collision_eq_one` gives `1`, so {name}`bindingGame_le_sharp` formalizes `1 = 0 + 1`.
Conversely, when verification ignores the challenge and the digest changes at the same `ctx_red`
(`H.red x.1 = H.red T.intent.1`), {name}`challengeFree_malleate_eq_one` drives the malleability term
to `1` (without a separate `crAdv = 0` lemma for the `1 = 1 + 0` side).

{docstring MoleSpec.Endorsement.bindingGame_le_sharp}

{docstring MoleSpec.Endorsement.challengeFree_malleate_eq_one}

## Redemption context and cross-Moderator linking
%%%
tag := "endorsement-necessity-pcross"
%%%

What happens when `ctx_red` is fixed across two Moderators? {name}`P_CROSS` itself does not
become false, because {name}`Schedule` enforces `fresh` on `(token, ctx_red, show_index)`. What
breaks is the *per-Moderator allowance*: a Client that uses `show_index = 0` independently at
each Moderator obeys {name}`Plan.Reserved` (injective on `(token, origin, show_index)`), yet
violates {name}`Plan.Fresh` when two origins share `ctx_red`.

To state this without weakening {name}`Schedule`, the counterexamples work over its parent
{name}`Plan` (which omits `fresh`, introduced in
{ref "endorsement-schedule"}[Admissible batch schedules]), and
{name}`planGame_eq` proves that {name}`planGame` coincides with {name}`unlinkGame` on every
{name}`Schedule`. {name}`CrossPlan` is the matching relaxation of {name}`CrossChallenge`.

{docstring MoleSpec.Endorsement.Plan.Fresh}

{docstring MoleSpec.Endorsement.Plan.Reserved}

{docstring MoleSpec.Endorsement.Plan.Reserved.fresh}

{docstring MoleSpec.Endorsement.planGame_eq}

{docstring MoleSpec.Endorsement.CrossPlan}

{docstring MoleSpec.Endorsement.CrossPlan.not_fresh_of_fixed}

The deterministic observer {name}`linker` ignores proofs and Anchor state and simply checks
whether the two nullifiers are equal (returning `false` on abort, via {name}`linkTest`). Against
non-aborting Anchors ({name}`Completes`), when the reuse side is {name}`CrossPlan.Linked`—either
from a shared `ctx_red` and equal show index ({name}`CrossPlan.linked_of_fixed`) or from a
`deriveNf` that ignores `ctx_red` at an equal show index ({name}`CrossPlan.linked_of_ctxFree`)—the
observer accepts with
probability `1` on the reuse side ({name}`crossModLink_prob_one`, a one-sided detection
probability), and its distinguishing advantage is *exactly* `1 - Pr[collision]`. A 1-query PRF
distinguisher {name}`CrossPlan.collisionPRF` then bounds `Pr[collision]` by
`1 / |Nullifier| + PRF.advantage`, giving a concrete lower bound even for equal show indices
`(0, 0)` and `presentationLimit = 1`.

{docstring MoleSpec.Endorsement.linker}

{docstring MoleSpec.Endorsement.CrossPlan.collision}

{docstring MoleSpec.Endorsement.CrossPlan.collisionPRF}

{docstring MoleSpec.Endorsement.CrossPlan.collisionPRF_queries}

{docstring MoleSpec.Endorsement.CrossPlan.collision_le}

{docstring MoleSpec.Endorsement.crossModLink_prob_one}

{docstring MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS}

{docstring MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS_of_eq}

{docstring MoleSpec.Endorsement.fixedCtxRed_planAdv_ge}

{docstring MoleSpec.Endorsement.fixedCtxRed_planAdv_ge_of_eq}

:::callout (kind := "caution") (title := "Why the advantage is 1 − Pr[collision], not 1")
On the two-grant side, if both Moderators share `ctx_red` and both grants are shown at the same
`show_index`, two independent keys can emit equal nullifiers (with probability
$`1 / |\text{Nullifier}|` for a random function, or at least $`1 / |\text{NfKey}|` when keys
collide). So `planAdv ... linker = 1` cannot hold for shared `ctx_red`, equal show indices, and
finite `NfKey`. {name}`fixedCtxRed_breaks_P_CROSS` gives the exact formula `1 - Pr[collision]`, and
{name}`fixedCtxRed_planAdv_ge` lowers it to `1 - 1 / |Nullifier| - PRF.advantage` (in `ℝ≥0`, whose
truncated subtraction on the left of `≤` against a non-negative right-hand side is equivalent to
the ordinary `ℝ` inequality). Both {name}`crossModLink_prob_one` and
{name}`fixedCtxRed_breaks_P_CROSS` require {name}`Completes` because {name}`linkTest` returns
`false` on `none` (so aborts would otherwise collapse both sides or perturb the `true` side away
from `Q.collision`).
:::

As soon as `H.red` separates the two origins, the very same {name}`CrossPlan` lifts to a
{name}`CrossChallenge` and {name}`P_CROSS` applies. Conversely, if a genuine
{name}`CrossChallenge` is still linked (because `deriveNf` ignores `ctx_red` at an equal show
index), then
{name}`P_CROSS_simAdv_ge` forces `2 * ihatSimAdv` to be at least `1 - Pr[collision]`, proving
the simulation term cannot be dropped.

{docstring MoleSpec.Endorsement.separatedCtxRed_P_CROSS}

{docstring MoleSpec.Endorsement.linked_breaks_P_CROSS}

{docstring MoleSpec.Endorsement.P_CROSS_simAdv_ge}

## Issuance context in the tag and salt in the signature
%%%
tag := "endorsement-necessity-tag"
%%%

Dropping `ctx_iss` from `tag` ({name}`ContextFreeTag`) lets a Client commit to epoch `st.ctxIss`,
obtain an Anchor signature in a different epoch `x ≠ st.ctxIss` (where the grant is billed), and
hold a valid redemption witness for `st.ctxIss`. Beyond winning the tag-collision game with
probability `1`, the 1-query {name}`ctxFreeAdversary` lifts this transfer directly into
{name}`rateGame`, breaking both {name}`S1` and {name}`S2` with probability `1` (assuming
`sig.Correct`, `redeemSys.Complete`, an honest in-policy Anchor `a : Fin N`, `allHonestAnchors`,
the scheme's `maxShowsCap`/`maxAnchorsCap`, `x ≠ issuanceContext`, and
`∀ pks, (policy pks).WellFormed`, which holds for singleton or deduplicated multi-Anchor
policies). Dropping the salt from signature verification ({name}`SaltFree`) lets anyone swap the
salt for a distinct one and obtain a second valid signature on the same tag.

{docstring MoleSpec.Endorsement.ContextFreeTag}

{docstring MoleSpec.Endorsement.SaltFree}

{docstring MoleSpec.Endorsement.ctxFreeTag_collision_prob_one}

{docstring MoleSpec.Endorsement.ctxFreeTag_grant_transfer}

{docstring MoleSpec.Endorsement.ctxFreeAdversary}

{docstring MoleSpec.Endorsement.ctxFreeAdversary_queries}

{docstring MoleSpec.Endorsement.ctxFreeTag_breaks_S1}

{docstring MoleSpec.Endorsement.ctxFreeTag_breaks_S2}

{docstring MoleSpec.Endorsement.unboundSalt_response_malleable}

{docstring MoleSpec.Endorsement.tag_and_salt_ablation}

Keep the salt caveat sharp: {name}`SaltFree` (with `|Salt| > 1`) in
{name}`unboundSalt_response_malleable` and {name}`tag_and_salt_ablation` shows *signature
malleability* alone—it is not `Salt = Unit`, does not formalize the one-more-UOV motivation from
VOLE-IHAT `{#security}`, and is not an attack on {name}`S1` or {name}`S2`.

## Consistency model (`Witness`)
%%%
tag := "endorsement-witness"
%%%

A theorem whose hypotheses are contradictory proves nothing. The namespace
`MoleSpec.Endorsement.Witness` uses a full random-function table
`NfKey := Bool × Fin 65536 → Fin 4` with `Nullifier := Fin 4`, `PK := Unit` (so `Witness.policy` is
a singleton and there is no `|anchors| ≥ 2` `¬ UniqueVerifier` witness), `Bool` contexts,
challenges, and salts, `presentationLimit = 1`, and _equal_ show indices `(0, 0)` on both sides,
paired with constant commitments and always-accepting signatures and proofs. On this model,
{name}`Witness.prf_advantage_eq_zero` holds unconditionally over the entire
{name Endorsement.Domain}`Domain`, giving
an exact privacy separation between `fixed` (`planAdv = 3 / 4 = 1 - 1 / 4`) and `separated`
(`⟨id, fun _ r => r⟩`, whose `digest` ignores `ctx_red` and is injective in the request so
`separated.bind = id`, giving
`ihatSimAdv = 0` and `planAdv = 0`). A sibling `ctxFreePriv` ignores `ctx_red` in `deriveNf` to
witness `linked_unlinkAdv_eq` (`= 3 / 4`) and `linked_simAdv_ge`. Because signatures and proofs
always accept on `Witness.scheme`, the replay, `S1`/`S2`, tag, and salt witnesses below are
*inhabitation* witnesses showing the general necessity theorems' hypotheses are satisfiable (the
general theorems themselves hold for any correct/complete primitives).

{docstring MoleSpec.Endorsement.Witness.prf_advantage_eq_zero}

{docstring MoleSpec.Endorsement.Witness.ablated}

{docstring MoleSpec.Endorsement.Witness.fixed_crossModLink_eq_one}

{docstring MoleSpec.Endorsement.Witness.fixed_advantage_eq}

{docstring MoleSpec.Endorsement.Witness.separated_bound}

{docstring MoleSpec.Endorsement.Witness.separated_simAdv_eq_zero}

{docstring MoleSpec.Endorsement.Witness.separated_planAdv_eq_zero}

{docstring MoleSpec.Endorsement.Witness.linked_unlinkAdv_eq}

{docstring MoleSpec.Endorsement.Witness.linked_simAdv_ge}

{docstring MoleSpec.Endorsement.Witness.request_replay_eq_one}

{docstring MoleSpec.Endorsement.Witness.origin_replay_eq_one}

{docstring MoleSpec.Endorsement.Witness.unbound_challenge_eq_one}

{docstring MoleSpec.Endorsement.Witness.challengeFree_malleate_eq_one}

{docstring MoleSpec.Endorsement.Witness.binding_sharp}

{docstring MoleSpec.Endorsement.Witness.ctxFreeTag_collision_eq_one}

{docstring MoleSpec.Endorsement.Witness.ctxFreeTag_transfer}

{docstring MoleSpec.Endorsement.Witness.ctxFreeTag_S1_eq_one}

{docstring MoleSpec.Endorsement.Witness.ctxFreeTag_S2_eq_one}

{docstring MoleSpec.Endorsement.Witness.tag_and_salt}

Notice that `|NfKey| > |Nullifier| = 4` in this full-table witness, so {name}`H1_of_card_le` does
not apply while the unconditional `1 / |Nullifier|` form of {name}`H1` applies directly (giving
baseline `1 / 4`, though no separate named `Witness` theorem instantiates `H1`), and the `3 / 4`
versus `0` separation holds with equal show indices `(0, 0)` and `presentationLimit = 1`:

```lean
example :
    planAdv (Witness.cross Witness.fixed).plan
      (Witness.issuers Witness.fixed) linker = 3 / 4 ∧
    planAdv (Witness.cross Witness.separated).plan
      (Witness.issuers Witness.separated) linker = 0 :=
  ⟨Witness.fixed_advantage_eq,
   Witness.separated_planAdv_eq_zero linker⟩

example : Witness.policy.WellFormed :=
  Witness.policy_wf
```
