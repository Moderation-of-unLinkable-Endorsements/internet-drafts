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
older fixed-context `IssueRelation` in `draft-authors-mole-vole-ihat` or the proof-bearing
6,909-octet `blinded_request` and unsalted 119-octet `encoded_response` currently shown in
`{#vole-ihat-request}` and `{#vole-ihat-response}`.
:::

::::scroll
:::table +header (align := left)
*
  * Property
  * Draft section
  * Main Lean result
  * Bound
*
  * Proof-free salted issuance
  * Anchor `{#vole-ihat}`, VOLE-IHAT `{#security}`
  * {name}`IhatScheme.issueResp`
  * {badge "proved"}[exact]
*
  * S1: grant traceability
  * Anchor `{#presentation-verification}`
  * {name}`S1`
  * {badge "proved"}[≤ OMUF]
*
  * S2: bounded multishow
  * Anchor `{#presentation-creation}`, `{#presentation-verification}`
  * {name}`S2`, {name}`ihatOneMoreAdv_le`
  * {badge "proved"}[≤ OMUF]
*
  * S3a / S3b: request & origin binding
  * Moderator `Issuance`, VOLE-IHAT `{#redemption}`
  * {name}`S3a`, {name}`S3b`, {name}`malleability_discharge`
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
  * {badge "proved"}[≤ 1/|K| + sim]
*
  * Necessity of bound inputs
  * Anchor `{#security-considerations}`, VOLE-IHAT `{#security}`
  * {name}`unboundDigest_S3a_prob_one`, {name}`fixedCtxRed_breaks_P_CROSS`,
    {name}`ctxFreeTag_grant_transfer`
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

{docstring MoleSpec.Endorsement.IhatScheme +hideFields}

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
  * Sets `proofFreeIssue = true`, makes `IssueProof` a subsingleton, and forces the issuance
    verifier to accept every request.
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
  * Draws a fresh uniform salt from a finite space of size at least 2 on every call to `sign`, and
    passes that salt to `verifyBody`.
:::
::::

Because the issuance proof is trivial, the Anchor's response algorithm reduces to sampling a salt
and signing the *unsalted* tag `tag(c, ctx_iss)`. The Client never chooses the salt, and the
Anchor never asks for a commitment opening.

{docstring MoleSpec.Endorsement.IhatScheme.issueResp}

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

{docstring MoleSpec.Endorsement.IhatPrivScheme +hideFields}

Its two extra fields are {name IhatPrivScheme.uniformKeys}`uniformKeys` (stating
`cfg.nfKeyGen = ProbComp.uniform C.NfKey`) and {name IhatPrivScheme.dummy}`dummy`. In the
binding discharge ({ref "endorsement-malleability"}[Discharging non-malleability]),
`uniformKeys` rewrites the Client's key draw directly; in the batch privacy game
({ref "endorsement-hybrid"}[The three-hop simulation]), {name}`viewProgram` samples
`ProbComp.uniform (Fin u → C.NfKey)` directly, matching `uniformKeys` for each of the `u` slots.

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

{docstring MoleSpec.Endorsement.Binding +hideFields}

{docstring MoleSpec.Endorsement.Binding.bind}

{docstring MoleSpec.Endorsement.Binding.params}

The proof system's statement, witness, and straight-line extractor are abbreviated for
readability, and zero-knowledge is measured by a single multi-theorem distinguishing game over
valid statement-witness pairs ({name}`ProofInput`).

{docstring MoleSpec.Endorsement.Statement}

{docstring MoleSpec.Endorsement.Witness}

{docstring MoleSpec.Endorsement.Extractor}

{docstring MoleSpec.Endorsement.proofGame}

{docstring MoleSpec.Endorsement.zkAdv}

The parameter lengths recorded in {name}`IhatParams.draft` match the two binding outputs:

```lean
example : IhatParams.draft.contextLen = 16 := rfl

example : IhatParams.draft.challengeDigestLen = 32 := rfl

example : IhatParams.draft.maxAnchors = 64 := rfl
```

# Grant traceability and bounded multishow (S1 and S2)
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

{docstring MoleSpec.Endorsement.Ledger +hideFields}

{docstring MoleSpec.Endorsement.record}

{docstring MoleSpec.Endorsement.replay_invariant}

For each attempt, {name}`candidates` discards any Client-supplied digest and recomputes
`challenge_digest` from the Moderator's own origin `m` and the raw request bytes. {name}`evidence`
packages the surviving accepted redemptions into an output for the library's `IHAT-OMUF`
experiment, and {name}`oneMore_of_overflow` proves that exceeding $`L \cdot g` on a well-formed,
all-honest Anchor Set directly wins that experiment.

{docstring MoleSpec.Endorsement.oneMore_of_overflow}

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
grants from other issuance contexts do not increment the budget.

{docstring MoleSpec.Endorsement.rateGame}

{docstring MoleSpec.Endorsement.rateGame_le}

{docstring MoleSpec.Endorsement.S1}

{docstring MoleSpec.Endorsement.S2}

:::callout (kind := "scope") (title := "Per-Moderator, per-policy scope")
Both {name}`S1` and {name}`S2` fix one Moderator origin `m` and one policy selector `policy`
(which may depend on the honest Anchor public keys `pks`). The budget $`L \cdot g` is per
redemption context, not shared across Moderators, and the bound is for each fixed Moderator
rather than a simultaneous union bound over all Moderators.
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
  * `multiExtractFailExperiment`
  * Producing an accepted redemption proof from which `ext` fails to extract a valid witness.
:::
::::

{docstring MoleSpec.Endorsement.signing_queries}

{docstring MoleSpec.Endorsement.ihatOneMoreAdv_le}

{docstring MoleSpec.Endorsement.ihatOneMoreAdv_le_of_sound}

Chaining {name}`S2` with {name}`ihatOneMoreAdv_le_of_sound` gives a single-step, typechecked
bound from the Moderator's replay-checked rate game to the three remaining primitives whenever
the extractor is perfectly sound:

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

The binding game fixes one honest {name}`Target` presentation (with fields
{name Target.intent}`intent`, {name Target.policy}`policy`, {name Target.issuer}`issuer`,
{name Target.index}`index`, {name Target.valid}`valid`, {name Target.showCap}`showCap`, and
{name Target.anchorCap}`anchorCap`). Notice that the Anchor public keys in `policy` are already
fixed; the game samples a fresh Client key and commitment opening in {name}`prepare`. The
adversary {name}`Binder` plays *both* the issuing Anchor ({name Binder.issue}`issue`, which sees
the blinded commitment and returns a verifying signature plus arbitrary state `σ`) and the
network ({name Binder.finish}`finish`, which sees `σ`, the honest nullifier `nf`, and the proof,
and outputs a {name}`Submission` of a new `intent`, `policy`, and `proof`).

{docstring MoleSpec.Endorsement.Target +hideFields}

{docstring MoleSpec.Endorsement.Submission +hideFields}

{docstring MoleSpec.Endorsement.Binder +hideFields}

The receiving Moderator recomputes `H.bind` on the submitted `(origin, request)` and checks the
candidate proof against the *same* target nullifier `nf` ({name}`accepts`). Other nullifiers are
outside this single-target event.

{docstring MoleSpec.Endorsement.bindingTrace}

{docstring MoleSpec.Endorsement.ihatMalleateAdv}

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
colliding origins) versus a collision in the 32-octet `H.digest` (256 bits) on distinct request
bytes. In the proof of `crAdv_le`, the second branch is only entered when `m = m'`, though the
stated event keeps the slightly looser condition `x.1.2 ≠ x.2.2` (still a valid collision of the
two-argument function `H.digest`).

{docstring MoleSpec.Endorsement.bindingGame}

{docstring MoleSpec.Endorsement.bindingGame_le}

{docstring MoleSpec.Endorsement.S3a}

{docstring MoleSpec.Endorsement.S3b}

When `H.bind` is idealized as injective, the collision term drops out completely:

{docstring MoleSpec.Endorsement.S3a_ideal}

{docstring MoleSpec.Endorsement.S3b_ideal}

## Discharging non-malleability
%%%
tag := "endorsement-malleability"
%%%

{name}`ihatMalleateAdv` is discharged in four crisp steps across
{module}`MoleSpec.Endorsement.Extraction` and {module}`MoleSpec.Endorsement.Target`. Every oracle
reduction makes at most *one* query.

::::hops
:::hop (step := "Step 1 · Simulate the honest proof") (cost := "zkAdv (1 query)")
Replace the single honest redemption proof in {name}`bindingTrace` with `simProve` on the public
statement. The distinguisher {name}`bindingZK` makes 1 proof query ({name}`bindingZK_queries`,
{name}`bindingZK_eq`).
:::
:::hop (step := "Step 2 · Extract from the fresh statement") (cost := "simExtractFail (1 query)")
Because `H.bind` changed, the submitted statement differs from the single simulated statement,
even if the adversary copied the proof bytes verbatim. By {name}`changed_cases`, either the
straight-line extractor fails ({name}`extractReduction`, 1 query via
{name}`extractReduction_queries`), or it returns a witness whose `(nfKey, ctxRed, showIndex)`
maps under `deriveNf` to the target nullifier `nf` ({name}`committedTarget`).
:::
:::hop (step := "Step 3 · Hide the issuance commitment") (cost := "targetHideCost (1 challenge)")
Because the proof is now simulated, the commitment opening is unused. {name}`targetHider` swaps
the commitment to `(k, ctx_iss)` for a commitment to `S.dummy`, while keeping `nf` in its state
for the terminal preimage check.
:::
:::hop (step := "Step 4 · Replace the nullifier with uniform") (cost := "PRF.advantage (1 query)")
The key `k` now appears only in `deriveNf k (H.red m) idx`. Using `S.uniformKeys`,
{name}`targetPRF` replaces that single evaluation with a uniform random function on `Unit`
({name}`targetPRF_queries`, {name}`targetPRF_ideal`), leaving {name}`uniformTarget`: finding _any_
preimage of a uniformly random nullifier.
:::
::::

:::callout (kind := "note") (title := "Preimage resistance versus PRF security")
Ordinary PRF unpredictability asks an adversary to predict `deriveNf k x` at an unseen input `x`
under a *hidden* key `k`. In Step 2, however, the extracted witness may supply an
*adversary-chosen* key `k'`, context `ctx'`, and show index `i'` such that
`deriveNf k' ctx' i' = nf` ({name}`hits`). A PRF can be secure and still fail that test if, for
instance, a degenerate key hits every output; keeping {name}`uniformTarget` explicit avoids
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
    [DecidableEq C.Context] [DecidableEq C.Challenge]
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
          PRF.advantage (targetFunction S H T)
            (targetPRF S I))) +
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

{docstring MoleSpec.Endorsement.Schedule +hideFields}

::::scroll
:::table +header (align := left)
*
  * Kind
  * Fields
  * Meaning
*
  * Public (shared)
  * {name Schedule.pk}`pk`, {name Schedule.epoch}`epoch`, {name Schedule.policy}`policy`,
    {name Schedule.intent}`intent`
  * Fixed across both sides `b`: `u` issuance keys/epochs and `v` redemption policies and
    `(origin, request)` pairs.
*
  * Private (per side `b`)
  * {name Schedule.slot}`slot`, {name Schedule.issuer}`issuer`, {name Schedule.index}`index`
  * Which of the `u` grants backs presentation `i`, where its Anchor sits in `anchorSet`, and
    which 16-bit `show_index` is used.
*
  * Validity
  * {name Schedule.valid}`valid`, {name Schedule.showCap}`showCap`,
    {name Schedule.anchorCap}`anchorCap`, {name Schedule.member}`member`,
    {name Schedule.sameEpoch}`sameEpoch`, {name Schedule.inRange}`inRange`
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

{docstring MoleSpec.Endorsement.Layout +hideFields}

{docstring MoleSpec.Endorsement.Issuers}

{docstring MoleSpec.Endorsement.View}

:::callout (kind := "scope") (title := "Batch schedule and abort model")
The schedule is fixed before issuance: this game does not model an adversary that adaptively
reschedules later presentations after inspecting earlier ones. Malicious Anchors
({name}`Issuers`) see all `u` blinded commitments at once, keep arbitrary state `σ` (including
all signing keys), and either return valid signatures on all `u` slots or trigger a public abort
(`none`), which behaves identically on both sides.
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
{name}`game0` runs {name}`realView`: sample `u` uniform keys and openings, send `P.blind k r` to
the colluding Anchors, and (if they do not abort) generate `v` real redemption proofs using the
true witnesses.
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

{docstring MoleSpec.Endorsement.CrossChallenge +hideFields}

{docstring MoleSpec.Endorsement.P_CROSS}

{docstring MoleSpec.Endorsement.MultiChallenge +hideFields}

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

{docstring MoleSpec.Endorsement.H1_discharge}

:::callout (kind := "caution") (title := "The key-size hypothesis and query cost")
{name}`H1` and {name}`H1_discharge` convert $`1 / |\text{Nullifier}|` into the guessing baseline
$`1 / |\text{NfKey}|` using `size : Fintype.card C.NfKey ≤ Fintype.card C.Nullifier`. In
{name}`IhatParams.draft`, `nullifierLen` is 24 octets (192 bits), so `size` holds for any
nullifier key of at most 24 octets (for example 16 or 24 octets, or 32 octets if `nf_len` is
raised to 32). If a 32-octet key were paired with a 24-octet nullifier, `size` would not hold,
though {name}`keyTest_ideal` plus {name}`simGap_le` still bounds `keyGame` by
$`2^{-192} + \text{primitiveCost}`. The reserved check adds *one* PRF query per single-key hybrid
(`w = v + 1`), and zero extra proof queries or commitment slots.
:::

# Necessity and sharpness
%%%
tag := "endorsement-necessity"
%%%

{module}`MoleSpec.Endorsement.Necessity` removes each bound input one at a time and exhibits an
explicit counterexample. Every attack on binding uses only perfect completeness of the redemption
proof system (`S.cfg.redeemSys.Complete`) and makes no assumption about how the Anchor signs.

## Challenge digest and origin (S3a and S3b)
%%%
tag := "endorsement-necessity-s3"
%%%

{name}`Binder.replay` runs the issuance phase of any adversary `A` and forwards the honest proof
unchanged, relabelled with a different `(origin, request)` pair `x`. Whenever `x` is
{name}`Replayable`—either because `H.bind x = H.bind T.intent` or because verification is
{name}`ChallengeFree` and `H.red` matches—the replay wins with probability 1.

{docstring MoleSpec.Endorsement.Binder.replay}

{docstring MoleSpec.Endorsement.ChallengeFree}

{docstring MoleSpec.Endorsement.unboundDigest_S3a_prob_one}

{docstring MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one}

{docstring MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3}

Together, these also show that *both* summands of {name}`bindingGame_le` are tight. On a
colliding `(origin, request)`, {name}`replay_malleate_eq_zero` gives `0` while
{name}`replay_collision_eq_one` gives `1`, so the bound reads `1 = 0 + 1`. Conversely, when
verification ignores the challenge and the digest changes, {name}`challengeFree_malleate_eq_one`
drives the malleability term to `1`.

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

To state this without weakening {name}`Schedule`, {name}`Plan` drops `fresh` and
{name}`planGame_eq` proves that {name}`planGame` coincides with {name}`unlinkGame` on every
{name}`Schedule`. {name}`CrossPlan` is the matching relaxation of {name}`CrossChallenge`.

{docstring MoleSpec.Endorsement.Plan +hideFields}

{docstring MoleSpec.Endorsement.Plan.Fresh}

{docstring MoleSpec.Endorsement.Plan.Reserved}

{docstring MoleSpec.Endorsement.Plan.Reserved.fresh}

{docstring MoleSpec.Endorsement.planGame_eq}

{docstring MoleSpec.Endorsement.CrossPlan +hideFields}

{docstring MoleSpec.Endorsement.CrossPlan.not_fresh_of_fixed}

The deterministic observer {name}`linker` ignores proofs and Anchor state and simply checks
whether the two nullifiers are equal (returning `true` on abort, via {name}`linkTest`). When the
reuse side is {name}`CrossPlan.Linked`—either from a shared `ctx_red` and equal show index
({name}`CrossPlan.linked_of_fixed`) or from a `deriveNf` that ignores `ctx_red`
({name}`CrossPlan.linked_of_ctxFree`)—the observer accepts with probability `1` on the reuse
side. Against Anchors that do not abort ({name}`Completes`), its distinguishing advantage is
*exactly* `1 - Pr[collision]`.

{docstring MoleSpec.Endorsement.linker}

{docstring MoleSpec.Endorsement.CrossPlan.collision}

{docstring MoleSpec.Endorsement.crossModLink_prob_one}

{docstring MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS}

{docstring MoleSpec.Endorsement.fixedCtxRed_advantage_eq_one}

:::callout (kind := "caution") (title := "Why the advantage is 1 − Pr[collision], not 1")
On the two-grant side, if both Moderators share `ctx_red` and both grants are shown at the same
`show_index`, two independent uniform keys coincide with probability $`1 / |\text{NfKey}|` and
then emit equal nullifiers. So `planAdv = 1` cannot hold unconditionally.
{name}`fixedCtxRed_breaks_P_CROSS` gives the exact formula, while
{name}`fixedCtxRed_advantage_eq_one` adds the non-collision hypothesis (realized below in
`Witness` using distinct show indices `0` and `1` on the two-grant side). Note also that
{name}`crossModLink_prob_one` holds even for aborting Anchors only because {name}`linkTest`
returns `true` on `none`; {name}`fixedCtxRed_breaks_P_CROSS` needs {name}`Completes` so the
two-grant side actually produces presentations.
:::

As soon as `H.red` separates the two origins, the very same {name}`CrossPlan` lifts to a
{name}`CrossChallenge` and {name}`P_CROSS` applies. Conversely, if a genuine
{name}`CrossChallenge` is still linked (because `deriveNf` ignores `ctx_red`), then
{name}`P_CROSS_simAdv_ge` forces `2 * ihatSimAdv` to be at least `1 - Pr[collision]`, proving
the simulation term cannot be dropped.

{docstring MoleSpec.Endorsement.separatedCtxRed_P_CROSS}

{docstring MoleSpec.Endorsement.linked_breaks_P_CROSS}

{docstring MoleSpec.Endorsement.P_CROSS_simAdv_ge}

## Issuance context and salt in the tag
%%%
tag := "endorsement-necessity-tag"
%%%

Dropping `ctx_iss` from `tag` ({name}`ContextFreeTag`) lets a Client commit to epoch `st.ctxIss`,
obtain an Anchor signature in a different epoch `x` (where the grant is billed), and hold a valid
redemption witness for `st.ctxIss`. It also wins the library's tag-collision game with
probability `1`. Dropping the salt from signature verification ({name}`SaltFree`) lets anyone
swap the salt for a distinct one and obtain a second valid signature on the same tag.

{docstring MoleSpec.Endorsement.ContextFreeTag}

{docstring MoleSpec.Endorsement.SaltFree}

{docstring MoleSpec.Endorsement.ctxFreeTag_collision_prob_one}

{docstring MoleSpec.Endorsement.ctxFreeTag_grant_transfer}

{docstring MoleSpec.Endorsement.unboundSalt_response_malleable}

{docstring MoleSpec.Endorsement.unsaltedTag_collision_ablation}

Two scope limits are worth keeping in view: {name}`ctxFreeTag_grant_transfer` proves transfer of
the *redemption relation* (paired with the tag-collision experiment, not yet an explicit
{name}`GrantAdversary` winning `rateGame` with probability `1`), and
{name}`unboundSalt_response_malleable` is a statement about the signature alone, not a break of
{name}`S1` or {name}`S2`.

## Consistency model (`Witness`)
%%%
tag := "endorsement-witness"
%%%

A theorem whose hypotheses are contradictory proves nothing. The namespace
`MoleSpec.Endorsement.Witness` builds a tiny, intentionally insecure model—`Bool` keys and
contexts, `Bool × Bool` nullifiers revealing `(ctx_red, decide (i = 0))`, a `Bool` salt, and
always-accepting signatures and proofs—showing that {name}`IhatScheme`, {name}`IhatPrivScheme`,
{name}`Target`, {name}`Binder`, {name}`CrossChallenge`, and every ablation hypothesis are jointly
inhabited, and that {name}`P_CROSS` applies once `ctx_red` separates the two origins.

{docstring MoleSpec.Endorsement.Witness.ablated}

{docstring MoleSpec.Endorsement.Witness.fixed_advantage_eq_one}

{docstring MoleSpec.Endorsement.Witness.separated_bound}

{docstring MoleSpec.Endorsement.Witness.request_replay_eq_one}

{docstring MoleSpec.Endorsement.Witness.origin_replay_eq_one}

In the same model, the key-size hypothesis of {name}`H1` also holds (`2 ≤ 4`), and the two-grant
side of {name}`Witness.plan` separates its nullifiers cleanly by using show indices `0` and `1`:

```lean
example :
    Fintype.card Witness.carriers.NfKey ≤
      Fintype.card Witness.carriers.Nullifier := by
  decide

example :
    planAdv (Witness.cross Witness.fixed).plan
      (Witness.issuers Witness.fixed) linker = 1 :=
  Witness.fixed_advantage_eq_one

example : Witness.policy.WellFormed :=
  Witness.policy_wf
```
