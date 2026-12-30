import VersoManual
import MoleSpec.Credential
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open scoped NNReal
open MoleSpec
open MoleSpec.Credential

#doc (Manual) "Credentials" =>
%%%
tag := "credential"
shortTitle := "Credentials"
%%%

After redeeming an Endorsement, a Client receives a Credential from a Moderator. A Credential
carries a hidden integer balance of credits. To present it, the Client reveals a fresh nullifier,
commits to the remaining change, and proves in zero knowledge that the balance covers the spend;
the Moderator checks the proof, records the nullifier, and may sign a replacement Credential that
adds a refund. When the balance drops to zero, the Credential is revoked and can no longer fund a
positive spend.

This chapter presents {module}`MoleSpec.Credential`: the abstract Credential layer (balances of
arbitrary bit width `w`, including 16-bit {name}`U16` and its exact two-valued {name}`Standing`
specialization), its multi-Moderator security and privacy theorems, the salted proof-free
VOLE-ACT construction and its discharges against `cslib-frontier`, the probability-one ablation
attacks, and concrete 16-bit consistency witnesses.

{credentialFlowFigure}

:::callout (kind := "scope") (title := "Which variant of VOLE-ACT is formalized")
* *Salted, proof-free issuance:* {name}`voleAct` signs
  `TagMsg = (com, salt, is_init, ctx_cred, amount)` with a fresh uniform salt on every issuance
  and update. Initial issuance sends only a commitment (no issuance proof), places the initial
  balance in the tag, and enforces `is_init = true → t = 0` inside {name}`spendRel`. By contrast,
  `draft-authors-mole-vole-act` (`{#tag}`, `{#issuance}`, `{#spending}`) still describes unsalted
  `Tag(c, x)` and a proof-bearing `IssueRelation` (with `{#proof-status}` noting that adding a
  tag randomizer is an open direction).
* *Balance width and zero-balance issuance:* `draft-authors-mole-vole-act` fixes `L = 8` bytes
  (64 bits) in `{#parameters}` and rejects `T_init = 0` in `{#issuance}`, whereas
  `draft-authors-mole-moderator-protocol`
  (`{#moderator-configuration-format}`) allows `balance_width` in `1..64` (with `16` in its
  example). The Lean model is parameterized by any bit width `w : ℕ`, specializes headline bounds
  to `w = 16` ({name}`U16`), and permits `c = 0` at issuance (needed for `Standing.blocked` and
  used in the `noInit` and `noRange` counterexamples).
* *Width bounds and update-time overflow:* {name}`ComMsg`, {name}`TagMsg`, and
  {name}`VoleActPrims` are indexed by `w` and store {name}`Balance` `w` amounts. {name}`spendRel`
  enforces all four `< 2 ^ w` bounds (`t`, `x`, `t'`, `s`, even when `b.range = false`, allowing
  `t + x` up to `2 * (2 ^ w - 1)` via the `(w + 1)`-st carry bit, matching the draft's
  ripple-carry sum; a verifier circuit rejecting carry-out `t + x ≥ 2 ^ w` cannot satisfy
  `P.nizk.Complete (spendRel w .full P)`). `voleAct.verify` checks `s < 2 ^ w`, `voleAct.update`
  checks `r < 2 ^ w` (returning `none` otherwise, in which case `modOracle` leaves `pending[h]`
  intact), and `validUpdate` checks
  `u.1 < 2 ^ w`. `finalizeUpdate` checks `t' + r < 2 ^ w` immediately so every valid Credential
  carries a {name}`Balance` `w`, whereas `draft-authors-mole-vole-act`'s `FinalizeSpend` checks
  only `x' < 2^(8*L)` and defers `t + x - d < 2^(8*L)` to the next `SpendRequest`.
* *Abstract primitives, salt, and challenge binding:* signatures, commitments, and proofs are
  taken from `cslib-frontier`; `P.sig` absorbs `Keccak-p[800,12]` `Tag` collision resistance and
  the salted hash-and-sign-to-UOV random-oracle bridge, leaving `V.Salt` inert in the proofs.
  (Because `V.Salt` sits inside `TagMsg`, a general EUF-CMA forger may pick salts; callers with a
  signer-chosen-salt EUF-CMA bound should set `V.Salt = Unit` and put the salt inside `V.Sg`, or,
  if keeping `V.Salt` in `TagMsg`, rely on the three reductions sampling `salt` uniformly together
  with a bound ruling out fresh-salt forgeries on already-signed messages (e.g., strong EUF-CMA or
  salted hash-and-sign in the random-oracle model), since `sigGame` checks freshness of the full
  `TagMsg` including `salt`.) The challenge `chal`
  (`challenge_digest`) is placed in {name}`SpendStmt` rather than a separate message input;
  {name}`spendRel` does not inspect `chal`, and no standalone challenge-malleability theorem is
  proved in this layer.
:::

::::scroll
:::table +header (align := left)
*
  * Property
  * Draft section
  * Main Lean result
  * Bound
*
  * Correctness & `U16` tracking
  * VOLE-ACT `{#issuance}`, `{#spending}`
  * {name}`voleAct_correct`, {name}`spendRel_of_spendOk`
  * {badge "proved"}[exact]
*
  * Binary `ok` / `blocked`
  * Model specialization (cf. Moderator `{#moderator-configuration-format}`)
  * {name}`eval_run_binGame`, {name}`s4_binary_voleAct`
  * {badge "proved"}[exact spec.]
*
  * `S5`: single-use nullifier
  * VOLE-ACT `{#spending}` (atomic store)
  * {name}`s5_single_use_prob`, {name}`s5_single_use_pr`, {name}`s5_voleAct_prob`
  * {badge "zero"}[Pr = 0]
*
  * `S4`: credit conservation (+ any)
  * Arch. `Security Goals and Threat Model`, VOLE-ACT `{#proof-status}`
  * {name}`s4_voleAct`, {name}`s4_voleAct_u16`, {name}`s4_credit_conservation_any`,
    {name}`s4_binary_any`, {name}`s4_binary_blocked_only`
  * {badge "proved"}[≤ ∑ m, prim₄]
*
  * `H2`: unissued-context unforgeability (incl. `s = 0`)
  * Arch. `Security Goals and Threat Model`, VOLE-ACT `{#proof-status}`
  * {name}`h2_unforgeability`, {name}`h2_unforgeability_any`, {name}`h2_voleAct`
  * {badge "proved"}[≤ ∑ m, prim₃]
*
  * `S6`: revocation sticks (+ any)
  * Arch. `Security Goals and Threat Model`, VOLE-ACT `{#spending}`
  * {name}`zero_balance_no_witness`, {name}`s6_voleAct_u16`, {name}`s6_revocation_sticks_any`
  * {badge "proved"}[≤ ∑ m, prim₄]
*
  * Stored-Credential authenticity
  * VOLE-ACT `{#issuance}`
  * {name}`voleAct_stored_cred_issued`
  * {badge "proved"}[≤ sigUfAdv]
*
  * `P_CRED`: chain unlinkability
  * Arch. `{#privacy-properties}`
  * {name}`pCredAdv_le`, {name}`pCredAdv_voleAct_u16_le`
  * {badge "proved"}[≤ sim₀ + sim₁]
*
  * Selective failure, key check & ablations
  * VOLE-ACT `{#tag}`, `{#spending}` (selective failure: game-level `P_CRED`)
  * {name}`selective_failure_links_voleAct`, {name}`selective_failure_links_invalid_voleAct`,
    {name}`noKeyCheck_links`, {name}`noInit_breaks_s4`, {name}`noCtx_breaks_s4`,
    {name}`noRange_breaks_s6`
  * {badge "attack"}[Pr / Adv = 1]
:::
::::

# Balances, syntax, and the Moderator's books
%%%
tag := "credential-scheme"
%%%

Balances reuse {name}`Balance` and {name}`U16` from {ref "balances"}[Architecture]. A balance of
width `w` is a natural number strictly below $`2^w` (so `0` through `65535` for `w = 16`). Spending
`s` credits and receiving a refund `r` transitions `c` to `c'` via {name}`Balance.update` exactly
when the balance covers the spend and the result does not overflow
({name}`Balance.update_eq_some_iff`, {name}`Balance.val_add_of_update_eq_some`):

$$`0 \le s \le c, \qquad c' = c - s + r < 2^w.`

```lean
example : Balance.update (⟨100, by decide⟩ : U16) 30 10 =
    some ⟨80, by decide⟩ := by decide

example : Balance.update (⟨10, by decide⟩ : U16) 11 5 =
    none := by decide

example : Balance.update (⟨65535, by decide⟩ : U16) 0 1 =
    none := by decide
```

The abstract interface in {module}`MoleSpec.Credential.Defs` separates initial issuance (`issue`,
where `is_init` is true) from replacement after a presentation (`update`, where `is_init` is
false). Every issuance, presentation, and update operation takes a credential context `ctx_cred`
(`T.Ctx`), matching the `credentialContext` field (`credential_context` in JSON) of a Moderator's
published {name}`CredentialKey`.

{docstring MoleSpec.Credential.ActTypes}

{docstring MoleSpec.Credential.ActScheme}

{docstring MoleSpec.Credential.ActScheme.Correct}

To state privacy without fixing a construction, {name}`ActPrivScheme` adds a simulator that builds
issuance requests and presentations from public inputs and a simulation trapdoor `T.SimTrap` (from
`simSetup`)—never touching a Credential or a Client's identity—together with two public-transcript
acceptance checks.

{docstring MoleSpec.Credential.ActPrivScheme}

A single Moderator's books ({name}`Ledger`) track, per credential context, total credits granted at
initial issuance, the issuance count `issuedCount` (incremented even for `c = 0`), credits
refunded in updates, and credits spent in accepted presentations, alongside the nullifier store
`seen` and the list `pending` of accepted presentations awaiting an update. In {name}`modOracle`,
checking freshness of `(ctx, nf)` and recording it happen in one atomic step, and clearing
`pending[h]` to `none` guarantees that each accepted presentation receives at most one update.

{docstring MoleSpec.Credential.Ledger}

{docstring MoleSpec.Credential.Ledger.Conserved}

{docstring MoleSpec.Credential.Ledger.HasAccepted}

{docstring MoleSpec.Credential.ModQuery}

{docstring MoleSpec.Credential.ModState}

{docstring MoleSpec.Credential.modOracle}

{docstring MoleSpec.Credential.consGame}

## Stateful reductions and deferred sampling
%%%
tag := "credential-reduction"
%%%

The stateless wrapper {name}`OracleGame.comap` from {ref "reductions"}[Games] is not enough here:
a reduction to signature unforgeability must simulate an entire Moderator and remember its ledger
and transcript, and a multi-Moderator reduction must keep the states of the other `n - 1`
Moderators. {module}`MoleSpec.Credential.Reduction` packages stateful reductions once and proves
both correctness and multiplicative query-budget preservation.

{docstring MoleSpec.Credential.Reduction}

{docstring MoleSpec.Credential.Reduction.adv}

{docstring MoleSpec.Credential.Reduction.game}

{docstring MoleSpec.Credential.Reduction.run_game}

{docstring MoleSpec.Credential.Reduction.isQueryBounded_adv}

The same module adds reusable game-hopping lemmas over {name}`OracleGame`, including
{name}`OracleGame.run_of_readOnly` (for reductions against read-only-state primitive oracles),
{name}`OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad` (used by the stopping `H2`
reduction), and the deferred-sampling theorem {name}`OracleGame.eval_run_eq_of_kernel` (used later
in {ref "credential-privacy-hops"}[the privacy discharge] to draw nullifiers when they are revealed
rather than when they are committed).

{docstring MoleSpec.OracleGame.run_of_readOnly}

{docstring MoleSpec.OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad}

{docstring MoleSpec.OracleGame.eval_run_eq_of_kernel}

## Many Moderators with adaptive corruption
%%%
tag := "credential-multi"
%%%

A MOLE deployment has `n` Moderators with independent keys, and an adversary may adaptively
corrupt some of them to obtain their secret keys. {module}`MoleSpec.Credential.MultiModerator`
lifts any single-Moderator {name}`OracleGame` to `n` copies sharing the public parameters. (It uses
its own {name}`MultiQuery.corrupt` constructor rather than {name}`CorruptQuery.moderator`.)

To bound the probability of winning at an uncorrupted copy, {name}`multiReduction` plants the
external single-Moderator game at position `m` and samples `n` local copies, holding the local copy
at `m` as a spare. If the adversary ever calls `corrupt m`, the reduction returns the spare's key.
The real `n`-copy game and the spare-key game are identical until `m` is corrupted, and winning at
`m` requires `m ∉ corrupted`, so the two games assign the exact same probability to winning at `m`.
Summing over `m : Fin n` yields {name}`eval_run_multiGame_le`, with no extra oracle queries.

{docstring MoleSpec.Credential.MultiQuery}

{docstring MoleSpec.Credential.MultiState}

{docstring MoleSpec.Credential.multiGame}

{docstring MoleSpec.Credential.multiReduction}

{docstring MoleSpec.Credential.eval_run_multiGame_le}

{docstring MoleSpec.Credential.isQueryBounded_multiReduction}

When the single-Moderator game has `Unit` output, {name}`multiGameAny` drops the requirement that
the adversary name the winning Moderator `m` at the end: it wins whenever _some_ uncorrupted
`m : Fin n` wins, with the same `Fin n` sum and `q`-query budget via {name}`multiReductionAny`.

{docstring MoleSpec.Credential.multiGameAny}

{docstring MoleSpec.Credential.multiReductionAny}

{docstring MoleSpec.Credential.eval_run_multiGameAny_le}

{docstring MoleSpec.Credential.isQueryBounded_multiReductionAny}

## The exact binary specialization
%%%
tag := "credential-binary"
%%%

A Moderator that only distinguishes Clients in good standing from blocked ones does not need a
second protocol. In {ref "standing"}[Architecture], {name}`Standing.toBalance` embeds `ok` as `1`
and `blocked` as `0` inside {name}`U16`, and {name}`Standing.map_toBalance_update` proves that
presenting with `reinstate : Bool` matches {name}`Balance.update` with spend `1` and refund `1` or
`0` (while {name}`Standing.update_toBalance_blocked` ensures a blocked Client cannot present):

```lean
example (st : Standing) (reinstate : Bool) :
    (st.update reinstate).map Standing.toBalance =
      st.toBalance.update 1 (if reinstate then 1 else 0) :=
  Standing.map_toBalance_update st reinstate
```

{module}`MoleSpec.Credential.Defs` and {module}`MoleSpec.Credential.Security` lift that equality
from a single balance to the full interactive game. Translating each {name}`BinQuery` through
{name}`BinQuery.toMod` and collapsing `granted + refunded` into `okIssued` via
{name}`ModState.toBin` preserves the exact outcome distribution—not merely an inequality. Issuing
or replacing a Credential as `blocked` adds zero to `okIssued` ({name}`okIssued_blocked`). The
VOLE-ACT instantiation is {name}`s4_binary_voleAct` in
{ref "credential-conservation-discharge"}[the conservation discharge].

{docstring MoleSpec.Credential.BinQuery}

{docstring MoleSpec.Credential.BinQuery.toMod}

{docstring MoleSpec.Credential.BinLedger}

{docstring MoleSpec.Credential.binGame}

{docstring MoleSpec.Credential.binToMod}

{docstring MoleSpec.Credential.ModState.toBin}

{docstring MoleSpec.Credential.eval_run_binGame}

{docstring MoleSpec.Credential.binExperiment}

{docstring MoleSpec.Credential.BinAdversary.toCons}

{docstring MoleSpec.Credential.pr_binExperiment}

{docstring MoleSpec.Credential.isQueryBounded_toCons}

{docstring MoleSpec.Credential.multiBinExperiment}

{docstring MoleSpec.Credential.multiBinReduction}

{docstring MoleSpec.Credential.s4_binary}

{docstring MoleSpec.Credential.isQueryBounded_multiBinReduction}

{docstring MoleSpec.Credential.okIssued_blocked}

# Security at the abstract layer: S5, S4, H2, and S6
%%%
tag := "credential-security"
%%%

Before opening VOLE-ACT, {module}`MoleSpec.Credential.Invariant` and
{module}`MoleSpec.Credential.Security` prove the four Moderator-side security goals for any
{name}`ActScheme`: `S5` unconditionally, and `S4`, `H2`, and `S6` by reducing `n` Moderators with
adaptive corruption to a single-Moderator advantage.

## S5: single-use nullifiers
%%%
tag := "credential-s5"
%%%

Because {name}`modOracle` checks `(ctx, nf) ∉ st.ledger.seen` and inserts `(ctx, nf)` in the same
step, the nullifier store never repeats an entry. This holds on every run, for every scheme and
every adversary, with probability zero of violation. Note that in {name}`multiGame`, corrupting a
Moderator reveals its secret key while queries to that copy still execute {name}`modOracle`, which
is why {name}`s5_single_use` quantifies over every `m : Fin n`; a real Moderator that deviates from
its own bookkeeping is outside that check.

{docstring MoleSpec.Credential.Ledger.WellFormed}

{docstring MoleSpec.Credential.Ledger.accepted}

{docstring MoleSpec.Credential.wellFormed_modOracle}

{docstring MoleSpec.Credential.wellFormed_consGame}

{docstring MoleSpec.Credential.s5_single_use}

{docstring MoleSpec.Credential.s5_single_use_prob}

{docstring MoleSpec.Credential.s5_single_use_pr}

{docstring MoleSpec.Credential.nodup_seen_honestGame}

## S4 and H2: credit conservation and unforgeability
%%%
tag := "credential-s4-h2"
%%%

In {name}`consExperiment`, the adversary plays every Client at once, chooses arbitrary issuance
balances and refund amounts (which the Moderator faithfully records in `granted` and `refunded`),
and wins by naming a context where `spent > granted + refunded`. Goal `S4`
({name}`s4_credit_conservation`) lifts this to `n` Moderators with adaptive corruption (the
adversary names `(m, ctx)` at the end).

Goal `H2` ({name}`h2_unforgeability`) is strictly stronger than a zero-issuance corollary of `S4`
(and incomparable with a zero-budget `granted = refunded = 0 < spent` check, since `issue ctx 0`
sets `issuedCount ctx = 1`):
{name}`forgeGame` and {name Credential.forgeExperiment}`forgeExperiment` check
`issuedCount ctx = 0 ∧ HasAccepted ctx`, so they catch *both* zero-credit (`s = 0`) forgeries and
`s = 0 → refund` bootstrapping in any context where the Moderator never completed an initial
issuance (even of balance `0`). Once `issuedCount ctx ≥ 1`, `H2` does not apply: `S4` bounds net
credit there, and `S6` covers `honestGame`, while extra `s = 0` forgeries after a raw `issue` are
not ruled out by `H2` or `S4`. (When `Cslib.Crypto` is open, qualify
`Credential.forgeExperiment` to distinguish it from `Cslib.Crypto.forgeExperiment`.)

{docstring MoleSpec.Credential.consExperiment}

{docstring MoleSpec.Credential.actConservationAdv}

{docstring MoleSpec.Credential.forgeGame}

{docstring MoleSpec.Credential.forgeExperiment}

{docstring MoleSpec.Credential.actForgeAdv}

{docstring MoleSpec.Credential.multiConsExperiment}

{docstring MoleSpec.Credential.multiConsReduction}

{docstring MoleSpec.Credential.s4_credit_conservation}

{docstring MoleSpec.Credential.isQueryBounded_multiConsReduction}

{docstring MoleSpec.Credential.multiForgeExperiment}

{docstring MoleSpec.Credential.h2_unforgeability}

## Simultaneous bounds across all Moderators and contexts
%%%
tag := "credential-simultaneous"
%%%

To remove the requirement that the adversary output a chosen `(m, ctx)` pair, the simultaneous
variants quantify over `∃ m : Fin n` and `∃ ctx : T.Ctx` directly. Because any violated context
must appear in `l.seen` ({name}`consAny_iff_exists_ctx`, {name}`forgeAny_iff_exists_ctx`,
{name}`binAny_iff_exists_ctx`), stateful ledger-tracking wrappers (`trackConsAdv`,
`trackForgeAdv`, `trackBinAdv`, requiring `[Inhabited T.Ctx]` for the fallback) locate a violated
context with zero extra oracle queries and compose with {name}`multiReductionAny` to keep the `q`
query budget and `Fin n` sum. {name}`s4_binary_blocked_only` shows that issuing only `blocked`
(balance-`0`) Credentials in a context also reduces through {name}`binAnyGame` to
`actConservationAdv`.

{docstring MoleSpec.Credential.consAny_iff_exists_ctx}

{docstring MoleSpec.Credential.forgeAny_iff_exists_ctx}

{docstring MoleSpec.Credential.binAny_iff_exists_ctx}

{docstring MoleSpec.Credential.isQueryBounded_trackConsAdv}

{docstring MoleSpec.Credential.isQueryBounded_trackForgeAdv}

{docstring MoleSpec.Credential.isQueryBounded_trackBinAdv}

{docstring MoleSpec.Credential.isQueryBounded_s4AnyReduction}

{docstring MoleSpec.Credential.isQueryBounded_h2AnyReduction}

{docstring MoleSpec.Credential.isQueryBounded_s4BinAnyReduction}

{docstring MoleSpec.Credential.s4_credit_conservation_any}

{docstring MoleSpec.Credential.h2_unforgeability_any}

{docstring MoleSpec.Credential.s4_binary_any}

{docstring MoleSpec.Credential.s4_binary_blocked_only}

## S6: zero-balance revocation
%%%
tag := "credential-s6"
%%%

Conservation bounds *aggregate* credits per context; revocation (`S6`) asks about a *specific*
Credential whose balance has reached zero, even when other honest Clients still hold positive
balances in the same context. In {name}`honestGame`, the adversary directs honest Clients through
issuance and presentation-plus-update, observes every transcript, calls `reveal` to steal any
honest Client's stored Credential, and calls `submit` to send arbitrary presentations of its own.

:::callout (kind := "note") (title := "Scope of the revocation game")
* *No raw issuance or submit-update oracle:* {name}`HonestQuery` does not let the adversary submit
  its own commitment to `issue` (even for `c = 0`), nor request an `update` on a `submit` (even
  for `r = 0`). With raw `issue`, it could mint a fresh positive-balance Credential under an
  existing revoked nullifier, which no scheme can stop and which `S4` accounts for.
* *All matching notes must be zero (final state):* {name}`SpendsRevoked` (and `Covered`) is
  evaluated on the final `st.notes`; `SpendsRevoked` requires `1 ≤ s`, at least one honest
  {name}`Note` with `(ctx, nf)`, and `n.bal = 0` for _every_ honest note with that `(ctx, nf)`.
  This excludes collisions with a _positive-balance_ honest note (even one issued later) without
  adding a birthday term; fresh-nullifier forgeries are covered by `zero = false`
  ({name}`s6_honest_credentials_cover`).
* *In-range honest updates and named target:* `honestOracle` runs `present i chal s r` only when
  `((S.balance cred).update s r).isSome`. In {name}`multiHonestExperiment`, the adversary names
  the uncorrupted Moderator `m` at the end (it need not call `reveal` to win, though without
  `reveal` it may not know which `m` triggered `SpendsRevoked`). {name}`s6_revocation_sticks_any`
  and {name}`s6_honest_credentials_cover_any` below drop that requirement via {name}`multiGameAny`,
  quantifying over `∃ m : Fin n` with the same `Fin n` sum and `q`-query budget.
:::

{docstring MoleSpec.Credential.HonestQuery}

{docstring MoleSpec.Credential.Note}

{docstring MoleSpec.Credential.HonestState}

{docstring MoleSpec.Credential.Covered}

{docstring MoleSpec.Credential.SpendsRevoked}

{docstring MoleSpec.Credential.not_covered_of_spendsRevoked}

{docstring MoleSpec.Credential.honestOracle}

{docstring MoleSpec.Credential.honestGame}

{docstring MoleSpec.Credential.honestExperiment}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv}

{docstring MoleSpec.Credential.actHonestForgeAdv}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_le}

{docstring MoleSpec.Credential.multiHonestExperiment}

{docstring MoleSpec.Credential.multiHonestReduction}

{docstring MoleSpec.Credential.s6_revocation_sticks}

{docstring MoleSpec.Credential.s6_honest_credentials_cover}

{docstring MoleSpec.Credential.isQueryBounded_multiHonestReduction}

{docstring MoleSpec.Credential.isQueryBounded_multiHonestAnyReduction}

{docstring MoleSpec.Credential.s6_revocation_sticks_any}

{docstring MoleSpec.Credential.s6_honest_credentials_cover_any}

# Update-chain unlinkability and selective failure (`P_CRED`)
%%%
tag := "credential-privacy"
%%%

In {module}`MoleSpec.Credential.Privacy`, the adversary plays a malicious Moderator against `k`
honest Clients: it chooses arbitrary public keys (not necessarily honestly generated), issues
Credentials, drives individual and paired presentations, and supplies arbitrary updates. In
`presentPair i j chal s`, two distinct live Clients sharing the same `pk` and `ctx` and both able
to cover `s` (their balances need not be equal) present together; at most one pair may be pending
at a time. A hidden bit `b` in {name}`lrHandler` swaps `(i, j)` to `(j, i)` when `b = true`.

How the two Clients handle `updatePair u₁ u₂` is governed by {name}`PairRule`:

::::scroll
:::table +header (align := left)
*
  * Rule
  * Behavior on `presentPair` / `updatePair`
  * `P_CRED` status
*
  * `PairRule.joint`
  * Both keep replacements iff both finalize to `live` (including `bal - s + r < 2 ^ w` in
    `idealFinalize` / `voleAct.finalizeUpdate`) _and_ {name}`sameRefund` holds; otherwise both
    become `idle`.
  * {badge "proved"}[≤ sim₀ + sim₁]
*
  * `PairRule.retire`
  * Both Clients become `idle` immediately at `presentPair`; no update is accepted.
  * {badge "proved"}[≤ sim₀ + sim₁]
*
  * `PairRule.individual`
  * Each Client independently keeps or drops its own replacement (the query returns
    `ca.isLive && cb.isLive`).
  * {badge "attack"}[Adv = 1] (7 queries)
:::
::::

`PairRule.joint` is a *game-level admissibility restriction*, not a rule a single Client can
enforce locally without coordinating with the other Client. Requiring both updates to finalize
*and* {name}`sameRefund` excludes selective failure, differential-refund tagging (e.g., refund `1`
vs. `0`), and differential-overflow probing (when two Clients hold different balances and
`bal - s + r` overflows for only one). The game also assumes honest `pp`, at most one pending pair
at a time, shared `pk`, `ctx`, `chal`, and `s`, and no `reveal` query.

When `rule ≠ .individual`, the ideal game commutes with swapping the two Client indices of the
pending pair, so {name}`eval_privIdealExperiment_lrAdv` proves exact equality between `b = false`
and `b = true`. One `advantage_triangle` step (two hops, plus `advantage_comm`) through the ideal
world gives {name}`pCredAdv_le`, summing `sim₀ = actSimAdv (lrAdv false A)` and
`sim₁ = actSimAdv (lrAdv true A)`
(each {name}`lrAdv` makes at most as many queries as `A`, swapping `presentPair` arguments when
`b = true`). {name}`pCredAdv_le_two_mul_of_class` restricts the `2 * ε` bound to any adversary
class `Adm` closed under {name}`lrAdv` (for `rule ≠ .individual`), while
{name}`pCredAdv_le_two_mul` is the information-theoretic form quantifying over all `n`-query
adversaries.

{docstring MoleSpec.Credential.PairRule}

{docstring MoleSpec.Credential.PrivQuery}

{docstring MoleSpec.Credential.RealClient}

{docstring MoleSpec.Credential.sameRefund}

{docstring MoleSpec.Credential.privRealGame}

{docstring MoleSpec.Credential.IdealClient}

{docstring MoleSpec.Credential.privIdealGame}

{docstring MoleSpec.Credential.privRealExperiment}

{docstring MoleSpec.Credential.privIdealExperiment}

{docstring MoleSpec.Credential.actSimAdv}

{docstring MoleSpec.Credential.lrHandler}

{docstring MoleSpec.Credential.lrAdv}

{docstring MoleSpec.Credential.pCredExperiment}

{docstring MoleSpec.Credential.pCredAdv}

{docstring MoleSpec.Credential.eval_privIdealExperiment_lrAdv}

{docstring MoleSpec.Credential.pCredAdv_le}

{docstring MoleSpec.Credential.isQueryBounded_lrAdv}

{docstring MoleSpec.Credential.pCredAdv_le_two_mul_of_class}

{docstring MoleSpec.Credential.pCredAdv_le_two_mul}

## Adaptive unlinkability over continuing Credential chains
%%%
tag := "credential-adaptive-privacy"
%%%

{module}`MoleSpec.Credential.AdaptivePrivacy` adds an adaptive unlinkability game over continuing
Credential chains ({name}`adaptivePrivRealGame`, {name}`adaptivePrivIdealGame`,
{name}`pCredAdaptiveAdv`) alongside {module}`MoleSpec.Credential.Privacy` without altering any
existing privacy definition or theorem. In this game, the adversary adaptively interleaves
`issue`, single-client `present` / `update`, paired `presentPair` / `updatePair`, and chain
continuation across multiple slots under `PairRule.joint` or `PairRule.retire` (enforcing the
non-triviality and distinctness guard on paired slots), rather than restricting to a non-adaptive
or single-step schedule. {name}`pCredAdaptiveAdv_le` bounds adaptive unlinkability by the sum of
two {name}`actAdaptiveSimAdv` terms (via {name}`adaptiveLrAdv`, bounded by
{name}`isQueryBounded_adaptiveLrAdv`), and {name}`actAdaptiveSimAdv_voleAct_le` /
{name}`pCredAdaptiveAdv_voleAct_le` / {name}`pCredAdaptiveAdv_voleAct_le_hiding` /
{name}`pCredAdaptiveAdv_voleAct_u16_le` discharge it for VOLE-ACT via
{name}`adaptiveToPrivAdv` ({name}`isQueryBounded_adaptiveToPrivAdv`) to the multi-query ZK and
single-message commitment-hiding bounds.

{docstring MoleSpec.Credential.AdaptivePrivQuery}

{docstring MoleSpec.Credential.adaptivePrivRealGame}

{docstring MoleSpec.Credential.adaptivePrivIdealGame}

{docstring MoleSpec.Credential.actAdaptiveSimAdv}

{docstring MoleSpec.Credential.pCredAdaptiveAdv}

{docstring MoleSpec.Credential.isQueryBounded_adaptiveLrAdv}

{docstring MoleSpec.Credential.eval_adaptivePrivIdealExperiment_lrAdv}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_le}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul_of_class}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_le_two_mul}

{docstring MoleSpec.Credential.isQueryBounded_adaptiveToPrivAdv}

{docstring MoleSpec.Credential.actAdaptiveSimAdv_voleAct_eq}

{docstring MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le}

{docstring MoleSpec.Credential.actAdaptiveSimAdv_voleAct_le_hiding}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_voleAct_le_hiding}

{docstring MoleSpec.Credential.pCredAdaptiveAdv_voleAct_u16_le}

## Selective-failure linking under the individual rule
%%%
tag := "credential-selective-failure"
%%%

Dropping to `PairRule.individual` breaks `P_CRED` for *every* correct Credential scheme, even one
with zero simulation advantage. {name}`selectiveFailureAdv` generates an honest key pair and makes
at most 7 oracle queries:

1. `issue 0 pk ctx c` and `issueDone 0 resp₀` (queries 1–2): give Client `0` a valid Credential of
   balance `c`.
2. `issue 1 pk ctx c` and `issueDone 1 resp₁` (queries 3–4): give Client `1` a valid Credential of
   balance `c`.
3. `presentPair 0 1 chal 0` (query 5): collect `(pres, _)` in the order chosen by hidden bit `b`.
4. `updatePair upd none` (query 6): honestly update `pres` with refund `0`, and withhold the
   second update.
5. `present 0 chal 0` (query 7): return `again.isSome`.

When `b = false`, `pres` came from Client `0`, so Client `0` stays live and the attack outputs
`true`. When `b = true`, `pres` came from Client `1`, so Client `0` becomes `idle` and the attack
outputs `false`. Thus the attack outputs `!b` on every run and achieves advantage `|1 - 0| = 1`.
More generally, {name}`selectiveFailureSpendAdv` performs the exact same 7-query attack for *any*
spend `s ≤ c.val` (refunding `s` to the first presentation so the surviving Client can spend `s`
again—covering deployments that forbid zero-credit spends, such as `s = 1` with `c ≥ 1`);
{name}`selectiveFailureAdv` is its `s = 0` specialization.

{docstring MoleSpec.Credential.selectiveFailureSpendAdv}

{docstring MoleSpec.Credential.isQueryBounded_selectiveFailureSpendAdv}

{docstring MoleSpec.Credential.selective_failure_links_spend}

{docstring MoleSpec.Credential.selectiveFailureAdv}

{docstring MoleSpec.Credential.isQueryBounded_selectiveFailureAdv}

{docstring MoleSpec.Credential.selective_failure_links}

Two companion attacks sharpen the privacy boundary further. First,
{name}`selectiveFailureInvalidAdv` (`≤ 7` queries, any `s ≤ c.val`) returns a *malformed* update
`bad` whose `finalizeUpdate` returns `none` instead of withholding `none`, showing that rejecting
an invalid update on one side of a pair still links with advantage `1` under `PairRule.individual`.
Second, {name}`noKeyCheckAdv` (`≤ 5` queries, any `s ≤ c.val`) breaks `P_CRED` with advantage `1`
under *every* {name}`PairRule`—including `.joint` and `.retire`—whenever a Client accepts a tagged
alternate issuance response `altResp` under the *same* claimed `pk` whose later presentation is
distinguished by `test` (stopping before any update step).

{docstring MoleSpec.Credential.selectiveFailureInvalidAdv}

{docstring MoleSpec.Credential.isQueryBounded_selectiveFailureInvalidAdv}

{docstring MoleSpec.Credential.selective_failure_links_invalid}

{docstring MoleSpec.Credential.noKeyCheckAdv}

{docstring MoleSpec.Credential.isQueryBounded_noKeyCheckAdv}

{docstring MoleSpec.Credential.noKeyCheck_links}

# The VOLE-ACT construction and its primitives
%%%
tag := "credential-voleact"
%%%

## Primitives from `cslib-frontier`
%%%
tag := "credential-prims"
%%%

{module}`MoleSpec.Credential.Prims` imports three primitives from
`cslib-frontier`—`Signature.Scheme`, `Commitment.Scheme`, and `CRSNIZK`—and connects them to
{name}`OracleGame`:

* *Signatures:* {name}`sigGame` exposes the signing log of `Signature.Scheme.eufCmaExperiment` as
  an {name}`OracleGame`; {name}`pr_run_sigGame` proves the two have the exact same success
  probability.
* *Commitments:* {name}`HashCommitment` models a deterministic function `com : K → M → O → C` with
  key and opening samplers, mirroring `Com` (`{#commitment}`; an unkeyed permutation like
  `Keccak-p[800,12]` takes `K = Unit`, though for a compressing unkeyed function `K = Unit`
  trivializes `bindAdv` in the plain model). {name}`HashCommitment.toScheme` embeds it as a correct
  `Commitment.Scheme` ({name}`hashCommitment_toScheme_correct`, defined in
  {module}`MoleSpec.Credential.Discharge`), and {name}`bindAdv` is literally
  its `bindingExperiment`. {name}`hideAdv` is a multi-query left-or-right hiding game, bridged
  with _exact_ equality and factor `q` (given `hM : ∃ m₀ m₁, m₀ ≠ m₁` and a fallback
  `defaultMsg : M`, and holding trivially at `q = 0`) to single-message
  `Commitment.Scheme.hidingExperiment` via `Commitment.adaptiveMultiCommit_hiding_eq`
  ({name}`eval_hideGame_eq_multiCommitExperiment`, {name}`hideAdv_eq_mul_hidingExperiment`).
* *Zero-knowledge proofs and dual-mode extraction:* {name}`zkAdv` is a multi-query game comparing
  honest proofs under `N.setup` against simulated proofs under `N.simSetup` on
  {name}`TrueStatement` inputs (folding in the reference-string switch).
  {name}`zkAdv_twoStageToZkAdv` gives a one-way 1-query embedding of any
  `CRSNIZK.ValidZKAdversary` into `zkAdv` (not the converse, and multi-theorem adaptive `zkAdv` is
  strictly stronger than single-theorem `CRSNIZK.zkAdvantage`, since it is not black-box
  hybrid-reducible without `td`). For soundness, {name}`Extractor`, {name}`ksExperiment`, and
  {name}`ksAdv` take a *separate* extraction setup `extSetup : ProbComp (CRS × ExtTrap)` (with no
  `simProve` oracle), admitting dual-mode and statistically-ZK CRS-NIZKs; soundness pays
  `distAdvantage N.setup (Prod.fst <$> extSetup)`, which recovers `N.crsAdvantage` by `rfl` when
  `extSetup = N.simSetup` ({name}`distAdvantage_simSetup_eq_crsAdvantage`).
  {name}`ksAdv_le_mul_ksOneAdv` reduces `q`-proof {name}`ksAdv` to `q` times single-proof
  {name}`ksOneAdv` (safe at `q = 0`). As in Endorsements, `extSetup` and `E` carry no running-time
  bound (computational soundness requires efficient `extSetup` and `E`, with `E` invoked at most
  `q` times; input-independent bounded extractor randomness can live in `ExtTrap`), and
  straight-line CRS extraction abstracts away VOLEitH's random-oracle / Fiat–Shamir extraction.

{docstring MoleSpec.Credential.sigGame}

{docstring MoleSpec.Credential.sigUfAdv}

{docstring MoleSpec.Credential.pr_run_sigGame}

{docstring MoleSpec.Credential.HashCommitment}

{docstring MoleSpec.Credential.HashCommitment.toScheme}

{docstring MoleSpec.Credential.hashCommitment_toScheme_correct}

{docstring MoleSpec.Credential.bindAdv}

{docstring MoleSpec.Credential.hideGame}

{docstring MoleSpec.Credential.hideAdv}

{docstring MoleSpec.Credential.eval_hideGame_eq_multiCommitExperiment}

{docstring MoleSpec.Credential.hideAdv_eq_mul_hidingExperiment}

{docstring MoleSpec.Credential.TrueStatement}

{docstring MoleSpec.Credential.zkRealGame}

{docstring MoleSpec.Credential.zkSimGame}

{docstring MoleSpec.Credential.zkAdv}

{docstring MoleSpec.Credential.isQueryBounded_twoStageToZkAdv}

{docstring MoleSpec.Credential.zkAdv_twoStageToZkAdv}

{docstring MoleSpec.Credential.distAdvantage_simSetup_eq_crsAdvantage}

{docstring MoleSpec.Credential.Extractor}

{docstring MoleSpec.Credential.Escapes}

{docstring MoleSpec.Credential.ksExperiment}

{docstring MoleSpec.Credential.ksAdv}

{docstring MoleSpec.Credential.ksOneExperiment}

{docstring MoleSpec.Credential.ksOneAdv}

{docstring MoleSpec.Credential.ksAdv_le_mul_ksOneAdv}

## Salted, proof-free VOLE-ACT and correctness
%%%
tag := "credential-construction"
%%%

In {module}`MoleSpec.Credential.VoleAct`, a stored Credential ({name}`VCred`) splits its effective
balance `t + x` between a committed credit `t` inside `Com(nf, ctx, t; opn)` and a public-at-issue
amount `x` inside the signed tag `(com, salt, isInit, ctx, x)`. At initial issuance the Client
commits to `t = 0` without a proof, and the Moderator signs with `isInit = true` and `x = c`
(`Balance w`).
At an update the Moderator signs the Client's new commitment `com'` with `isInit = false` and
`x = r`. The three boolean flags of {name}`Binding` switch off `is_init`, `ctx_cred`, or the
integer range check for the ablations in {ref "credential-attacks"}[the final section];
{name}`Binding.full` turns all three on.

Under {name}`Binding.full`, {name}`spendRel` checks the four conditions of `SpendRelation`
(`{#spending}`, V1–V4) plus the proof-free issuance guard:

$$`\begin{aligned}
&t, x, t', s < 2^w, \\
&\mathsf{Verify}(pk,\, (\mathsf{Com}(ck, (nf, ctx, t), opn),\, salt,\, isInit,\, ctx,\, x),\, sig)
  = \mathrm{true}, \\
&com' = \mathsf{Com}(ck, (nf', ctx, t'), opn'), \qquad
  (isInit = \mathrm{true} \implies t = 0), \\
&t + x = t' + s \;\text{ (in } \mathbb{N}\text{, up to } 2(2^w - 1)\text{)}.
\end{aligned}`

Note that `voleAct.balance` returns `0` if given a malformed {name}`VCred` with `t + x ≥ 2 ^ w`;
for every Credential satisfying {name}`VoleActValid`, `bal_lt` guarantees `t + x < 2 ^ w`. Also,
`voleAct` stores `pk` inside `SK := V.SPK × V.SSK` because `verify` uses only the public key.

{docstring MoleSpec.Credential.VoleActTypes}

{docstring MoleSpec.Credential.ComMsg}

{docstring MoleSpec.Credential.TagMsg}

{docstring MoleSpec.Credential.SpendStmt}

{docstring MoleSpec.Credential.SpendWit}

{docstring MoleSpec.Credential.VoleActPrims}

{docstring MoleSpec.Credential.Binding}

{docstring MoleSpec.Credential.Binding.full}

{docstring MoleSpec.Credential.comMsg}

{docstring MoleSpec.Credential.tagMsg}

{docstring MoleSpec.Credential.spendRel}

{docstring MoleSpec.Credential.spendRel_bounds}

{docstring MoleSpec.Credential.VCred}

{docstring MoleSpec.Credential.VPres}

{docstring MoleSpec.Credential.voleActTypes}

{docstring MoleSpec.Credential.credOk}

{docstring MoleSpec.Credential.spendOk}

{docstring MoleSpec.Credential.spendRel_of_spendOk}

{docstring MoleSpec.Credential.dummyMsg}

{docstring MoleSpec.Credential.voleAct}

{docstring MoleSpec.Credential.VoleActValid}

{docstring MoleSpec.Credential.voleAct_correct}

# Discharging VOLE-ACT against its primitives
%%%
tag := "credential-discharge"
%%%

{module}`MoleSpec.Credential.Discharge` and its six submodules bound all four abstract
advantages—{name}`actSimAdv`, {name}`actConservationAdv`, {name}`actForgeAdv`, and
{name}`actHonestZeroForgeAdv` (via {name}`actHonestForgeAdv`)—by explicit reductions to the
primitives of {module}`MoleSpec.Credential.Prims`, then compose them with the multi-Moderator and
`P_CRED` theorems.

## Four-step privacy discharge
%%%
tag := "credential-privacy-hops"
%%%

{module}`MoleSpec.Credential.Discharge.Hybrids` parameterizes the intermediate simulated-proof
games by {name}`hybridScheme` (taking the simulation trapdoor `td : V.Trap` and two boolean
switches `blind` and `dummy`). The four hops from
{name}`privRealExperiment` to {name}`privIdealExperiment` must run in order: proofs are simulated
first so openings become unused; openings are dropped so commitments can be obtained from a hiding
oracle; commitments become dummies so stored nullifiers are unused until revealed; finally,
nullifier sampling is deferred to presentation time.

::::hops
:::hop (step := "Game 0 · Real Clients") (cost := "start")
{name}`privRealExperiment` runs {name}`voleAct` under an honest `(ck, crs)` with real proofs and
commitments to `(nf, ctx, t)`.
:::
:::hop (step := "Hop 1 · Game 0 → Game 1 (ZkHide)") (cost := "≤ zkAdv (≤ 2q queries)")
Switch to `simSetup` and `simProve` (`hybridExperiment ... false false`). Every honest Client
checks {name}`spendOk`, so {name}`spendRel_of_spendOk` supplies a {name}`TrueStatement` to the
proving oracle. {name}`zkReduction` makes at most `2 * q` queries because `presentPair` produces
two proofs ({name}`advantage_real_hybrid_le`, {name}`isQueryBounded_zkReduction`).
:::
:::hop (step := "Hop 2 · Game 1 → Game 1' (Blind)") (cost := "exact (= 0)")
Replace every stored opening with `default` and skip the opening check before presenting
(`hybridExperiment ... true false`). Under the invariant {name}`OpensOk`, every honest Client's
stored commitment already opens as expected, so {name}`forgetState` gives an exact equality
({name}`eval_hybrid_blind`).
:::
:::hop (step := "Hop 3 · Game 1' → Game 2 (ZkHide)") (cost := "≤ hideAdv (≤ 2q queries)")
Replace every commitment with a commitment to {name}`dummyMsg` (`hybridExperiment ... true true`).
Because openings are no longer stored, {name}`hideReduction` can sample `(crs, td)` itself and ask
{name}`hideGame` for each commitment, making at most `2 * q` queries
({name}`advantage_hybrid_blind_dummy_le`, {name}`isQueryBounded_hideReduction`).
:::
:::hop (step := "Hop 4 · Game 2 → Ideal (Ideal)") (cost := "exact (= 0)")
Project Game 2 onto {name}`eagerGame` under {name}`DummyOk`
({name}`eval_hybrid_dummy_eq_eagerGame`), then defer sampling each active Client's uniform
nullifier from issuance or the preceding presentation to the presentation that reveals it via
{name}`fillStore` and
{name}`OracleGame.eval_run_eq_of_kernel` ({name}`eval_eagerGame_eq_privIdealGame`), yielding
{name}`eval_hybrid_dummy_eq_ideal`.
:::
::::

Note that {name}`advantage_real_hybrid_le` and {name}`advantage_hybrid_blind_dummy_le` are stated
with `≤`, though their proofs rewrite exact outcome-distribution equalities
({name}`eval_privRealExperiment_eq_zkRealGame`, {name}`eval_hybridExperiment_eq_zkSimGame`, and
{name}`eval_hybridExperiment_eq_hideGame`). Unlike Endorsements, there is no PRF hop: each
Credential nullifier is sampled uniformly and revealed once. And {name}`actSimAdv_voleAct_le` holds
for *every* {name}`Binding` and *every* {name}`PairRule`—including `.individual`, showing that
selective failure comes from the update rule, not from a leak in the cryptography. Under
`hw : 1 < 2 ^ w` and a `q`-query bound, {name}`actSimAdv_voleAct_le_hiding` and
{name}`pCredAdv_voleAct_le_hiding` push `hideAdv` down to single-message `hidingExperiment` with
factor `2 * q` per `lrAdv` branch (`4 * q` combined under a shared hiding bound).

{docstring MoleSpec.Credential.hybridScheme}

{docstring MoleSpec.Credential.hybridExperiment}

{docstring MoleSpec.Credential.zkReduction}

{docstring MoleSpec.Credential.advantage_real_hybrid_le}

{docstring MoleSpec.Credential.isQueryBounded_zkReduction}

{docstring MoleSpec.Credential.forgetState}

{docstring MoleSpec.Credential.OpensOk}

{docstring MoleSpec.Credential.eval_hybrid_blind}

{docstring MoleSpec.Credential.hideReduction}

{docstring MoleSpec.Credential.advantage_hybrid_blind_dummy_le}

{docstring MoleSpec.Credential.isQueryBounded_hideReduction}

{docstring MoleSpec.Credential.eagerGame}

{docstring MoleSpec.Credential.fillStore}

{docstring MoleSpec.Credential.DummyOk}

{docstring MoleSpec.Credential.eval_hybrid_dummy_eq_eagerGame}

{docstring MoleSpec.Credential.eval_eagerGame_eq_privIdealGame}

{docstring MoleSpec.Credential.eval_hybrid_dummy_eq_ideal}

{docstring MoleSpec.Credential.actSimAdv_voleAct_le}

{docstring MoleSpec.Credential.actSimAdv_voleAct_le_hiding}

{docstring MoleSpec.Credential.pCredAdv_voleAct_le}

{docstring MoleSpec.Credential.pCredAdv_voleAct_le_hiding}

{docstring MoleSpec.Credential.pCredAdv_voleAct_u16_le}

{docstring MoleSpec.Credential.isQueryBounded_zkReduction_lrAdv}

{docstring MoleSpec.Credential.isQueryBounded_hideReduction_lrAdv}

## Conservation discharge (`S4`, `H2`, binary `S4`, and `S5`)
%%%
tag := "credential-conservation-discharge"
%%%

{module}`MoleSpec.Credential.Discharge.Conservation` splits credit conservation into an offline
telescoping sum and a four-term online reduction. Suppose every accepted presentation `p` in
context `ctx` carries a valid witness of `spendRel w .full P`, every presented tag was signed by
the Moderator, no two openings of the same commitment disagree, and update tags answer distinct
accepted presentations (enforced because `pending[h]` is cleared on refund).

Because accepted pairs `(ctx, nf)` are pairwise distinct and commitments are binding, the
presented tags are pairwise distinct—so no salt-collision term is needed even though salts are
drawn uniformly (and {name}`sigUfAdv` covers the entire {name}`TagMsg`). Initial tags force
`t = 0`, while each update tag's committed credit `t` equals its parent presentation's change
`t'`. Summing `t + x = t' + s` over all accepted presentations in `ctx` (with `init` and `upd`
ranging over signed tags in `ctx`, counted with multiplicity) gives:

$$`\begin{aligned}
\sum_{p} (t'_p + s_p) = \sum_{p} (t_p + x_p)
  &\le \sum_{\tau \in \mathrm{init}} x_\tau + \sum_{\tau \in \mathrm{upd}} x_\tau
    + \sum_{p} t'_p \\
\implies \sum_{p} s_p &\le \mathrm{granted}(ctx) + \mathrm{refunded}(ctx).
\end{aligned}`

::::hops
:::hop (step := "Step 1 · Switch to extraction CRS") (cost := "distAdvantage")
Replace `P.nizk.setup` with `Prod.fst <$> extSetup` using {name}`consCrsDist`, giving the signature
and binding reductions (Steps 3–4) access to the extraction trapdoor in `ExtTrap` (while
`consKsReduction` in Step 2 receives only `crs`, as `ksExperiment` withholds `ExtTrap`; this
recovers `crsAdvantage` when `extSetup = P.nizk.simSetup`).
:::
:::hop (step := "Step 2 · Extract all accepted spends") (cost := "ksAdv")
Run the Moderator while logging {name}`ConsLog`. If any accepted proof fails to extract under `E`,
{name}`consKsReduction` wins {name}`ksExperiment` by outputting all accepted `(stmt, proof)` pairs.
:::
:::hop (step := "Step 3 · Catch unsigned tags") (cost := "sigUfAdv (≤ q queries)")
Play the Moderator around {name}`sigGame` (at most one signing query per `issue` or `refund`, zero
for `spend`). If an extracted witness carries an unsigned {name}`TagMsg`, {name}`consSigReduction`
outputs it ({name}`isQueryBounded_consSigReduction`).
:::
:::hop (step := "Step 4 · Catch colliding openings") (cost := "bindAdv")
If two extracted input or output openings map to the same commitment with distinct
{name}`ComMsg` values, {name}`consBindReduction` outputs the pair; otherwise
{name}`ConsLog.Sound.conserved` proves credit is conserved in every context.
:::
::::

For strengthened `H2` ({name}`actForgeAdv_voleAct_le` and {name}`h2_voleAct`), no commitment
binding and no `1 < 2 ^ w` guard are needed: in a context with `issuedCount ctx = 0`, the
Moderator has signed *no* tag for `ctx` before the first accepted presentation, so its extracted
tag is immediately a forgery—yielding a *three-term* bound (`distAdvantage` on
{name}`forgeCrsDist`, `ksAdv` reusing {name}`consKsReduction`, and `sigUfAdv` on
{name}`forgeSigReduction`). {name}`forgeSigReduction` uses a stopping handler (via
{name}`OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad`) that halts signing once it captures
an unsigned tag, so a later `issue` or `refund` with a colliding salt (even when `V.Salt = Unit`)
cannot mask the forgery.

Notice two details when reading the composed bounds. First, neither `S4` nor `H2` requires
`P.sig.Correct` (while `S4` takes `hw : 1 < 2 ^ w` for {name}`comMsg_nontrivial`, automatic at
`w = 16`). Second, {name}`s4_voleAct`, {name}`s4_voleAct_u16`, and {name}`s4_binary_voleAct` sum
all four primitive terms—and {name}`h2_voleAct` sums its three terms—inside `∑ m : Fin n`,
including `distAdvantage` (and `bindAdv` for `S4`) on the shared public parameters. Proof-count
bounds (`length_le_of_mem_support_*`) pair with {name}`ksAdv_le_mul_ksOneAdv` to give
single-Moderator, single-proof `*_ksOne` corollaries with factor `q` (for `actForgeAdv`,
`actConservationAdv`, and `actHonestZeroForgeAdv`).

{docstring MoleSpec.Credential.ConsLog}

{docstring MoleSpec.Credential.sum_spent_le_of_wits}

{docstring MoleSpec.Credential.ConsLog.Sound.conserved}

{docstring MoleSpec.Credential.comMsg_nontrivial}

{docstring MoleSpec.Credential.consCrsDist}

{docstring MoleSpec.Credential.consKsReduction}

{docstring MoleSpec.Credential.consSigReduction}

{docstring MoleSpec.Credential.consBindReduction}

{docstring MoleSpec.Credential.isQueryBounded_consSigReduction}

{docstring MoleSpec.Credential.length_le_of_mem_support_consKsReduction}

{docstring MoleSpec.Credential.actConservationAdv_voleAct_le}

{docstring MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma}

{docstring MoleSpec.Credential.actConservationAdv_voleAct_le_ksOne}

{docstring MoleSpec.Credential.forgeCrsDist}

{docstring MoleSpec.Credential.forgeSigReduction}

{docstring MoleSpec.Credential.isQueryBounded_forgeSigReduction}

{docstring MoleSpec.Credential.actForgeAdv_voleAct_le}

{docstring MoleSpec.Credential.actForgeAdv_voleAct_le_eufCma}

{docstring MoleSpec.Credential.actForgeAdv_voleAct_le_ksOne}

{docstring MoleSpec.Credential.s4_voleAct}

{docstring MoleSpec.Credential.s4_voleAct_u16}

{docstring MoleSpec.Credential.h2_voleAct}

{docstring MoleSpec.Credential.s4_binary_voleAct}

{docstring MoleSpec.Credential.s5_voleAct_prob}

{docstring MoleSpec.Credential.isQueryBounded_s4_sigReduction}

{docstring MoleSpec.Credential.isQueryBounded_h2_sigReduction}

{docstring MoleSpec.Credential.isQueryBounded_s4_binary_sigReduction}

{docstring MoleSpec.Credential.length_le_of_mem_support_s4_ksReduction}

{docstring MoleSpec.Credential.length_le_of_mem_support_s4_binary_ksReduction}

## Stored-Credential authenticity
%%%
tag := "credential-stored-cred"
%%%

{name}`storedCredGame` tests whether an adversary interacting with a single Moderator's
`ModQuery` oracle ({name}`storedCredOracle_map_modOracle` verifies that `storedCredOracle` projects
identically to {name}`modOracle`) can cause `finalizeIssue` to accept a Credential whose
`(com, salt, ctx, c)` tuple was never signed by an initial `issue` query. Because `Binding.full`
sets `isInit = true` on initial tags and `false` on updates, {name}`voleAct_stored_cred_issued`
reduces this directly to {name}`sigUfAdv` with at most `q` signing queries. It is single-Moderator,
covers `finalizeIssue` only (not `finalizeUpdate`), checks `(com, salt, ctx, c)` rather than
directly covering `(nf, opn)` or `σ`, and lets `P.sig` absorb `Tag` collision resistance.

{docstring MoleSpec.Credential.storedCredGame}

{docstring MoleSpec.Credential.storedCredOracle_map_modOracle}

{docstring MoleSpec.Credential.isQueryBounded_storedCredSigReduction}

{docstring MoleSpec.Credential.voleAct_stored_cred_issued}

## Revocation discharge (`S6`)
%%%
tag := "credential-revocation-discharge"
%%%

At the heart of `S6` is a standalone relation-level arithmetic fact: because {name}`spendRel`
under {name}`Binding.full` equates `t + x = t' + s` in `ℕ`, a Credential with `t + x = 0` has no
witness for any `s ≥ 1` ({name}`zero_balance_no_witness`).

{module}`MoleSpec.Credential.Discharge.Revocation` lifts this to {name}`honestGame` with the same
four-term pattern as conservation (taking `hw : 1 < 2 ^ w` and a separate `extSetup` with
`distAdvantage`). It runs the Moderator around {name}`sigGame`, recording every
certified tag together with the honest Client's message and opening in {name}`RevState`. Unlike
`S4`, the invariant {name}`RevInv` requires `hsig : P.sig.Correct`: every tag the Moderator signs
must be accepted by the honest Client's `finalizeIssue` or `finalizeUpdate` so that it is recorded
as a {name}`Note` (otherwise a signed-but-rejected tag would be absent from `notes`). Given an
accepted `submit`, unless extraction fails, the tag is unsigned, or the extracted opening collides
with the honest opening, the witness matches a recorded `Note` with `s ≤ t + x = n.bal`. That
proves {name}`actHonestForgeAdv_voleAct_le` (full coverage, with {name}`revCrsDist` running
`honestGame ... false`), and {name}`actHonestZeroForgeAdv_le` immediately yields
{name}`actHonestZeroForgeAdv_voleAct_le`. As in `S4`, the multi-Moderator theorems sum all four
terms over `Fin n`.

{docstring MoleSpec.Credential.zero_balance_no_witness}

{docstring MoleSpec.Credential.RevState}

{docstring MoleSpec.Credential.RevInv}

{docstring MoleSpec.Credential.revCrsDist}

{docstring MoleSpec.Credential.revKsReduction}

{docstring MoleSpec.Credential.revSigReduction}

{docstring MoleSpec.Credential.revBindReduction}

{docstring MoleSpec.Credential.isQueryBounded_revSigReduction}

{docstring MoleSpec.Credential.length_le_of_mem_support_revKsReduction}

{docstring MoleSpec.Credential.actHonestForgeAdv_voleAct_le}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_ksOne}

{docstring MoleSpec.Credential.s6_voleAct}

{docstring MoleSpec.Credential.s6_voleAct_u16}

{docstring MoleSpec.Credential.s6_cover_voleAct}

{docstring MoleSpec.Credential.isQueryBounded_s6_sigReduction}

{docstring MoleSpec.Credential.length_le_of_mem_support_s6_ksReduction}

## Challenge binding without constraining `spendRel`
%%%
tag := "credential-challenge-bind"
%%%

:::callout (kind := "note") (title := "Why spendRel leaves chal unconstrained while VOLE-ACT still binds challenges")
In {module}`MoleSpec.Credential.VoleAct`, {name}`spendRel` intentionally leaves `st.chal`
unconstrained so that the relation stays faithful to the VOLE-ACT spend circuit in
`draft-authors-mole-vole-act` (`{#spending}`), as recorded by {name}`spendRel_indep_chal`. Even
without an artificial circuit constraint on `chal`, the challenge digest is still a public input
inside `SpendStmt = (pk, nf, ctx, chal, s, com')`. Under fresh-statement (weak)
simulation-extractability ({name}`weakSimExtractAdv`, bridged to `cslib-frontier`'s
`MintPresent.simExtractFailExperiment` by
{name}`eval_weakSimExtractExperiment_eq_simExtractFail`), any accepted spend presentation for a
distinct `challenge_digest` defines a fresh NIZK statement `(pk, nf, ctx, chal', s, com'')` not
queried to the honest simulation oracle, so the extractor recovers a valid witness and the proof
reduces to signature unforgeability, commitment hiding, and commitment binding.
:::

{module}`MoleSpec.Credential.ChallengeBind` formalizes this S3-style challenge-binding and
non-malleability property for VOLE-ACT ({name}`chalBindExperiment`, {name}`chalBindAdv`). Given an
honest spend proof on one challenge, an adversary producing an accepted spend presentation for a
distinct `challenge_digest` under the same unrevealed `(ctx, nf)` wins.
{name}`chalBindAdv_voleAct_le`, {name}`chalBindAdv_voleAct_le_hiding`, and
{name}`chalBindAdv_voleAct_u16_le` reduce this advantage to multi-query `zkAdv`, weak
fresh-statement {name}`weakSimExtractAdv`, signature `eufCmaExperiment`, and commitment hiding and
binding, with explicit query bounds on every oracle reduction
({name}`isQueryBounded_chalBindZkReduction`, {name}`isQueryBounded_chalBindSeReduction`,
{name}`isQueryBounded_chalBindSigReduction`, {name}`isQueryBounded_chalBindHideReduction`).

{docstring MoleSpec.Credential.spendRel_indep_chal}

{docstring MoleSpec.Credential.weakSimExtractGame}

{docstring MoleSpec.Credential.weakSimExtractAdv}

{docstring MoleSpec.Credential.eval_weakSimExtractExperiment_eq_simExtractFail}

{docstring MoleSpec.Credential.weakSimExtractAdv_eq_zero_of_sound}

{docstring MoleSpec.Credential.chalBindExperiment}

{docstring MoleSpec.Credential.chalBindAdv}

{docstring MoleSpec.Credential.isQueryBounded_chalBindZkReduction}

{docstring MoleSpec.Credential.isQueryBounded_chalBindSeReduction}

{docstring MoleSpec.Credential.isQueryBounded_chalBindSigReduction}

{docstring MoleSpec.Credential.isQueryBounded_chalBindHideReduction}

{docstring MoleSpec.Credential.chalBindAdv_voleAct_le}

{docstring MoleSpec.Credential.chalBindAdv_voleAct_le_hiding}

{docstring MoleSpec.Credential.chalBindAdv_voleAct_u16_le}

# Why each binding is necessary
%%%
tag := "credential-attacks"
%%%

{module}`MoleSpec.Credential.Attacks` switches off the three fields of {name}`Binding` one at a
time and breaks the weakened scheme with probability `1`. Every ablation assumes *only*
`P.sig.Correct`, `P.nizk.Complete` (for the _ablated_ `spendRel w b P`), and `1 < 2 ^ w` (plus
`ctx₁ ≠ ctx₂` for `noCtx`)—so the
attacks apply even when the signature is EUF-CMA-secure, the commitment is binding, and the proof
system is knowledge-sound.

::::scroll
:::table +header (align := left)
*
  * Configuration
  * Adversary
  * Queries
  * Goal broken
  * Theorem
*
  * {name}`noInit` (`init = false`)
  * {name}`noInitAttack`
  * `≤ 2`
  * `S4` (1-Mod & `n + 1`)
  * {name}`noInit_breaks_conservation`, {name}`noInit_breaks_s4`
*
  * {name}`noCtx` (`ctx = false`)
  * {name}`noCtxAttack`
  * `≤ 2`
  * `S4` (1-Mod & `n + 1`)
  * {name}`noCtx_breaks_conservation`, {name}`noCtx_breaks_s4`
*
  * {name}`noCtx` (`ctx = false`)
  * {name}`noCtxReplayAttack`
  * `≤ 3`
  * `S4` on `ctx₁ + ctx₂` (`2 > 1`)
  * {name}`noCtx_double_spend`
*
  * {name}`noRange` (`range = false`)
  * {name}`noRangeAttack`
  * `≤ 3`
  * `S6` (1-Mod & `n + 1`)
  * {name}`noRange_breaks_revocation`, {name}`noRange_breaks_s6`
*
  * {name}`noRange` (`range = false`)
  * {name}`noRangeConsAttack`
  * `≤ 2`
  * `S4` (1-Mod)
  * {name}`noRange_breaks_conservation`
*
  * `PairRule.individual`
  * {name}`selectiveFailureAdv`, {name}`selectiveFailureSpendAdv`
  * `≤ 7`
  * `P_CRED` (any `Binding`)
  * {name}`selective_failure_links_voleAct` (`s = 0`, no `1 < 2 ^ w`),
    {name}`selective_failure_links_spend` (abstract, `s ≤ c.val`)
*
  * `PairRule.individual` (bad `upd`)
  * {name selectiveFailureInvalidAdv}`…FailureInvalidAdv`
  * `≤ 7`
  * `P_CRED` (any `Binding`, `s ≤ c.val`)
  * {name}`selective_failure_links_invalid`,
    {name selective_failure_links_invalid_voleAct}`…_invalid_voleAct`
*
  * {name}`voleActNoKeyCheck` (no `sig.verify`)
  * {name}`noKeyCheckAdv`
  * `≤ 5`
  * `P_CRED` (every `PairRule`, `s ≤ c.val`)
  * {name}`noKeyCheck_links`,
    {name Witness.twoKey_noKeyCheck_pCredAdv_eq_one}`twoKey_noKeyCheck_…_eq_one`
:::
::::

## Dropping `is_init`, `ctx_cred`, or the range check
%%%
tag := "credential-ablations"
%%%

Without `is_init`, proof-free issuance lets a Client commit to `t = 1`, request a zero-balance
initial tag (`x = 0`), and present it as an update tag (`isInit = false`) to spend `1` credit from
nothing. Without `ctx_cred` (note that {name}`noCtx` drops `ctx` from *both* {name}`comMsg` and
{name}`tagMsg` simultaneously), a 1-credit Credential issued in `ctx₁` spends in `ctx₂`—and because
`seen` is keyed by `(ctx, nf)`, {name}`noCtxReplayAttack` spends that same Credential in *both*
`ctx₁` and `ctx₂`, violating total conservation (`2 > 1`). Without the range binding,
{name}`noRange` keeps all four `< 2 ^ w` bounds intact and replaces only `t + x = t' + s` with
equality modulo `2 ^ w`, isolating modular wraparound: from an initial zero-balance Credential
(`t = 0, x = 0`, rather than a revoked replacement), the adversary spends `s = 1` with change
`t' = 2 ^ w - 1` (`65535` at `w = 16`). All five binding-ablation attacks require `1 < 2 ^ w`.
The two checks below illustrate `w = 16` modular wraparound and `noInit` tag collapse:

```lean
example : (0 + 0) % 2 ^ 16 = (65535 + 1) % 2 ^ 16 ∧
    ¬ (0 + 0 = 65535 + 1) := by
  decide

example (c : (Witness.soundTypes 16).Com) :
    tagMsg (V := Witness.soundTypes 16) noInit
        c () true false (0 : Balance 16) =
      tagMsg (V := Witness.soundTypes 16) noInit
        c () false false (0 : Balance 16) :=
  rfl
```

{docstring MoleSpec.Credential.noInit}

{docstring MoleSpec.Credential.noInitAttack}

{docstring MoleSpec.Credential.isQueryBounded_noInitAttack}

{docstring MoleSpec.Credential.noInit_breaks_conservation}

{docstring MoleSpec.Credential.noCtx}

{docstring MoleSpec.Credential.noCtxAttack}

{docstring MoleSpec.Credential.isQueryBounded_noCtxAttack}

{docstring MoleSpec.Credential.noCtx_breaks_conservation}

{docstring MoleSpec.Credential.noCtxReplayAttack}

{docstring MoleSpec.Credential.isQueryBounded_noCtxReplayAttack}

{docstring MoleSpec.Credential.crossCtxDoubleSpendExperiment}

{docstring MoleSpec.Credential.noCtx_double_spend}

{docstring MoleSpec.Credential.noRange}

{docstring MoleSpec.Credential.noRangeAttack}

{docstring MoleSpec.Credential.isQueryBounded_noRangeAttack}

{docstring MoleSpec.Credential.noRange_breaks_revocation}

{docstring MoleSpec.Credential.noRangeConsAttack}

{docstring MoleSpec.Credential.isQueryBounded_noRangeConsAttack}

{docstring MoleSpec.Credential.noRange_breaks_conservation}

## Lifting attacks to many Moderators and selective failure
%%%
tag := "credential-attacks-lift"
%%%

{name}`liftToMulti` directs any single-Moderator adversary at Moderator `0` of `n + 1` Moderators
with zero corruption queries. Any attack that wins with probability `1` at one Moderator therefore
breaks the corresponding `(n + 1)`-Moderator experiment with probability `1`. (The same lemma also
lifts {name}`noRange_breaks_conservation`, though only the three headline lifts below are named.)
Separately, {name}`selective_failure_links_voleAct` combines {name}`selective_failure_links` with
{name}`voleAct_correct`.

{docstring MoleSpec.Credential.liftToMulti}

{docstring MoleSpec.Credential.isQueryBounded_liftToMulti}

{docstring MoleSpec.Credential.pr_multiGame_lift_eq_one}

{docstring MoleSpec.Credential.noInit_breaks_s4}

{docstring MoleSpec.Credential.noCtx_breaks_s4}

{docstring MoleSpec.Credential.noRange_breaks_s6}

{docstring MoleSpec.Credential.selective_failure_links_voleAct}

{docstring MoleSpec.Credential.selective_failure_links_invalid_voleAct}

To instantiate {name}`noKeyCheck_links` on VOLE-ACT, {name}`voleActNoKeyCheck` drops
`P.sig.verify pk` in `finalizeIssue`, `present`, and `validIssue` (while `finalizeUpdate` retains
it; dropping `finalizeIssue` alone is still caught by `credOk` inside `present`). It models
tagging under *one* claimed `pk`, not two distinct public keys `pk₀ ≠ pk₁`.

{docstring MoleSpec.Credential.voleActNoKeyCheck}

## Concrete 16-bit consistency witnesses
%%%
tag := "credential-witness"
%%%

To verify that no typeclass, correctness, or completeness hypothesis is vacuously false,
`MoleSpec.Credential.Witness` builds two core width-parametric instantiations of
{name}`VoleActPrims` (specialized to 16-bit {name}`U16` below)—one for the soundness side and one
for the privacy side, because no
information-theoretic commitment can be simultaneously perfectly binding and perfectly hiding—plus
a third, {name}`Witness.twoKeyPrivPrims`, for the key-check privacy separation.

:::callout (kind := "caution") (title := "What soundPrimsOf, echoSig, and privPrims prove")
{name}`Witness.soundPrimsOf` is parametric in *any* signature scheme `sig`, pairing it with the
identity commitment (`bindAdv = 0`) and a witness-in-the-clear proof system (`distAdvantage = 0`,
`ksAdv = 0`) that enforces `sig.verify` and all four `< 2 ^ w` bounds
({name}`Witness.sound_verify_rejects_ge` checks `2 ^ w ≤ st.s`). Both
`sound_conservation_le_sigUfAdv` and `sound_revocation_le_sigUfAdv` are parametric in `sig` (with
`sig.Correct` for revocation), collapsing the other three terms to zero and yielding a small bound
whenever `sig` is EUF-CMA-secure. {name}`Witness.soundPrims` instantiates `soundPrimsOf` with the
message-binding {name}`Witness.echoSig` (`Sg := Option (SoundTag w)`, `default = none`,
`sign _ m := pure (some m)`, `verify _ m σ := decide (σ = some m)`). Because `echoSig` is _not_
EUF-CMA-secure (anyone can output `(m, some m)`), instantiating those bounds with `echoSig`
witnesses inhabitation only rather than proving a zero-advantage `S4`/`S6` bound. Likewise,
`sigUfAdv (echoSig 16) = 0` holds specifically for `consSigReduction` and `revSigReduction` applied
to the trivial zero-Moderator-query protocol adversaries `fun _ _ => pure false` and
`fun _ _ => pure ()`, whose reductions fall back to `dummyForgery` (`default = none`)—not for
arbitrary 0-query `sigGame` forgers or a 1-`spend` adversary presenting `(tag, some tag)` (which
makes 0 signing queries). On `Binding.full`, `noInitAttack`, `noCtxAttack`, and `noRangeAttack`
drop from `1` to `0` (`noInit_full_eq_zero` and `noCtx_full_eq_zero` via `echoSig` tag binding, and
`noRange_full_eq_zero` via integer addition `t + x = t' + s`; `noCtxReplayAttack` and
`noRangeConsAttack` have no named `*_full_eq_zero` controls). On the privacy side,
{name}`Witness.privPrims` sets `Sg := Bool`
(`verify _ _ σ := σ`) so invalid signatures are rejected
({name}`Witness.priv_rejects_invalid_sig`), while giving an exact `0`-versus-`1` separation for
`P_CRED` on the very same 16-bit scheme (including malformed update `(s, (), false)` in
{name}`Witness.priv_selective_failure_invalid_eq_one`). {name}`Witness.twoKeyPrivPrims` is likewise
a *privacy-separation witness only* (not unforgeable, binding, or sound): its `keyGen` returns
constant `(true, true)`, so the alternate tag `false` lies outside `keyGen`'s support, and its
`0`-versus-`1` separation pairs {name}`Witness.twoKey_pCredAdv_eq_zero` (for `rule ≠ .individual`)
against {name}`Witness.twoKey_noKeyCheck_pCredAdv_eq_one` (for _every_ `PairRule`).
:::

```lean
example (c : U16) :
    let S := voleAct 16 .full (Witness.privPrims 16)
    let A := selectiveFailureAdv S.toActScheme false () c 0
    actSimAdv S .individual 2 A = 0 ∧
    pCredAdv S .joint 2 A = 0 ∧
    pCredAdv S .individual 2 A = 1 :=
  ⟨Witness.priv_actSimAdv_eq_zero .individual 2 _,
   Witness.priv_pCredAdv_eq_zero .joint (by decide) 2 _,
   Witness.priv_selective_failure_eq_one c 0⟩
```

{docstring MoleSpec.Credential.Witness.soundPrimsOf}

{docstring MoleSpec.Credential.Witness.echoSig}

{docstring MoleSpec.Credential.Witness.soundTypes}

{docstring MoleSpec.Credential.Witness.soundPrims}

{docstring MoleSpec.Credential.Witness.soundExtractor}

{docstring MoleSpec.Credential.Witness.sound_verify_rejects_ge}

{docstring MoleSpec.Credential.Witness.sound_voleAct_correct}

{docstring MoleSpec.Credential.Witness.sound_conservation_le_sigUfAdv}

{docstring MoleSpec.Credential.Witness.sound_revocation_le_sigUfAdv}

{docstring MoleSpec.Credential.Witness.echo_voleAct_correct}

{docstring MoleSpec.Credential.Witness.echo_zero_query_cons_sigUfAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.echo_zero_query_rev_sigUfAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.noInit_eq_one}

{docstring MoleSpec.Credential.Witness.noInit_full_eq_zero}

{docstring MoleSpec.Credential.Witness.full_ne_noInit}

{docstring MoleSpec.Credential.Witness.noCtx_eq_one}

{docstring MoleSpec.Credential.Witness.noCtx_full_eq_zero}

{docstring MoleSpec.Credential.Witness.noCtx_double_spend_eq_one}

{docstring MoleSpec.Credential.Witness.noRange_eq_one}

{docstring MoleSpec.Credential.Witness.noRange_full_eq_zero}

{docstring MoleSpec.Credential.Witness.noRange_cons_eq_one}

{docstring MoleSpec.Credential.Witness.privTypes}

{docstring MoleSpec.Credential.Witness.privPrims}

{docstring MoleSpec.Credential.Witness.priv_rejects_invalid_sig}

{docstring MoleSpec.Credential.Witness.priv_actSimAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.priv_pCredAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.priv_selective_failure_eq_one}

{docstring MoleSpec.Credential.Witness.priv_selective_failure_invalid_eq_one}

{docstring MoleSpec.Credential.Witness.twoKeyPrivPrims}

{docstring MoleSpec.Credential.Witness.twoKey_sig_correct}

{docstring MoleSpec.Credential.Witness.twoKey_nizk_complete}

{docstring MoleSpec.Credential.Witness.twoKey_pCredAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.twoKey_noKeyCheck_pCredAdv_eq_one}
