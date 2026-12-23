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
* *Balance width and zero-balance issuance:* `draft-authors-mole-vole-act` (`{#parameters}`) fixes
  `L = 8` bytes (64 bits) and rejects `T_init = 0`, whereas `draft-authors-mole-moderator-protocol`
  (`{#moderator-configuration-format}`) allows `balance_width` in `1..64` (with `16` in its
  example). The Lean model is parameterized by any bit width `w : ℕ`, specializes headline bounds
  to `w = 16` ({name}`U16`), and permits `c = 0` at issuance (needed for `Standing.blocked` and
  used in the `noInit` and `noRange` counterexamples).
* *Range checks at update time:* `draft-authors-mole-vole-act` checks `d, x' < 2^(8*L)` in
  `SpendResponse` and `x' < 2^(8*L)` in `FinalizeSpend`, deferring `t + x - d < 2^(8*L)` to the
  next `SpendRequest`. Here {name}`voleAct` leaves `r : ℕ` unchecked in `update` and enforces
  `t' + r < 2 ^ w` in `finalizeUpdate` so every valid Credential carries a {name}`Balance` `w`.
* *Abstract primitives and challenge binding:* signatures, commitments, and proofs are taken from
  `cslib-frontier`; there is no random-oracle reduction to raw UOV, `Keccak-p[800,12]`, or
  VOLEitH. The challenge `chal` (`challenge_digest`) is placed in {name}`SpendStmt` rather than a
  separate message input; {name}`spendRel` does not inspect `chal`, and no standalone
  challenge-malleability theorem is proved in this layer.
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
  * Moderator `{#moderator-configuration-format}`
  * {name}`eval_run_binGame`, {name}`s4_binary_voleAct`
  * {badge "proved"}[exact spec.]
*
  * `S5`: single-use nullifier
  * VOLE-ACT `{#spending}` (atomic store)
  * {name}`s5_single_use_prob`, {name}`s5_voleAct_prob`
  * {badge "zero"}[Pr = 0]
*
  * `S4` / `H2`: conservation & forgery
  * Arch. `Security Goals`, VOLE-ACT `{#proof-status}`
  * {name}`s4_voleAct_u16`, {name}`h2_voleAct`
  * {badge "proved"}[≤ ∑ prim₄]
*
  * `S6`: revocation sticks
  * Arch. `Security Goals`, VOLE-ACT `{#spending}`
  * {name}`zero_balance_no_witness`, {name}`s6_voleAct_u16`
  * {badge "proved"}[≤ ∑ prim₄]
*
  * `P_CRED`: chain unlinkability
  * Arch. `{#privacy-properties}`
  * {name}`pCredAdv_le`, {name}`pCredAdv_voleAct_u16_le`
  * {badge "proved"}[≤ 2 · sim]
*
  * Selective failure & ablations
  * VOLE-ACT `{#tag}`, `{#spending}`, `{#security}`
  * {name}`selective_failure_links_voleAct`, {name}`noInit_breaks_s4`,
    {name}`noCtx_breaks_s4`, {name}`noRange_breaks_s6`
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
false). Every operation takes a credential context `ctx_cred` (`T.Ctx`), matching the
`credential_context` field of a Moderator's published {name}`CredentialKey`.

{docstring MoleSpec.Credential.ActTypes}

{docstring MoleSpec.Credential.ActScheme}

{docstring MoleSpec.Credential.ActScheme.Correct}

To state privacy without fixing a construction, {name}`ActPrivScheme` adds a simulator that builds
issuance requests and presentations from public inputs alone—never touching a Credential or a
Client's identity—together with two public-transcript acceptance checks.

{docstring MoleSpec.Credential.ActPrivScheme}

A single Moderator's books ({name}`Ledger`) track, per credential context, total credits granted at
initial issuance, refunded in updates, and spent in accepted presentations, alongside the
nullifier store `seen` and the list `pending` of accepted presentations awaiting an update. In
{name}`modOracle`, checking freshness of `(ctx, nf)` and recording it happen in one atomic step,
and clearing `pending[h]` to `none` guarantees that each accepted presentation receives at most one
update.

{docstring MoleSpec.Credential.Ledger}

{docstring MoleSpec.Credential.Ledger.Conserved}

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

The same module adds reusable game-hopping lemmas over {name}`OracleGame`, including the
deferred-sampling theorem {name}`OracleGame.eval_run_eq_of_kernel` (used later in
{ref "credential-privacy-hops"}[the privacy discharge] to draw nullifiers when they are revealed
rather than when they are committed), invariant-guarded perfect hops, and exact equality on
bad-free events for games that are identical until a bad state.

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

{docstring MoleSpec.Credential.s5_single_use}

{docstring MoleSpec.Credential.s5_single_use_prob}

{docstring MoleSpec.Credential.nodup_seen_honestGame}

## S4 and H2: credit conservation and unforgeability
%%%
tag := "credential-s4-h2"
%%%

In {name}`consExperiment`, the adversary plays every Client at once, chooses arbitrary issuance
balances and refund amounts (which the Moderator faithfully records in `granted` and `refunded`),
and wins by naming a context where `spent > granted + refunded`. Goal `S4`
({name}`s4_credit_conservation`) lifts this to `n` Moderators with adaptive corruption. Goal `H2`
({name}`h2_unforgeability`) is an immediate corollary: if an uncorrupted Moderator has
`granted ctx = 0` and `refunded ctx = 0` yet `0 < spent ctx`, then credit was not conserved there.
Notice that `H2` rules out *positive* spends when zero credits were granted or refunded; a
zero-credit presentation (`s = 0`) does not trigger {name}`multiForgeExperiment`, and zero-balance
issuances leave `granted ctx = 0`.

{docstring MoleSpec.Credential.consExperiment}

{docstring MoleSpec.Credential.actConservationAdv}

{docstring MoleSpec.Credential.multiConsExperiment}

{docstring MoleSpec.Credential.multiConsReduction}

{docstring MoleSpec.Credential.s4_credit_conservation}

{docstring MoleSpec.Credential.isQueryBounded_multiConsReduction}

{docstring MoleSpec.Credential.multiForgeExperiment}

{docstring MoleSpec.Credential.h2_unforgeability}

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
* *No raw issuance oracle:* {name}`HonestQuery` does not let the adversary submit its own
  commitment to `issue`. Otherwise it could obtain a fresh positive-balance Credential under an
  existing revoked nullifier, which no scheme can stop and which `S4` already accounts for.
* *All matching notes must be zero:* {name}`SpendsRevoked` requires `1 ≤ s`, at least one honest
  {name}`Note` with `(ctx, nf)`, and `n.bal = 0` for *every* honest note with that `(ctx, nf)`.
  This avoids a spurious win if two honest Clients' uniform nullifiers ever collided and one held a
  positive balance.
* *In-range honest updates:* `honestOracle` runs `present i chal s r` only when
  `((S.balance cred).update s r).isSome`, and leaves `submit` without an update.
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
  * Both keep replacements iff both finalize to `live` (including `bal + r < 2 ^ w`) *and*
    {name}`sameRefund` holds; otherwise both become `idle`.
  * {badge "proved"}[≤ 2 · actSimAdv]
*
  * `PairRule.retire`
  * Both Clients become `idle` immediately at `presentPair`; no update is accepted.
  * {badge "proved"}[≤ 2 · actSimAdv]
*
  * `PairRule.individual`
  * Each Client independently keeps or drops its own replacement (the query returns
    `ca.isLive && cb.isLive`).
  * {badge "attack"}[Adv = 1] (7 queries)
:::
::::

Notice why {name}`sameRefund` belongs in `.joint`: if the Moderator gave `u₁` refund `1` and `u₂`
refund `0`, both updates could be valid yet still tag the two Clients by their future balances.
When `rule ≠ .individual`, the ideal game commutes with swapping the two Client indices of the
pending pair, so {name}`eval_privIdealExperiment_lrAdv` proves exact equality between `b = false`
and `b = true`. Two triangle-inequality steps through the ideal world give {name}`pCredAdv_le` and
{name}`pCredAdv_le_two_mul`. (Each {name}`lrAdv` makes the same *number* of queries as `A`, with
`presentPair` arguments swapped when `b = true`.)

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

{docstring MoleSpec.Credential.pCredAdv_le_two_mul}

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
Because it uses `s = 0` and `r = 0`, it works for every `c : Balance w` (including `c = 0`).

{docstring MoleSpec.Credential.selectiveFailureAdv}

{docstring MoleSpec.Credential.isQueryBounded_selectiveFailureAdv}

{docstring MoleSpec.Credential.selective_failure_links}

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
  key and opening samplers, mirroring `Com` (`{#commitment}`). {name}`HashCommitment.toScheme`
  embeds it as a correct `Commitment.Scheme` ({name}`hashCommitment_toScheme_correct`), and
  {name}`bindAdv` is literally its `bindingExperiment`. {name}`hideAdv` is a *multi-query*
  left-or-right hiding game (not reduced to single-query hiding by a hybrid).
* *Zero-knowledge proofs:* {name}`zkAdv` is a *multi-query* game comparing honest proofs under
  `N.setup` against simulated proofs under `N.simSetup` on {name}`TrueStatement` inputs (so it
  already includes the reference-string switch). {name}`ksAdv` tests a deterministic trapdoor
  {name}`Extractor` against `N.simSetup` on a list of `(stmt, proof)` pairs, with no `simProve`
  oracle; note that `CRSNIZK` uses one `Trap` type for both `simProve` and extraction.

{docstring MoleSpec.Credential.sigGame}

{docstring MoleSpec.Credential.sigUfAdv}

{docstring MoleSpec.Credential.pr_run_sigGame}

{docstring MoleSpec.Credential.HashCommitment}

{docstring MoleSpec.Credential.HashCommitment.toScheme}

{docstring MoleSpec.Credential.hashCommitment_toScheme_correct}

{docstring MoleSpec.Credential.bindAdv}

{docstring MoleSpec.Credential.hideGame}

{docstring MoleSpec.Credential.hideAdv}

{docstring MoleSpec.Credential.TrueStatement}

{docstring MoleSpec.Credential.zkRealGame}

{docstring MoleSpec.Credential.zkSimGame}

{docstring MoleSpec.Credential.zkAdv}

{docstring MoleSpec.Credential.Extractor}

{docstring MoleSpec.Credential.Escapes}

{docstring MoleSpec.Credential.ksExperiment}

{docstring MoleSpec.Credential.ksAdv}

## Salted, proof-free VOLE-ACT and correctness
%%%
tag := "credential-construction"
%%%

In {module}`MoleSpec.Credential.VoleAct`, a stored Credential ({name}`VCred`) splits its effective
balance `t + x` between a committed credit `t` inside `Com(nf, ctx, t; opn)` and a public-at-issue
amount `x` inside the signed tag `(com, salt, isInit, ctx, x)`. At initial issuance the Client
commits to `t = 0` without a proof, and the Moderator signs with `isInit = true` and `x = c.val`.
At an update the Moderator signs the Client's new commitment `com'` with `isInit = false` and
`x = r`. The three boolean flags of {name}`Binding` switch off `is_init`, `ctx_cred`, or the
integer range check for the ablations in {ref "credential-attacks"}[the final section];
{name}`Binding.full` turns all three on.

Under {name}`Binding.full`, {name}`spendRel` checks the four conditions of `SpendRelation`
(`{#spending}`, V1–V4) plus the proof-free issuance guard:

$$`\begin{aligned}
&\mathsf{Verify}(pk,\, (\mathsf{Com}(ck, (nf, ctx, t), opn),\, salt,\, isInit,\, ctx,\, x),\, sig)
  = \mathrm{true}, \\
&com' = \mathsf{Com}(ck, (nf', ctx, t'), opn'), \qquad
  (isInit = \mathrm{true} \implies t = 0), \\
&t + x = t' + s \;\text{ (in } \mathbb{N}\text{)} \;\land\; t' < 2^w.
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

{module}`MoleSpec.Credential.Discharge` and its six submodules bound all three abstract
advantages—{name}`actSimAdv`, {name}`actConservationAdv`, and {name}`actHonestZeroForgeAdv` (via
{name}`actHonestForgeAdv`)—by explicit reductions to the primitives of
{module}`MoleSpec.Credential.Prims`, then compose them with the multi-Moderator and `P_CRED`
theorems.

## Four-step privacy discharge
%%%
tag := "credential-privacy-hops"
%%%

{module}`MoleSpec.Credential.Discharge.Hybrids` parameterizes the intermediate games by
{name}`hybridScheme` (switches `td`, `blind`, `dummy`). The four hops from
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
nullifier from issuance/update to presentation via {name}`fillStore` and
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
selective failure comes from the update rule, not from a leak in the cryptography.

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

{docstring MoleSpec.Credential.pCredAdv_voleAct_le}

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
`t'`. Summing `t + x = t' + s` over all accepted presentations in `ctx` gives:

$$`\begin{aligned}
\sum_{p} (t'_p + s_p) = \sum_{p} (t_p + x_p)
  &\le \sum_{\tau \in \mathrm{init}} x_\tau + \sum_{\tau \in \mathrm{upd}} x_\tau
    + \sum_{p} t'_p \\
\implies \sum_{p} s_p &\le \mathrm{granted}(ctx) + \mathrm{refunded}(ctx).
\end{aligned}`

::::hops
:::hop (step := "Step 1 · Switch to simulated CRS") (cost := "crsAdvantage")
Replace `P.nizk.setup` with `P.nizk.simSetup` using {name}`consCrsDist`, giving the remaining
reductions access to the extraction trapdoor `td`.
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

Notice two details when reading the composed bounds. First, {name}`actConservationAdv_voleAct_le`
and {name}`s4_voleAct` do *not* require `P.sig.Correct`. Second, {name}`s4_voleAct`,
{name}`s4_voleAct_u16`, {name}`h2_voleAct`, and {name}`s4_binary_voleAct` apply
{name}`actConservationAdv_voleAct_le` inside `∑ m : Fin n`, so all four primitive terms—including
`crsAdvantage` and `bindAdv` on the shared public parameters—are summed over the `n` Moderators.

{docstring MoleSpec.Credential.ConsLog}

{docstring MoleSpec.Credential.sum_spent_le_of_wits}

{docstring MoleSpec.Credential.ConsLog.Sound.conserved}

{docstring MoleSpec.Credential.comMsg_nontrivial}

{docstring MoleSpec.Credential.consCrsDist}

{docstring MoleSpec.Credential.consKsReduction}

{docstring MoleSpec.Credential.consSigReduction}

{docstring MoleSpec.Credential.consBindReduction}

{docstring MoleSpec.Credential.isQueryBounded_consSigReduction}

{docstring MoleSpec.Credential.actConservationAdv_voleAct_le}

{docstring MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma}

{docstring MoleSpec.Credential.s4_voleAct}

{docstring MoleSpec.Credential.s4_voleAct_u16}

{docstring MoleSpec.Credential.h2_voleAct}

{docstring MoleSpec.Credential.s4_binary_voleAct}

{docstring MoleSpec.Credential.s5_voleAct_prob}

{docstring MoleSpec.Credential.isQueryBounded_s4_sigReduction}

## Revocation discharge (`S6`)
%%%
tag := "credential-revocation-discharge"
%%%

At the heart of `S6` is a one-line arithmetic fact: because {name}`spendRel` under
{name}`Binding.full` equates `t + x = t' + s` in `ℕ`, a Credential with `t + x = 0` has no witness
for any `s ≥ 1` ({name}`zero_balance_no_witness`).

{module}`MoleSpec.Credential.Discharge.Revocation` lifts this to {name}`honestGame` with the same
four-term pattern as conservation. It runs the Moderator around {name}`sigGame`, recording every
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

{docstring MoleSpec.Credential.actHonestForgeAdv_voleAct_le}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le}

{docstring MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma}

{docstring MoleSpec.Credential.s6_voleAct}

{docstring MoleSpec.Credential.s6_voleAct_u16}

{docstring MoleSpec.Credential.s6_cover_voleAct}

{docstring MoleSpec.Credential.isQueryBounded_s6_sigReduction}

# Why each binding is necessary
%%%
tag := "credential-attacks"
%%%

{module}`MoleSpec.Credential.Attacks` switches off the three fields of {name}`Binding` one at a
time and breaks the weakened scheme with probability `1`. Every ablation assumes *only*
`P.sig.Correct` and `P.nizk.Complete`—so the attacks apply even when the signature is
EUF-CMA-secure, the commitment is binding, and the proof system is knowledge-sound.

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
  * `2`
  * `S4` (1-Mod & `n + 1`)
  * {name}`noInit_breaks_conservation`, {name}`noInit_breaks_s4`
*
  * {name}`noCtx` (`ctx = false`)
  * {name}`noCtxAttack`
  * `2`
  * `S4` (1-Mod & `n + 1`)
  * {name}`noCtx_breaks_conservation`, {name}`noCtx_breaks_s4`
*
  * {name}`noCtx` (`ctx = false`)
  * {name}`noCtxReplayAttack`
  * `3`
  * Total `S4` (`2 > 1`)
  * {name}`noCtx_double_spend`
*
  * {name}`noRange` (`range = false`)
  * {name}`noRangeAttack`
  * `3`
  * `S6` (1-Mod & `n + 1`)
  * {name}`noRange_breaks_revocation`, {name}`noRange_breaks_s6`
*
  * {name}`noRange` (`range = false`)
  * {name}`noRangeConsAttack`
  * `2`
  * `S4` (1-Mod)
  * {name}`noRange_breaks_conservation`
*
  * `PairRule.individual`
  * {name}`selectiveFailureAdv`
  * `7`
  * `P_CRED` (any `Binding`)
  * {name}`selective_failure_links_voleAct`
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
{name}`noRange` replaces `t + x = t' + s ∧ t' < 2 ^ w` with equality modulo `2 ^ w`; from a
zero-balance Credential (`t = 0, x = 0`), the adversary spends `s = 1` with change
`t' = 2 ^ w - 1` (`65535` at `w = 16`, which is itself below `2 ^ 16`—the break comes from modular
wraparound):

```lean
example : (0 + 0) % 2 ^ 16 = (65535 + 1) % 2 ^ 16 ∧
    ¬ (0 + 0 = 65535 + 1) := by
  decide

example (c : Witness.soundTypes.Com) :
    tagMsg (V := Witness.soundTypes) noInit
        c () true false 0 =
      tagMsg (V := Witness.soundTypes) noInit
        c () false false 0 :=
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

{docstring MoleSpec.Credential.pr_multiGame_lift_eq_one}

{docstring MoleSpec.Credential.noInit_breaks_s4}

{docstring MoleSpec.Credential.noCtx_breaks_s4}

{docstring MoleSpec.Credential.noRange_breaks_s6}

{docstring MoleSpec.Credential.selective_failure_links_voleAct}

## Concrete 16-bit consistency witnesses
%%%
tag := "credential-witness"
%%%

To verify that no typeclass, correctness, or completeness hypothesis is vacuously false,
`MoleSpec.Credential.Witness` builds two concrete 16-bit ({name}`U16`) instantiations of
{name}`VoleActPrims`—one for the soundness side and one for the privacy side, because no
information-theoretic commitment can be simultaneously perfectly binding and perfectly hiding.

:::callout (kind := "caution") (title := "What soundPrims does and does not prove")
{name}`Witness.soundPrims` uses the identity commitment (`bindAdv = 0`) and a proof system that
sends the witness in the clear (`crsAdvantage = 0`, `ksAdv = 0`), paired with a trivial
always-accepting signature (`verify _ _ _ = true`). That signature is *not* EUF-CMA-secure—a
deterministic public-key verifier cannot be information-theoretically unforgeable against
unbounded forgers. Thus {name}`Witness.sound_conservation_le_sigUfAdv` and
{name}`Witness.sound_revocation_le_sigUfAdv` witness inhabitation and collapse the other three
terms to zero; they do not give a zero-advantage `S4` or `S6` bound. By contrast,
{name}`Witness.privPrims` gives an exact `0`-versus-`1` separation for `P_CRED` on the very same
16-bit scheme.
:::

```lean
example (c : U16) :
    let S := voleAct 16 .full Witness.privPrims
    let A := selectiveFailureAdv S.toActScheme false () c 0
    actSimAdv S .individual 2 A = 0 ∧
    pCredAdv S .joint 2 A = 0 ∧
    pCredAdv S .individual 2 A = 1 :=
  ⟨Witness.priv_actSimAdv_eq_zero .individual 2 _,
   Witness.priv_pCredAdv_eq_zero .joint (by decide) 2 _,
   Witness.priv_selective_failure_eq_one c 0⟩
```

{docstring MoleSpec.Credential.Witness.soundTypes}

{docstring MoleSpec.Credential.Witness.soundPrims}

{docstring MoleSpec.Credential.Witness.soundExtractor}

{docstring MoleSpec.Credential.Witness.sound_voleAct_correct}

{docstring MoleSpec.Credential.Witness.sound_conservation_le_sigUfAdv}

{docstring MoleSpec.Credential.Witness.sound_revocation_le_sigUfAdv}

{docstring MoleSpec.Credential.Witness.noInit_eq_one}

{docstring MoleSpec.Credential.Witness.noCtx_eq_one}

{docstring MoleSpec.Credential.Witness.noCtx_double_spend_eq_one}

{docstring MoleSpec.Credential.Witness.noRange_eq_one}

{docstring MoleSpec.Credential.Witness.noRange_cons_eq_one}

{docstring MoleSpec.Credential.Witness.privTypes}

{docstring MoleSpec.Credential.Witness.privPrims}

{docstring MoleSpec.Credential.Witness.priv_actSimAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.priv_pCredAdv_eq_zero}

{docstring MoleSpec.Credential.Witness.priv_selective_failure_eq_one}
