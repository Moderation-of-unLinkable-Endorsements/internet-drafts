import VersoManual
import MoleSpec.Moderation
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open MoleSpec
open MoleSpec.Moderation

#doc (Manual) "The Moderation Protocol" =>
%%%
tag := "moderation"
shortTitle := "Moderation"
%%%

Once a Client holds a Credential, spending it at a Relying Party takes five steps: the Relying
Party sends a spend challenge, the Client presents its Credential to the Moderator for a receipt,
the Client delivers the receipt to open a session, the Relying Party optionally decides a refund,
and the Client asks the Moderator to finalize an update. Because every message passes through the
Client, each handoff relies on an {name}`AuthScheme` from
{ref "auth-deploy"}[Authenticators and Deployments].

This chapter presents {module}`MoleSpec.Moderation`: a multi-Moderator, multi-Relying-Party model
with possibly shared platform keys, adaptive Relying Party corruption, full 16-bit spend and
refund amounts, and four toggleable protocol rules ({name}`Fixes`). One joint-state invariant
proves every positive theorem; nine explicit adversaries show that every rule in `Fixes`, role
separation, and (for tag-exact `S7`) strong unforgeability are needed; and a byte-level codec
({name}`WireCodec`) connects the protocol directly
to the deployments and single-key reductions of {module}`MoleSpec.Deploy`.

{moderationFlowFigure}

:::callout (kind := "scope") (title := "Where this model is stricter or looser than the draft")
* *Abstract Credentials:* the Credential itself is not modeled here. A presentation is represented
  by its nullifier `nf : Nf`, and the Moderator records accepted nullifiers and granted refunds.
  Joining this layer with VOLE-IHAT and VOLE-ACT is carried out in
  {ref "composed"}[Three-Layer Composition].
* *Honest Moderators, corruptible Relying Parties:* Moderators follow the protocol. The adversary
  plays every Client, controls the network, chooses challenge and refund amounts, and adaptively
  corrupts Relying Parties (`corrupt` and `forge`). Each Relying Party `r : R` maps to one key
  index `D.keyOf r` and hence one Moderator `D.moderatorOf (D.keyOf r)`.
* *Conservative `Query.forge`:* a corrupted Relying Party may ask the authenticator to tag _any_
  {name}`Msg` under its own key index, including `.receipt` (matching shared-key MACs and
  `corrupt i` in {name}`Deploy.sigAsym`).
* *16-bit amounts and net-positive top-ups:* `spend`, `maxTopUp`, and refunds are {name}`U16`.
  {name}`Deployment.CapOk` checks `amount.val ≤ p.spend.val + p.maxTopUp.val` in `ℕ` (matching
  MOLE's `0 ≤ t ≤ s + a` rule, with `amount : U16` keeping `amount < 2 ^ 16`). This allows
  net-positive top-ups up to `maxTopUp`—so a corrupted Relying Party can mint up to `maxTopUp` net
  credits per presentation unless `maxTopUp = 0`—and models a cap check at `/finalize` that the
  draft's `Update` section should state normatively.
* *Per-Relying-Party 256-bit counter nonces:* under `FIX_SPEND_NONCE`, a challenge's fresh value is
  `some (Nonce.ofNat (s.issuedBy r))` in {name}`Nonce` (`Fin (2 ^ 256)`), starting at `0` for each
  Relying Party. It is unique _within_ one Relying Party (wraparound past `2 ^ 256` affects only
  liveness, because `¬s.Answered` still rejects already-used nonces), not globally across Relying
  Parties. Note also that `present` checks nullifier freshness, not spend-context uniqueness, so
  one `spend_context` may be presented under distinct nullifiers.
* *Idempotent updates:* {name}`Deployment.applyUpdate` deduplicates repeated requests for the same
  `(presentation, amount)` pair, keeping the first record (including its `byRP` flag) and returning
  the existing refund without adding a second record. It does not track duplication of the
  remaining change balance `c - s` when two _different_ amounts are recorded.
:::

# Rules, deployments, and shared keys
%%%
tag := "moderation-model"
%%%

The four protocol rules under study are collected in {name}`Fixes`. The first two are already
mandated by `draft-authors-mole-moderator-protocol`; the last two are what its `Update` section
needs and does not yet state normatively.

::::scroll
:::table +header (align := left)
*
  * Flag
  * Rule name
  * Status in draft
  * What it enforces
*
  * `spendNonce`
  * `FIX_SPEND_NONCE`
  * Mandated (`{#spend-context}`, `Presentation`)
  * Fresh per-challenge nonce; RP accepts a receipt only for an issued, unanswered challenge.
*
  * `origin`
  * `FIX_ORIGIN`
  * Mandated (`{#spend-context}`, `Presentation`)
  * Spend context names the issuing RP; both Moderator and RP check that origin matches.
*
  * `zeroDefault`
  * `FIX_ZERO_DEFAULT`
  * Missing (`Update` / `Client Initiated`)
  * An update with no RP refund context refunds `0` (instead of `spend`).
*
  * `oneUpdate`
  * `FIX_ONE_UPDATE`
  * Missing (`Update`)
  * A Moderator records at most one update per presentation (exact-amount retries return the
    existing amount without adding a record).
:::
::::

{docstring MoleSpec.Moderation.Fixes}

{docstring MoleSpec.Moderation.Fixes.all}

A {name}`Deployment` connects Relying Parties `R` to key indices `I` via `keyOf`, and key indices
to Moderators `M` via `moderatorOf`. When `Function.Injective D.keyOf` holds, every Relying Party
has its own key. When `D.keyOf r₁ = D.keyOf r₂` for `r₁ ≠ r₂`, they share a platform key with the
same Moderator—so corrupting `r₁` also compromises `r₂`'s key.

{docstring MoleSpec.Moderation.Deployment}

{docstring MoleSpec.Moderation.Nonce}

{docstring MoleSpec.Moderation.SpendParams}

{docstring MoleSpec.Moderation.Spent}

{docstring MoleSpec.Moderation.Receipt}

{docstring MoleSpec.Moderation.Msg}

# State and honest-party checks
%%%
tag := "moderation-state"
%%%

The honest parties' memory {name}`State` tracks five append-only event logs (oldest first)—issued
{name}`Challenge`s, accepted {name}`Presentation`s, opened {name}`Session`s, authorized
{name}`Grant`s, and completed {name}`Update`s—plus `corrupted`, which prepends newly corrupted
Relying Parties (most recent first).

{docstring MoleSpec.Moderation.State}

{docstring MoleSpec.Moderation.Update}

{docstring MoleSpec.Moderation.State.Used}

{docstring MoleSpec.Moderation.State.Issued}

{docstring MoleSpec.Moderation.State.Answered}

{docstring MoleSpec.Moderation.State.AuthorizeOk}

Each step of the protocol checks a small, decidable predicate before calling the authenticator or
writing to memory. In particular, {name}`State.Issued` checks both `c.params = p` (the spend
parameters, including `origin` and `nonce` when enabled) _and_ the exact spend-context tag
`c.ctx = ctx`.

{docstring MoleSpec.Moderation.Deployment.defaultRefund}

{docstring MoleSpec.Moderation.Deployment.CapOk}

{docstring MoleSpec.Moderation.Deployment.nextParams}

{docstring MoleSpec.Moderation.Deployment.PresentOk}

{docstring MoleSpec.Moderation.Deployment.DeliverOk}

{docstring MoleSpec.Moderation.Deployment.applyUpdate}

A short check illustrates how `zeroDefault` and `CapOk` behave on 16-bit amounts:

```lean
example :
    let p : SpendParams Unit Unit := ⟨(), 5, 3, none, none⟩
    (Witness.single Fixes.all).defaultRefund p = 0 ∧
    (Witness.single
      { Fixes.all with zeroDefault := false }).defaultRefund
      p = 5 := by
  decide

example :
    let p : SpendParams Unit Unit := ⟨(), 5, 3, none, none⟩
    Deployment.CapOk 8 p ∧ ¬Deployment.CapOk 9 p := by
  decide
```

# Execution, reduction, and the joint invariant
%%%
tag := "moderation-invariant"
%%%

The adversary drives the protocol through seven {name}`Query` constructors. Alongside
`Query.corrupt` (which reveals the key `K` of `D.keyOf r`), `Query.forge` lets an
already-corrupted Relying Party ask the authenticator to issue a tag for _any_ {name}`Msg` under
its own key index. That matters for keyless deployments like {name}`Deploy.lookup`, where
`K = Unit` reveals nothing, yet a corrupted Relying Party can still insert records under its own
index.

{docstring MoleSpec.Moderation.Query}

{docstring MoleSpec.Moderation.handler}

Rather than defining a brand-new probability game, {name}`Deployment.reduction` wraps
{name}`handler` around the protocol adversary `A` using stateful oracle simulation
(`ProbOracleComp.simulateState`), yielding an adversary against {name}`Auth.game`. A protocol
experiment {name}`exp` is simply {name}`Auth.exp` played by `D.reduction A`. Because `present`
makes at most two authenticator calls (`0`, `1`, or `2`: verify `.spend`, then issue `.receipt`)
and every other query makes
at most one, the query budget at most doubles.

{docstring MoleSpec.Moderation.Deployment.reduction}

{docstring MoleSpec.Moderation.handler_isQueryBounded}

{docstring MoleSpec.Moderation.Deployment.isQueryBounded_reduction}

{docstring MoleSpec.Moderation.exp}

{docstring MoleSpec.Moderation.Step.mono}

{docstring MoleSpec.Moderation.pr_exp_le_ufAdv}

{docstring MoleSpec.Moderation.pr_exp_le_eufAdv}

## The single invariant
%%%
tag := "moderation-inv"
%%%

Every security theorem in this chapter is a corollary of one 21-field invariant
{name Moderation.Inv}`Inv` on the joint state `(s, a)` of the honest parties and the authenticator
challenger, proved from the seven exact step characterizations in
{module}`MoleSpec.Moderation.Frame`:

* *Corruption and provenance (4 fields):* every corrupted RP's key index is corrupted, and every
  record issued under an uncorrupted key came from an honest `challenge`, `present`, or
  `authorize` step.
* *Bookkeeping (13 fields):* nullifiers are unique per Moderator; every accepted presentation
  names its origin's Moderator (`presented_moderator`); under `FIX_ORIGIN`, challenges,
  presentations, and sessions carry their own RP (`challenge_origin`, `presented_origin`,
  `session_origin`); under `FIX_SPEND_NONCE`, every session answers an issued `(params, ctx)`
  challenge (`session_issued`) with distinct nonces per RP (`session_nonce`);
  `grantCount ≤ sessionCount`; every update targets a recorded presentation, passes `CapOk`, uses
  `defaultRefund` when `byRP = false`, never repeats `(presentation, amount)`, and is unique per
  presentation under `FIX_ONE_UPDATE`.
* *Authenticity (4 fields):* whenever `a.forged = false`, every accepted presentation, exact
  session receipt, and RP-initiated update under an uncorrupted key traces back to an honest
  challenge, presentation, or grant; and whenever no existential forgery occurred
  (`session_payload_auth`, matching `a.eufForged = false`), every session's `spent` payload under
  an uncorrupted key traces back to an accepted presentation (possibly with a different tag).

{docstring MoleSpec.Moderation.Inv}

{docstring MoleSpec.Moderation.inv_of_mem_support}

{docstring MoleSpec.Moderation.corrupted_eq_map_of_mem_support}

# Security theorems (S5, S7–S10b)
%%%
tag := "moderation-security"
%%%

Every bound falls into one of three shapes: probability `0` when honest bookkeeping excludes the
violation for _every_ authenticator, `≤ auth.eufAdv (D.reduction A)` when violating it requires a
fresh payload (existential forgery), or `≤ auth.ufAdv (D.reduction A)` when violating it forces a
strong forgery under an uncorrupted key. Below, `orig` abbreviates
`origin = true ∨ Function.Injective D.keyOf`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Theorem
  * Required rules
  * Bound
  * Corrupted RPs
*
  * S5 (nullifier)
  * {name}`S5_game_eq_zero`
  * None
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * Spend context
  * {name}`spend_context_game_le`
  * None (up to shared key)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * Spend ctx (exact)
  * {name}`spend_context_exact_game_le`
  * `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S7 (tag-exact)
  * {name}`S7_game_le`
  * None (up to shared key)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S7 (exact origin)
  * {name}`S7_exact_game_le`
  * `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S7 (payload)
  * {name}`S7_payload_game_le`
  * None (up to shared key)
  * {badge "proved"}[≤ eufAdv]
  * Uncorrupted key
*
  * S8 (same-RP body)
  * {name}`S8_game_eq_zero`
  * `spendNonce`
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * S8 (same-RP nf)
  * {name}`S8_nullifier_game_le`
  * `spendNonce`
  * {badge "proved"}[≤ eufAdv]
  * Uncorrupted key
*
  * S9 (origin, strict)
  * {name}`S9_game_eq_zero`
  * `origin`
  * {badge "zero"}[Pr = 0]
  * Uncorrupted keys
*
  * S9 (origin, either)
  * {name}`S9_game_le`
  * `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted keys
*
  * S10 (one-update)
  * {name}`S10_game_le`
  * `zeroDefault` + `oneUpdate`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S10 (nonce path)
  * {name}`S10_game_nonce_le`
  * `zeroDefault` + `spendNonce` + `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S10 (exact origin)
  * {name}`S10_exact_game_le`
  * `zeroDefault` + `orig` + (`oneUpdate` ∨ `spendNonce`)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * Strict revocation
  * {name}`strict_revocation_game_le`, {name}`max_revocation_game_le`
  * `zeroDefault` + `spendNonce` + `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S10b (refund auth)
  * {name}`S10b_game_le`
  * None (up to shared key)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S10b (exact origin)
  * {name}`S10b_exact_game_le`
  * `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * Single update
  * {name}`multiple_updates_game_eq_zero`
  * `oneUpdate`
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * Per-update cap
  * {name}`refund_cap_game_eq_zero`
  * None
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * Per-show cap
  * {name}`credited_cap_game_eq_zero`
  * `oneUpdate`
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * Per-show cap (nonce)
  * {name}`credited_cap_nonce_game_le`
  * `zeroDefault` + `spendNonce` + `orig`
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * Total cap / no-top-up
  * {name}`refund_conservation_game_eq_zero`,
    {name}`refund_conservation_noTopUp_game_eq_zero`
  * `oneUpdate` (+ `NoTopUp` event)
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * Per-Mod cap / no-top-up
  * {name}`mod_refund_conservation_game_eq_zero`,
    {name}`mod_refund_conservation_noTopUp_game_eq_zero`
  * `oneUpdate` (+ `ModNoTopUp` event)
  * {badge "zero"}[Pr = 0]
  * All allowed
:::
::::

## Single-use nullifiers and authenticity (S5, spend context, S7)
%%%
tag := "moderation-s5-s7"
%%%

{name}`S5_game_eq_zero` is unconditional: {name}`Deployment.PresentOk` checks
`¬s.Used p.moderator nf` before accepting, so no Moderator ever accepts the same nullifier twice,
even if every Relying Party is corrupted and the authenticator is trivial. By contrast,
{name}`spend_context_game_le` and {name}`S7_game_le` protect uncorrupted key indices up to
`ufAdv`, attributing each presentation or session to _some_ Relying Party sharing that key. Adding
origin binding (`origin = true ∨ Function.Injective D.keyOf`) sharpens both to the _exact_ origin
({name}`spend_context_exact_game_le`, {name}`S7_exact_game_le`). Because {name}`UnbackedSession`
compares the full {name}`Receipt` (`pr.receipt = q.receipt`, including its tag), it needs strong
unforgeability; {name}`S7_payload_game_le` checks only the `spent` payload and therefore needs
only existential unforgeability (`eufAdv`).

{docstring MoleSpec.Moderation.NullifierReuse}

{docstring MoleSpec.Moderation.S5_game_eq_zero}

{docstring MoleSpec.Moderation.UnbackedPresentation}

{docstring MoleSpec.Moderation.spend_context_game_le}

{docstring MoleSpec.Moderation.UnbackedPresentationExact}

{docstring MoleSpec.Moderation.spend_context_exact_game_le}

{docstring MoleSpec.Moderation.UnbackedSession}

{docstring MoleSpec.Moderation.S7_game_le}

{docstring MoleSpec.Moderation.UnbackedSessionExact}

{docstring MoleSpec.Moderation.S7_exact_game_le}

{docstring MoleSpec.Moderation.UnbackedSessionPayload}

{docstring MoleSpec.Moderation.S7_payload_game_le}

## Replay resistance and origin binding (S8 and S9)
%%%
tag := "moderation-s8-s9"
%%%

Under `FIX_SPEND_NONCE`, each Relying Party's sessions carry distinct nonces, so it cannot open
two sessions on the same `Spent` body—even if the authenticator is completely broken
({name}`S8_game_eq_zero`). Strengthening that from the full `Spent` body to the nullifier `nf`
alone ({name}`S8_nullifier_game_le`) links both sessions back to accepted presentations via
`session_payload_auth` and `presented_nodup`, costing only `eufAdv` (for an uncorrupted key).

{docstring MoleSpec.Moderation.ReceiptReuse}

{docstring MoleSpec.Moderation.S8_game_eq_zero}

{docstring MoleSpec.Moderation.SessionNullifierReuse}

{docstring MoleSpec.Moderation.S8_nullifier_game_le}

Across _two_ Relying Parties, S9 has two proofs. With `FIX_ORIGIN`, each Relying Party directly
checks `params.origin = some r`, so the probability is `0` ({name}`S9_game_eq_zero`). Without
`FIX_ORIGIN`, if `keyOf` is injective, {name}`S9_game_le` uses `ufAdv` to link both sessions back
to accepted presentations, then uses `presented_nodup` (same Moderator and nullifier) to conclude
both came from the same presentation and hence the same key—contradicting `q.rp ≠ q'.rp`.

{docstring MoleSpec.Moderation.SharedReceipt}

{docstring MoleSpec.Moderation.S9_game_eq_zero}

{docstring MoleSpec.Moderation.S9_game_le}

## Refund enforcement and strict revocation (S10 and S10b)
%%%
tag := "moderation-s10"
%%%

The module tracks two per-presentation credit metrics. {name}`State.credited` sums `u.amount.val`
over all recorded updates for `pr`, while {name}`State.maxCredited` takes their maximum (`0` if
none). In single-nullifier Credential schemes such as VOLE-ACT and EC-ACT, a presentation commits
to one next-credential nullifier, so a Client given multiple updates can spend at most one of them
and obtains `maxCredited`; `credited` is an additive over-approximation
({name}`State.maxCredited_le_credited`), and under `FIX_ONE_UPDATE` the two coincide
({name}`Inv.maxCredited_eq_credited_of_oneUpdate`).

{name}`ExcessRefund` holds when a presentation under an uncorrupted key receives a positive
`credited` total that strictly exceeds _every_ refund granted for its receipt by a Relying Party
sharing its key—in particular, any positive credit when no grant exists or every grant is `0`.
{name}`S10_exact_game_le` and {name}`S10b_exact_game_le` tighten attribution from a shared-key
Relying Party to `pr.origin` itself. {name}`strict_revocation_game_le` and
{name}`max_revocation_game_le` strengthen the quantifier so that credit never exceeds _any_
explicit grant `g ∈ s.grants` by `pr.origin` (so a single `0` grant enforces revocation; withheld
grants with no entry in `s.grants` are covered by {name}`S10_exact_game_le`). Finally,
{name}`multiple_updates_game_eq_zero` guarantees at most one recorded update per presentation
under `FIX_ONE_UPDATE`, even when every Relying Party is corrupted.

{docstring MoleSpec.Moderation.State.credited}

{docstring MoleSpec.Moderation.State.maxCredited}

{docstring MoleSpec.Moderation.State.maxCredited_le_credited}

{docstring MoleSpec.Moderation.Inv.maxCredited_eq_credited_of_oneUpdate}

{docstring MoleSpec.Moderation.ExcessRefund}

{docstring MoleSpec.Moderation.S10_game_le}

{docstring MoleSpec.Moderation.Inv.grant_unique}

{docstring MoleSpec.Moderation.S10_game_nonce_le}

{docstring MoleSpec.Moderation.ExcessRefundExact}

{docstring MoleSpec.Moderation.S10_exact_game_le}

{docstring MoleSpec.Moderation.Inv.credited_le_all_grants}

{docstring MoleSpec.Moderation.Inv.maxCredited_le_all_grants}

{docstring MoleSpec.Moderation.StrictRevocationViolation}

{docstring MoleSpec.Moderation.strict_revocation_game_le}

{docstring MoleSpec.Moderation.MaxRevocationViolation}

{docstring MoleSpec.Moderation.max_revocation_game_le}

{docstring MoleSpec.Moderation.UngrantedRefund}

{docstring MoleSpec.Moderation.S10b_game_le}

{docstring MoleSpec.Moderation.UngrantedRefundExact}

{docstring MoleSpec.Moderation.S10b_exact_game_le}

{docstring MoleSpec.Moderation.MultipleUpdates}

{docstring MoleSpec.Moderation.multiple_updates_game_eq_zero}

:::callout (kind := "caution") (title := "Comparing the two S10 paths")
* *One-update path ({name}`S10_game_le`):* requires `zeroDefault` and `oneUpdate`. Because
  {name}`ExcessRefund` compares against _every_ grant (meaning credit is bounded by _some_ grant),
  if `spendNonce = false` and a Relying Party grants `0` in one session and `1` in a second
  session on the same receipt, finalizing `1` is not flagged as `ExcessRefund`.
* *Nonce path ({name}`S10_game_nonce_le`):* drops `oneUpdate` in favor of `spendNonce` _plus_
  origin binding (`origin = true ∨ Function.Injective D.keyOf`). That forces at most one grant `g₀`
  ({name}`Inv.grant_unique`), so every update for `pr` refunds either `0` (default) or
  `g₀.amount`; deduplication in {name}`Deployment.applyUpdate` then caps the sum at `g₀.amount`.
  However, without `FIX_ONE_UPDATE`, a Client can still record _both_ a `0` default update and a
  positive update ({name}`multiple_updates_necessity_game_eq_one`), which violates the
  one-update-per-presentation rule (and would duplicate the change balance `c - s` in an additive
  scheme), and a corrupted Relying Party can double-refund
  ({name}`corruptRP_double_refund_eq_one`). Keeping all four flags on ({name}`Fixes.all`) gives
  the strongest guarantee.
:::

Every `ufAdv` theorem composes directly with {name}`AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv`
or any deployment from {ref "auth-deployments"}[Concrete deployments]:

```lean
example {I K P M R Nf T β : Type}
    [DecidableEq I] [DecidableEq M] [DecidableEq R]
    [DecidableEq Nf] [DecidableEq T]
    (D : Deployment I M R)
    (auth : AuthScheme I K P (Msg M R Nf T) T)
    (A : Adversary K P M R Nf T β)
    (hz : D.fixes.zeroDefault = true)
    (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D auth A] ≤
      auth.ufRoleAdv Msg.role (D.reduction A) +
      auth.roleSepAdv Msg.role (D.reduction A) :=
  (S10_game_le D auth A hz ho).trans
    (auth.ufAdv_le_ufRoleAdv_add_roleSepAdv Msg.role _)
```

# 16-bit refund caps and conservation
%%%
tag := "moderation-caps"
%%%

Because {name}`Deployment.CapOk` checks `amount.val ≤ p.spend.val + p.maxTopUp.val`, every valid
refund fits back into a 16-bit {name}`Balance` whenever `p.spend ≤ c` and the starting balance has
headroom `c.val + p.maxTopUp.val < 2 ^ 16`, leaving at most `c.val + p.maxTopUp.val`. When
`maxTopUp = 0`, no extra headroom hypothesis beyond `p.spend ≤ c` is needed and the balance never
rises above `c`.

{docstring MoleSpec.Moderation.Deployment.CapOk.exists_update_le}

{docstring MoleSpec.Moderation.Deployment.CapOk.exists_update_le_of_noTopUp}

{docstring MoleSpec.Moderation.refund_cap_game_eq_zero}

{docstring MoleSpec.Moderation.Inv.maxCredited_le_cap}

Bounding each _individual_ update caps `maxCredited` unconditionally, but does not cap the
additive sum `credited` if a presentation can be updated twice with different amounts. Under
`FIX_ONE_UPDATE`, the per-presentation sum fits in 16 bits, stays within `spend + maxTopUp`, and
sums—both globally and per Moderator `m`—to at most `∑ (spend + maxTopUp)`, all with violation
probability `0` (and `credited < 2 ^ 16` on every reachable state) _even when every Relying Party
is corrupted_. When `maxTopUp = 0` on every accepted
presentation ({name}`State.NoTopUp` or {name}`State.ModNoTopUp`), total refunds never exceed total
spends. Note that `NoTopUp` and `ModNoTopUp` are conjuncts of the winning event in the
`*_noTopUp` games, not gates enforced by {name}`Deployment.PresentOk`: a deployment that wants
strict `∑ refund ≤ ∑ spend` against corrupted Relying Parties must reject `maxTopUp > 0`
challenges. Without `FIX_ONE_UPDATE`, the nonce path still bounds per-presentation `credited` by
`spend + maxTopUp`, but only for uncorrupted keys and up to `ufAdv`.

{docstring MoleSpec.Moderation.Inv.credited_lt_of_oneUpdate}

{docstring MoleSpec.Moderation.credited_cap_game_eq_zero}

{docstring MoleSpec.Moderation.credited_cap_nonce_game_le}

{docstring MoleSpec.Moderation.State.NoTopUp}

{docstring MoleSpec.Moderation.State.ModNoTopUp}

{docstring MoleSpec.Moderation.TotalRefundExceedsCap}

{docstring MoleSpec.Moderation.refund_conservation_game_eq_zero}

{docstring MoleSpec.Moderation.TotalRefundExceedsSpend}

{docstring MoleSpec.Moderation.refund_conservation_noTopUp_game_eq_zero}

{docstring MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_add_topUp}

{docstring MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_of_noTopUp}

{docstring MoleSpec.Moderation.ModRefundExceedsCap}

{docstring MoleSpec.Moderation.mod_refund_conservation_game_eq_zero}

{docstring MoleSpec.Moderation.ModRefundExceedsSpend}

{docstring MoleSpec.Moderation.mod_refund_conservation_noTopUp_game_eq_zero}

# Necessity of every rule
%%%
tag := "moderation-necessity"
%%%

{module}`MoleSpec.Moderation.Necessity` proves that no rule in {name}`Fixes` is redundant, and
tests role separation and (for tag-exact `S7`) SUF-CMA over EUF-CMA (it does not prove a
protocol-level `bindAdv` attack or SUF-CMA necessity for `S9`, `S10`, `S10b`, or
`spend_context_game`). Every `Fixes` counterexample works against _every_ complete
authenticator (with {name}`AuthScheme.Deterministic` added for the two cross-RP attacks when
`spendNonce = true`, and instantiated below with `ufAdv = 0` lookup schemes) and leaves all
unmentioned flags in {name}`Fixes` arbitrary, so it succeeds with every remaining rule turned on.

::::scroll
:::table +header (align := left)
*
  * Game / adversary
  * Dropped requirement
  * Breaks
  * Queries
  * Exact result
*
  * {name}`replay_game`
  * `spendNonce = false`
  * S8
  * 4
  * {badge "attack"}[Pr = 1]
*
  * {name}`crossRP_game`
  * `origin = false`, shared key (+ det if nonce)
  * S9
  * 5
  * {badge "attack"}[Pr = 1]
*
  * {name}`finalize_game`
  * `zeroDefault = false`
  * S10
  * 3
  * {badge "attack"}[Pr = 1]
*
  * {name}`double_refund_game` (+ siblings)
  * `spendNonce = false`, `oneUpdate = false`
  * S10; per-show cap (additive), sum, 1-update
  * 8
  * {badge "attack"}[Pr = 1]
*
  * {name}`upgrade_revocation_game`
  * `spendNonce = false`, `oneUpdate = false`
  * `maxCredited` revocation
  * 8
  * {badge "attack"}[Pr = 1]
*
  * {name}`multiple_updates_necessity_game`
  * `oneUpdate = false` (`zeroDefault = true`)
  * 1-update (0 corruptions)
  * 6
  * {badge "attack"}[Pr = 1]
*
  * {name}`corruptRPDoubleRefundAdversary`
  * `oneUpdate = false` (1 corrupt RP)
  * Per-show cap (additive), sum, 1-update
  * 7
  * {badge "attack"}[Pr = 1]
*
  * {name}`crossRP_double_refund_game`
  * `origin = false`, `oneUpdate = false`, shared key (+ det if nonce)
  * S10 (nonce path)
  * 9
  * {badge "attack"}[Pr = 1]
*
  * {name}`role_confusion_game` (+ sibling)
  * Role separation ({name}`ConfusesSpendWithRefund`)
  * S10b; S10
  * 3
  * {badge "attack"}[Pr = 1]
*
  * {name}`malleable_sig_game`
  * SUF-CMA ({name}`Deploy.Sig.pad`)
  * S7 (tag-exact only)
  * 3
  * {badge "attack"}[Pr = 1]
:::
::::

## Dropping `FIX_SPEND_NONCE` or `FIX_ORIGIN`
%%%
tag := "moderation-necessity-replay"
%%%

{name}`replayAdversary` calls `challenge`, `present`, and then `deliver` twice with the same
receipt at `r`. {name}`crossRPAdversary` asks `r₁` and `r₂` (sharing a key) for matching
challenges, presents `r₁`'s challenge once, and delivers the receipt to both. Because
{name}`State.Issued` checks `c.ctx = ctx` as well as `c.params = p`, when `spendNonce = true`
the attack requires `auth.Deterministic` (such as HMAC via {name}`Deploy.Mac.ofDet`) so that both
Relying Parties compute the same spend-context tag on counter nonce `0`. Under the draft's
`nonce = random(32)`, two Relying Parties collide with probability `2 ^ (-256)` for one challenge
each (and at most `q ^ 2 * 2 ^ (-256)` for `q` challenges each); when `spendNonce = false`, no
determinism hypothesis is needed.

{docstring MoleSpec.Moderation.replay_game}

{docstring MoleSpec.Moderation.replay_game_eq_one}

{docstring MoleSpec.Moderation.crossRP_game}

{docstring MoleSpec.Moderation.crossRP_game_eq_one}

## Dropping `FIX_ZERO_DEFAULT` or `FIX_ONE_UPDATE`
%%%
tag := "moderation-necessity-refund"
%%%

Without `FIX_ZERO_DEFAULT`, {name}`finalizeAdversary` never even visits the Relying Party with
its receipt: it calls `challenge`, `present`, and `finalize x none` to pocket `spend > 0` (even
when `maxTopUp = 0`).

{docstring MoleSpec.Moderation.finalize_game}

{docstring MoleSpec.Moderation.finalize_game_eq_one}

Without both `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, {name}`doubleRefundAdversary` delivers one
receipt twice, obtains two _distinct_ in-bounds grants `amt₁ ≠ amt₂` (distinct so
{name}`Deployment.applyUpdate` does not deduplicate them), and finalizes both for `amt₁ + amt₂`.
With `spend = 2`, `maxTopUp = 0`, `amt₁ = 1`, `amt₂ = 2`, the total `3 > 2 + 0` breaks S10, the
per-presentation cap, aggregate refund conservation, and single-update uniqueness simultaneously.
Running the same adversary with `amt₁ = 0` and `amt₂ = amt > 0` ({name}`upgrade_revocation_game`)
upgrades an already-finalized zero revocation to `amt` even under the single-nullifier
`State.maxCredited` metric. (Discarding the `0` grant and finalizing only `amt` would bypass the
zero grant without even needing `oneUpdate = false`.)

{docstring MoleSpec.Moderation.double_refund_game}

{docstring MoleSpec.Moderation.double_refund_game_eq_one}

{docstring MoleSpec.Moderation.double_refund_credited_cap_eq_one}

{docstring MoleSpec.Moderation.double_refund_conservation_eq_one}

{docstring MoleSpec.Moderation.double_refund_multiple_updates_eq_one}

{docstring MoleSpec.Moderation.upgrade_revocation_game}

{docstring MoleSpec.Moderation.upgrade_revocation_game_eq_one}

Two further attacks drop `FIX_ONE_UPDATE` _alone_, keeping `spendNonce`, `origin`, and
`zeroDefault` enabled. With zero corruptions, {name}`honestMultipleUpdatesAdversary` triggers a
Client-initiated default `finalize` (`0`, requiring `zeroDefault = true`), then delivers the
receipt, gets an honest grant `amt` (`0 < amt.val ≤ spend.val + maxTopUp.val`), and finalizes a
second time (6 queries). With one corrupted Relying Party,
{name}`corruptRPDoubleRefundAdversary` forges _only_ `.refund` messages (never `.receipt`) for two
distinct in-bounds amounts `amt₁ ≠ amt₂` (each `≤ spend + maxTopUp`) with
`amt₁ + amt₂ > spend + maxTopUp` and finalizes both (7 queries), breaking the additive
per-presentation `credited` cap, aggregate conservation, and single-update uniqueness.

{docstring MoleSpec.Moderation.honestMultipleUpdatesAdversary}

{docstring MoleSpec.Moderation.multiple_updates_necessity_game}

{docstring MoleSpec.Moderation.multiple_updates_necessity_game_eq_one}

{docstring MoleSpec.Moderation.corruptRPDoubleRefundAdversary}

{docstring MoleSpec.Moderation.corruptRP_double_refund_eq_one}

{docstring MoleSpec.Moderation.corruptRP_double_refund_conservation_eq_one}

{docstring MoleSpec.Moderation.corruptRP_double_refund_multiple_updates_eq_one}

Finally, {name}`crossRPDoubleRefundAdversary` shows why {name}`S10_game_nonce_le` cannot omit
origin binding: even with `zeroDefault = true` and `spendNonce = true`, two Relying Parties
sharing a key under a deterministic authenticator with `origin = false` and `oneUpdate = false`
each open one session on the same receipt (both at counter nonce `0`) and grant distinct positive
in-bounds amounts `amt₁ ≠ amt₂`, crediting `amt₁ + amt₂`.

{docstring MoleSpec.Moderation.crossRP_double_refund_game}

{docstring MoleSpec.Moderation.crossRP_double_refund_game_eq_one}

## Dropping role separation or strong unforgeability
%%%
tag := "moderation-necessity-auth"
%%%

Even with {name}`Fixes.all` enabled, weakening the authenticator breaks the protocol in three
queries. If an encoding satisfies {name}`ConfusesSpendWithRefund`, {name}`roleConfusionAdversary`
reuses the spend context `c.2` directly as a refund context in `finalize`, skipping `deliver` and
`authorize` altogether. Note that {name}`ConfusesSpendWithRefund` is strictly an *abstract*
`AuthScheme` separation: it is not satisfiable by {name}`Deploy.draftEnc` over a key-dependent MAC
(both because `SpendParams.maxTopUp` is 16-bit and because the refund must match the live receipt
tag issued after `challenge`), so it is instantiated below with {name}`Witness.confusingEnc`
hardcoding `singleLookup`'s sequential tags `0` and `1`.

{docstring MoleSpec.Moderation.ConfusesSpendWithRefund}

{docstring MoleSpec.Moderation.role_confusion_game}

{docstring MoleSpec.Moderation.role_confusion_game_eq_one}

{docstring MoleSpec.Moderation.role_confusion_S10_eq_one}

Over {name}`Deploy.Sig.pad`, {name}`malleableSigAdversary` flips the ignored trailing bit of a
receipt's signature before calling `deliver`. The Relying Party opens a session on a receipt with
the same `spent` body but a `tag` the Moderator never issued, winning {name}`S7_game` with
probability `1` (for any `sig` with `sig.Complete keyGen`) even under {name}`Fixes.all` and an
injective encoding. Together with
{name}`Deploy.Sig.pad_eufAdv`, this shows tag-exact {name}`S7_game_le` cannot weaken SUF-CMA to
EUF-CMA—whereas payload-level {name}`S7_payload_game_le` holds under `eufAdv` alone.

{docstring MoleSpec.Moderation.malleable_sig_game}

{docstring MoleSpec.Moderation.malleable_sig_game_eq_one}

## Concrete consistency witnesses
%%%
tag := "moderation-witness"
%%%

The namespace `MoleSpec.Moderation.Witness` instantiates every attack above on `Unit` and `Bool`
party, key, and nullifier types (with tag type `T = ℕ` for `Deploy.lookup`, `Unit` for
`sharedDetLookup`, and `Unit × Bool` for `trivialSig.pad`) with zero remaining hypotheses,
alongside the matching zero-violation-probability bounds under
{name}`Fixes.all` and {name}`Deploy.lookup` ({name}`Witness.all_fixes_S7_eq_zero` and
{name}`Witness.all_fixes_S10_eq_zero`, meaning `Pr[S7_game] = 0` and `Pr[S10_game] = 0`). For the
two cross-RP attacks with `spendNonce = true`, {name}`Witness.sharedDetLookup` provides an
idealized stateful deterministic set-lookup (`T = Unit`, `ufAdv = 0`, not a stateless MAC);
{name}`Witness.crossRP_no_nonce_eq_one` runs on the log-dependent counter-based `sharedLookup`
(which is not `AuthScheme.Deterministic`) with `spendNonce = false`, and
{name}`WireCodec.crossRP_macTagged_eq_one` below covers any
stateless deterministic MAC. {name}`Witness.confusingEnc` is injective within every role, so it
yields `ufRoleAdv = 0` and `bindAdv = 0` while still breaking S10b and S10 with probability `1`.
For `malleable_sig_eq_one`, {name}`Witness.trivialSig` serves strictly as a completeness witness
(it is not EUF-CMA-secure; the EUF-CMA separation is {name}`Deploy.Sig.pad_eufAdv` for an
arbitrary `sig`).

{docstring MoleSpec.Moderation.Witness.sharedDetLookup}

{docstring MoleSpec.Moderation.Witness.sharedDetLookup_ufAdv}

{docstring MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero}

{docstring MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero}

{docstring MoleSpec.Moderation.Witness.replay_eq_one}

{docstring MoleSpec.Moderation.Witness.crossRP_eq_one}

{docstring MoleSpec.Moderation.Witness.crossRP_no_nonce_eq_one}

{docstring MoleSpec.Moderation.Witness.finalize_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_conservation_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_multiple_updates_eq_one}

{docstring MoleSpec.Moderation.Witness.upgrade_revocation_eq_one}

{docstring MoleSpec.Moderation.Witness.multiple_updates_eq_one}

{docstring MoleSpec.Moderation.Witness.corruptRP_double_refund_eq_one}

{docstring MoleSpec.Moderation.Witness.corruptRP_double_refund_conservation_eq_one}

{docstring MoleSpec.Moderation.Witness.corruptRP_double_refund_multiple_updates_eq_one}

{docstring MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one}

{docstring MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv}

{docstring MoleSpec.Moderation.Witness.role_confusion_eq_one}

{docstring MoleSpec.Moderation.Witness.role_confusion_S10_eq_one}

{docstring MoleSpec.Moderation.Witness.malleable_sig_eq_one}

# Wire-encoding bridge and single-key bounds
%%%
tag := "moderation-bridge"
%%%

{module}`MoleSpec.Moderation.Bridge` connects abstract {name}`Msg` values to the byte-level
{name}`Deploy.WireMsg` deployments and single-key `cslib-frontier` reductions of
{ref "auth-deploy"}[Authenticators and Deployments]. Because {name}`Nonce` is `Fin (2 ^ 256)`,
{name}`encodeOptNonce` encodes `none` as 0 octets and `some n` as `I2OSP(n, 32)` injectively. A
{name}`WireCodec` supplies injective encodings of `M`, `R` (into non-empty octet strings), `Nf`,
and `T`, each capped
at `12000` octets so packed spend contexts (`≤ 36048` octets) and receipts (`≤ 60054` octets) fit
inside a 2-octet-length {name}`Deploy.Field`.

{docstring MoleSpec.Moderation.encodeOptNonce}

{docstring MoleSpec.Moderation.encodeOptNonce_injective}

{docstring MoleSpec.Moderation.WireCodec}

{docstring MoleSpec.Moderation.WireCodec.toWire}

{docstring MoleSpec.Moderation.WireCodec.toWire_injective}

{docstring MoleSpec.Moderation.WireCodec.toWire_isU16Nonempty}

{docstring MoleSpec.Moderation.WireCodec.draftEnc_comp_toWire_injective}

{docstring MoleSpec.Moderation.exampleCodec}

:::callout (kind := "scope") (title := "Receipt packing and fragility of untagged draftEnc")
* *`Msg.receipt` vs. `{#receipts}`:* in `Moderation`, `Msg.receipt` authenticates the full
  `(params, ctx, nf)` triple, whereas the draft's `{#receipts}` HMAC example covers only
  `(spend_context, nullifier)` where `spend_context = nonce || HMAC(k, input)` omits plaintext
  `params` other than `nonce`. `WireCodec.encSpendCtx` packs serialized `params` alongside `ctx`
  (and `encReceipt`
  packs `encSpendCtx`, `nf`, and `tag`) so {name}`WireCodec.toWire` is unconditionally injective.
  Deployments omitting plaintext `params` instead rely on the Relying Party's stored challenge
  lookup ({name}`State.Issued`) and MAC binding of `ctx` to `params`.
* *Do not rely on `draftEnc_comp_toWire_injective`:* composing {name}`Deploy.draftEnc` with
  `toWire` is proved injective because `Moderation` restricts amounts to `U16`, `encSpendCtx` is
  non-empty, and `draftEnc` uses 2-octet lengths. The underlying
  {name}`Deploy.draftEnc_injective_of_u16` guarantee no longer applies once amounts reach `2 ^ 16`
  (on raw `WireMsg`, spend-vs-refund collisions start at `maxTopUp ≥ 6 * 2 ^ 16`, and receipt
  collisions exist for `spend`/`amount ≥ 2 ^ 16 + 1`) or when `len(...)` is 4 octets
  ({name}`Deploy.draftEnc4_u16_collision` on raw `WireMsg`); use {name}`Deploy.taggedEnc` or
  independent per-role keys.
:::

## Instantiations over concrete deployments
%%%
tag := "moderation-bridge-inst"
%%%

Pulling the four sound keyed deployments (excluding `Deploy.lookup`) back along `c.toWire` yields
exact `ufAdv` (and, for `sigTaggedAuth`, `eufAdv`) equalities, ready-made `S7` (plus
`S7_payload_sigTagged_le`), `S9`, `oneUpdate`-path `S10`, and `S10b` bounds, and a
concrete cross-RP replay theorem over any deterministic MAC `Deploy.Mac.ofDet tag`.

::::scroll
:::table +header (align := left)
*
  * Authenticator
  * Multi-key target
  * Single-key target (`Fin N`)
  * Loss
  * Queries (`n` reqs)
*
  * {name}`WireCodec.macTaggedAuth`
  * `Mac.sufAdv` (`I`)
  * `vqForgeExperiment`
  * `N`
  * `≤ 2 * n`
*
  * {name}`WireCodec.macPerRoleAuth`
  * `Mac.sufAdv` (`I × AuthRole`)
  * `vqForgeExperiment`
  * `3 * N`
  * `≤ 3 * (2 * n)` (loose)
*
  * {name}`WireCodec.sigTaggedAuth`
  * `Sig.sufAdv` / `Sig.eufAdv` (`I`)
  * `sufCmaExperiment` (`ufAdv` only)
  * `N`
  * `≤ 2 * n`
*
  * {name}`WireCodec.sigAsymAuth`
  * `Sig.sufAdv` (`I × AuthIssuer`)
  * `sufCmaExperiment`
  * `2 * N`
  * `≤ 2 * (2 * n)` (loose)
:::
::::

{docstring MoleSpec.Moderation.WireCodec.macTaggedAuth}

{docstring MoleSpec.Moderation.WireCodec.macPerRoleAuth}

{docstring MoleSpec.Moderation.WireCodec.sigTaggedAuth}

{docstring MoleSpec.Moderation.WireCodec.sigAsymAuth}

{docstring MoleSpec.Moderation.WireCodec.macTaggedAuth_ufAdv}

{docstring MoleSpec.Moderation.WireCodec.macPerRoleAuth_ufAdv}

{docstring MoleSpec.Moderation.WireCodec.sigTaggedAuth_ufAdv}

{docstring MoleSpec.Moderation.WireCodec.sigTaggedAuth_eufAdv}

{docstring MoleSpec.Moderation.WireCodec.sigAsymAuth_ufAdv}

{docstring MoleSpec.Moderation.WireCodec.S7_macTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S9_macTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S10_macTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S10b_macTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S7_macPerRole_le}

{docstring MoleSpec.Moderation.WireCodec.S9_macPerRole_le}

{docstring MoleSpec.Moderation.WireCodec.S10_macPerRole_le}

{docstring MoleSpec.Moderation.WireCodec.S10b_macPerRole_le}

{docstring MoleSpec.Moderation.WireCodec.S7_sigTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S7_payload_sigTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S9_sigTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S10_sigTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S10b_sigTagged_le}

{docstring MoleSpec.Moderation.WireCodec.S7_sigAsym_le}

{docstring MoleSpec.Moderation.WireCodec.S9_sigAsym_le}

{docstring MoleSpec.Moderation.WireCodec.S10_sigAsym_le}

{docstring MoleSpec.Moderation.WireCodec.S10b_sigAsym_le}

{docstring MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one}

## Single-key `Fin N` bounds
%%%
tag := "moderation-bridge-singlekey"
%%%

Over `Fin N` with i.i.d. keys (and `[Inhabited T]`; `sigAsymAuth` draws a separate Moderator key
pair per `i : Fin N`), the four `ufAdv_*_le_*` theorems compose with _any_ `ufAdv` protocol bound
(such as `S7_game_le`, `S9_game_le`, `S10_exact_game_le`, or `strict_revocation_game_le`). Named
end-to-end single-key wrappers are provided for `S10` ({name}`WireCodec.S10_macTagged_le_vqForge`
and {name}`WireCodec.S10_sigAsym_le_sufCma`); the `S7_*`, `S9_*`, `S10b_*`, `S10_macPerRole_le`,
and `S10_sigTagged_le` wrappers above stop at multi-key `sufAdv` (and
{name}`WireCodec.S7_payload_sigTagged_le` stops at multi-key `Sig.eufAdv`, as `Deploy.MultiKey` has
no `eufCmaExperiment` bridge yet).

{docstring MoleSpec.Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge}

{docstring MoleSpec.Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge}

{docstring MoleSpec.Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma}

{docstring MoleSpec.Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma}

{docstring MoleSpec.Moderation.WireCodec.isQueryBounded_macTaggedVqForger}

{docstring MoleSpec.Moderation.WireCodec.isQueryBounded_macPerRoleVqForger}

{docstring MoleSpec.Moderation.WireCodec.isQueryBounded_sigTaggedSufForger}

{docstring MoleSpec.Moderation.WireCodec.isQueryBounded_sigAsymSufForger}

{docstring MoleSpec.Moderation.WireCodec.S10_macTagged_le_vqForge}

{docstring MoleSpec.Moderation.WireCodec.S10_sigAsym_le_sufCma}
