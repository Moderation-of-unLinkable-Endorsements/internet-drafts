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
proves every positive theorem; seven explicit adversaries prove that every rule and authenticator
requirement is needed.

{moderationFlowFigure}

:::callout (kind := "scope") (title := "Where this model is stricter or looser than the draft")
* *Abstract Credentials:* the Credential itself is not modeled here. A presentation is represented
  by its nullifier `nf : Nf`, and the Moderator records accepted nullifiers and granted refunds.
  Joining this layer with VOLE-ACT belongs to the pending composition chapter.
* *Honest Moderators, corruptible Relying Parties:* Moderators follow the protocol. The adversary
  plays every Client, controls the network, chooses challenge and refund amounts, and adaptively
  corrupts Relying Parties (`corrupt` and `forge`).
* *16-bit amounts, no net top-ups:* `spend`, `maxTopUp`, and refunds are {name}`U16`.
  {name}`Deployment.CapOk` requires `amount ≤ spend` as well as `amount ≤ maxTopUp`, ruling out
  net-positive top-ups so 16-bit updates never overflow and total refunds never exceed total
  spends.
* *Per-Relying-Party counter nonces:* under `FIX_SPEND_NONCE`, a challenge's fresh value is
  `some (s.issuedBy r)`, starting at `0` for each Relying Party. It is unique _within_ one Relying
  Party, not globally across Relying Parties.
* *Idempotent updates:* {name}`Deployment.applyUpdate` deduplicates repeated requests for the same
  `(presentation, amount)` pair and returns the existing refund without adding a second record.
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
  * An update with no RP refund context refunds `0` (instead of `min spend maxTopUp`).
*
  * `oneUpdate`
  * `FIX_ONE_UPDATE`
  * Missing (`Update`)
  * A Moderator records at most one update per presentation (apart from exact-amount retries).
:::
::::

{docstring MoleSpec.Moderation.Fixes}

{docstring MoleSpec.Moderation.Fixes.all}

A {name}`Deployment` connects Relying Parties `R` to key indices `I` via `keyOf`, and key indices
to Moderators `M` via `moderatorOf`. When `Function.Injective D.keyOf` holds, every Relying Party
has its own key. When `D.keyOf r₁ = D.keyOf r₂` for `r₁ ≠ r₂`, they share a platform key with the
same Moderator—so corrupting `r₁` also compromises `r₂`'s key.

{docstring MoleSpec.Moderation.Deployment}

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
writing to memory. Notice that {name}`State.Issued` compares `c.params = p` (the spend parameters,
including `origin` and `nonce` when enabled), not the authenticator tag `c.ctx`.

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
      p = 3 := by
  decide

example :
    let p : SpendParams Unit Unit := ⟨(), 5, 3, none, none⟩
    Deployment.CapOk 3 p ∧ ¬Deployment.CapOk 4 p := by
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
makes two authenticator calls (verify `.spend`, then issue `.receipt`) and every other query makes
at most one, the query budget at most doubles.

{docstring MoleSpec.Moderation.Deployment.reduction}

{docstring MoleSpec.Moderation.handler_isQueryBounded}

{docstring MoleSpec.Moderation.Deployment.isQueryBounded_reduction}

{docstring MoleSpec.Moderation.exp}

{docstring MoleSpec.Moderation.Step.mono}

{docstring MoleSpec.Moderation.pr_exp_le_ufAdv}

## The single invariant
%%%
tag := "moderation-inv"
%%%

Every security theorem in this chapter is a corollary of one 16-field invariant
{name Moderation.Inv}`Inv` on the joint state `(s, a)` of the honest parties and the authenticator
challenger, proved from the seven exact step characterizations in
{module}`MoleSpec.Moderation.Frame`:

* *Corruption and provenance (4 fields):* every corrupted RP's key index is corrupted, and every
  record issued under an uncorrupted key came from an honest `challenge`, `present`, or
  `authorize` step.
* *Bookkeeping (9 fields):* nullifiers are unique per Moderator; `FIX_ORIGIN`, `FIX_SPEND_NONCE`,
  and `FIX_ONE_UPDATE` hold when enabled; `grantCount ≤ sessionCount`; every update targets a
  recorded presentation, passes `CapOk`, uses `defaultRefund` when `byRP = false`, and never
  repeats `(presentation, amount)`.
* *Authenticity (3 fields):* whenever `a.forged = false`, every accepted presentation, session,
  and RP-initiated update under an uncorrupted key traces back to an honest challenge,
  presentation, or grant.

{docstring MoleSpec.Moderation.Inv}

{docstring MoleSpec.Moderation.inv_of_mem_support}

{docstring MoleSpec.Moderation.corrupted_eq_map_of_mem_support}

# Security theorems (S5, S7–S10b)
%%%
tag := "moderation-security"
%%%

Every bound falls into one of two shapes: probability `0` when honest bookkeeping excludes the
violation for _every_ authenticator, or `≤ auth.ufAdv (D.reduction A)` when violating it forces a
forgery under an uncorrupted key.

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
  * None
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S7 (receipt)
  * {name}`S7_game_le`
  * None
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S8 (same-RP replay)
  * {name}`S8_game_eq_zero`
  * `spendNonce`
  * {badge "zero"}[Pr = 0]
  * All allowed
*
  * S9 (origin, strict)
  * {name}`S9_game_eq_zero`
  * `origin`
  * {badge "zero"}[Pr = 0]
  * Uncorrupted keys
*
  * S9 (origin, either)
  * {name}`S9_game_le`
  * `origin` or injective `keyOf`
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
  * `zeroDefault` + `spendNonce` + (`origin` ∨ inj `keyOf`)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * S10b (refund auth)
  * {name}`S10b_game_le`
  * None
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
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
  * `zeroDefault` + `spendNonce` + (`origin` ∨ inj `keyOf`)
  * {badge "proved"}[≤ ufAdv]
  * Uncorrupted key
*
  * Total conservation
  * {name}`refund_conservation_game_eq_zero`
  * `oneUpdate`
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
`ufAdv`. Note that {name}`UnbackedSession` compares the full {name}`Receipt` (`pr.receipt =
q.receipt`), including its tag.

{docstring MoleSpec.Moderation.NullifierReuse}

{docstring MoleSpec.Moderation.S5_game_eq_zero}

{docstring MoleSpec.Moderation.UnbackedPresentation}

{docstring MoleSpec.Moderation.spend_context_game_le}

{docstring MoleSpec.Moderation.UnbackedSession}

{docstring MoleSpec.Moderation.S7_game_le}

## Replay resistance and origin binding (S8 and S9)
%%%
tag := "moderation-s8-s9"
%%%

Under `FIX_SPEND_NONCE`, each Relying Party's sessions carry distinct nonces, so it cannot open
two sessions on the same `Spent` body—even if the authenticator is completely broken.

{docstring MoleSpec.Moderation.ReceiptReuse}

{docstring MoleSpec.Moderation.S8_game_eq_zero}

Across _two_ Relying Parties, S9 has two proofs. With `FIX_ORIGIN`, each Relying Party directly
checks `params.origin = some r`, so the probability is `0` ({name}`S9_game_eq_zero`). Without
`FIX_ORIGIN`, if `keyOf` is injective, {name}`S9_game_le` uses `ufAdv` to link both sessions back
to accepted presentations, then uses `presented_nodup` (same Moderator and nullifier) to conclude
both came from the same presentation and hence the same key—contradicting `q.rp ≠ q'.rp`.

{docstring MoleSpec.Moderation.SharedReceipt}

{docstring MoleSpec.Moderation.S9_game_eq_zero}

{docstring MoleSpec.Moderation.S9_game_le}

## Refund enforcement (S10 and S10b)
%%%
tag := "moderation-s10"
%%%

The total refund credited to a presentation is {name}`State.credited`, the sum of `u.amount.val`
over all recorded updates for that presentation. {name}`ExcessRefund` holds when a presentation
under an uncorrupted key receives a positive total that strictly exceeds _every_ refund granted
for its receipt under that key—in particular, any positive credit when the Relying Party granted
nothing or granted `0` to revoke the Client.

{docstring MoleSpec.Moderation.State.credited}

{docstring MoleSpec.Moderation.ExcessRefund}

{docstring MoleSpec.Moderation.S10_game_le}

{docstring MoleSpec.Moderation.Inv.grant_unique}

{docstring MoleSpec.Moderation.S10_game_nonce_le}

{docstring MoleSpec.Moderation.UngrantedRefund}

{docstring MoleSpec.Moderation.S10b_game_le}

:::callout (kind := "caution") (title := "Comparing the two S10 paths")
* *One-update path ({name}`S10_game_le`):* requires `zeroDefault` and `oneUpdate`. Because
  {name}`ExcessRefund` compares against _every_ grant, if `spendNonce = false` and a Relying Party
  grants `0` in one session and `1` in a second session on the same receipt, finalizing `1` is
  not flagged as `ExcessRefund`.
* *Nonce path ({name}`S10_game_nonce_le`):* drops `oneUpdate` in favor of `spendNonce` _plus_
  origin binding (`origin = true ∨ Function.Injective D.keyOf`). That forces a unique grant `g₀`
  ({name}`Inv.grant_unique`), so every update for `pr` refunds either `0` (default) or
  `g₀.amount`; deduplication in {name}`Deployment.applyUpdate` then caps the sum at `g₀.amount`.
  Notice, however, that at the _Credential_ layer, issuing two distinct replacement Credentials
  (one with refund `0` and one with refund `g₀.amount`) would still matter when remaining balance
  `c - s > 0`, and `FIX_ONE_UPDATE` also protects against corrupted Relying Parties below.
  Keeping all four flags on ({name}`Fixes.all`) gives the strongest guarantee.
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

Because {name}`Deployment.CapOk` checks `amount ≤ spend` and `amount ≤ maxTopUp`, every valid
refund fits cleanly back into a 16-bit {name}`Balance` without overflow and never increases the
Client's balance above `c`.

{docstring MoleSpec.Moderation.Deployment.CapOk.exists_update_le}

{docstring MoleSpec.Moderation.refund_cap_game_eq_zero}

Bounding each _individual_ update is not enough if a presentation can be updated twice with
different amounts. Under `FIX_ONE_UPDATE`, the per-presentation total fits in 16 bits, respects
both `spend` and `maxTopUp`, and sums across all presentations to at most the total spend—all
with probability `0`, *even when every Relying Party is corrupted*. Without `FIX_ONE_UPDATE`,
the nonce path still bounds per-presentation credit, but only for uncorrupted keys and up to
`ufAdv`.

{docstring MoleSpec.Moderation.Inv.credited_lt_of_oneUpdate}

{docstring MoleSpec.Moderation.credited_cap_game_eq_zero}

{docstring MoleSpec.Moderation.credited_cap_nonce_game_le}

{docstring MoleSpec.Moderation.refund_conservation_game_eq_zero}

# Necessity of every rule
%%%
tag := "moderation-necessity"
%%%

{module}`MoleSpec.Moderation.Necessity` proves that no rule in {name}`Fixes` and no part of
{name}`AuthScheme.ufAdv` is redundant. Every `Fixes` counterexample works against *every* complete
authenticator (even {name}`Deploy.lookup`, where `ufAdv = 0`) and leaves all other flags in
{name}`Fixes` arbitrary, so it succeeds with every remaining rule turned on.

::::scroll
:::table +header (align := left)
*
  * Game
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
  * `origin = false`, shared key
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
  * {name}`double_refund_game`
  * `spendNonce = false`, `oneUpdate = false`
  * S10, caps, conservation
  * 8
  * {badge "attack"}[Pr = 1]
*
  * {name}`crossRP_double_refund_game`
  * `origin = false`, `oneUpdate = false`, shared key
  * S10 (nonce path)
  * 9
  * {badge "attack"}[Pr = 1]
*
  * {name}`role_confusion_game`
  * Role separation ({name}`ConfusesSpendWithRefund`)
  * S10b, S10
  * 3
  * {badge "attack"}[Pr = 1]
*
  * {name}`malleable_sig_game`
  * SUF-CMA ({name}`Deploy.Sig.pad`)
  * S7 (receipt tag)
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
challenges, presents `r₁`'s challenge once, and delivers the receipt to both. Because each
Relying Party's counter nonce starts at `0` and {name}`State.Issued` compares `params` rather than
`ctx`, `r₂` accepts `r₁`'s receipt even when `spendNonce = true`. (With globally
collision-resistant random nonces such as `random(32)`, `r₂` would reject `r₁`'s nonce except on
a collision; when `spendNonce = false`, `r₂` would not need to issue a challenge at all.)

{docstring MoleSpec.Moderation.replay_game}

{docstring MoleSpec.Moderation.replay_game_eq_one}

{docstring MoleSpec.Moderation.crossRP_game}

{docstring MoleSpec.Moderation.crossRP_game_eq_one}

## Dropping `FIX_ZERO_DEFAULT` or `FIX_ONE_UPDATE`
%%%
tag := "moderation-necessity-refund"
%%%

Without `FIX_ZERO_DEFAULT`, {name}`finalizeAdversary` never even visits the Relying Party with
its receipt: it calls `challenge`, `present`, and `finalize x none` to pocket
`min spend maxTopUp > 0`.

{docstring MoleSpec.Moderation.finalize_game}

{docstring MoleSpec.Moderation.finalize_game_eq_one}

Without both `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, {name}`doubleRefundAdversary` delivers one
receipt twice, obtains two _distinct_ positive in-bounds grants `amt₁ ≠ amt₂` (distinct so
{name}`Deployment.applyUpdate` does not deduplicate them), and finalizes both for `amt₁ + amt₂`.
With `spend = maxTopUp = 2`, `amt₁ = 1`, `amt₂ = 2`, the total `3 > 2` breaks S10, the
per-presentation cap, and aggregate refund conservation simultaneously.

{docstring MoleSpec.Moderation.double_refund_game}

{docstring MoleSpec.Moderation.double_refund_game_eq_one}

{docstring MoleSpec.Moderation.double_refund_credited_cap_eq_one}

{docstring MoleSpec.Moderation.double_refund_conservation_eq_one}

Finally, {name}`crossRPDoubleRefundAdversary` shows why {name}`S10_game_nonce_le` cannot omit
origin binding: even with `zeroDefault = true` and `spendNonce = true`, two Relying Parties
sharing a key with `origin = false` and `oneUpdate = false` each open one session on the same
receipt (both at counter nonce `0`) and grant `amt₁ ≠ amt₂`, crediting `amt₁ + amt₂`.

{docstring MoleSpec.Moderation.crossRP_double_refund_game}

{docstring MoleSpec.Moderation.crossRP_double_refund_game_eq_one}

## Dropping role separation or strong unforgeability
%%%
tag := "moderation-necessity-auth"
%%%

Even with {name}`Fixes.all` enabled, weakening the authenticator breaks the protocol in three
queries. If an encoding satisfies {name}`ConfusesSpendWithRefund`, {name}`roleConfusionAdversary`
reuses the spend context `c.2` directly as a refund context in `finalize`, skipping `deliver` and
`authorize` altogether. (Because `SpendParams.maxTopUp` is 16-bit while
{name}`Deploy.draftEnc_collision` uses a 32-bit `maxTopUp`, this theorem is parameterized by `enc`
and instantiated below with {name}`Witness.confusingEnc`.)

{docstring MoleSpec.Moderation.ConfusesSpendWithRefund}

{docstring MoleSpec.Moderation.role_confusion_game}

{docstring MoleSpec.Moderation.role_confusion_game_eq_one}

{docstring MoleSpec.Moderation.role_confusion_S10_eq_one}

Over {name}`Deploy.Sig.pad`, {name}`malleableSigAdversary` flips the ignored trailing bit of a
receipt's signature before calling `deliver`. The Relying Party opens a session on a receipt with
the same `spent` body but a `tag` the Moderator never issued, winning {name}`S7_game` with
probability `1` even under {name}`Fixes.all` and an injective encoding. Together with
{name}`Deploy.Sig.pad_eufAdv`, this shows {name}`S7_game_le` cannot weaken SUF-CMA to EUF-CMA.

{docstring MoleSpec.Moderation.malleable_sig_game}

{docstring MoleSpec.Moderation.malleable_sig_game_eq_one}

## Concrete consistency witnesses
%%%
tag := "moderation-witness"
%%%

The namespace `MoleSpec.Moderation.Witness` instantiates every attack above on `Unit` and `Bool`
with zero remaining hypotheses, alongside the matching zero-violation-probability bounds under
{name}`Fixes.all` and {name}`Deploy.lookup` ({name}`Witness.all_fixes_S7_eq_zero` and
{name}`Witness.all_fixes_S10_eq_zero`, meaning `Pr[S7_game] = 0` and `Pr[S10_game] = 0`).
{name}`Witness.confusingEnc` is injective within every role, so it yields `ufRoleAdv = 0` and
`bindAdv = 0` while still breaking S10b and S10 with probability `1`. For `malleable_sig_eq_one`,
{name}`Witness.trivialSig` serves strictly as a completeness witness (it is not EUF-CMA-secure;
the EUF-CMA separation is {name}`Deploy.Sig.pad_eufAdv` for an arbitrary `sig`).

{docstring MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero}

{docstring MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero}

{docstring MoleSpec.Moderation.Witness.replay_eq_one}

{docstring MoleSpec.Moderation.Witness.crossRP_eq_one}

{docstring MoleSpec.Moderation.Witness.finalize_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_eq_one}

{docstring MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one}

{docstring MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one}

{docstring MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv}

{docstring MoleSpec.Moderation.Witness.role_confusion_eq_one}

{docstring MoleSpec.Moderation.Witness.role_confusion_S10_eq_one}

{docstring MoleSpec.Moderation.Witness.malleable_sig_eq_one}
