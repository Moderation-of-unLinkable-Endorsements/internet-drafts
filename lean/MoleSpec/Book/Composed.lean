import VersoManual
import MoleSpec.Composed
import MoleSpec.Endorsement.Adaptive
import MoleSpec.Moderation.Bridge
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open MoleSpec
open MoleSpec.Composed

#doc (Manual) "Three-Layer Composition" =>
%%%
tag := "composed"
shortTitle := "Composition"
%%%

The preceding chapters verify each layer of MOLE in isolation: salted, proof-free, late-binding
Endorsements ({ref "endorsement"}[Endorsements]), 16-bit and binary Credentials
({ref "credential"}[Credentials]), and HTTP Moderation over abstract and concrete authenticators
({ref "auth-deploy"}[Authenticators and Deployments],
{ref "moderation"}[The Moderation Protocol]). This chapter presents {module}`MoleSpec.Composed`,
which joins all three layers in one multi-Anchor, multi-Moderator, multi-Relying-Party,
multi-Client model and proves end-to-end rate limiting, binding, authenticity, revocation, and
unlinkability with explicit, computable reductions.

{composedFlowFigure}

Because MOLE's security and privacy goals live in different threat models, the 14 modules under
{module}`MoleSpec.Composed` organize the proofs around four games:

::::scroll
:::table +header (align := left)
*
  * Game
  * Threat model
  * Goals proved
  * Primary modules
*
  * {name Composed.Config.jointGame}`Config.jointGame`
  * `N` honest Anchors; malicious Clients; adaptive RP & Moderator corruption
  * Rate limits (`U16`, binary), `S1`, `S2`, `S4`, `S5`, `S7`–`S10b`
  * `Defs`, `Invariant`, `Reductions.*`, `Security`, `Discharge`
*
  * {name Composed.Config.bindingExp}`Config.bindingExp`
  * Live-key 3-phase `jointGame` + 1 honest target redemption
  * `S3a` (request), `S3b` (Moderator origin)
  * `Defs`, `Reductions.Endorsement`, `Security`
*
  * {name Composed.Config.revGame}`Config.revGame`
  * Honest-Client `honestGame` + `reveal` + adaptive RP & Moderator corruption
  * `S6` (revocation sticks, coverage), `e2e_rev_*` (`S5`, `S7`–`S10b`)
  * `Defs`, `RevInvariant`, `Reductions.Revocation`, `Security`, `Discharge`
*
  * {name}`e2ePrivGame`
  * All Anchors, Moderators, and RPs collude against `k` honest Clients
  * `P_GRANT`, `P_CROSS`, `P_MULTI`, `P_CRED`, selective failure
  * `Privacy`, `Witness.Privacy`
:::
::::

:::callout (kind := "scope") (title := "Cross-layer scope and modeling choices")
* *Static Anchor honesty:* `Fin N` indexes the honest Anchors, matching `IHAT.omufExperiment`.
  There is no adaptive `corruptAnchor` query; malicious Anchors outside `Fin N` are controlled
  directly by the adversary, and {name Composed.Config.PolicyHonest}`Config.PolicyHonest` checks
  that a target Moderator's policy is well formed and names only keys from `Fin N`.
* *One policy, one context, one Moderator per RP:* each Moderator `m : Fin M` has one active
  Endorsement policy and one Credential context `credCtx m`. Each `r : K.RP` maps to a single
  Moderator `deploy.moderatorOf (deploy.keyOf r)`; a Relying Party serving several Moderators is
  represented by distinct `K.RP` values.
* *Oracle-enforced ledgers after corruption:* `corruptModerator m` leaks `m`'s Credential secret
  key and every assigned Relying Party's authenticator key, while `jointOracle` still executes
  `m`'s bookkeeping honestly. Thus `e2e_S1`, `e2e_S2`, `e2e_S5`, and `e2e_S8` bound the modeled
  oracle's ledgers; a real-world corrupted Moderator or Relying Party need not enforce its own
  store.
* *Update multiplicity and top-ups:* when `oneUpdate = false`,
  {name Composed.Config.applyCredUpdate}`Config.applyCredUpdate` genuinely calls `act.update` again
  for a second distinct refund amount (serving exact `(presentation, amount)` repeats from
  `updCache` while ignoring `byRP` on cache hits), and adds both amounts to `ledger.refunded`.
  The reduction to `Credential.consGame` requires `oneUpdate = true`. Because
  {name}`Moderation.Deployment.CapOk` permits `amount ≤ spend + maxTopUp`,
  `Config.maxAllowedTopUp` adds a local Moderator-side per-origin, _per-presentation_ cap on
  `p.maxTopUp` (not a cumulative cap and not a named draft wire field; set to `65535` to disable).
* *Unconstrained `spendChal`:* `Config.spendChal` derives the Credential presentation challenge
  from `(origin, p, spendCtx)` with no injectivity or collision-resistance assumption; no
  Credential-level `S3`-style presentation non-malleability theorem is proved here.
* *Separate revocation game:* `jointGame` and `revGame` are *not* composed into a single theorem;
  see {ref "composed-revocation"}[Refund enforcement and revocation] for the exact split.
:::

# The joint three-layer model
%%%
tag := "composed-model"
%%%

{module}`MoleSpec.Composed.Defs` bundles the carrier types of all three layers, defines the
deployment configuration, and constructs the three security games (`jointGame`, `bindingExp`, and
`revGame`). Every definition in `Defs`, `Invariant`, `RevInvariant`, `Reductions`, `Security`, and
`Discharge` is computable (zero `noncomputable` declarations).

## Carriers, configuration, and top-up caps
%%%
tag := "composed-config"
%%%

{name}`Carriers` collects the Endorsement carriers, 16-bit Credential carriers, and authenticator
types; concrete instantiations define it as an `abbrev` so typeclass search reduces projections
transparently. {name Composed.Config}`Config` wires together `ihat`, `act` (fixed at width `16`),
`auth`, and `deploy`, plus a duplicate-free list `rpsOf m` of the Relying Parties assigned to each
Moderator `m` (so `corruptModerator m` can leak all of their authenticator keys), the binding
`bind`, `policy`, `credCtx`, `initBal`, `maxAllowedTopUp`, and `spendChal`.

{docstring MoleSpec.Composed.Carriers}

{docstring MoleSpec.Composed.Config}

{docstring MoleSpec.Composed.PublicNullifier}

{docstring MoleSpec.Composed.Config.maxRps}

{docstring MoleSpec.Composed.Config.PolicyHonest}

{docstring MoleSpec.Composed.Config.SpendPreOk}

{docstring MoleSpec.Composed.Config.OriginBound}

## The unified security game
%%%
tag := "composed-joint"
%%%

At startup, `jointInit` samples shared Credential public parameters `actPP`, `N` independent
Anchor key pairs, `M` independent Moderator Credential key pairs, and the authenticator keys,
handing {name}`Pub` to the adversary. {name}`JointState` holds all three layers' memories alongside
the cross-layer join tables: `redemptions` (most recent first), `presTable` (pairing each accepted
Moderation presentation with its Credential ledger handle and wire `pres`), `updCache` (caching
each `(Update, Upd)` pair for idempotent retries), and `directCorruptRPs` (distinguishing Relying
Parties corrupted directly from those compromised via `corruptModerator`).

{docstring MoleSpec.Composed.Pub}

{docstring MoleSpec.Composed.Redemption}

{docstring MoleSpec.Composed.PresEntry}

{docstring MoleSpec.Composed.JointState}

{docstring MoleSpec.Composed.JointState.corruption}

The spend-cap theorems read off per-Moderator accounting totals directly from {name}`JointState`,
splitting sessions, grants, presentations, and updates by whether `deploy.keyOf` is in
`st.auth.corrupted`:

{docstring MoleSpec.Composed.JointState.anchorGrants}

{docstring MoleSpec.Composed.JointState.showLimit}

{docstring MoleSpec.Composed.JointState.honestRpSpend}

{docstring MoleSpec.Composed.JointState.honestRpRefunds}

{docstring MoleSpec.Composed.JointState.corruptPresentedTopUp}

{docstring MoleSpec.Composed.JointState.honestPosSessions}

{docstring MoleSpec.Composed.JointState.honestOkGrants}

The adversary interacts through ten {name Composed.Query}`Query` constructors. In `redeemIssue`,
the Moderator verifies the Endorsement against `cfg.bind.params pol (m, req)`, rejects spent
Endorsement nullifiers, and calls `Credential.modOracle` to mint `initBal m` in `credCtx m`; the
Endorsement nullifier is recorded only when Credential issuance returns `some resp`. In `spend`,
the Moderator checks `SpendPreOk` (including `p.maxTopUp ≤ maxAllowedTopUp`), verifies `.spend`,
verifies and records the Credential presentation under `spendChal`, issues `.receipt`, and—when
`immediate = true`—immediately runs `applyCredUpdate` with `defaultRefund p`. In
`corruptModerator m`, {name}`corruptRPList` calls `Moderation.reveal` for every `r ∈ rpsOf m`;
{name Composed.Config.corruptModerator_leaks_all}`Config.corruptModerator_leaks_all` proves that
the reply contains `m`'s Credential secret key and every assigned Relying Party's authenticator
key.

{docstring MoleSpec.Composed.Query}

{docstring MoleSpec.Composed.corruptRPList}

{docstring MoleSpec.Composed.isQueryBounded_corruptRPList}

{docstring MoleSpec.Composed.Config.applyCredUpdate}

{docstring MoleSpec.Composed.Config.jointOracle}

{docstring MoleSpec.Composed.Config.jointGame}

{docstring MoleSpec.Composed.Config.jointExp}

{docstring MoleSpec.Composed.Config.corruptModerator_leaks_all}

## Live-key binding and honest-Client revocation games
%%%
tag := "composed-aux-games"
%%%

To state `S3a` and `S3b` without fixing the target Endorsement *before* deployment keys exist,
{name}`ComposedBinder` runs in three phases against `jointOracle`. First,
{name Composed.Config.bindingPrep}`Config.bindingPrep` runs `jointInit` and lets `A.choose` query
`jointOracle` and pick any {name}`Endorsement.Target` (e.g., matching `cfg.policy m pub.anchorPKs`
and a freshly generated `act.issueReq`, though `ComposedBinder` does not enforce this; or `none`
to abort). Second,
{name Composed.Config.bindingExpAt}`Config.bindingExpAt` samples the honest Client's `nfKey` and
opening, hands the blinded commitment to `A.issue` (which may invoke `Query.endorse` and may return
`none` to abort), and proves the honest redemption. Third, `A.run` continues interacting with
`jointOracle` and wins if any recorded redemption `rd ∈ st₂.redemptions` sits under a `WellFormed`
Moderator policy, shares the target nullifier, and differs on the projected `field` (`Prod.snd`
for `S3a`, `Prod.fst` for `S3b`).

{docstring MoleSpec.Composed.ComposedBinder}

{docstring MoleSpec.Composed.BindSnapshot}

{docstring MoleSpec.Composed.Config.bindingPrep}

{docstring MoleSpec.Composed.Config.bindingExpAt}

{docstring MoleSpec.Composed.Config.bindingExp}

For `S6`, {name Composed.Config.revGame}`Config.revGame` replaces `Credential.consGame` with
`Credential.honestGame` so honest Clients' Credentials and `notes` are tracked explicitly.
{name}`RevQuery` (12 constructors, versus 10 in `Query`) replaces `redeemIssue` and `spend` with
`honestIssue`, `honestSpend`, `reveal`, and `submitSpend`, and retains a Moderation-only
`finalize`.
Notably, `honestSpend` returns `Option (K.cred.Pres × Option (Receipt K M × K.cred.Upd))`, so when
`honestOracle` produces a presentation without an update (for example on a nullifier collision)
the adversary still sees `some (pres, none)` rather than having `pres` silently dropped.
`RevQuery.finalize` forwards `Moderation.Query.finalize` (verifying `.refund` tags via
`Auth.verifyOracle` and updating `mod.updates`) without calling `act.update`, because
`honestSpend` already settled the Credential update atomically.

{docstring MoleSpec.Composed.RevState}

{docstring MoleSpec.Composed.RevQuery}

{docstring MoleSpec.Composed.Config.revOracle}

{docstring MoleSpec.Composed.Config.revGame}

{docstring MoleSpec.Composed.Config.revExp}

# Joint invariants and deterministic accounting
%%%
tag := "composed-invariants"
%%%

Before invoking any reduction, {module}`MoleSpec.Composed.Invariant` and
{module}`MoleSpec.Composed.RevInvariant` prove deterministic invariants on every reachable state
of `jointGame`, `bindingPrep`, and `revGame`.

## The joint-game invariant and spend-cap algebra
%%%
tag := "composed-jinv"
%%%

{name}`JInv` ties together the three per-layer invariants ({name}`EndInv`,
`Credential.Ledger.WellFormed`, and {name Moderation.Inv}`Moderation.Inv`) with three glue
structures: {name}`RedeemLink` (matching Endorsement acceptances to `ledger.granted`),
{name}`SpendLink` (matching `presTable`, `updCache`, `seen`, `spent`, `refunded`, pending handles,
and `maxAllowedTopUp` to `Moderation.State`), and {name}`CorruptLink` (tracking both direct RP
corruptions and Moderator corruptions). Note that {name}`CorruptLink.key_corrupted_iff` requires
an assigned Relying Party `r` with `keyOf r = i`, so an orphan `KeyIdx` with no Relying Party is
never added to `auth.corrupted`.

{docstring MoleSpec.Composed.EndInv}

{docstring MoleSpec.Composed.RedeemLink}

{docstring MoleSpec.Composed.SpendLink}

{docstring MoleSpec.Composed.CorruptLink}

{docstring MoleSpec.Composed.JInv}

{docstring MoleSpec.Composed.CorruptLink.key_corrupted_iff}

{docstring MoleSpec.Composed.CorruptLink.key_not_corrupted_of_honest}

{docstring MoleSpec.Composed.SpendLink.length_presentedAt_eq}

{docstring MoleSpec.Composed.jinv_of_mem_support_bindingPrep}

{docstring MoleSpec.Composed.jinv_of_mem_support}

{docstring MoleSpec.Composed.challengeLogged_of_mem_support_joint}

{docstring MoleSpec.Composed.JInv.corruption_honest_of_key_not_corrupted}

{docstring MoleSpec.Composed.JInv.session_backed_by_verified_pres}

The cross-layer spend cap follows from a short cancellation under `zeroDefault`, `oneUpdate`,
`spendNonce`, and `OriginBound` once three bad events are excluded (`|accepted| ≤ B`,
`ledger.Conserved`, and `auth.forged = false`). Writing $`S_h, S_c` for `honestRpSpend` and
`corruptPresentedSpend`, $`R_h, R_c` for `honestRpRefunds` and `corruptUpdatedRefund`, and $`T_c`
for `corruptPresentedTopUp`:

$$`\begin{aligned}
S_h + S_c &\le \mathrm{spent} \le \mathrm{granted} + \mathrm{refunded}
  \le \mathrm{initBal}\cdot B + R_h + R_c, \\
R_c &\le S_c + T_c \quad (\text{under } \mathsf{oneUpdate} \text{ and } \mathsf{CapOk}), \\
\implies S_h &\le \mathrm{initBal}\cdot B + R_h + T_c.
\end{aligned}`

Subtracting $`S_c` from both sides is why corrupted Relying Parties of the _same_ Moderator `m`
cannot inflate an honest Relying Party's spend budget beyond $`T_c`—the _cumulative sum_ of
`maxTopUp` across all accepted corrupted-key presentations at `m` (so `Config.maxAllowedTopUp` caps
each presentation individually, not the total). Setting `maxAllowedTopUp m r = 0` for every `r`
forces $`T_c = 0`. When `m ∉ st.cred.corrupted` and no Relying Party of `m` is directly corrupted,
{name}`JInv.rp_spend_le_of_all_rps_honest` avoids `CapOk` altogether and bounds unfiltered
`rpSpend`.

{docstring MoleSpec.Composed.JInv.corrupt_refund_le_spend_add_topUp}

{docstring MoleSpec.Composed.JInv.rp_spend_add_corrupt_le}

{docstring MoleSpec.Composed.JInv.honest_rp_spend_le}

{docstring MoleSpec.Composed.JInv.honest_rp_spend_le_of_noTopUp}

{docstring MoleSpec.Composed.JInv.rp_spend_le_of_all_rps_honest}

{docstring MoleSpec.Composed.JInv.honest_pos_sessions_le_binary}

{docstring MoleSpec.Composed.JInv.revoked_replacement_balance_zero}

## The revocation-game invariant
%%%
tag := "composed-revinv"
%%%

In `revGame`, {name}`RevInv` keeps every active honest Client slot valid and recorded in `notes`,
preserves `Moderation.Inv` and `CorruptLink`, and asserts (`presented_origin_kind`) that every
accepted presentation at `m` is either covered by an honest note in `credCtx m` (from
`honestSpend`) or recorded in `m`'s `accepted` list (from `submitSpend`).
Under `cfg.act.Correct Valid`, {name}`honestSpend_revoke_zero` confirms that a full-balance
`honestSpend` settled with effective refund `0` and returning `some (pres, some (rcpt, upd))`
stores a balance-`0` replacement Credential (whose `Valid` predicate follows from
`RevInv.clients_valid` preservation) and leaves a matching balance-`0` note in `notes` (`∈`).

{docstring MoleSpec.Composed.RevInv}

{docstring MoleSpec.Composed.revInv_of_mem_support}

{docstring MoleSpec.Composed.challengeLogged_of_mem_support_rev}

{docstring MoleSpec.Composed.honestSpend_revoke_zero}

# Explicit single-layer reductions
%%%
tag := "composed-reductions"
%%%

{module}`MoleSpec.Composed.Reductions` re-exports four submodules that cut the composed games into
standalone single-layer (scheme-level) experiments. Each oracle reduction is a computable
{name}`Credential.Reduction` that samples and simulates the other two layers locally, paired with
an exact `ProbComp.eval` equality and an explicit query-count upper bound (plus output-length
upper bounds for the Endorsement reductions).

::::scroll
:::table +header (align := left)
*
  * Reduction
  * Target game
  * Relation
  * Queries / output
  * Notes
*
  * {name Composed.Config.ihatGrantAdv}`ihatGrantAdv`,
    {name Composed.Config.ihatAdv}`ihatAdv`
  * `rateGame` / `omufExperiment`
  * Exact `eval` `=`
  * `≤ q` issue, `≤ q` proofs
  * Forwards only `endorse`
*
  * {name Composed.Config.bindingRedAt}`bindingRedAt`
  * `Endorsement.bindingGame`
  * Exact `eval` `=`
  * Oracle-free (`ProbComp`)
  * Needs `JInv st₀`; advice `snap`
*
  * {name Composed.Config.actMultiAdv}`actMultiAdv`,
    {name Composed.Config.actAdv}`actAdv`
  * `multiCons` / `consGame`
  * `=` then `≤` (`1×`)
  * `≤ 2 * q`
  * Needs `oneUpdate = true`
*
  * {name Composed.Config.authAdv}`authAdv`
  * `Auth.game` (any `win`)
  * Exact `eval` `=`
  * `≤ max 2 maxRps * q`
  * All `issue`/`verify`/`corrupt`
*
  * {name Composed.Config.revActMultiAdv}`revActMultiAdv`,
    {name Composed.Config.revActAdv}`revActAdv`
  * `multiHonest` / `honestGame`
  * `=` then `≤` (`1×`)
  * `≤ q`
  * Uses `PublicNullifier`
*
  * {name Composed.Config.revAuthAdv}`revAuthAdv`
  * `Auth.game` (any `win`)
  * Exact `eval` `=`
  * `≤ max 2 maxRps * q`
  * All `issue`/`verify`/`corrupt`
:::
::::

## Endorsement and binding reductions
%%%
tag := "composed-red-endorse"
%%%

In {module}`MoleSpec.Composed.Reductions.Endorsement`, `ihatGrantAdv` and `ihatAdv` simulate `act`
and `auth` internally and forward only `Query.endorse`. Each `jointOracle` query makes at most one
issuance call and appends at most one redemption, yielding both `≤ q` queries and `≤ q` returned
redemption proofs (feeding `Endorsement.redeemExtract_length_le` in
{ref "composed-discharge"}[Primitive discharge]).

For binding, `bindingRedAt` runs stages 1 and 2 of a {name}`ComposedBinder` from a fixed
`JInv`-satisfying post-stage-0 snapshot `(st₀, aux₀, T)` embedded as non-uniform advice, and
returns the *most recently* accepted redemption (since `redemptions` is prepended) under a
`WellFormed` policy whose nullifier matches the target and whose projected `field` differs.

{docstring MoleSpec.Composed.Config.ihatGrantAdv}

{docstring MoleSpec.Composed.Config.ihatAdv}

{docstring MoleSpec.Composed.Config.ihatOmufWin}

{docstring MoleSpec.Composed.Config.ihatOverflow}

{docstring MoleSpec.Composed.Config.eval_ihatRate_eq}

{docstring MoleSpec.Composed.Config.eval_ihatOmuf_eq}

{docstring MoleSpec.Composed.Config.pr_ihatOmuf_eq}

{docstring MoleSpec.Composed.Config.pr_ihatOverflow_le}

{docstring MoleSpec.Composed.Config.isQueryBounded_ihatGrantAdv}

{docstring MoleSpec.Composed.Config.isQueryBounded_ihatAdv}

{docstring MoleSpec.Composed.Config.length_le_of_mem_support_ihatGrantAdv}

{docstring MoleSpec.Composed.Config.length_le_of_mem_support_ihatAdv}

{docstring MoleSpec.Composed.Config.bindingRedAt}

{docstring MoleSpec.Composed.Config.eval_bindingExpAt_eq}

## Credential reduction and lossless planting
%%%
tag := "composed-red-cred"
%%%

{module}`MoleSpec.Composed.Reductions.Credential` first proves
{name}`eval_run_multiGame_at_le`: when the target Moderator `m : Fin n` is fixed in advance,
planting the single-Moderator challenger at `m` via `Credential.multiReduction` incurs *no*
factor-`M` loss (unlike guessing an adaptively chosen Moderator). Under `oneUpdate = true`,
`actMultiAdv` matches `Credential.multiConsExperiment` exactly, making at most `2 * q` queries
because `Query.spend` with `immediate = true` triggers both a `spend` and a `refund` call on
`Credential.modOracle`.

{docstring MoleSpec.Composed.eval_run_multiGame_at_le}

{docstring MoleSpec.Composed.Config.actMultiAdv}

{docstring MoleSpec.Composed.Config.actAdv}

{docstring MoleSpec.Composed.Config.actBad}

{docstring MoleSpec.Composed.Config.eval_actBad_eq_multiCons}

{docstring MoleSpec.Composed.Config.pr_actBad_eq_multiCons}

{docstring MoleSpec.Composed.Config.isQueryBounded_actMultiAdv}

{docstring MoleSpec.Composed.Config.isQueryBounded_actAdv}

## Authenticator reduction
%%%
tag := "composed-red-auth"
%%%

{module}`MoleSpec.Composed.Reductions.Auth` simulates `ihat` and `act` internally and forwards
every authenticator call to `Auth.game`. Because
{name Composed.Config.eval_auth_eq}`Config.eval_auth_eq` holds for *every* terminal predicate
`win` on `AuthState`, it transfers `ufAdv`, `eufAdv`, `collAdv`, `ufRoleAdv`, `roleSepAdv`,
`bindAdv`, and the three-way split advantages alike. Each `spend` makes at most `2` authenticator
queries and each `corruptModerator` makes at
most `cfg.maxRps` `corrupt` queries (without caching repeated `corruptModerator` calls, and
counting `issue`, `verify`, and `corrupt` together), giving `max 2 cfg.maxRps * q`.

{docstring MoleSpec.Composed.Config.authAdv}

{docstring MoleSpec.Composed.Config.eval_auth_eq}

{docstring MoleSpec.Composed.Config.pr_authForged_eq_ufAdv}

{docstring MoleSpec.Composed.Config.pr_authEufForged_eq_eufAdv}

{docstring MoleSpec.Composed.Config.pr_authCollided_eq_collAdv}

{docstring MoleSpec.Composed.Config.isQueryBounded_authAdv}

## Revocation-game reductions
%%%
tag := "composed-red-rev"
%%%

{module}`MoleSpec.Composed.Reductions.Revocation` builds the matching reductions out of `revGame`:
`revActMultiAdv` / `revActAdv` (at most `q` queries, since `honestSpend` is a single atomic
`HonestQuery.present` call, and lossless at a fixed `m` via {name}`eval_run_multiGame_at_le`) and
`revAuthAdv` (at most `max 2 cfg.maxRps * q` queries).

{docstring MoleSpec.Composed.revActBad}

{docstring MoleSpec.Composed.Config.revActMultiAdv}

{docstring MoleSpec.Composed.Config.revActAdv}

{docstring MoleSpec.Composed.Config.eval_revActBad_eq_multiHonest}

{docstring MoleSpec.Composed.Config.pr_revActBad_eq_multiHonest}

{docstring MoleSpec.Composed.Config.pr_revActBad_le_zeroForge}

{docstring MoleSpec.Composed.Config.pr_revActBad_le_forge}

{docstring MoleSpec.Composed.Config.isQueryBounded_revActMultiAdv}

{docstring MoleSpec.Composed.Config.isQueryBounded_revActAdv}

{docstring MoleSpec.Composed.Config.revAuthAdv}

{docstring MoleSpec.Composed.Config.eval_revAuth_eq}

{docstring MoleSpec.Composed.Config.pr_revAuthForged_eq_ufAdv}

{docstring MoleSpec.Composed.Config.pr_revAuthCollided_eq_collAdv}

{docstring MoleSpec.Composed.Config.isQueryBounded_revAuthAdv}

# End-to-end security theorems
%%%
tag := "composed-security"
%%%

{module}`MoleSpec.Composed.Security` combines `JInv` and `RevInv` with the single-layer reductions
above via union bounds. Below, `all₄` abbreviates `zeroDefault = true`, `oneUpdate = true`,
`spendNonce = true`, and `cfg.OriginBound` (`origin = true ∨ Injective keyOf`), and `ε₃`
abbreviates `ihatOneMoreAdv + actConservationAdv + auth.ufAdv` at a fixed Moderator `m`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Headline theorem(s)
  * Key rules / game
  * Bound
*
  * `S1`, `S2` (+ any-Mod)
  * {name}`e2e_S1`, {name}`e2e_S2`, {name}`e2e_S1_any`, {name}`e2e_S2_any`
  * `jointGame`; `PolicyHonest` (`∑` over `Fin M` for `_any`)
  * {badge "proved"}[≤ (∑) ihatOneMoreAdv]
*
  * `S4` (+ any / pres / 0-init)
  * {name}`e2e_S4`, {name}`e2e_S4_any`, {name}`e2e_S4_presented`, {name}`e2e_S4_presented_any`,
    {name}`e2e_S4_zero_init`
  * `jointGame`; `oneUpdate` (`initBal m = 0` for `_zero_init`)
  * {badge "proved"}[≤ (∑) actConservationAdv]
*
  * `U16` rate limit
  * {name}`e2e_rate_limit_u16`, {name}`e2e_rate_limit_u16_noTopUp`
  * `jointGame`; `all₄` (`maxAllowedTopUp = 0` for `_noTopUp`; `PolicyHonest`, `m ∉ corrupted`
    in event)
  * {badge "proved"}[≤ ε₃]
*
  * Any-Mod limit
  * {name}`e2e_rate_limit_u16_any`
  * `jointGame`; `all₄` (all `m : Fin M`)
  * {badge "proved"}[≤ ∑(ihat+act) + ufAdv]
*
  * Binary limit
  * {name}`e2e_rate_limit_binary`, {name}`e2e_rate_limit_binary_noTopUp`
  * `jointGame`; `all₄`; `initBal = 1`, honest-key `g ≤ 1` (`maxAllowedTopUp = 0` for `_noTopUp`;
    `PolicyHonest`, `m ∉ corrupted` in event)
  * {badge "proved"}[≤ ε₃]
*
  * `S3a`, `S3b`
  * {name}`e2e_S3a`, {name}`e2e_S3b` (`_ideal`)
  * `bindingExp`; live-key 3-phase
  * {badge "proved"}[≤ E(malleate + cr)]
*
  * `S5` (3-layer nf)
  * {name}`e2e_S5`
  * `jointGame`; none (oracle ledgers)
  * {badge "zero"}[Pr = 0]
*
  * Spend ctx, `S7`
  * {name}`e2e_spend_context`, {name}`e2e_spend_context_exact`, {name}`e2e_S7`,
    {name}`e2e_S7_cred`, {name}`e2e_S7_origin`
  * `jointGame` (`OriginBound` for `_exact`, `_origin`)
  * {badge "proved"}[≤ ufAdv]
*
  * `S7` (payload)
  * {name}`e2e_S7_payload`
  * `jointGame`; `spent` body only
  * {badge "proved"}[≤ eufAdv]
*
  * `S8` (body / global / nf)
  * {name}`e2e_S8`, {name}`e2e_S8_global`, {name}`e2e_S8_nullifier`
  * `jointGame`; `spendNonce` (+ `origin` for `_global`)
  * {badge "zero"}[0] / {badge "proved"}[≤ eufAdv]
*
  * `S8` (`(ctx, nf)`-keyed)
  * {name}`e2e_S8_ctx`, {name}`e2e_S8_global_ctx`
  * `jointGame`; `spendNonce` (+ `OriginBound` for `_global_ctx`)
  * {badge "proved"}[≤ collAdv]
*
  * `S9` (origin)
  * {name}`e2e_S9_eq_zero`, {name}`e2e_S9`
  * `jointGame`; `origin` / `OriginBound`
  * {badge "zero"}[0] / {badge "proved"}[≤ ufAdv]
*
  * `S10`, `S10b`
  * {name}`e2e_S10`, {name}`e2e_S10_nonce`, {name}`e2e_S10_exact`, {name}`e2e_S10_revoke`,
    {name}`e2e_S10_revoke_all_zero`, {name}`e2e_S10b`, {name}`e2e_S10b_exact`
  * `jointGame`; `zeroDefault` plus: `oneUpdate` (`S10`), `spendNonce` + `OriginBound` (`_nonce`,
    `_revoke`), `OriginBound` + (`oneUpdate` ∨ `spendNonce`) (`_exact`), or nothing (`_all_zero`);
    none for `S10b`, `OriginBound` for `S10b_exact`
  * {badge "proved"}[≤ ufAdv]
*
  * 3-way `ufAdv` splits (7)
  * {name}`e2e_rate_limit_u16_split`, `e2e_S7*_split`, `e2e_S9_split`, `e2e_S10*_split`
  * `jointGame`; same rules as base bound
  * {badge "proved"}[ufAdv → 3-way]
*
  * `S6` (Mod / RP)
  * {name}`e2e_S6_mod`, {name}`e2e_S6_mod_any`, {name}`e2e_S6`, {name}`e2e_S6_any`
  * `revGame`; `PublicNullifier` (`act.Correct` for `S6`, `_any`)
  * {badge "proved"}[≤ (∑) zeroForge (+ ufAdv)]
*
  * `S6` (cover)
  * {name}`e2e_S6_cover`, {name}`e2e_S6_cover_any`
  * `revGame`; `act.Correct`, `PublicNullifier`
  * {badge "proved"}[≤ (∑) forge + ufAdv]
*
  * `revGame` HTTP (`S5`, `S7`–`S10b`)
  * {name}`e2e_rev_S5`, {name}`e2e_rev_S7`, {name}`e2e_rev_S7_origin`, {name}`e2e_rev_S8`,
    {name}`e2e_rev_S8_global_ctx`, {name}`e2e_rev_S9`, {name}`e2e_rev_S10`,
    {name}`e2e_rev_S10_nonce`, {name}`e2e_rev_S10b`
  * `revGame`; `act.Correct`, `PublicNullifier`, matching `Fixes`
  * {badge "zero"}[0] / {badge "proved"}[≤ ufAdv / collAdv]
:::
::::

## Rate limits and lifted layer bounds (S1, S2, S4)
%%%
tag := "composed-rate-limit"
%%%

At any uncorrupted Moderator `m` with an honest, well-formed Endorsement policy—even while other
Moderators and *other* Relying Parties of `m` are adaptively corrupted—{name}`e2e_rate_limit_u16`
bounds the probability that uncorrupted-key Relying Parties of `m` accept more than
`initBal * L * anchorGrants + honestRpRefunds + corruptPresentedTopUp` total credits (where
`corruptPresentedTopUp` is the cumulative sum across accepted corrupted-key presentations, each
capped individually by `Config.maxAllowedTopUp`):

$$`\begin{aligned}
\Pr[\mathsf{rateLimitGame}\; cfg\; m\; A]
  &\le \mathsf{ihatOneMoreAdv}(\mathsf{ihatAdv}\; m\; A) \\
  &\quad + \mathsf{actConservationAdv}(\mathsf{actAdv}\; m\; A)
         + \mathsf{ufAdv}(\mathsf{authAdv}\; A).
\end{aligned}`

Specialized variants drop `corruptPresentedTopUp` either via the Moderator-enforced gate
`∀ r, cfg.maxAllowedTopUp m r = 0` ({name}`e2e_rate_limit_u16_noTopUp`) or as an event conjunct
`st.mod.ModNoTopUp m` ({name}`e2e_rate_limit_u16_of_modNoTopUp`, which a corrupted-key RP can
falsify whenever `maxAllowedTopUp m r > 0`), discharge `PolicyHonest` on all `keyGen`-supported
Anchor key vectors (or injective ones in {name}`e2e_rate_limit_u16_of_policy_injective`, which
guards `Function.Injective st.anchorPKs` as an event conjunct rather than adding
`Pr[¬Injective]`), handle all-honest RPs,
take a union bound across all `m : Fin M` (paying `auth.ufAdv` only *once* in
{name}`e2e_rate_limit_u16_any`), specialize to zero-refund and binary `Standing` (`initBal = 1`,
every honest-key grant `≤ 1`), and split `ufAdv` into `ufRoleAdv + roleSepAdv`.

:::callout (kind := "note") (title := "Reading the rate-limit variants")
* *No-refund and `all_honest_rps` details:* {name}`e2e_rate_limit_u16_all_honest_rps` omits
  `corruptPresentedTopUp` without invoking `CapOk`, though it still requires `oneUpdate = true` for
  the `actAdv` reduction. {name}`e2e_rate_limit_u16_no_refunds` still includes
  `corruptPresentedTopUp` unless `∀ r, maxAllowedTopUp m r = 0`
  ({name}`e2e_rate_limit_u16_no_refunds_noTopUp`).
* *Role split:* in {name}`e2e_rate_limit_u16_role_split`, `ufRoleAdv` excludes only exact-tag
  cross-role replays while keeping `issue` and `verify` access to all roles under the same key.
* *Oracle-enforced `S1`/`S2` and factor-`M` sums:* {name}`e2e_S1` and {name}`e2e_S2` do not assume
  `m ∉ st.cred.corrupted`, because `jointOracle` still checks `redeemIssue` after
  `corruptModerator m`. The simultaneous variants {name}`e2e_S1_any` and {name}`e2e_S2_any` take a
  factor-`M` union bound over `Fin M` (unlike standalone
  {name Endorsement.adaptive_S1S2_le}`Endorsement.adaptive_S1S2_le`, which avoids the `M` factor by
  picking an overflowing Moderator inside the reduction).
* *Presented-spend `S4` and zero initial balance:* {name}`e2e_S4_presented` and
  {name}`e2e_S4_presented_any` restate conservation directly in terms of `redemptionsAt`,
  `updatesAt`, and `presentedAt` ({name}`PresentedSpendViolation`). {name}`e2e_S4_zero_init`
  specializes to `cfg.initBal m = 0` (otherwise unconstrained in `Config`), bounding total presented
  spend by total recorded updates—so it forces zero spend only when no positive updates occur.
:::

{docstring MoleSpec.Composed.RateLimitViolation}

{docstring MoleSpec.Composed.NoTopUpRateLimitViolation}

{docstring MoleSpec.Composed.AllHonestRateLimitViolation}

{docstring MoleSpec.Composed.BinaryRateLimitViolation}

{docstring MoleSpec.Composed.rateLimitGame}

{docstring MoleSpec.Composed.noTopUpRateLimitGame}

{docstring MoleSpec.Composed.e2e_S1}

{docstring MoleSpec.Composed.e2e_S1_any}

{docstring MoleSpec.Composed.e2e_S2}

{docstring MoleSpec.Composed.e2e_S2_any}

{docstring MoleSpec.Composed.e2e_S4}

{docstring MoleSpec.Composed.e2e_S4_any}

{docstring MoleSpec.Composed.PresentedSpendViolation}

{docstring MoleSpec.Composed.e2e_S4_presented}

{docstring MoleSpec.Composed.e2e_S4_presented_any}

{docstring MoleSpec.Composed.e2e_S4_zero_init}

{docstring MoleSpec.Composed.e2e_rate_limit_u16}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_noTopUp}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_of_modNoTopUp}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_of_policy}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_of_policy_injective}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_all_honest_rps}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_any}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_no_refunds}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_no_refunds_noTopUp}

{docstring MoleSpec.Composed.e2e_rate_limit_binary}

{docstring MoleSpec.Composed.e2e_rate_limit_binary_noTopUp}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_role_split}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_split}

## Live-key issuance and origin binding (S3a and S3b)
%%%
tag := "composed-binding"
%%%

Because `A.choose` picks `T` *after* `jointInit` samples the live deployment keys,
{name}`e2e_S3a` and {name}`e2e_S3b` average the single-target Endorsement binding bound over
`cfg.bindingPrep A` as a real expectation (`tsum`, unconditionally summable because every term is
bounded in `[0, 2]` or `[0, 1]`). Each snapshot `snap` is embedded as *non-uniform advice* in
{name Composed.Config.bindingRedAt}`Config.bindingRedAt`; a single uniform reduction would require
adding a stage-0 randomized target phase to `Endorsement.bindingGame`. Both theorems inherit
`Endorsement.Binding`'s single-target, single-show, same-nullifier, stored-issuer-index scope.
In {ref "composed-witness-security"}[Witnesses], `constBind_replay_S3a_eq_one` and
`constBind_replay_S3b_eq_one` verify live-key non-degeneracy by hitting probability `1` over
uniform Anchor keys `Fin (n + 1)` for every `n`—note that `pkIhat n` also sets `Challenge := Unit`
and ignores `ctxRed` and `chal` (so the replay does not isolate `constBind` alone), and
`constBindReplayBinder` flips both Moderator and `IssueReq` simultaneously.

{docstring MoleSpec.Composed.summable_binding_bound}

{docstring MoleSpec.Composed.summable_binding_ideal_bound}

{docstring MoleSpec.Composed.e2e_S3a}

{docstring MoleSpec.Composed.e2e_S3b}

{docstring MoleSpec.Composed.e2e_S3a_ideal}

{docstring MoleSpec.Composed.e2e_S3b_ideal}

## Authenticity, single-use, and replay (S5, S7–S9)
%%%
tag := "composed-http"
%%%

{name}`e2e_S5` rules out nullifier reuse simultaneously across all three layers (Moderation,
Credential `seen`, and Endorsement `spent`) with probability `0`. The HTTP authenticity and replay
bounds lift `Moderation.Security` into `jointGame` via `authAdv`: {name}`e2e_S7_payload` and
{name}`e2e_S8_nullifier` require only existential unforgeability (`eufAdv`), while
{name}`e2e_S7_origin` attributes each session to its exact origin under `cfg.OriginBound`.
{name}`e2e_S7_cred` goes one step further, showing every uncorrupted-key session is backed by a
`presTable` entry whose Credential presentation actually passed `cfg.act.verify` and sits in
`ledger.seen`—note that `e.presentation.origin` is only required to *share a key* with `q.rp`, and
`spendChal` is evaluated at `e.presentation.origin` (the theorem holds even if `spendChal` is
constant).

{docstring MoleSpec.Composed.AnyNullifierReuse}

{docstring MoleSpec.Composed.UnbackedCredSession}

{docstring MoleSpec.Composed.UnbackedOriginSession}

{docstring MoleSpec.Composed.e2e_spend_context}

{docstring MoleSpec.Composed.e2e_spend_context_exact}

{docstring MoleSpec.Composed.e2e_S7}

{docstring MoleSpec.Composed.e2e_S7_payload}

{docstring MoleSpec.Composed.e2e_S7_cred}

{docstring MoleSpec.Composed.e2e_S7_origin}

{docstring MoleSpec.Composed.e2e_S9}

{docstring MoleSpec.Composed.e2e_S9_eq_zero}

{docstring MoleSpec.Composed.e2e_S5}

{docstring MoleSpec.Composed.e2e_S8}

{docstring MoleSpec.Composed.e2e_S8_nullifier}

Combining `JInv` with {name}`challengeLogged_of_mem_support_joint` also lifts the global and
`(ctx, nf)`-keyed `S8` bounds into `jointGame`. Because `Query` exposes `corruptRP`, `forge`, and
`corruptModerator`, `cfg.auth.collAdv` in {name}`e2e_S8_ctx` and {name}`e2e_S8_global_ctx` carries
the full *known-key* collision-resistance caveat from {ref "auth-coll"}[Authenticators and
Deployments] (not implied by PRF security or SUF-CMA). Alongside them, three-way split corollaries
expand `ufAdv` into `freshAdv + crossRoleAdv + rebindAdv`.

{docstring MoleSpec.Composed.e2e_S8_global}

{docstring MoleSpec.Composed.e2e_S8_ctx}

{docstring MoleSpec.Composed.e2e_S8_global_ctx}

{docstring MoleSpec.Composed.e2e_S7_split}

{docstring MoleSpec.Composed.e2e_S7_origin_split}

{docstring MoleSpec.Composed.e2e_S9_split}

## Refund enforcement and revocation (S10, S10b, and S6)
%%%
tag := "composed-revocation"
%%%

Revocation is proved in two halves. In `jointGame`, {name}`e2e_S10_revoke` (under `zeroDefault`,
`spendNonce`, and `OriginBound`) and {name}`e2e_S10_revoke_all_zero` (under `zeroDefault` alone,
when every grant under `origin`'s key for that receipt is `0`, or none exists) prove that, for
every presentation with `keyOf origin ∉ st.auth.corrupted`, any cached Credential update in
`updCache` for a revoked receipt carries refund `0`; on a full-balance spend,
{name}`JInv.revoked_replacement_balance_zero` turns that into a balance-`0` replacement
Credential. In `revGame`, {name}`e2e_S6` (and {name}`e2e_S6_mod`, {name}`e2e_S6_any`,
{name}`e2e_S6_cover`) proves that even after calling `reveal` on every honest Client's Credential,
no uncorrupted-key Relying Party of an uncorrupted Moderator `m` opens a positive-spend session on
a revoked nullifier (or, for `e2e_S6_cover`, an uncovered spend).

:::callout (kind := "caution") (title := "The jointGame vs. revGame split and final-notes scope")
* *Two separate games:* no single theorem yet chains `authorize r x 0 → finalize` in `jointGame`
  with `e2e_S6` in `revGame`, because upstream `Credential.honestGame` settles `present` and its
  refund atomically rather than splitting `present` and `update`.
* *Why `e2e_S6` takes no `Fixes`:* `RevQuery.honestSpend` receives `refund` directly from the
  adversary, so `e2e_S6*` do not themselves enforce `authorize r x 0 → refund = 0`.
  `RevQuery.finalize` checks `.refund` tags and updates `mod.updates` without calling `act.update`.
* *`HonestQuery` and `endorse` scope:* `revGame` omits raw adversary-chosen `redeemIssue` (so the
  adversary cannot mint a fresh positive-balance Credential under an old nullifier; `jointGame`'s
  rate limit tracks total minting), returns no update on `submitSpend`, and decouples
  `RevQuery.endorse` from `honestIssue` (which needs no Endorsement and always issues `initBal m`).
* *Final `notes` and nullifier collisions:* {name}`RevokedRpSpend` evaluates
  `Credential.SpendsRevoked` against `m`'s *final* `notes` in `credCtx m`—requiring at least one
  honest note with that nullifier and *all* such notes to have balance `0`. That excludes
  nullifier collisions with positive-balance honest notes instead of adding a birthday term.
:::

{docstring MoleSpec.Composed.RevokedPositiveUpdate}

{docstring MoleSpec.Composed.UnfundedPositiveUpdate}

{docstring MoleSpec.Composed.e2e_S10}

{docstring MoleSpec.Composed.e2e_S10_nonce}

{docstring MoleSpec.Composed.e2e_S10_exact}

{docstring MoleSpec.Composed.e2e_S10_revoke}

{docstring MoleSpec.Composed.e2e_S10_revoke_all_zero}

{docstring MoleSpec.Composed.e2e_S10b}

{docstring MoleSpec.Composed.e2e_S10b_exact}

{docstring MoleSpec.Composed.e2e_S10_split}

{docstring MoleSpec.Composed.e2e_S10_nonce_split}

{docstring MoleSpec.Composed.e2e_S10b_split}

{docstring MoleSpec.Composed.RevokedRpSpend}

{docstring MoleSpec.Composed.UncoveredRpSpend}

{docstring MoleSpec.Composed.S6_game}

{docstring MoleSpec.Composed.e2e_S6_mod}

{docstring MoleSpec.Composed.e2e_S6_mod_any}

{docstring MoleSpec.Composed.e2e_S6}

{docstring MoleSpec.Composed.e2e_S6_any}

{docstring MoleSpec.Composed.e2e_S6_cover}

{docstring MoleSpec.Composed.e2e_S6_cover_any}

Note that {name}`e2e_S6_mod_any` requires neither `act.Correct` nor `auth.ufAdv` (summing
`actHonestZeroForgeAdv` over `Fin M`), while {name}`e2e_S6_cover_any` requires `act.Correct` and
pays `auth.ufAdv` once alongside the sum of `actHonestForgeAdv`.

Finally, nine `e2e_rev_*` theorems lift the Moderation-layer invariants (`S5`, `S7`, `S7_origin`,
`S8`, `S8_global_ctx`, `S9`, `S10`, `S10_nonce`, `S10b`) directly into `revGame`. All nine carry
`hact : cfg.act.Correct Valid` (used solely to invoke {name}`revInv_of_mem_support`) and
`pnf : PublicNullifier cfg.act`. Because `RevQuery.finalize` updates `mod.updates` without calling
`act.update`, {name}`e2e_rev_S10`, {name}`e2e_rev_S10_nonce`, and {name}`e2e_rev_S10b` bound
Moderation's recorded update log rather than the adversary-chosen `refund` argument passed to
`RevQuery.honestSpend`. In {name}`e2e_rev_S8_global_ctx`, `cfg.auth.collAdv` is again the
known-key collision-resistance assumption (since `RevQuery` also permits `corruptRP`, `forge`, and
`corruptModerator`).

{docstring MoleSpec.Composed.e2e_rev_S5}

{docstring MoleSpec.Composed.e2e_rev_S7}

{docstring MoleSpec.Composed.e2e_rev_S7_origin}

{docstring MoleSpec.Composed.e2e_rev_S8}

{docstring MoleSpec.Composed.e2e_rev_S8_global_ctx}

{docstring MoleSpec.Composed.e2e_rev_S9}

{docstring MoleSpec.Composed.e2e_rev_S10}

{docstring MoleSpec.Composed.e2e_rev_S10_nonce}

{docstring MoleSpec.Composed.e2e_rev_S10b}

# Primitive discharge for VOLE-IHAT and VOLE-ACT
%%%
tag := "composed-discharge"
%%%

{module}`MoleSpec.Composed.Discharge` instantiates the Credential layer with
{name}`Credential.voleAct` at width `16` and chains {name}`e2e_rate_limit_u16` and {name}`e2e_S6`
directly to the primitive-level bounds of {module}`MoleSpec.Endorsement.Discharge` and
{module}`MoleSpec.Credential.Discharge`—without importing any attack or toy-witness module
(`Credential.Attacks`, `Deploy.Instances`, or `Moderation.Bridge`). For a `q`-query adversary,
{name}`e2e_rate_limit_u16_vole` yields a 9-term concrete bound (4 VOLE-IHAT terms, 4 VOLE-ACT
terms using single-proof `ksOneAdv` at factor `2 * q`, plus `cfg.auth.ufAdv`), and
{name}`e2e_S6_voleAct` yields a 5-term bound (4 VOLE-ACT terms with `ksOneAdv` at factor `q`, plus
`cfg.auth.ufAdv`).

{docstring MoleSpec.Composed.voleAct_publicNullifier}

{docstring MoleSpec.Composed.voleCarriers}

{docstring MoleSpec.Composed.length_le_redeemExtract_ihatAdv}

{docstring MoleSpec.Composed.isQueryBounded_ihatSingleKeyForger_ihatAdv}

{docstring MoleSpec.Composed.isQueryBounded_consSigReduction_actAdv}

{docstring MoleSpec.Composed.isQueryBounded_revSigReduction_revActAdv}

{docstring MoleSpec.Composed.e2e_rate_limit_u16_vole}

{docstring MoleSpec.Composed.e2e_S6_voleAct}

To discharge the remaining `cfg.auth.ufAdv` term to a single-key `cslib-frontier` experiment,
chain it with {name}`Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge` (or the `macPerRole`,
`sigTagged`, or `sigAsym` counterparts in {ref "moderation-bridge-singlekey"}[Moderation]). For
example, `e2e_S7` over `Nk` independent tagged MAC keys reduces in one line:

```lean
example {K : Carriers} {N M Nk : ℕ} {β : Type}
    [DecidableEq K.endorse.PK]
    [DecidableEq K.endorse.Nullifier]
    [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
    [DecidableEq K.RP] [DecidableEq K.Tag]
    [Inhabited K.Tag]
    (cfg : Composed.Config
      { K with KeyIdx := Fin Nk, AuthPub := Unit } N M)
    (c : Moderation.WireCodec (Fin M) K.RP K.cred.Nf K.Tag)
    (mac : Deploy.Mac K.AuthKey OctetString K.Tag)
    (kg : ProbComp K.AuthKey)
    (hauth : cfg.auth = c.macTaggedAuth mac
      (OracleComp.replicateFin Nk kg))
    (A : Composed.Adversary
      { K with KeyIdx := Fin Nk, AuthPub := Unit } N M β) :
    Pr[S7_game cfg A] ≤ (Nk : ℝ) *
      Pr[vqForgeExperiment (((), ·) <$> kg)
        (Signer.ofSign mac.tag) (fun () => mac.verify)
        (mac.toVqForger kg Nk
          (((cfg.authAdv A).comap c.toWire).comap
            Deploy.taggedEnc))] := by
  refine (e2e_S7 cfg A).trans ?_
  rw [hauth]
  exact c.ufAdv_macTaggedAuth_le_vqForge mac kg Nk _
```

:::callout (kind := "scope") (title := "Extractor efficiency, ROM gap, and authenticator layer")
* *No running-time bound on extractors:* the query-counting model places no runtime bound on the
  Endorsement extractor `ext`, the Credential extractor `E`, or `extSetup`. Because the signature,
  tag-collision, and commitment-binding reductions invoke them, these bounds are computationally
  meaningful only when `ext`, `E`, and `extSetup` are efficient.
* *Plain-model / CRS extraction vs. Fiat-Shamir VOLEitH:* `Endorsement.ihatOneMoreAdv_le` uses a
  plain-model stateless straight-line extractor `ext` and salted hash-and-sign EUF-CMA (not raw
  UOV preimage derivation), while `Credential`'s `*_le_ksOne` theorems use CRS-trapdoor
  straight-line extraction (`extSetup`, `E`). Connecting either to Fiat-Shamir VOLEitH in the
  random-oracle model requires a separate random-oracle-observing or rewinding bridge.
* *Why `cfg.auth.ufAdv` stays abstract here:* `Composed.Discharge` avoids importing
  {module}`MoleSpec.Moderation.Bridge` because `Bridge` publicly imports `Moderation.Necessity`.
  Callers combine `cfg.auth.ufAdv` with `WireCodec.ufAdv_*` at the deployment site, as above.
:::

# End-to-end unlinkability
%%%
tag := "composed-privacy"
%%%

{module}`MoleSpec.Composed.Privacy` composes Endorsement unlinkability (`P_GRANT`, `P_CROSS`,
`P_MULTI`) with Credential update-chain unlinkability (`P_CRED`). Here *all* Anchors,
Moderators, and Relying Parties collude and may deviate arbitrarily. Because the adversary holds
every authenticator key itself, it constructs and inspects all `spend_context`s, receipts, and
`refund_context`s locally via `ProbOracleComp.sample` and passes the resulting challenges to the
`k` honest Clients.

{name}`e2ePrivGame` takes two hidden bits—`bEnd` (left or right Endorsement schedule) and `bCred`
(pair order in every `PrivQuery.presentPair`)—and runs in three stages: (1) sample `pp ← Sc.setup`
and run `A.prepare` against `k` honest Clients under `rule : PairRule` and `bCred` (for instance
via {name}`issueBatch`) to obtain `v` fresh `IssueReq`s (or `none` to skip stage 2 while still
calling `A.spend snap.pp snap.aux none` in stage 3); (2) when `some reqs` is returned, run
`Endorsement.realView` on `withReqs P reqs` under `bEnd` against malicious Anchors `A.issuers`;
and (3) run `A.spend` on the _same_ `k` honest Clients under `rule` and `bCred`.

::::hops
:::hop (step := "Game (false, false) · Left schedule, left pair order") (cost := "start")
Run {name}`e2ePrivGame` with `bEnd = false` and `bCred = false`. Stage 1 samples `snap` from
{name}`e2ePrep`; stage 2 binds each Endorsement redemption to `(m_i, reqs i)` via {name}`withReqs`.
:::
:::hop (step := "Hop 1 · (false, false) → (true, false)") (cost := "≤ 2 · E[ihatSimAdv]")
Hold `bCred = false` fixed and flip `bEnd` using {name}`e2e_ihat_hop`. Conditioning on each
stage-1 {name}`PrepSnapshot` `snap`, {name}`e2eIhatDist` resumes stage 3 from `snap.clientState`
and passes through `Endorsement`'s ideal simulator (`real false → ideal → real true`), giving
twice the expectation of {name}`e2eSnapIhatSimAdv` (or `2 * ihatSimAdv` directly for static
{name}`SeqPrivAdversary`).
:::
:::hop (step := "Hop 2 · (true, false) → (true, true)") (cost := "≤ 2 · actSimAdvMax")
Hold `bEnd = true` fixed and rewrite {name}`e2ePrivGame` as `Credential.pCredExperiment` played by
{name}`e2eActAdv` ({name}`e2ePrivGame_eq_pCredExperiment`), which samples `Endorsement.realView`
locally. Under `rule ≠ .individual`, {name}`e2e_act_hop` (via {name}`e2e_P_CRED`) flips `bCred` at
cost `2 * actSimAdvMax` (at most `q₁ + q₂` queries on each `lrAdv` branch).
:::
::::

## Rebinding schedules and the two-bit game
%%%
tag := "composed-privacy-game"
%%%

{name}`withReqs` replaces only the request half of each `P.intent i`, so `Schedule.fresh` (which
reads only the Moderator origin `(P.intent i).1`) and the `CrossChallenge` / `MultiChallenge`
predicates stay intact. Both `e2eActAdv` and `e2ePrivGame` are computable.

{docstring MoleSpec.Composed.withReqs}

{docstring MoleSpec.Composed.withReqsCross}

{docstring MoleSpec.Composed.withReqsMulti}

{docstring MoleSpec.Composed.issueBatch}

{docstring MoleSpec.Composed.isQueryBounded_issueBatch}

{docstring MoleSpec.Composed.E2EPrivAdversary}

{docstring MoleSpec.Composed.SeqPrivAdversary}

{docstring MoleSpec.Composed.PrepSnapshot}

{docstring MoleSpec.Composed.e2eActAdv}

{docstring MoleSpec.Composed.isQueryBounded_e2eActAdv}

{docstring MoleSpec.Composed.isQueryBounded_e2eActLrAdv}

{docstring MoleSpec.Composed.isQueryBounded_seqActLrAdv}

{docstring MoleSpec.Composed.actSimAdvMax}

{docstring MoleSpec.Composed.e2ePrep}

{docstring MoleSpec.Composed.e2eIhatDist}

{docstring MoleSpec.Composed.e2ePrivGame}

{docstring MoleSpec.Composed.e2ePrivAdv}

{docstring MoleSpec.Composed.e2ePrivGame_eq_pCredExperiment}

{docstring MoleSpec.Composed.seqIhatDist}

{docstring MoleSpec.Composed.eval_e2ePrivGame_seq_eq_unlinkGame}

## Dynamic bound-request bounds (expectation form)
%%%
tag := "composed-privacy-dynamic"
%%%

When `reqs` are freshly generated by honest Clients in stage 1, {name}`e2e_ihat_hop` and
{name}`e2e_unlinkability_dynamic` bound the Endorsement hop by twice the *expectation* (`tsum` in
`ℝ`) of {name}`e2eSnapIhatSimAdv` over `e2ePrep` (returning `0` when `snap.reqs = none`). Unlike a
worst-case supremum over support, a rare `IssueReq` yielding a larger Endorsement simulation gap
contributes only in proportion to its probability. {name}`e2e_ihat_hop_of_forall` and
{name}`e2e_unlinkability_dynamic_of_forall` are kept as strictly weaker worst-case-over-support
corollaries in `ℝ≥0`, and {name}`e2e_unlinkability_bits` covers arbitrary bit pairs
`(bEnd₀, bCred₀)` and `(bEnd₁, bCred₁)`.

For computational Credential assumptions, prefer {name}`e2e_unlinkability_le_two_mul_of_class`
(which restricts `hCred` to an adversary class `Adm` closed under `Credential.lrAdv`) over
{name}`e2e_unlinkability_le_two_mul` (which quantifies over *all* computationally unbounded
`(q₁ + q₂)`-query adversaries, making `hCred` information-theoretic).

{docstring MoleSpec.Composed.e2eSnapIhatSimAdv}

{docstring MoleSpec.Composed.e2eSnapIhatSimAdv_le_one}

{docstring MoleSpec.Composed.summable_e2eSnapIhatSimAdv}

{docstring MoleSpec.Composed.e2e_ihat_hop}

{docstring MoleSpec.Composed.e2e_ihat_hop_of_forall}

{docstring MoleSpec.Composed.e2e_act_hop}

{docstring MoleSpec.Composed.e2e_P_CRED}

{docstring MoleSpec.Composed.e2e_unlinkability_dynamic}

{docstring MoleSpec.Composed.e2e_unlinkability_dynamic_of_forall}

{docstring MoleSpec.Composed.e2e_unlinkability_bits}

{docstring MoleSpec.Composed.e2e_P_GRANT_dynamic}

{docstring MoleSpec.Composed.e2e_P_CROSS_dynamic}

{docstring MoleSpec.Composed.e2e_P_MULTI_dynamic}

{docstring MoleSpec.Composed.e2e_unlinkability_le_two_mul_of_class}

{docstring MoleSpec.Composed.e2e_unlinkability_le_two_mul}

## Static-request corollaries and selective-failure sharpness
%%%
tag := "composed-privacy-static"
%%%

When the `v` bound `IssueReq`s are *static*—fixed in `P.intent` _before_ `Sc.setup`, rather than
produced by `PrivQuery.issue`—and `issuers` runs before `Sc.setup`, {name}`SeqPrivAdversary` gives
quantifier-free, single-reduction bounds without snapshot advice:
`e2ePrivAdv ≤ 2 * ihatSimAdv + 2 * actSimAdvMax` (or the tighter sum of the two `lrAdv` branches
in {name}`e2e_unlinkability_add`).

{docstring MoleSpec.Composed.e2e_unlinkability_add}

{docstring MoleSpec.Composed.e2e_unlinkability}

{docstring MoleSpec.Composed.e2e_unlinkability_seq_bits}

{docstring MoleSpec.Composed.e2e_P_GRANT}

{docstring MoleSpec.Composed.e2e_P_CROSS}

{docstring MoleSpec.Composed.e2e_P_MULTI}

Conversely, for any `Sc` satisfying `Sc.toActScheme.Correct Valid`, `k + 2` (at least two) honest
Clients, and any `ctx` and `chal`, dropping `rule ≠ .individual` breaks `e2ePrivGame` with
advantage `1` in at most `7` queries for _any_ spend `s ≤ c.val` and _any_ pair of Endorsement
bits `(bEnd₀, bEnd₁)`:
{name}`e2eSelectiveFailureSpendAdv` aborts the Endorsement stage and distinguishes `bCred` in
stage 3 via {name}`Credential.selectiveFailureSpendAdv`.

{docstring MoleSpec.Composed.e2eSelectiveFailureSpendAdv}

{docstring MoleSpec.Composed.isQueryBounded_e2eSelectiveFailureSpendAdv}

{docstring MoleSpec.Composed.e2e_selective_failure_links_spend}

{docstring MoleSpec.Composed.e2e_selective_failure_links}

:::callout (kind := "scope") (title := "Cross-layer privacy boundaries")
* *`FIX_SPEND_NONCE` vs. shared `chal`:* `Credential.PrivQuery.presentPair` forces both paired
  Clients to share `pk`, `ctx`, `s`, and `chal`. Under `FIX_SPEND_NONCE` (required by
  `e2e_rate_limit_u16` and `e2e_S8`), two compliant challenges carry distinct nonces and hence
  distinct `spend_context`s, and two distinct Relying Parties have distinct origins. Whenever
  `Config.spendChal` is injective in `(origin, p, spendCtx)`, `presentPair` cannot represent two
  distinct-nonce or cross-origin presentations—only a colluding Relying Party reusing one `chal`.
  Lifting this requires generalizing `presentPair` to accept `(chal₀, chal₁)`.
* *Non-uniform advice `snap`:* in both the expectation and worst-case dynamic bounds,
  `e2eIhatDist` and `A.issuers snap.pp snap.aux reqs` hardwire `snap` (including `snap.pp`,
  `snap.aux`, `snap.reqs`, and `snap.clientState`). A single uniform reduction would require a
  stage-0 randomized-schedule `Endorsement.unlinkGame`.
* *Stage ordering:* passing `reqs` to `A.issuers` gives malicious Anchors extra visibility, but
  because `A.prepare` finishes *before* `Endorsement.realView` starts, a colluding Moderator
  cannot inspect the blinded Endorsement commitments or Anchor signing state before choosing
  `(pk, ctx, bal)` or `reqs`, nor interleave `PrivQuery` calls between signing and redemption.
* *Single batch and independent setups:* `e2ePrivGame` runs one Endorsement batch (no
  post-revocation re-issuance interleaved with stage-3 spends), assumes `Se` and `Sc` share no
  setup, CRS, or random oracle, and inherits `PairRule.joint` as a game-level admissibility rule
  (not a local rule two independent Clients can execute).
:::

# Consistency and non-degeneracy witnesses
%%%
tag := "composed-witness"
%%%

{module}`MoleSpec.Composed.Witness` and {module}`MoleSpec.Composed.Witness.Privacy` instantiate the
composed theorems on concrete 16-bit finite models, verify that honest execution and revocation
succeed with probability `1`, and test that `bindingExp` and `e2ePrivGame` are non-degenerate.

## Soundness-side inhabitation, live-key binding, and honest traces
%%%
tag := "composed-witness-security"
%%%

{name Composed.Witness.soundCfgOf}`Witness.soundCfgOf` builds a 2-Anchor, 2-Moderator, 4-RP
(`Fin 2 × Bool`) deployment over `toyIhat`, `Credential.Witness.soundPrimsOf 16 .full sig` (for an
arbitrary signature scheme `sig`), and per-RP {name}`Deploy.lookup` (`ufAdv = 0`).
{name Composed.Witness.soundCfg}`Witness.soundCfg` specializes `sig` to
`Credential.Witness.echoSig 16` and `maxAllowedTopUp = 0`;
{name Composed.Witness.sharedCfg}`Witness.sharedCfg` shares one `Fin 2` key index between each
Moderator's two Relying Parties.

:::callout (kind := "caution") (title := "Inhabitation witnesses vs. cryptographic security")
`toyIhat` uses an always-accepting signature and redemption verifier, and `echoSig 16` is
message-binding but _not_ EUF-CMA-secure: its `sigUfAdv = 0` theorems below apply only to the
trivial zero-query protocol adversary `fun _ => pure ()` (whose reduction falls back to
`dummyForgery` with `default = none`), not to arbitrary zero-query `sigGame` forgers or a
1-`spend` adversary. Note that `sound_rate_limit_u16_of` and `sound_S6_le_sigUfAdv_of` are
parametric in `sig` (though `sound_rate_limit_u16_of` still carries `toyIhat`'s `ihatOneMoreAdv`);
the `echoSig 16` instantiations `sound_rate_limit_*`, `sound_S3*`, and `sound_S6_le_sigUfAdv` are
*hypothesis-inhabitation* checks (not cryptographic security claims). By contrast,
{name Composed.Witness.sound_moderation_games_eq_zero}`sound_moderation_games_eq_zero` (13
conjuncts), `sound_S9_injective_eq_zero`, and `shared_S10_nonce_eq_zero` prove literal `Pr = 0`
for every adversary because `Deploy.lookup` has `ufAdv = 0`. Note also that `twoAnchorPolicy`
deduplicates two uniform `Bool` Anchor keys, so it collapses to 1 Anchor with probability `1/2`
(and `(true, true)` with probability `1/4`).
:::

{docstring MoleSpec.Composed.Witness.soundCfgOf}

{docstring MoleSpec.Composed.Witness.soundCfg}

{docstring MoleSpec.Composed.Witness.sharedCfg}

{docstring MoleSpec.Composed.Witness.soundBind_injective}

{docstring MoleSpec.Composed.Witness.sound_policyHonest}

{docstring MoleSpec.Composed.Witness.sound_isQueryBounded_authAdv}

{docstring MoleSpec.Composed.Witness.sound_rate_limit_u16_of}

{docstring MoleSpec.Composed.Witness.sound_rate_limit_u16}

{docstring MoleSpec.Composed.Witness.sound_rate_limit_u16_noTopUp}

{docstring MoleSpec.Composed.Witness.sound_rate_limit_binary}

{docstring MoleSpec.Composed.Witness.sound_zero_query_cons_sigUfAdv_eq_zero}

{docstring MoleSpec.Composed.Witness.sound_zero_query_rev_sigUfAdv_eq_zero}

{docstring MoleSpec.Composed.Witness.sound_S3a_ideal}

{docstring MoleSpec.Composed.Witness.sound_S3b_ideal}

{docstring MoleSpec.Composed.Witness.sound_S3a_ideal_binder}

{docstring MoleSpec.Composed.Witness.sound_moderation_games_eq_zero}

{docstring MoleSpec.Composed.Witness.sound_S9_injective_eq_zero}

{docstring MoleSpec.Composed.Witness.shared_S10_nonce_eq_zero}

{docstring MoleSpec.Composed.Witness.sound_S6_le_sigUfAdv_of}

{docstring MoleSpec.Composed.Witness.sound_S6_le_sigUfAdv}

To verify that `Config.bindingExp` truly lets the adversary target the *live* sampled Anchor key
(rather than suffering a `1 / (n + 1)` guessing penalty from fixing `T` before `jointInit`),
`pkCfg n` draws a uniform Anchor key in `Fin (n + 1)` via `pkIhat n`—which sets
`Challenge := Unit` and whose redemption verifier checks only `pf = stmt.anchors`, ignoring both
`ctxRed` and `chal`—and pairs it with the constant binding `constBind n`. For _every_ `n : ℕ`,
`constBindReplayBinder n` wins both `S3a` and `S3b` with probability `1`. Because `pkIhat n`
ignores `ctxRed` and `chal`, the shared proof `constBind_replay_eq_one` never unfolds `constBind`
and does not isolate `constBind` alone (stopping the replay also requires a `ctxRed`/`chal`-binding
`redeemSys`); moreover, `constBindReplayBinder` flips both the Moderator (`0 → 1`) and `IssueReq`
(`(!req.1, req.2)`) simultaneously, so `constBind_replay_S3a_eq_one` does not separately isolate
same-Moderator request substitution.

{docstring MoleSpec.Composed.Witness.pkIhat}

{docstring MoleSpec.Composed.Witness.constBind}

{docstring MoleSpec.Composed.Witness.pkCfg}

{docstring MoleSpec.Composed.Witness.constBindReplayBinder}

{docstring MoleSpec.Composed.Witness.pkIhat_redeem_complete}

{docstring MoleSpec.Composed.Witness.pkCfg_policyHonest}

{docstring MoleSpec.Composed.Witness.constBind_replay_S3a_eq_one}

{docstring MoleSpec.Composed.Witness.constBind_replay_S3b_eq_one}

Two full execution traces verify that the games do not achieve security by rejecting honest
traffic. `honestRunAdv` (at most `8` queries) calls
`toyIhat.scheme.{issueReq, finalizeIssue, redeemReq}` (with `findLastMatchIdx?` selecting the last
entry of `twoAnchorPolicy`), redeems at Moderator `0`, requests a no-top-up challenge `(1, 0)`,
spends, delivers, authorizes refund `1`, finalizes, corrupts Moderator `1`, and verifies
`soundAct.balance cred' = 1`—succeeding with probability `1`. `honestRevokeAdv` (at most `7`
queries) exercises `honestIssue`, `challenge (1, 0)`, `honestSpend` with `some 0`, `deliver`,
`authorize 0`, `RevQuery.finalize`, and `reveal`, leaving `mod.updates.length = 1` and a
balance-`0` note in `notes` (it asserts `∃ n, n.bal = 0` rather than `SpendsRevoked` because
`Bool` nullifiers collide with the initial balance-`1` note with probability `1/2`).

{docstring MoleSpec.Composed.Witness.honestRunAdv}

{docstring MoleSpec.Composed.Witness.isQueryBounded_honestRunAdv}

{docstring MoleSpec.Composed.Witness.honest_run_succeeds}

{docstring MoleSpec.Composed.Witness.honestRevokeAdv}

{docstring MoleSpec.Composed.Witness.isQueryBounded_honestRevokeAdv}

{docstring MoleSpec.Composed.Witness.honest_revoke_run_succeeds}

## Privacy witnesses and nontrivial dynamic binding
%%%
tag := "composed-witness-privacy"
%%%

{module}`MoleSpec.Composed.Witness.Privacy` gives `toyIhatPriv` a full random-function table
`NfKey := Bool × Fin 65536 → Bool`, proving `simGap = 0` and `ihatSimAdv = 0` for every schedule.
Pairing it with `Credential.Witness.privPrims 16` (`privIhat` / `privAct`, `IssueReq = Unit`)
yields `e2ePrivAdv = 0` under `rule ≠ .individual` (including concrete `P_GRANT`, `P_CROSS`, and
`P_MULTI` challenges) and `1` under `PairRule.individual` for any `s ≤ c.val`. Because
`IssueReq = Unit` makes `withReqs` a no-op there, `dynPrivPrims` sets `Com = Opn = Bool` with
`com _ _ o = o` and uniform `Bool` openings, paired with injective `dynPrivBind`: `withReqs` is
provably nontrivial, `actSimAdv = 0`, and `dynIssueBatchAdv` calls {name}`issueBatch` on two
honest Clients to instantiate `e2e_P_CROSS_dynamic` at advantage `0` (note `dynPrivIhat` sets
`RedeemProof = Unit` and `dynIssueBatchAdv` does not call `presentPair`; adversaries calling
`presentPair` are covered by the universal `dynPriv_e2e_unlinkability_eq_zero`).

{docstring MoleSpec.Composed.Witness.toyIhatPriv}

{docstring MoleSpec.Composed.Witness.toyIhatPriv_simGap_eq_zero}

{docstring MoleSpec.Composed.Witness.toyIhatPriv_simAdv_eq_zero}

{docstring MoleSpec.Composed.Witness.priv_e2e_unlinkability_eq_zero}

{docstring MoleSpec.Composed.Witness.priv_P_GRANT_eq_zero}

{docstring MoleSpec.Composed.Witness.priv_P_CROSS_eq_zero}

{docstring MoleSpec.Composed.Witness.priv_P_MULTI_eq_zero}

{docstring MoleSpec.Composed.Witness.priv_e2e_selective_failure_spend_eq_one}

{docstring MoleSpec.Composed.Witness.priv_e2e_selective_failure_eq_one}

{docstring MoleSpec.Composed.Witness.dynPrivPrims}

{docstring MoleSpec.Composed.Witness.dynPrivBind}

{docstring MoleSpec.Composed.Witness.dynCrossChallenge}

{docstring MoleSpec.Composed.Witness.dynIssueBatchAdv}

{docstring MoleSpec.Composed.Witness.dynPriv_actSimAdv_eq_zero}

{docstring MoleSpec.Composed.Witness.dynPrivBind_injective}

{docstring MoleSpec.Composed.Witness.dynPriv_withReqs_nontrivial}

{docstring MoleSpec.Composed.Witness.dynPriv_e2e_unlinkability_eq_zero}

{docstring MoleSpec.Composed.Witness.isQueryBounded_dynIssueBatchAdv_prepare}

{docstring MoleSpec.Composed.Witness.isQueryBounded_dynIssueBatchAdv_spend}

{docstring MoleSpec.Composed.Witness.dynPriv_issueBatch_P_CROSS_eq_zero}

The live checks below verify live-key replay, nontrivial dynamic `withReqs` with `dynIssueBatchAdv`
(including its `2 + 2` composed Credential query bound), and the exact `0`-versus-`1` `PairRule`
boundary on `(privIhat, privAct)`:

```lean
open Composed.Witness in
example (n : ℕ) :
    Pr[(pkCfg n).bindingExp
      (constBindReplayBinder n) Prod.snd] = 1 ∧
    Pr[(pkCfg n).bindingExp
      (constBindReplayBinder n) Prod.fst] = 1 :=
  ⟨constBind_replay_S3a_eq_one n,
   constBind_replay_S3b_eq_one n⟩
```

```lean
open Composed.Witness in
example (pp : dynPrivActTypes.PP) :
    withReqs dynCrossChallenge.plan (fun _ => false) ≠
      withReqs dynCrossChallenge.plan (fun _ => true) ∧
    e2ePrivAdv dynPrivIhat dynPrivAct
      dynCrossChallenge.plan .joint dynIssueBatchAdv = 0 ∧
    (e2eActAdv dynPrivIhat dynCrossChallenge.plan true
      dynIssueBatchAdv pp).IsQueryBounded (2 + 2) :=
  ⟨dynPriv_withReqs_nontrivial,
   dynPriv_issueBatch_P_CROSS_eq_zero .joint (by decide),
   isQueryBounded_e2eActAdv _ _ true
     isQueryBounded_dynIssueBatchAdv_prepare
     (fun p _ mid =>
       isQueryBounded_dynIssueBatchAdv_spend p mid) pp⟩
```

```lean
open Composed.Witness in
example (c : U16) (s : ℕ) (hs : s ≤ c.val) :
    let A := e2eSelectiveFailureSpendAdv privIhat
      privAct.toActScheme crossChallenge.plan false () c s 0
    e2ePrivAdv privIhat privAct crossChallenge.plan
      .individual A.toE2E = 1 ∧
    e2ePrivAdv privIhat privAct crossChallenge.plan
      .joint A.toE2E = 0 :=
  ⟨priv_e2e_selective_failure_spend_eq_one c s hs 0
     false true,
   priv_e2e_unlinkability_eq_zero _ .joint (by decide) _⟩
```

# Parameterized balance width (1 to 64 bits) in three-layer composition
%%%
tag := "composed-wide-balance"
%%%

{module}`MoleSpec.Composed.WideBalance` adds a width-parameterized (`ValidBalanceWidth w`,
`1 ≤ w ≤ 64`) three-layer composed model ({name}`ConfigW`, {name}`ConfigW.jointGameW`,
{name}`JInvW`) with 4-octet `Deploy.U32` wire amounts, leaving all existing `MoleSpec.Composed`
signatures and 16-bit theorems untouched. On the VOLE-ACT side,
{name}`voleAct_finalizeUpdate_eq_some_iff`, {name}`voleAct_finalizeUpdate_eq_none_of_overflow`, and
{name}`voleAct_finalizeUpdate_matches_finalizeBalanceW` prove that VOLE-ACT's `finalizeUpdate`
enforces the exact same `t' + r < 2 ^ w` overflow guard as {name}`Moderation.finalizeBalanceW`.
Explicit single-layer reductions ({name}`ConfigW.isQueryBounded_ihatAdvW`,
{name}`ConfigW.isQueryBounded_actAdvW`, {name}`ConfigW.isQueryBounded_authAdvW`) and the joint
invariant {name}`jinvW_of_mem_support` then establish end-to-end wide rate limiting
({name}`e2e_rate_limit_wide`, {name}`e2e_rate_limit_wide_noTopUp`, and the `w = 16` specialization
{name}`e2e_rate_limit_wide_16`), together with wide `S5`, `S7`, `S7_payload`, `S10`, and refund
cap bounds.

{docstring MoleSpec.Composed.voleAct_update_eq_none_of_ge_two_pow}

{docstring MoleSpec.Composed.voleAct_finalizeUpdate_eq_some_iff}

{docstring MoleSpec.Composed.voleAct_finalizeUpdate_eq_none_of_overflow}

{docstring MoleSpec.Composed.voleAct_finalizeUpdate_balance_of_some}

{docstring MoleSpec.Composed.voleAct_finalizeUpdate_matches_finalizeBalanceW}

{docstring MoleSpec.Composed.ConfigW}

{docstring MoleSpec.Composed.ConfigW.jointGameW}

{docstring MoleSpec.Composed.JInvW}

{docstring MoleSpec.Composed.jinvW_of_mem_support}

{docstring MoleSpec.Composed.JInvW.corrupt_refund_le_spend_add_topUp}

{docstring MoleSpec.Composed.JInvW.honest_rp_spend_le}

{docstring MoleSpec.Composed.ConfigW.isQueryBounded_ihatAdvW}

{docstring MoleSpec.Composed.ConfigW.pr_ihatOverflowW_le}

{docstring MoleSpec.Composed.ConfigW.isQueryBounded_actAdvW}

{docstring MoleSpec.Composed.ConfigW.pr_actBadW_le_consAdv}

{docstring MoleSpec.Composed.ConfigW.isQueryBounded_authAdvW}

{docstring MoleSpec.Composed.ConfigW.pr_authForgedW_eq_ufAdv}

{docstring MoleSpec.Composed.ConfigW.pr_authEufForgedW_eq_eufAdv}

{docstring MoleSpec.Composed.e2e_wide_S5}

{docstring MoleSpec.Composed.e2e_wide_S7}

{docstring MoleSpec.Composed.e2e_wide_S7_payload}

{docstring MoleSpec.Composed.e2e_wide_S10}

{docstring MoleSpec.Composed.e2e_wide_refund_cap}

{docstring MoleSpec.Composed.e2e_rate_limit_wide}

{docstring MoleSpec.Composed.e2e_rate_limit_wide_noTopUp}

{docstring MoleSpec.Composed.e2e_rate_limit_wide_16}
