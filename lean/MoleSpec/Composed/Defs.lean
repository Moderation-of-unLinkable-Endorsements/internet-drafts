module

public import MoleSpec.Endorsement.Security
public import MoleSpec.Endorsement.Binding
public import MoleSpec.Credential.Security
public import MoleSpec.Moderation.Security

/-!
# The composed three-layer MOLE protocol: syntax and games

This module joins all three layers of the MOLE stack in one multi-Anchor, multi-Moderator,
multi-Relying-Party, multi-Client model:

1. **Endorsements** (`MoleSpec.Endorsement`, salted, proof-free, late-binding VOLE-IHAT): `N`
   honest Anchors issue Endorsements; a Moderator accepts a redemption in `Query.redeemIssue` only
   when it verifies against that Moderator's policy and recomputed `redemption_context` and
   `challenge_digest`, its nullifier is fresh, and Credential issuance succeeds (Moderator
   Protocol, "Issuance").
2. **Credentials** (`MoleSpec.Credential`, 16-bit `U16` balances, VOLE-ACT): `M` Moderators hold
   independent Credential key pairs under shared public parameters `actPP`. Each accepted
   `Query.redeemIssue` mints an initial Credential of balance `initBal m` in context `credCtx m`.
   Each accepted `Query.spend` verifies a Credential presentation bound to a challenge derived
   from the origin, spend parameters and authenticated spend context (`spendChal`), records its
   nullifier, and optionally issues an immediate default-refund update (Moderator Protocol,
   "Presentation"). `Query.finalize` issues or replays a deferred update, either Relying-Party-
   initiated (`{#rp-initiated-update}`) or Client-initiated ("Client Initiated").
3. **Moderation and authenticators** (`MoleSpec.Moderation`, `MoleSpec.Auth`): Relying Parties and
   Moderators share authenticator key indices via `Moderation.Deployment` (supporting both
   per-Relying-Party and shared platform keys) and enforce the four protocol rules in
   `Moderation.Fixes`.

The adversary plays every Client, controls the network, may adaptively corrupt any Relying Party
(`Query.corruptRP`, plus `Query.forge` for keyless authenticators such as out-of-band lookups),
and may adaptively corrupt any Moderator (`Query.corruptModerator`, leaking both its Credential
secret key and the authenticator key of every Relying Party assigned to it).

## Scope and modeling choices

* **Anchors and Relying Parties.** `Fin N` indexes the honest Anchors (matching
  `Endorsement.Security` and `IHAT.omufExperiment`). There is no adaptive `corruptAnchor` query for
  Anchors in `Fin N`; malicious Anchors outside `Fin N` are static and controlled directly by the
  adversary. `Config.PolicyHonest` checks that a target Moderator's policy is well formed and
  contains only keys from `Fin N`. Each Moderator has one active Endorsement policy and one active
  credential context `credCtx m`. Each `r : K.RP` maps to a single Moderator
  `deploy.moderatorOf (deploy.keyOf r)`, so a Relying Party serving multiple Moderators is modeled
  as distinct `K.RP` identities.
* **Update multiplicity (`FIX_ONE_UPDATE`).** When `oneUpdate = false`, `applyCredUpdate`
  genuinely invokes `act.update` again for a second distinct refund amount on the same
  presentation (while still serving repeated requests for the exact same `(presentation, amount)`
  from `updCache`, ignoring `byRP` on cache hits, matching `Moderation.Deployment.applyUpdate`).
  Thus `e2e_S10_nonce` is not silently enforced by the Credential ledger. Note that when
  `oneUpdate = false`, recording two distinct refunds `amt₁` and `amt₂` adds `amt₁ + amt₂` to
  `ledger.refunded` (over-counting single-nullifier VOLE-ACT updates and ignoring duplicated
  `c - s` change in additive schemes). Conversely, the reduction to `Credential.consGame` (whose
  oracle clears each pending handle after one update) requires `oneUpdate = true`.
* **Refund caps and top-ups.** `Query.finalize` inherits `Moderation.Deployment.CapOk`, which
  enforces `amount.val ≤ spend.val + maxTopUp.val` (MOLE's `0 ≤ t ≤ s + a` net-increase semantics,
  with `defaultRefund` returning `0` under `FIX_ZERO_DEFAULT` and `p.spend` otherwise). Because a
  corrupted-key Relying Party can otherwise request `maxTopUp = 65535` to mint net new credits,
  `Config.maxAllowedTopUp` provides a Moderator-side per-origin cap on `p.maxTopUp` checked in
  `Config.SpendPreOk` (setting it to `65535` disables the cap completely).
* **Binding and revocation games.** Alongside the main `jointGame` (for `S1`, `S2`, `S4`, `S5`,
  `S7`, `S8`, `S9`, `S10`, `S10b`, and the end-to-end rate limit), this module defines
  `bindingExp` (for `S3a` and `S3b`) and `revGame` (for `S6`). In `bindingExp`, `jointInit` runs
  *before* the adversary's stage-0 `choose` selects a live target `T` (so `T` can match
  `cfg.policy m pub.anchorPKs`, embed a freshly sampled `act.issueReq`, and be signed via
  `Query.endorse`), stage-1 `issue` may abort, and the winning event checks `WellFormed` on the
  accepting Moderator's policy (matching `Endorsement.accepts`).
  `jointGame` and `revGame` are **separate, uncomposed** games: `jointGame` covers
  `authorize → finalize → refund 0` (`e2e_S10_revoke`, `JInv.revoked_replacement_balance_zero`),
  while `revGame` wraps `Credential.honestGame` to show a balance-`0` honest note cannot fund a
  positive-spend session (`e2e_S6`). In `revGame`, `RevQuery.honestSpend` takes `refund` directly
  from the adversary and settles atomically (matching `Credential.HonestQuery.present`), so
  `e2e_S6` does not itself enforce `authorize r x 0 → refund = 0` and requires none of
  `Moderation.Fixes`. `RevQuery.finalize` forwards `Moderation.Query.finalize` (exercising
  `Auth.verifyOracle` on `.refund` and updating `mod.updates`) without calling `act.update`. Raw
  adversary-chosen `redeemIssue` is omitted so the adversary cannot mint a fresh positive-balance
  Credential under an existing nullifier (which `jointGame` and `e2e_rate_limit_u16` account for),
  and `RevQuery.endorse` is decoupled from `honest`, `mod`, and `auth` (`honestIssue` requires no
  Endorsement, strengthening the adversary for `S6`, and always issues `initBal m`).

## Main definitions

* `MoleSpec.Composed.Carriers`, `MoleSpec.Composed.Config`: bundled carrier types and deployment
  configuration joining all three layers.
* `MoleSpec.Composed.PublicNullifier`: a Credential scheme whose wire presentation exposes its
  nullifier publicly (used by `revGame` and satisfied by every `Credential.voleAct` instance).
* `MoleSpec.Composed.Pub`, `MoleSpec.Composed.JointState`, `MoleSpec.Composed.Query`,
  `MoleSpec.Composed.Config.jointGame`, `MoleSpec.Composed.Config.jointExp`: the unified
  three-layer game and its experiments.
* `MoleSpec.Composed.ComposedBinder`, `MoleSpec.Composed.BindSnapshot`,
  `MoleSpec.Composed.Config.bindingPrep`, `MoleSpec.Composed.Config.bindingExpAt`,
  `MoleSpec.Composed.Config.bindingExp`: the three-layer target-redemption binding game.
* `MoleSpec.Composed.RevState`, `MoleSpec.Composed.RevQuery`,
  `MoleSpec.Composed.Config.revGame`, `MoleSpec.Composed.Config.revExp`: the three-layer
  honest-Client revocation game.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped Endorsement

/-! ### Carriers and deployment configuration -/

/-- Bundled carrier types for a three-layer MOLE deployment. Define concrete instances with
`abbrev` so typeclass search reduces projections transparently. -/
structure Carriers : Type 1 where
  /-- Carrier types of the Endorsement (VOLE-IHAT) scheme. -/
  endorse : IhatCarriers
  /-- Carrier types of the 16-bit Credential (VOLE-ACT) scheme. -/
  cred : Credential.ActTypes
  /-- Authenticator key indices, each pairing one Moderator with one or more Relying Parties. -/
  KeyIdx : Type
  /-- Authenticator secret keys. -/
  AuthKey : Type
  /-- Authenticator public parameters. -/
  AuthPub : Type
  /-- Relying Party identities (origins). -/
  RP : Type
  /-- Authenticator tags (spend contexts, receipt tags and refund contexts). -/
  Tag : Type

/-- Spend challenge parameters specialized to a composed deployment with `M` Moderators. -/
abbrev SpendParams (K : Carriers) (M : ℕ) : Type := Moderation.SpendParams (Fin M) K.RP

/-- A receipt specialized to a composed deployment with `M` Moderators. -/
abbrev Receipt (K : Carriers) (M : ℕ) : Type :=
  Moderation.Receipt (Fin M) K.RP K.cred.Nf K.Tag

/-- An authenticated Moderation message specialized to a composed deployment. -/
abbrev Msg (K : Carriers) (M : ℕ) : Type := Moderation.Msg (Fin M) K.RP K.cred.Nf K.Tag

/-- A Moderation-layer presentation record specialized to a composed deployment. -/
abbrev Presentation (K : Carriers) (M : ℕ) : Type :=
  Moderation.Presentation (Fin M) K.RP K.cred.Nf K.Tag

/-- A Relying Party session record specialized to a composed deployment. -/
abbrev Session (K : Carriers) (M : ℕ) : Type :=
  Moderation.Session (Fin M) K.RP K.cred.Nf K.Tag

/-- A Relying Party refund grant record specialized to a composed deployment. -/
abbrev Grant (K : Carriers) (M : ℕ) : Type := Moderation.Grant (Fin M) K.RP K.cred.Nf K.Tag

/-- A Moderation-layer update record specialized to a composed deployment. -/
abbrev Update (K : Carriers) (M : ℕ) : Type := Moderation.Update (Fin M) K.RP K.cred.Nf K.Tag

/-- The Moderation-layer memory of honest Relying Parties and Moderators. -/
abbrev ModMem (K : Carriers) (M : ℕ) : Type := Moderation.State (Fin M) K.RP K.cred.Nf K.Tag

/-- The authenticator challenger state for a composed deployment. -/
abbrev AuthState (K : Carriers) (M : ℕ) : Type :=
  Moderation.AState K.KeyIdx K.AuthKey (Fin M) K.RP K.cred.Nf K.Tag

/-- The authenticator oracle interface for a composed deployment. -/
abbrev AuthSpec (K : Carriers) (M : ℕ) : Auth.Query K.KeyIdx (Msg K M) K.Tag → Type :=
  Moderation.AuthSpec K.KeyIdx K.AuthKey (Fin M) K.RP K.cred.Nf K.Tag

/-- The multi-Moderator Credential conservation oracle interface. -/
abbrev MultiCredSpec (K : Carriers) (M : ℕ) :
    Credential.MultiQuery M (Credential.ModQuery 16 K.cred) → Type :=
  Credential.MultiQuery.Reply (n := M) (Credential.ModQuery.Reply (w := 16) (T := K.cred))
    K.cred.SK

/-- The multi-Moderator Credential revocation oracle interface. -/
abbrev MultiHonestSpec (K : Carriers) (M : ℕ) :
    Credential.MultiQuery M (Credential.HonestQuery 16 K.cred) → Type :=
  Credential.MultiQuery.Reply (n := M) (Credential.HonestQuery.Reply (w := 16) (T := K.cred))
    K.cred.SK

/-- A three-layer MOLE deployment with `N` honest Anchors and `M` Moderators. -/
structure Config (K : Carriers) (N M : ℕ) [DecidableEq K.endorse.PK] where
  /-- The Endorsement scheme (salted, proof-free, late-binding VOLE-IHAT). -/
  ihat : Endorsement.IhatScheme K.endorse
  /-- The 16-bit Credential scheme (VOLE-ACT). -/
  act : Credential.ActScheme 16 K.cred
  /-- The authenticator shared between Moderators and their Relying Parties. -/
  auth : AuthScheme K.KeyIdx K.AuthKey K.AuthPub (Msg K M) K.Tag
  /-- Key assignment, Moderator ownership, and active `Moderation.Fixes` rules. -/
  deploy : Moderation.Deployment K.KeyIdx (Fin M) K.RP
  /-- The list of Relying Parties assigned to each Moderator, used when corrupting a Moderator
  to reveal all of its Relying Parties' authenticator keys. -/
  rpsOf : Fin M → List K.RP
  /-- `rpsOf m` lists precisely the Relying Parties whose key belongs to Moderator `m`. -/
  mem_rpsOf : ∀ m r, r ∈ rpsOf m ↔ deploy.moderatorOf (deploy.keyOf r) = m
  /-- `rpsOf m` contains no duplicate Relying Party entries (so `maxRps` is not inflated by
  repeated entries). -/
  rpsOf_nodup : ∀ m, (rpsOf m).Nodup
  /-- The two-stage Endorsement binding (`DeriveRedemptionContext` and `DeriveChallengeDigest`),
  binding each redemption to a Moderator origin and an exact Credential issuance request. -/
  bind : Endorsement.Binding K.endorse (Fin M) K.cred.IssueReq
  /-- Each Moderator's accepted Endorsement policy, parameterized by the `N` honest Anchor public
  keys. -/
  policy : Fin M → (Fin N → K.endorse.PK) → EndorsementPolicy K.endorse.PK K.endorse.Context
  /-- Each Moderator's active credential context (`credential_context`). -/
  credCtx : Fin M → K.cred.Ctx
  /-- Each Moderator's published initial balance (`initial_balance`) for newly issued
  Credentials. -/
  initBal : Fin M → U16
  /-- Moderator-side policy cap on the `maxTopUp` net-increase allowance accepted in a spend
  request from each Relying Party origin. Setting this to `65535` (the `U16` maximum) disables the
  cap; setting it to `0` forbids net top-ups at that Moderator. -/
  maxAllowedTopUp : Fin M → K.RP → U16
  /-- Derivation of the Credential presentation challenge from the Relying Party origin, the
  spend parameters, and the authenticated spend context (VOLE-ACT, `{#spending}`). No injectivity
  or collision-resistance assumption is placed on `spendChal`, and `MoleSpec.Composed` proves no
  Credential-level challenge-binding or presentation non-malleability theorem (unlike `S3a`/`S3b`
  for Endorsements). -/
  spendChal : K.RP → SpendParams K M → K.Tag → K.cred.Chal

/-- A Credential scheme has a public nullifier when the nullifier returned by `verify` can be read
directly from the wire presentation without the Moderator's secret key. VOLE-ACT satisfies this
because `SpendRequest` carries the nullifier in the clear. -/
structure PublicNullifier {w : ℕ} {T : Credential.ActTypes} (S : Credential.ActScheme w T) where
  /-- Read the purported nullifier from a wire presentation. -/
  nfOf : T.Pres → T.Nf
  /-- Every accepted presentation reveals `nfOf pres` as its verified nullifier. -/
  nfOf_eq : ∀ pp sk ctx chal pres nf s,
    S.verify pp sk ctx chal pres = some (nf, s) → nfOf pres = nf

namespace Config

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]

private theorem le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max hx).trans (le_max_right _ _)

/-- The largest number of Relying Parties assigned to any single Moderator (zero when `M = 0`;
`rpsOf m` is duplicate-free by `rpsOf_nodup`). Bounds the authenticator corruption queries caused
by one `Query.corruptModerator`. -/
def maxRps (cfg : Config K N M) : ℕ :=
  ((List.finRange M).map fun m => (cfg.rpsOf m).length).foldr max 0

/-- Every Moderator's Relying Party list has length at most `cfg.maxRps`. -/
theorem length_rpsOf_le_maxRps (cfg : Config K N M) (m : Fin M) :
    (cfg.rpsOf m).length ≤ cfg.maxRps :=
  le_foldr_max (List.mem_map_of_mem (List.mem_finRange m))

/-- Public Endorsement verification at Moderator `m` under honest Anchor keys `pks`, matching the
check inside `Endorsement.evidence`. -/
def endCheck (cfg : Config K N M) (pks : Fin N → K.endorse.PK) (m : Fin M) :
    Endorsement.Verify (ihatTypes K.endorse) :=
  fun r =>
    let pol := cfg.policy m pks
    cfg.ihat.scheme.verifyRedeem
      ⟨pol.anchorSet, pol.issuanceContext, cfg.bind.red m, r.chal, pol.presentationLimit⟩ r.req

/-- Whether Moderator `m`'s Endorsement policy for `pks` is well formed and trusts only honest
Anchors from `Fin N`. -/
def PolicyHonest (cfg : Config K N M) (m : Fin M) (pks : Fin N → K.endorse.PK) : Prop :=
  (cfg.policy m pks).WellFormed ∧
    IHAT.allHonestAnchors pks (cfg.policy m pks).anchorSet = true

/-- Decidability of `PolicyHonest` (reusing `Endorsement.decidablePolicyWellFormed`). -/
instance (cfg : Config K N M) (m : Fin M) (pks : Fin N → K.endorse.PK) :
    Decidable (cfg.PolicyHonest m pks) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The Moderator's pre-verification checks on a spend request (the parts of
`Moderation.Deployment.PresentOk` that do not depend on the Credential nullifier, plus the
Moderator's `maxAllowedTopUp` policy cap): the origin's key belongs to `p.moderator`, under
`FIX_ORIGIN` the parameters name `origin`, and `p.maxTopUp ≤ cfg.maxAllowedTopUp p.moderator
origin`. -/
def SpendPreOk (cfg : Config K N M) (origin : K.RP) (p : SpendParams K M) : Prop :=
  cfg.deploy.moderatorOf (cfg.deploy.keyOf origin) = p.moderator ∧
    (cfg.deploy.fixes.origin = true → p.origin = some origin) ∧
    p.maxTopUp ≤ cfg.maxAllowedTopUp p.moderator origin

/-- Decidability of `SpendPreOk`. -/
instance [DecidableEq K.RP] (cfg : Config K N M) (origin : K.RP) (p : SpendParams K M) :
    Decidable (cfg.SpendPreOk origin p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Whether receipts are bound to a single Relying Party origin, either by `FIX_ORIGIN` or by
giving each Relying Party its own authenticator key index. -/
def OriginBound (cfg : Config K N M) : Prop :=
  cfg.deploy.fixes.origin = true ∨ Function.Injective cfg.deploy.keyOf

end Config

/-! ### Public input, records and joint state -/

/-- The public parameters and public keys handed to the adversary at initialization. -/
structure Pub (K : Carriers) (N M : ℕ) where
  /-- Public keys of the `N` honest Anchors. -/
  anchorPKs : Fin N → K.endorse.PK
  /-- Shared public parameters of the Credential scheme. -/
  actPP : K.cred.PP
  /-- Public Credential keys of the `M` Moderators. -/
  modPKs : Fin M → K.cred.PK
  /-- Public parameters of the authenticator scheme. -/
  authPub : K.AuthPub

/-- An accepted Endorsement redemption paired with the Credential issuance request it funded. -/
structure Redemption (K : Carriers) (M : ℕ) where
  /-- The Moderator that accepted the redemption and minted an initial Credential. -/
  moderator : Fin M
  /-- The exact Credential issuance request bound into the redemption. -/
  req : K.cred.IssueReq
  /-- The Endorsement redemption request (nullifier and proof) submitted to the Moderator. -/
  token : (ihatTypes K.endorse).RedeemRequest
  /-- The verified Endorsement nullifier inserted into the Moderator's replay store. -/
  nf : K.endorse.Nullifier

/-- A Moderator's link from an accepted Moderation presentation to its Credential-layer pending
handle and wire presentation. -/
structure PresEntry (K : Carriers) (M : ℕ) where
  /-- The Moderation-layer presentation record (origin and issued receipt). -/
  presentation : Presentation K M
  /-- The handle of the presentation in the Moderator's `Credential.Ledger.pending` list. -/
  handle : ℕ
  /-- The raw Credential presentation, retained so the Moderator can issue updates for it. -/
  pres : K.cred.Pres

/-- The joint state of the unified three-layer MOLE game. -/
structure JointState (K : Carriers) (N M : ℕ) where
  /-- Key pairs of the `N` honest Anchors. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Log of successful honest Anchor Endorsement grants. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger (accepted redemptions and spent nullifiers). -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- All accepted Endorsement redemptions across all Moderators, most recent first. -/
  redemptions : List (Redemption K M)
  /-- Shared public parameters of the Credential scheme. -/
  actPP : K.cred.PP
  /-- Multi-Moderator Credential state (secret keys, ledgers and corrupted Moderators). -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Moderation-layer memory of all honest Relying Parties and Moderators. -/
  mod : ModMem K M
  /-- Authenticator challenger state (keys, issued log, corrupted indices and forgeries). -/
  auth : AuthState K M
  /-- Links from accepted Moderation presentations to Credential handles, oldest first. -/
  presTable : List (PresEntry K M)
  /-- Cache of issued Credential updates paired with their Moderation update records, oldest
  first, so repeated requests for the same `(presentation, amount)` return the same update. -/
  updCache : List (Update K M × K.cred.Upd)
  /-- Relying Parties directly corrupted by `Query.corruptRP` (kept separate from Relying Parties
  whose shared key was exposed by `Query.corruptModerator`). -/
  directCorruptRPs : Finset K.RP

/-! ### Shared list-lookup and accounting helpers -/

/-- Look up the `PresEntry` recorded for receipt `x`. -/
def findPresIn {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (tbl : List (PresEntry K M)) (x : Receipt K M) :
    Option (PresEntry K M) :=
  tbl.find? fun e => decide (e.presentation.receipt = x)

/-- Look up a previously issued Credential update for `(pr, amt)`. -/
def findCachedIn {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (cache : List (Update K M × K.cred.Upd)) (pr : Presentation K M)
    (amt : U16) : Option K.cred.Upd :=
  (cache.find? fun p => decide (p.1.presentation = pr ∧ p.1.amount = amt)).map Prod.snd

/-- Whether `mod` already records at least one update for presentation `pr`. -/
def hasUpdateIn {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (mod : ModMem K M) (pr : Presentation K M) : Bool :=
  mod.updates.any fun v => decide (v.presentation = pr)

/-- Extract the accepted `(req, token)` attempts at Moderator `m`, most recent first. -/
def attemptsOf {K : Carriers} {M : ℕ} (rds : List (Redemption K M)) (m : Fin M) :
    Endorsement.Attempts K.endorse K.cred.IssueReq :=
  (rds.filter fun rd => decide (rd.moderator = m)).map fun rd => (rd.req, rd.token)

namespace JointState

variable {K : Carriers} {N M : ℕ}

/-- The public keys of the `N` honest Anchors. -/
def anchorPKs (st : JointState K N M) : Fin N → K.endorse.PK := fun k => (st.anchorKeys k).pk

/-- The corruption record in the vocabulary of `MoleSpec.Corruption`: no honest
Anchor in `Fin N` is corrupted, and Moderators and directly corrupted Relying Parties are tracked
separately. -/
def corruption (st : JointState K N M) : Corruption (Fin N) (Fin M) K.RP :=
  ⟨∅, st.cred.corrupted, st.directCorruptRPs⟩

/-- Accepted Endorsement redemptions at Moderator `m`, most recent first. -/
def redemptionsAt (st : JointState K N M) (m : Fin M) : List (Redemption K M) :=
  st.redemptions.filter fun rd => decide (rd.moderator = m)

/-- Accepted `(req, token)` attempts at Moderator `m`, most recent first. -/
def attempts (st : JointState K N M) (m : Fin M) :
    Endorsement.Attempts K.endorse K.cred.IssueReq :=
  attemptsOf st.redemptions m

/-- Moderation presentations accepted by Moderator `m`, oldest first. -/
def presentedAt (st : JointState K N M) (m : Fin M) : List (Presentation K M) :=
  st.mod.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)

/-- Moderation updates recorded by Moderator `m`, oldest first. -/
def updatesAt (st : JointState K N M) (m : Fin M) : List (Update K M) :=
  st.mod.updates.filter fun u => decide (u.presentation.receipt.spent.params.moderator = m)

/-- Number of honest Anchor grants credited toward Moderator `m`'s Endorsement policy and
issuance context. -/
def anchorGrants [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Context]
    (cfg : Config K N M) (st : JointState K N M) (m : Fin M) : ℕ :=
  let pol := cfg.policy m st.anchorPKs
  st.omuf.budgetOn st.anchorPKs pol.anchorSet pol.issuanceContext

/-- The presentation limit `L` of Moderator `m`'s Endorsement policy. -/
def showLimit [DecidableEq K.endorse.PK] (cfg : Config K N M) (st : JointState K N M)
    (m : Fin M) : ℕ :=
  (cfg.policy m st.anchorPKs).presentationLimit

section Accounting

variable [DecidableEq K.endorse.PK] [DecidableEq K.KeyIdx] (cfg : Config K N M)
  (st : JointState K N M) (m : Fin M)

/-- All sessions opened by Relying Parties of Moderator `m`. -/
def sessionsAt : List (Session K M) :=
  st.mod.sessions.filter fun q => decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) = m)

/-- Sessions opened by Relying Parties of Moderator `m` whose authenticator key is
uncorrupted. -/
def honestSessions : List (Session K M) :=
  st.mod.sessions.filter fun q =>
    decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) = m ∧
      cfg.deploy.keyOf q.rp ∉ st.auth.corrupted)

/-- All refund grants issued by Relying Parties of Moderator `m`. -/
def grantsAt : List (Grant K M) :=
  st.mod.grants.filter fun g => decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf g.rp) = m)

/-- Refund grants issued by Relying Parties of Moderator `m` whose authenticator key is
uncorrupted. -/
def honestGrants : List (Grant K M) :=
  st.mod.grants.filter fun g =>
    decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf g.rp) = m ∧
      cfg.deploy.keyOf g.rp ∉ st.auth.corrupted)

/-- Presentations accepted by Moderator `m` for origins with an uncorrupted authenticator key. -/
def honestPresented : List (Presentation K M) :=
  (st.presentedAt m).filter fun pr => decide (cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted)

/-- Presentations accepted by Moderator `m` for origins with a corrupted authenticator key. -/
def corruptPresented : List (Presentation K M) :=
  (st.presentedAt m).filter fun pr => decide (cfg.deploy.keyOf pr.origin ∈ st.auth.corrupted)

/-- Updates recorded by Moderator `m` for origins with an uncorrupted authenticator key. -/
def honestUpdates : List (Update K M) :=
  (st.updatesAt m).filter fun u =>
    decide (cfg.deploy.keyOf u.presentation.origin ∉ st.auth.corrupted)

/-- Updates recorded by Moderator `m` for origins with a corrupted authenticator key. -/
def corruptUpdates : List (Update K M) :=
  (st.updatesAt m).filter fun u =>
    decide (cfg.deploy.keyOf u.presentation.origin ∈ st.auth.corrupted)

/-- Total credits spent across all sessions opened by Relying Parties of Moderator `m`. -/
def rpSpend : ℕ := ((st.sessionsAt cfg m).map fun q => q.receipt.spent.params.spend.val).sum

/-- Total credits spent across sessions opened by uncorrupted-key Relying Parties of
Moderator `m`. -/
def honestRpSpend : ℕ :=
  ((st.honestSessions cfg m).map fun q => q.receipt.spent.params.spend.val).sum

/-- Total refunds authorized by all Relying Parties of Moderator `m`. -/
def rpRefunds : ℕ := ((st.grantsAt cfg m).map fun g => g.amount.val).sum

/-- Total refunds authorized by uncorrupted-key Relying Parties of Moderator `m`. -/
def honestRpRefunds : ℕ := ((st.honestGrants cfg m).map fun g => g.amount.val).sum

/-- Total credits spent in presentations accepted by Moderator `m` under corrupted keys. -/
def corruptPresentedSpend : ℕ :=
  ((st.corruptPresented cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum

/-- Total `maxTopUp` net-increase allowance across presentations accepted by Moderator `m` under
corrupted keys. Under `Moderation.Deployment.CapOk` (`amount.val ≤ spend.val + maxTopUp.val`) and
`FIX_ONE_UPDATE`, corrupted-key Relying Parties of `m` can add at most this many net credits above
`corruptPresentedSpend`. -/
def corruptPresentedTopUp : ℕ :=
  ((st.corruptPresented cfg m).map fun pr => pr.receipt.spent.params.maxTopUp.val).sum

/-- Total refunds issued by Moderator `m` for presentations under corrupted keys. -/
def corruptUpdatedRefund : ℕ :=
  ((st.corruptUpdates cfg m).map fun u => u.amount.val).sum

/-- Number of positive-spend sessions opened by uncorrupted-key Relying Parties of `m`. -/
def honestPosSessions : ℕ :=
  (st.honestSessions cfg m).countP fun q => decide (1 ≤ q.receipt.spent.params.spend.val)

/-- Number of binary `Standing.ok` (amount `1`) refund grants issued by uncorrupted-key Relying
Parties of `m`. -/
def honestOkGrants : ℕ :=
  (st.honestGrants cfg m).countP fun g => decide (g.amount = Standing.ok.toBalance)

end Accounting

end JointState

/-! ### Queries of the unified three-layer game -/

/-- The oracle queries of the unified three-layer MOLE game. -/
inductive Query (K : Carriers) (N M : ℕ) where
  /-- Request an Endorsement grant from one of the `N` honest Anchors. -/
  | endorse (q : IHAT.OmufQuery (ihatTypes K.endorse) N)
  /-- Redeem an Endorsement at Moderator `m` to mint an initial Credential of balance
  `initBal m` for the exact request `req` (Moderator Protocol, "Issuance"). -/
  | redeemIssue (m : Fin M) (req : K.cred.IssueReq)
      (token : (ihatTypes K.endorse).RedeemRequest)
  /-- Ask Relying Party `r` for a spend challenge (Moderator Protocol, "Spend Challenge"). -/
  | challenge (r : K.RP) (spend maxTopUp : U16)
  /-- Present a Credential `pres` to `p.moderator` for origin `origin` under spend parameters `p`
  and authenticated spend context `spendCtx`. When `immediate` is `true`, the Moderator also
  attempts an immediate default-refund update (Moderator Protocol, "Presentation"). -/
  | spend (origin : K.RP) (p : SpendParams K M) (spendCtx : K.Tag) (pres : K.cred.Pres)
      (immediate : Bool)
  /-- Deliver receipt `x` to Relying Party `r` to open a session. -/
  | deliver (r : K.RP) (x : Receipt K M)
  /-- Have Relying Party `r` decide refund `amount` for an undecided session on receipt `x`,
  returning a refund context (`{#rp-initiated-update}`). -/
  | authorize (r : K.RP) (x : Receipt K M) (amount : U16)
  /-- Ask the Moderator to finalize receipt `x`: with `some (amount, tag)` for a
  Relying-Party-initiated update (`{#rp-initiated-update}`), or `none` for a Client-initiated
  update ("Client Initiated"). -/
  | finalize (x : Receipt K M) (refund : Option (U16 × K.Tag))
  /-- Adaptively corrupt Relying Party `r`, leaking its authenticator key. -/
  | corruptRP (r : K.RP)
  /-- Have a corrupted Relying Party `r` (or a Relying Party of a corrupted Moderator)
  authenticate an arbitrary message `v` under its key index. -/
  | forge (r : K.RP) (v : Msg K M)
  /-- Adaptively corrupt Moderator `m`, leaking its Credential secret key and the authenticator
  key of every Relying Party in `rpsOf m`. -/
  | corruptModerator (m : Fin M)

/-- The reply type of each query in the unified three-layer game. -/
@[reducible] def Query.Reply {K : Carriers} {N M : ℕ} : Query K N M → Type
  | .endorse _ => Option (ihatTypes K.endorse).IssueResponse
  | .redeemIssue .. => Option K.cred.IssueResp
  | .challenge .. => SpendParams K M × K.Tag
  | .spend .. => Option (Receipt K M × Option K.cred.Upd)
  | .deliver .. => Bool
  | .authorize .. => Option K.Tag
  | .finalize .. => Option (U16 × K.cred.Upd)
  | .corruptRP _ => K.AuthKey
  | .forge .. => Option K.Tag
  | .corruptModerator _ => K.cred.SK × List (K.RP × K.AuthKey)

/-- The oracle interface of the unified three-layer game. -/
abbrev Spec (K : Carriers) (N M : ℕ) : Query K N M → Type := Query.Reply

/-- An adversary against the unified three-layer game returning a value of type `β`. -/
abbrev Adversary (K : Carriers) (N M : ℕ) (β : Type) : Type :=
  Pub K N M → ProbOracleComp (Spec K N M) β

/-! ### Shared authenticator helpers -/

/-- Corrupt every Relying Party in `rs` in order, calling the authenticator's corruption oracle
for each and recording each Relying Party in the Moderation memory. -/
def corruptRPList {K : Carriers} {M : ℕ} (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP) :
    List K.RP → StateT (ModMem K M) (ProbOracleComp (AuthSpec K M)) (List (K.RP × K.AuthKey))
  | [] => fun s => pure ([], s)
  | r :: rs => fun s => do
    let k ← Moderation.reveal (D.keyOf r)
    let (ks, s') ← corruptRPList D rs (s.addCorrupted r)
    pure ((r, k) :: ks, s')

/-- `corruptRPList` makes at most `rs.length` queries to the authenticator oracle. -/
theorem isQueryBounded_corruptRPList {K : Carriers} {M : ℕ}
    (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP) (rs : List K.RP) (s : ModMem K M) :
    (corruptRPList D rs s).IsQueryBounded rs.length := by
  induction rs generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons r rs ih =>
    have hq : (Moderation.reveal (K := K.AuthKey) (M := Fin M) (R := K.RP) (Nf := K.cred.Nf)
        (T := K.Tag) (D.keyOf r)).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query _
    have hb := hq.bind fun k =>
      (ih (s.addCorrupted r)).bind fun z =>
        OracleComp.IsCostBounded.pure ((r, k) :: z.1, z.2) 0
    simpa [corruptRPList, Nat.add_comm] using hb

/-- Running `corruptRPList` against `Auth.oracle` deterministically returns every Relying Party's
authenticator key and folds the corruptions into both states. -/
theorem runState_corruptRPList {K : Carriers} {M : ℕ}
    [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.cred.Nf] [DecidableEq K.Tag]
    (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP)
    (auth : AuthScheme K.KeyIdx K.AuthKey K.AuthPub (Msg K M) K.Tag)
    (rs : List K.RP) (s : ModMem K M) (a : AuthState K M) :
    ((corruptRPList D rs s).runState (Auth.oracle auth)).run a =
      pure ((rs.map fun r => (r, a.keys (D.keyOf r)),
          rs.foldl Moderation.State.addCorrupted s),
        rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a) := by
  induction rs generalizing s a with
  | nil =>
    simp [corruptRPList, ProbOracleComp.runState_pure]
  | cons r rs ih =>
    simp only [corruptRPList, Moderation.reveal, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure, Auth.oracle, pure_bind, ih, List.map_cons, List.foldl_cons]
    simp only [StateT.run, Auth.corruptOracle, pure_bind, Auth.State.keys_corrupt]

/-! ### The unified three-layer oracle and game -/

namespace Config

section Joint

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]

/-- Run a single Moderation-layer query against `Auth.oracle cfg.auth`. -/
def runMod [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]
    (cfg : Config K N M) (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag)
    (s : ModMem K M) (a : AuthState K M) :
    ProbComp ((mq.Resp K.AuthKey × ModMem K M) × AuthState K M) :=
  (((Moderation.handler cfg.deploy mq).run s).runState (Auth.oracle cfg.auth)).run a

/-- Support of `runMod` coincides with `Moderation.Step`. -/
theorem mem_support_runMod_iff [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
    [DecidableEq K.Tag] {cfg : Config K N M}
    {mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag} {s s' : ModMem K M}
    {a a' : AuthState K M} {resp : mq.Resp K.AuthKey} :
    ((resp, s'), a') ∈ (ProbComp.eval (cfg.runMod mq s a)).support ↔
      Moderation.Step cfg.deploy cfg.auth mq s a resp s' a' := by
  rw [runMod, ProbOracleComp.eval_runState, Moderation.step_iff]
  rfl

/-- Issue (or replay from cache) a Credential update of refund `amt` for the recorded presentation
entry `e`. Repeated requests for the same `(presentation, amt)` return the cached update without
calling `act.update` (ignoring `byRP` on cache hits, matching `Moderation.Deployment.applyUpdate`).
Under `FIX_ONE_UPDATE`, a request for a different amount on an already updated presentation is
refused. When `FIX_ONE_UPDATE` is off, `act.update` is invoked again and the new update is
recorded, adding `amt.val` to `ledger.refunded` (so two distinct amounts `amt₁`, `amt₂` sum to
`amt₁ + amt₂`). -/
def applyCredUpdate [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.RP]
    [DecidableEq K.Tag] (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (st : JointState K N M) : ProbComp (Option (U16 × K.cred.Upd) × JointState K N M) :=
  let pr := e.presentation
  match findCachedIn st.updCache pr amt with
  | some upd => pure (some (amt, upd), st)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn st.mod pr = true then
      pure (none, st)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := st.cred.inst m
      do
        match ← cfg.act.update st.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, st)
        | some upd =>
          let u : Update K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { st with
            cred := { st.cred with inst := Function.update st.cred.inst m mst' }
            mod := st.mod.addUpdate u
            updCache := st.updCache ++ [(u, upd)] })

/-- Initialize the three-layer game for fixed Credential public parameters `pp`. -/
def jointInitAt [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] (cfg : Config K N M)
    (pp : K.cred.PP) : ProbComp (Pub K N M × JointState K N M) := do
  let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
  let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
  let (apub, authKeys) ← cfg.auth.keyGen
  let pub : Pub K N M := ⟨fun k => (akeys k).pk, pp, mpks, apub⟩
  let st : JointState K N M :=
    ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.State.init,
      Auth.State.init authKeys, [], [], ∅⟩
  pure (pub, st)

/-- Initialize the three-layer game by sampling `act.setup` and then all party keys. -/
def jointInit [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] (cfg : Config K N M) :
    ProbComp (Pub K N M × JointState K N M) :=
  cfg.act.setup >>= cfg.jointInitAt

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- The oracle procedures of the unified three-layer MOLE game. -/
def jointOracle (cfg : Config K N M) :
    (q : Query K N M) → StateT (JointState K N M) ProbComp q.Reply
  | .endorse q => fun st => do
    let (resp, omuf') ← IHAT.omufOracle cfg.ihat.scheme st.anchorKeys q st.omuf
    pure (resp, { st with omuf := omuf' })
  | .redeemIssue m req tok => fun st =>
    let pol := cfg.policy m st.anchorPKs
    match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m, req)) tok with
    | none => pure (none, st)
    | some enf =>
      if enf ∈ (st.endLedger m).spent then pure (none, st)
      else do
        let (oresp, mst') ←
          Credential.modOracle cfg.act st.actPP (.issue (cfg.credCtx m) (cfg.initBal m) req)
            (st.cred.inst m)
        let cred' := { st.cred with inst := Function.update st.cred.inst m mst' }
        match oresp with
        | none => pure (none, { st with cred := cred' })
        | some resp =>
          let r : IHAT.OmufRedemption (ihatTypes K.endorse) := ⟨tok, (cfg.bind.bind (m, req)).2⟩
          let el := st.endLedger m
          pure (some resp, { st with
            endLedger := Function.update st.endLedger m ⟨r :: el.accepted, enf :: el.spent⟩
            redemptions := ⟨m, req, tok, enf⟩ :: st.redemptions
            cred := cred' })
  | .challenge r spend maxTopUp => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.challenge r spend maxTopUp) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .spend origin p spendCtx pres immediate => fun st =>
    if cfg.SpendPreOk origin p then do
      let (ok, a₁) ←
        Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx st.auth
      if ok then
        let m := p.moderator
        let chal := cfg.spendChal origin p spendCtx
        let (ores, mst₁) ←
          Credential.modOracle cfg.act st.actPP (.spend (cfg.credCtx m) chal p.spend.val pres)
            (st.cred.inst m)
        let cred₁ := { st.cred with inst := Function.update st.cred.inst m mst₁ }
        match ores with
        | none => pure (none, { st with cred := cred₁, auth := a₁ })
        | some (nf, h) => do
          let (rt, a₂) ←
            Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩) a₁
          let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
          let pr : Presentation K M := ⟨origin, rcpt⟩
          let e : PresEntry K M := ⟨pr, h, pres⟩
          let st₁ : JointState K N M := { st with
            cred := cred₁
            mod := cfg.deploy.present st.mod pr false
            auth := a₂
            presTable := st.presTable ++ [e] }
          if immediate then do
            let (ou, st₂) ← cfg.applyCredUpdate e (cfg.deploy.defaultRefund p) false st₁
            pure (some (rcpt, ou.map Prod.snd), st₂)
          else pure (some (rcpt, none), st₁)
      else pure (none, { st with auth := a₁ })
    else pure (none, st)
  | .deliver r x => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.deliver r x) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .authorize r x amount => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.authorize r x amount) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .finalize x refund => fun st =>
    match findPresIn st.presTable x, refund with
    | none, _ => pure (none, st)
    | some e, none =>
      cfg.applyCredUpdate e (cfg.deploy.defaultRefund x.spent.params) false st
    | some e, some (amt, t) =>
      if Moderation.Deployment.CapOk amt x.spent.params then do
        let (ok, a₁) ←
          Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
            (.refund amt x) t st.auth
        if ok then cfg.applyCredUpdate e amt true { st with auth := a₁ }
        else pure (none, { st with auth := a₁ })
      else pure (none, st)
  | .corruptRP r => fun st => do
    let ((k, mod'), auth') ← cfg.runMod (.corrupt r) st.mod st.auth
    pure (k, { st with
      mod := mod'
      auth := auth'
      directCorruptRPs := insert r st.directCorruptRPs })
  | .forge r v => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.forge r v) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .corruptModerator m => fun st => do
    let sk := (st.cred.inst m).sk
    let ((ks, mod'), auth') ←
      ((corruptRPList cfg.deploy (cfg.rpsOf m) st.mod).runState (Auth.oracle cfg.auth)).run st.auth
    pure ((sk, ks), { st with
      cred := { st.cred with corrupted := insert m st.cred.corrupted }
      mod := mod'
      auth := auth' })

/-- The unified three-layer game at fixed Credential public parameters `pp`, with outcome
predicate `finish`. -/
def jointGameAt {β : Type} (cfg : Config K N M) (pp : K.cred.PP)
    (finish : β → JointState K N M → Bool) :
    OracleGame (Spec K N M) (JointState K N M) (Pub K N M) β where
  init := cfg.jointInitAt pp
  oracle := cfg.jointOracle
  finish := finish

/-- The unified three-layer game, with outcome predicate `finish`. -/
def jointGame {β : Type} (cfg : Config K N M) (finish : β → JointState K N M → Bool) :
    OracleGame (Spec K N M) (JointState K N M) (Pub K N M) β where
  init := cfg.jointInit
  oracle := cfg.jointOracle
  finish := finish

/-- Run an adversary against the unified three-layer game and evaluate `finish`. -/
def jointExp {β : Type} (cfg : Config K N M) (finish : β → JointState K N M → Bool)
    (A : Adversary K N M β) : Experiment :=
  (cfg.jointGame finish).run A

/-- Running `jointGame` samples `act.setup` and then runs `jointGameAt`. -/
theorem run_jointGame_eq_bind {β : Type} (cfg : Config K N M)
    (finish : β → JointState K N M → Bool) (A : Adversary K N M β) :
    (cfg.jointGame finish).run A =
      cfg.act.setup >>= fun pp => (cfg.jointGameAt pp finish).run A := by
  simp only [OracleGame.run, jointGame, jointGameAt, jointInit, bind_assoc]

/-- Corrupting Moderator `m` deterministically leaks `m`'s Credential secret key and the
authenticator key of every Relying Party whose key belongs to `m`. -/
theorem corruptModerator_leaks_all (cfg : Config K N M) (m : Fin M) (st : JointState K N M)
    {z : (K.cred.SK × List (K.RP × K.AuthKey)) × JointState K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointOracle (.corruptModerator m) st)).support) :
    z.1.1 = (st.cred.inst m).sk ∧
      ∀ r, cfg.deploy.moderatorOf (cfg.deploy.keyOf r) = m →
        (r, st.auth.keys (cfg.deploy.keyOf r)) ∈ z.1.2 := by
  simp only [jointOracle, runState_corruptRPList, pure_bind, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hz
  subst hz
  refine ⟨rfl, fun r hr => ?_⟩
  exact List.mem_map_of_mem ((cfg.mem_rpsOf m r).mpr hr)

end Joint

end Config

/-! ### Three-layer target-redemption binding game (`S3a`, `S3b`) -/

/-- A three-phase adversary against Endorsement binding inside the full three-layer game. After
`Config.jointInit` samples the live Anchor, Credential and authenticator keys, `choose` selects
the honest target `T` (so `T.policy` can equal `cfg.policy m pub.anchorPKs` and `T.intent.2` can be
a freshly sampled `cfg.act.issueReq` output) or returns `none` to abort, before the target Client's
per-Endorsement `nfKey` and opening are sampled. Next, `issue` may query every oracle of
`jointGame` (including `Query.endorse` on a live honest Anchor in `Fin N`, `corruptModerator` and
`corruptRP`) and returns retained state plus either a verified Anchor signature or `none` to abort
issuance (matching `Endorsement.Binder`, covering non-surjective and selectively aborting Anchor
keys). Finally, `run` receives the honest Client's target redemption `(nf, pf)` and continues
querying `jointGame`. -/
structure ComposedBinder {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    (cfg : Config K N M) (σ₀ σ₁ : Type) where
  /-- Stage 0: given the live deployment public keys, interact with `jointGame` and return retained
  state together with a chosen target redemption `T` (or `none` to abort). -/
  choose : Pub K N M →
    ProbOracleComp (Spec K N M)
      (σ₀ × Option (Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq))
  /-- Stage 1: given stage-0 state, the chosen target `T` and the target Client's blinded
  commitment `c`, interact with `jointGame` and return retained state plus either a verified
  Anchor signature under `T.policy.anchorSet[T.issuer]` or `none` to abort issuance. -/
  issue : σ₀ → (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq) →
    (c : K.endorse.Com) →
    ProbOracleComp (Spec K N M)
      (σ₁ × Option {s : K.endorse.Sig // cfg.ihat.cfg.mint.sig.verify
        (T.policy.anchorSet[T.issuer])
        (cfg.ihat.cfg.mint.tag c T.policy.issuanceContext) s = true})
  /-- Stage 2: given stage-1 state and the target Client's honest redemption nullifier and proof,
  continue interacting with `jointGame`. -/
  run : σ₁ → K.endorse.Nullifier → K.endorse.RedeemProof → ProbOracleComp (Spec K N M) Unit

/-- Snapshot produced by stage 0 (`Config.bindingPrep`) of `Config.bindingExp`, after `jointInit`
and `A.choose` have executed and before the target Client's `nfKey` and opening are sampled. -/
structure BindSnapshot {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    (cfg : Config K N M) (σ₀ : Type) where
  /-- Adversary state retained from stage 0. -/
  aux : σ₀
  /-- Chosen honest target redemption, or `none` if stage 0 aborted. -/
  target : Option (Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
  /-- Joint three-layer game state at the end of stage 0. -/
  state : JointState K N M

namespace Config

section Binding

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- Stage 0 of `Config.bindingExp`: sample the live three-layer deployment with `jointInit` and
run `A.choose` against `jointOracle` to produce a `BindSnapshot`. -/
def bindingPrep (cfg : Config K N M) {σ₀ σ₁ : Type} (A : ComposedBinder cfg σ₀ σ₁) :
    ProbComp (BindSnapshot cfg σ₀) := do
  let (pub, st₀) ← cfg.jointInit
  let ((aux₀, oT), st₁) ← ((A.choose pub).runState cfg.jointOracle).run st₀
  pure ⟨aux₀, oT, st₁⟩

/-- Stages 1 and 2 of the three-layer Endorsement binding experiment from a fixed post-stage-0
joint state `st₀`, retained adversary state `aux₀`, chosen target `T`, and projected field `field`
(`Prod.snd` for `S3a` request binding, `Prod.fst` for `S3b` Moderator binding). If `A.issue`
returns `none`, the experiment outputs `false`. Otherwise the adversary wins iff some
`Query.redeemIssue` recorded in the final `redemptions` list (including earlier stages, which only
strengthens the adversary) took place under a well-formed policy
`(cfg.policy rd.moderator st₂.anchorPKs).WellFormed` (matching `Endorsement.accepts`, since
`verifyRedeem` alone does not check `presentationLimit ≤ 65535`), matches the target's nullifier,
and differs on `field`. -/
def bindingExpAt (cfg : Config K N M) (st₀ : JointState K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (aux₀ : σ₀) (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) : Experiment := do
  let k ← cfg.ihat.cfg.nfKeyGen
  let r ← cfg.ihat.cfg.mint.com.openSample
  let ((aux₁, osig), st₁) ←
    ((A.issue aux₀ T (Endorsement.Target.commit cfg.ihat T k r)).runState cfg.jointOracle).run st₀
  match osig with
  | none => pure false
  | some sig =>
    let inp := Endorsement.Target.input cfg.ihat cfg.bind T k r sig.val sig.property
    let pf ← cfg.ihat.cfg.redeemSys.prove inp.val.1 inp.val.2
    let (_, st₂) ← ((A.run aux₁ inp.val.1.nf pf).runState cfg.jointOracle).run st₁
    pure (decide (∃ rd ∈ st₂.redemptions,
      (cfg.policy rd.moderator st₂.anchorPKs).WellFormed ∧
        rd.nf = inp.val.1.nf ∧ field T.intent ≠ field (rd.moderator, rd.req)))

/-- The three-layer Endorsement binding experiment for projected field `field` (`Prod.snd` for
`S3a` request binding, `Prod.fst` for `S3b` Moderator binding). Samples the live deployment and
runs `A.choose` via `bindingPrep` *before* sampling the target Client's `nfKey` and opening,
returning `false` if `A.choose` or `A.issue` aborts, and otherwise running `bindingExpAt` (which
checks `WellFormed` on the accepting Moderator's policy, matching `Endorsement.accepts`). -/
def bindingExp (cfg : Config K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) : Experiment := do
  let snap ← cfg.bindingPrep A
  match snap.target with
  | none => pure false
  | some T => cfg.bindingExpAt snap.state snap.aux T A field

end Binding

end Config

/-! ### Three-layer honest-Client revocation game (`S6`) -/

/-- The joint state of the honest-Client revocation game (`Config.revGame`). Each Moderator runs
`Credential.honestOracle` to serve honest Clients (whose Credentials may be leaked via
`RevQuery.reveal`) alongside the Moderation and authenticator state and a decoupled Endorsement
issuance oracle (`anchorKeys`, `omuf`, not read by `honestIssue`). -/
structure RevState (K : Carriers) (N M : ℕ) where
  /-- Key pairs of the `N` honest Anchors. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Log of successful honest Anchor Endorsement grants. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Shared public parameters of the Credential scheme. -/
  actPP : K.cred.PP
  /-- Multi-Moderator honest-Client Credential state (keys, clients, notes, accepted submissions
  and corrupted Moderators). -/
  honest : Credential.MultiState M (Credential.HonestState K.cred)
  /-- Moderation-layer memory of all honest Relying Parties and Moderators. -/
  mod : ModMem K M
  /-- Authenticator challenger state. -/
  auth : AuthState K M
  /-- Relying Parties directly corrupted by `RevQuery.corruptRP`. -/
  directCorruptRPs : Finset K.RP

/-- The queries of the three-layer honest-Client revocation game. -/
inductive RevQuery (K : Carriers) (N M : ℕ) where
  /-- Request an Endorsement grant from one of the `N` honest Anchors. -/
  | endorse (q : IHAT.OmufQuery (ihatTypes K.endorse) N)
  /-- Have a fresh honest Client obtain an initial Credential of balance `initBal m` at Moderator
  `m` (without requiring an Endorsement, strictly strengthening the adversary). -/
  | honestIssue (m : Fin M)
  /-- Ask Relying Party `r` for a spend challenge. -/
  | challenge (r : K.RP) (spend maxTopUp : U16)
  /-- Have honest Client `client` at `p.moderator` present for `(origin, p, spendCtx)` and settle
  atomically with adversary-chosen refund `refund.getD (defaultRefund p)` (for instance `some 0` to
  revoke, or `none` for a default update; this bypasses `authorize`/`finalize`). Returns
  `some (pres, some (rcpt, upd))` when `honestOracle` accepts and updates, `some (pres, none)` when
  `honestOracle` produces `pres` without an update (for example on a nullifier collision, exposing
  `pres` just as `Credential.honestOracle` does), and `none` otherwise. -/
  | honestSpend (origin : K.RP) (p : SpendParams K M) (spendCtx : K.Tag) (client : ℕ)
      (refund : Option U16)
  /-- Leak honest Client `client`'s current Credential at Moderator `m` (including a revoked
  balance-zero Credential). -/
  | reveal (m : Fin M) (client : ℕ)
  /-- Submit an arbitrary adversary-crafted Credential presentation `pres` to `p.moderator` under
  `(origin, p, spendCtx)`. If accepted, the Moderator issues a receipt (no update is returned). -/
  | submitSpend (origin : K.RP) (p : SpendParams K M) (spendCtx : K.Tag) (pres : K.cred.Pres)
  /-- Deliver receipt `x` to Relying Party `r` to open a session. -/
  | deliver (r : K.RP) (x : Receipt K M)
  /-- Have Relying Party `r` authorize refund `amount` for an undecided session on receipt `x`. -/
  | authorize (r : K.RP) (x : Receipt K M) (amount : U16)
  /-- Forward a Moderation-layer `finalize` request on receipt `x` (verifying `.refund` tags via
  `Auth.verifyOracle` and recording `mod.updates`), without invoking `act.update` (since
  `Credential.honestOracle` settles honest updates atomically inside `honestSpend`). -/
  | finalize (x : Receipt K M) (refund : Option (U16 × K.Tag))
  /-- Adaptively corrupt Relying Party `r`, leaking its authenticator key. -/
  | corruptRP (r : K.RP)
  /-- Have a corrupted Relying Party `r` authenticate an arbitrary message `v`. -/
  | forge (r : K.RP) (v : Msg K M)
  /-- Adaptively corrupt Moderator `m`, leaking its Credential secret key and the authenticator
  key of every Relying Party in `rpsOf m`. -/
  | corruptModerator (m : Fin M)

/-- The reply type of each query in the three-layer revocation game. -/
@[reducible] def RevQuery.Reply {K : Carriers} {N M : ℕ} : RevQuery K N M → Type
  | .endorse _ => Option (ihatTypes K.endorse).IssueResponse
  | .honestIssue _ => Option (K.cred.IssueReq × K.cred.IssueResp)
  | .challenge .. => SpendParams K M × K.Tag
  | .honestSpend .. => Option (K.cred.Pres × Option (Receipt K M × K.cred.Upd))
  | .reveal .. => Option K.cred.Cred
  | .submitSpend .. => Option (Receipt K M)
  | .deliver .. => Bool
  | .authorize .. => Option K.Tag
  | .finalize .. => Option U16
  | .corruptRP _ => K.AuthKey
  | .forge .. => Option K.Tag
  | .corruptModerator _ => K.cred.SK × List (K.RP × K.AuthKey)

/-- The oracle interface of the three-layer revocation game. -/
abbrev RevSpec (K : Carriers) (N M : ℕ) : RevQuery K N M → Type := RevQuery.Reply

/-- An adversary against the three-layer revocation game. -/
abbrev RevAdversary (K : Carriers) (N M : ℕ) (β : Type) : Type :=
  Pub K N M → ProbOracleComp (RevSpec K N M) β

namespace Config

section Rev

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf]

/-- Initialize the three-layer revocation game at fixed Credential public parameters `pp`. -/
def revInitAt (cfg : Config K N M) (pp : K.cred.PP) :
    ProbComp (Pub K N M × RevState K N M) := do
  let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
  let (mpks, honest) ←
    (Credential.multiGame M (Credential.honestGame cfg.act pp true) (·.sk)).init
  let (apub, authKeys) ← cfg.auth.keyGen
  let pub : Pub K N M := ⟨fun k => (akeys k).pk, pp, mpks, apub⟩
  let st : RevState K N M :=
    ⟨akeys, ⟨[]⟩, pp, honest, Moderation.State.init, Auth.State.init authKeys, ∅⟩
  pure (pub, st)

/-- Initialize the three-layer revocation game by sampling `act.setup` and all party keys. -/
def revInit (cfg : Config K N M) : ProbComp (Pub K N M × RevState K N M) :=
  cfg.act.setup >>= cfg.revInitAt

variable [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- The oracle procedures of the three-layer honest-Client revocation game. -/
def revOracle (cfg : Config K N M) (pnf : PublicNullifier cfg.act) :
    (q : RevQuery K N M) → StateT (RevState K N M) ProbComp q.Reply
  | .endorse q => fun st => do
    let (resp, omuf') ← IHAT.omufOracle cfg.ihat.scheme st.anchorKeys q st.omuf
    pure (resp, { st with omuf := omuf' })
  | .honestIssue m => fun st => do
    let (resp, hst') ←
      Credential.honestOracle cfg.act st.actPP (.issue (cfg.credCtx m) (cfg.initBal m))
        (st.honest.inst m)
    pure (resp, { st with
      honest := { st.honest with inst := Function.update st.honest.inst m hst' } })
  | .challenge r spend maxTopUp => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.challenge r spend maxTopUp) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .honestSpend origin p spendCtx i refund => fun st =>
    let amt := refund.getD (cfg.deploy.defaultRefund p)
    if cfg.SpendPreOk origin p ∧ Moderation.Deployment.CapOk amt p then do
      let (ok, a₁) ←
        Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx st.auth
      if ok then
        let m := p.moderator
        let chal := cfg.spendChal origin p spendCtx
        let (ores, hst₁) ←
          Credential.honestOracle cfg.act st.actPP (.present i chal p.spend.val amt.val)
            (st.honest.inst m)
        let honest₁ := { st.honest with inst := Function.update st.honest.inst m hst₁ }
        match ores with
        | some (pres, some upd) => do
          let nf := pnf.nfOf pres
          let (rt, a₂) ←
            Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩) a₁
          let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
          pure (some (pres, some (rcpt, upd)), { st with
            honest := honest₁
            mod := cfg.deploy.present st.mod ⟨origin, rcpt⟩ false
            auth := a₂ })
        | some (pres, none) =>
          pure (some (pres, none), { st with honest := honest₁, auth := a₁ })
        | none => pure (none, { st with honest := honest₁, auth := a₁ })
      else pure (none, { st with auth := a₁ })
    else pure (none, st)
  | .reveal m i => fun st => do
    let (resp, hst') ←
      Credential.honestOracle cfg.act st.actPP (.reveal i) (st.honest.inst m)
    pure (resp, { st with
      honest := { st.honest with inst := Function.update st.honest.inst m hst' } })
  | .submitSpend origin p spendCtx pres => fun st =>
    if cfg.SpendPreOk origin p then do
      let (ok, a₁) ←
        Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx st.auth
      if ok then
        let m := p.moderator
        let chal := cfg.spendChal origin p spendCtx
        let (acc, hst₁) ←
          Credential.honestOracle cfg.act st.actPP
            (.submit (cfg.credCtx m) chal p.spend.val pres) (st.honest.inst m)
        let honest₁ := { st.honest with inst := Function.update st.honest.inst m hst₁ }
        if acc then do
          let nf := pnf.nfOf pres
          let (rt, a₂) ←
            Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩) a₁
          let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
          pure (some rcpt, { st with
            honest := honest₁
            mod := cfg.deploy.present st.mod ⟨origin, rcpt⟩ false
            auth := a₂ })
        else pure (none, { st with honest := honest₁, auth := a₁ })
      else pure (none, { st with auth := a₁ })
    else pure (none, st)
  | .deliver r x => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.deliver r x) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .authorize r x amount => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.authorize r x amount) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .finalize x refund => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.finalize x refund) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .corruptRP r => fun st => do
    let ((k, mod'), auth') ← cfg.runMod (.corrupt r) st.mod st.auth
    pure (k, { st with
      mod := mod'
      auth := auth'
      directCorruptRPs := insert r st.directCorruptRPs })
  | .forge r v => fun st => do
    let ((resp, mod'), auth') ← cfg.runMod (.forge r v) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .corruptModerator m => fun st => do
    let sk := (st.honest.inst m).sk
    let ((ks, mod'), auth') ←
      ((corruptRPList cfg.deploy (cfg.rpsOf m) st.mod).runState (Auth.oracle cfg.auth)).run st.auth
    pure ((sk, ks), { st with
      honest := { st.honest with corrupted := insert m st.honest.corrupted }
      mod := mod'
      auth := auth' })

/-- The three-layer revocation game at fixed Credential public parameters `pp`. -/
def revGameAt {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (pp : K.cred.PP)
    (finish : β → RevState K N M → Bool) :
    OracleGame (RevSpec K N M) (RevState K N M) (Pub K N M) β where
  init := cfg.revInitAt pp
  oracle := cfg.revOracle pnf
  finish := finish

/-- The three-layer honest-Client revocation game. -/
def revGame {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (finish : β → RevState K N M → Bool) :
    OracleGame (RevSpec K N M) (RevState K N M) (Pub K N M) β where
  init := cfg.revInit
  oracle := cfg.revOracle pnf
  finish := finish

/-- Run an adversary against the three-layer revocation game and evaluate `finish`. -/
def revExp {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (finish : β → RevState K N M → Bool) (A : RevAdversary K N M β) : Experiment :=
  (cfg.revGame pnf finish).run A

/-- Running `revGame` samples `act.setup` and then runs `revGameAt`. -/
theorem run_revGame_eq_bind {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (finish : β → RevState K N M → Bool) (A : RevAdversary K N M β) :
    (cfg.revGame pnf finish).run A =
      cfg.act.setup >>= fun pp => (cfg.revGameAt pnf pp finish).run A := by
  simp only [OracleGame.run, revGame, revGameAt, revInit, bind_assoc]

end Rev

end Config

end MoleSpec.Composed
