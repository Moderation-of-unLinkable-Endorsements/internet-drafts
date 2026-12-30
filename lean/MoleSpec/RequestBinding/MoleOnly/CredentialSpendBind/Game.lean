module

public import MoleSpec.RequestBinding.MoleOnly.Rfc9421
public import MoleSpec.Credential.Discharge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# MOLE-only Credential spend request signing: game and reductions

This module formalizes MOLE-only HTTP request signing with a Credential spend (VOLE-ACT,
`{#spending}`), where a **single** Credential spend proof both signs an HTTP request and proves
quota (established across separate theorems over the same game and proof; see below). Given a spend
context `sctx` and an HTTP request `(req, params)` passing `VerifyPolicy`, the Client computes the
canonical RFC 9421 Section 2.5 `SignatureBase` `sb` and sets the spend proof's challenge to
`challenge_digest = spendDigest sctx sb` (a 32-octet `ChallengeDigest` in `WireSpendReqBinding`,
matching VOLE-ACT `{#spending}`; no concrete length-prefixed framing or domain-separation tag is
fixed here, so cross-protocol replay is out of scope). Throughout, `Origin` models a canonicalized
`host[:port]` under a fixed `https` scheme (see `Rfc9421`), and `;body` transport is a
candidate/prototype framing rather than a standardized RFC 9421 parameter.

`spendSignGame` splits honest signing (`spendSign`, which emits the spend proof without touching
the nullifier store so a network adversary can intercept it) from verification and acceptance
(`submit`), alongside atomic honest `present` (sign, verify, refund, and finalize for update and
revocation chains), `issue`, `rawIssue`, `refund`, `finalize`, and adaptive `corruptClient`.
It is parameterized by `SpendSignMode`:

* `SpendSignMode.full`: all eight oracles are enabled. `S4` (quota conservation, including `U16`
  and binary `Standing`), `H2` (unissued-context unforgeability), `S5` (single-use nullifiers),
  and the abstract `moleOnly_act_reqBind` reduction (to `actBindAdv` plus two `digestCollAdv` terms,
  for `pairDigest` and `bodyHash`) hold in both `.full` and `.honest`.
* `SpendSignMode.honest`: disables `rawIssue`, `refund`, and `finalize` (matching
  `Credential.honestGame`), while keeping `issue`, `spendSign`, `present`, `submit`, and adaptive
  `corruptClient` (on `.live` slots). Both `S6` (revocation and honest coverage) and the VOLE-ACT
  primitive discharge of `actBindAdv` (in `CredentialSpendBind.Discharge`) require `.honest`.
  Because `finalize` is disabled, `spendSign` is **terminal per slot** in `.honest`: calling
  `spendSign i` permanently traps slot `i` in `.pending ctx ps`, stranding its change `bal - s` and
  leaving `submit`'s returned handle `sh` unusable. Thus `.honest` models arbitrary atomic
  (non-interceptable) `present` chains followed by at most one interceptable `spendSign` per issued
  Credential, not interleaved `spendSign → submit → refund → finalize → spendSign` chains.
  Disabling `rawIssue` is necessary for `UnrevealedHonestNf`-based binding in VOLE-ACT: because a
  Client chooses its own nullifier `nf` directly in `Com`, an adversary with `rawIssue` can observe
  an in-flight honest `nf`, mint a separate Credential carrying the same `nf` (even with
  `c = 0, s = 0` in `voleAct`, without positive quota, while `Ledger.Conserved ctx` still holds),
  and sign a different request under `nf` (see `rawIssue_shadows_spend_nf_eq_one`). Note that
  `corruptClient` + `submit` + `refund` is a second (unmechanized) shadowing vector via an
  attacker-chosen `nf' := nf` inside `com'`; by contrast, disabling `refund` and `finalize` on
  unmodified honest `spendSign` outputs is a modeling restriction, not separately shown necessary.

## Main definitions

* `SpendReqBinding`, `WireSpendReqBinding`, `PublicNullifier`, `voleActPublicNullifier`.
* `SpendSignMode`, `SpendSignQuery`, `SpendSignState`, `spendSignOracle`, `spendSignGame`,
  `spendSignExperiment`, `multiSpendSignExperiment`, `spendSignWireGame`.
* `UnrevealedHonestNf`, `SpendChangedAt`, `SpendChanged`, `actBindAdv`, `FieldTransplanted`,
  `SignedTransplanted`, `spendDigestCollFinder`, `spendBodyCollFinder`.
* `BinSpendQuery`, `binSpendSignGame`, `SpendPrivQuery`, `spendPrivAdv`,
  `SpendPrivDistinctQuery`, `spendPrivDistinctAdv`.

## Main results

* **Single-use (`S5`):** `spendSignGame_inv`, `spend_failedVerify_preserves_nullifiers`,
  `moleOnly_act_S5`, `moleOnly_act_S5_multi` (probability `0`, all modes).
* **Quota conservation (`S4`) and unissued-context unforgeability (`H2`):** `moleOnly_act_S4`,
  `moleOnly_act_S4_u16`, `moleOnly_act_S4_multi`, `moleOnly_act_S4_binary`, `moleOnly_act_H2`,
  `moleOnly_act_H2_multi` (all modes), plus VOLE-ACT discharges `moleOnly_act_S4_voleAct`,
  `moleOnly_act_S4_voleAct_ksOne`, `moleOnly_act_S4_voleAct_u16`, `moleOnly_act_S4_binary_voleAct`,
  and `moleOnly_act_H2_voleAct` (no `H2` `_ksOne`/`_u16` or `_multi_voleAct` wrappers) and explicit
  `IsQueryBounded` / proof-count bounds.
  Note: `MoleSpec.Credential.Security` names the `H2` advantage `actForgeAdv` (for
  `issuedCount ctx = 0 ∧ HasAccepted ctx`) and reserves `actHonestZeroForgeAdv` for `S6`.
* **Revocation (`S6`):** `moleOnly_act_S6`, `moleOnly_act_S6_cover`, `moleOnly_act_S6_all`,
  `moleOnly_act_S6_multi` (`.honest`), `revoked_client_cannot_spendSign` (all modes, `1 ≤ s`), plus
  VOLE-ACT discharges `moleOnly_act_S6_voleAct`, `moleOnly_act_S6_voleAct_ksOne`,
  `moleOnly_act_S6_voleAct_u16`, and `moleOnly_act_S6_all_voleAct`.
* **Request binding:** `moleOnly_act_reqBind_sigBase`, `moleOnly_act_reqBind_spendCtx`,
  `moleOnly_act_reqBind_origin`, `moleOnly_act_reqBind_covered`, `moleOnly_act_carrier_bind`,
  `moleOnly_act_reqBind_amount`, `moleOnly_act_reqBind_body`, `moleOnly_act_reqBind_body_strict`,
  `moleOnly_act_reqBind` (covering `req`, `sctx`, `sb`, and spend amount `s`),
  `moleOnly_act_reqBind_of_bodyHash_inj`, `moleOnly_act_reqBind_multi`,
  `moleOnly_act_reqBind_keyed` (`sigBase`-only, unkeyed `bodyHash`, `collisionGameFor` only,
  undischarged `SpendChanged`), `moleOnly_act_reqBind_wire`.
* **Unlinkability:** `moleOnly_act_unlink` (both `PairRule.joint` and `PairRule.retire`, shared
  request per pair, wrapping `Credential.pCredExperiment`), `_two_mul_of_class`, `_two_mul`,
  `_voleAct`, `_voleAct_hiding`, `_voleAct_u16`, plus `moleOnly_act_unlink_distinct` (two distinct
  HTTP requests per pair under `PairRule.retire`) and `moleOnly_act_unlink_distinct_voleAct`.

## Scope boundaries

* **Co-located verification and unauthenticated `sctx`:** `submit` checks `S.verify` against
  `spendDigest sctx sb` and atomically updates the Moderator's `Ledger`; separate RP-to-Moderator
  receipt forwarding is not modeled. Moreover, `submit` accepts an arbitrary adversary-chosen
  `sctx` with no freshness check or binding to `s`, `max_top_up`, `moderator_url`, or `req.origin`.
* **Separate theorems, `.full` quota scope, and `s = 0`:** the five properties are separate
  theorems, not a single joint bound (`S4`/`H2`/`S6` VOLE-ACT discharges take `extSetup`, whereas
  `moleOnly_act_reqBind_voleAct*` take joint-CRS `seSetup`, and unlinkability is a separate
  malicious-Moderator game). There is no `.full`-mode per-client quota-theft bound: `S4` is
  aggregate per-context (including uncorrupted honest balances), and no theorem bounds
  unsigned-request spending by the attacker's own `rawIssue`/corrupted budget. Zero-credit spends
  (`s = 0`) are permitted, so a balance-`0` Client can still sign `s = 0` requests or be
  replenished via `present` with `s = 0, r > 0`.
* **Unbound `com'`/`π`, fresh nullifiers, and final-state predicates:** `SpendChangedAt` checks
  only `B.spendDigest` and `s`, not the change commitment `com'` or proof `π`; swapping `com'` for
  an attacker-owned commitment while keeping `(nf, s, sctx, req, params)` steals the honest
  Client's change and refund without violating `S4`, `S5`, `S6`, or `FieldTransplanted`.
  Fresh-nullifier and cross-`ctx` transplants are excluded by `UnrevealedHonestNf` (delegated to
  `moleOnly_act_S6_cover` in `.honest`). `UnrevealedHonestNf`, `SpendChangedAt`,
  `FieldTransplanted`, `SpendsRevoked`, and `Covered` are evaluated on the final `notes`,
  `revealed`, and `signed` logs. A `(ctx, nf)` shared with a revealed or honestly matching
  Credential does not count as a win, avoiding a `q² / |Nf|` birthday term.
* **Single shared `VerifyPolicy`:** `spendSign`, `present`, and `submit` all share one fixed `pol`
  (unlike `EndorsementBind`, which applies `pol.withOrigin` per submission). Setting
  `expectedOrigin = some _`, `expectedCarrier = some _`, `expectedAlg`/`expectedKeyId`/
  `expectedTag`, or static `now = some t` restricts honest signers as well, so cross-origin and
  cross-carrier transplant are non-trivial only when `expectedOrigin = none` and
  `expectedCarrier = none` (where `submit` does not pin `req.origin` or `carrier`), and honest
  signers cannot sign under a weaker policy than `submit` (note `FullyCovered`, `ContentDigestOk`,
  and `StrictBodyBound` on `e.req` are genuinely needed by the corresponding binding theorems).
* **Client corruption timing:** `corruptClient i` and `present i` act **only** on currently `.live`
  slots (never `.pending`, and `corruptClient` never leaks `ps`). Calling `spendSign i` moves slot
  `i` to `.pending` (erasing the spent `Cred`); `finalize` runs **only** in `.full`, so in `.honest`
  a `spendSign`-ed slot stays `.pending` permanently.
* **Unlinkability scope:** `moleOnly_act_unlink` inherits `Credential.pCredAdv`'s honest `pp`,
  no-`reveal`, sequential single-pending-pair, and shared-`(pk, ctx, s, chal)` assumptions, with
  `PairRule.joint` a game-level admissibility restriction. `moleOnly_act_unlink_distinct` lifts the
  shared-`chal` restriction to two distinct requests when paired presentations retire; it is
  defined through `distinctPairRed` and gates on `ShadowClient`, which can desync from
  `RealState.clients` for abstract `ActPrivScheme`s whose `finalizeUpdate` does not enforce
  `balance = rem + refundOf v < 2 ^ w` (no direct `RealState` equivalence lemma is mechanized).
  Neither theorem covers two Clients signing *distinct* HTTP requests (even distinct `nonce` or
  `created`) on *continuing* Credential update chains (`PairRule.joint`).
* **Inherited VOLE-ACT draft divergences and framing:** `voleAct` inherits the five divergences
  from `draft-authors-mole-vole-act.md` documented in `MoleSpec.Credential.VoleAct` (salted
  proof-free `is_init` vs. `IssueRelation`, unmodeled `Tag` hash and inert `V.Salt`, `T_init = 0`
  permitted vs. rejected in `{#issuance}`, `finalizeUpdate` overflow-check timing, and `spendRel`
  ignoring `st.chal`), plus the `PKDigest(P)` and CRS-vs-ROM notes in
  `MoleSpec.Credential.Prims`. `SpendReqBinding` and `WireSpendReqBinding` specify no concrete
  length-prefixed framing or domain-separation tag separating HTTP-bound spends from non-HTTP
  VOLE-ACT spends; cross-protocol replay is not modeled.
* **No running-time bounds:** reductions are bounded in oracle queries and extracted-proof counts.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open MoleSpec.Credential
open scoped NNReal

/-! ### Binding configuration and public nullifier parsing -/

/-- Hash functions binding a spend context and an HTTP request to a MOLE-only Credential spend:
`spendDigest` computes `challenge_digest = H(spend_context, sigBase req)` and `bodyHash` computes
RFC 9530 `Content-Digest` values. Neither function is assumed injective. No concrete
length-prefixed framing or domain-separation tag is prescribed here, so cross-protocol replay
against non-HTTP VOLE-ACT spends is outside the model. -/
structure SpendReqBinding (SCtx Origin D Chal : Type) where
  /-- Challenge-digest derivation `(spend_context, SignatureBase) ↦ challenge_digest`. -/
  spendDigest : SCtx → SignatureBase Origin D → Chal
  /-- Body-digest function for RFC 9530 `Content-Digest`. -/
  bodyHash : OctetString → D

namespace SpendReqBinding

/-- Uncurried `spendDigest` over `SCtx × SignatureBase Origin D`, used as the target of
`digestCollAdv`. -/
def pairDigest {SCtx Origin D Chal : Type} (B : SpendReqBinding SCtx Origin D Chal) :
    SCtx × SignatureBase Origin D → Chal :=
  fun p => B.spendDigest p.1 p.2

/-- Instantiate a `SpendReqBinding` from `HashCR` families at a public parameter `d`. -/
def ofHashCR {Param SCtx Origin D Chal : Type}
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) Chal)
    (hBody : HashCR Param OctetString D) (d : Param) :
    SpendReqBinding SCtx Origin D Chal where
  spendDigest sctx sb := hChal.eval d (sctx, sb)
  bodyHash := hBody.eval d

/-- `pairDigest` of `ofHashCR` is `hChal.eval d`. -/
@[simp] theorem pairDigest_ofHashCR {Param SCtx Origin D Chal : Type}
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) Chal)
    (hBody : HashCR Param OctetString D) (d : Param) :
    (ofHashCR hChal hBody d).pairDigest = hChal.eval d := rfl

/-- `bodyHash` of `ofHashCR` is `hBody.eval d`. -/
@[simp] theorem bodyHash_ofHashCR {Param SCtx Origin D Chal : Type}
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) Chal)
    (hBody : HashCR Param OctetString D) (d : Param) :
    (ofHashCR hChal hBody d).bodyHash = hBody.eval d := rfl

end SpendReqBinding

/-- Wire-sized `SpendReqBinding` fixing both `challenge_digest` and `Content-Digest` (`D`) to
32-octet `ChallengeDigest` values (VOLE-ACT `{#spending}`; this excludes 64-octet SHA-512 RFC 9530
digests and specifies no concrete domain-separation tag or framing). -/
abbrev WireSpendReqBinding (SCtx Origin : Type) : Type :=
  SpendReqBinding SCtx Origin ChallengeDigest ChallengeDigest

/-- A Credential scheme has a publicly readable nullifier when every accepted presentation reveals
the nullifier parsed directly from its wire representation `T.Pres` (without `sk`). -/
structure PublicNullifier {w : ℕ} {T : ActTypes} (S : ActScheme w T) where
  /-- Read the purported nullifier from a wire presentation. -/
  parseNf : T.Pres → T.Nf
  /-- Every accepted presentation verifies to the parsed nullifier. -/
  verify_nf : ∀ pp sk ctx chal pres nf s,
    S.verify pp sk ctx chal pres = some (nf, s) → nf = parseNf pres

/-- VOLE-ACT carries the nullifier as the first component of `VPres`. -/
def voleActPublicNullifier {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com]
    [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    (w : ℕ) (b : Credential.Binding) (P : VoleActPrims w V) :
    PublicNullifier (voleAct w b P).toActScheme where
  parseNf pres := pres.1
  verify_nf _ _ _ _ _ _ _ h := by
    simp only [voleAct] at h
    split_ifs at h
    exact (Prod.mk.inj (Option.some.inj h)).1.symm

/-! ### The `spendSignGame` oracle game -/

/-- Oracle-access mode of `spendSignGame`. -/
inductive SpendSignMode where
  /-- Full interface including `rawIssue`, `refund`, and `finalize`. -/
  | full
  /-- Honest-issuance interface matching `Credential.honestGame`: disables `rawIssue`, `refund`,
  and `finalize`, while keeping `issue`, `spendSign`, `present`, `submit`, and `corruptClient`. -/
  | honest
  deriving DecidableEq, Repr

/-- Local state of one honest Client slot in `spendSignGame`. -/
inductive SpendClientSlot (T : ActTypes) where
  /-- No active Credential (failed issuance/spend or consumed). -/
  | empty
  /-- Holding a live Credential with unique creation identifier `id` in context `ctx`. -/
  | live (id : ℕ) (ctx : T.Ctx) (cred : T.Cred)
  /-- Waiting for an update after `spendSign` (the spent `Cred` is no longer held). -/
  | pending (ctx : T.Ctx) (ps : T.PresState)

/-- An honest Credential recorded by `spendSignGame`, tagged with its unique creation `id`. -/
structure TrackedNote (T : ActTypes) where
  /-- Unique creation identifier assigned at commitment creation. -/
  id : ℕ
  /-- Credential context. -/
  ctx : T.Ctx
  /-- Nullifier of the Credential. -/
  nf : T.Nf
  /-- Numeric balance of the Credential. -/
  bal : ℕ

/-- Forget the creation identifier of a `TrackedNote` to obtain a `Credential.Note`. -/
def TrackedNote.toNote {T : ActTypes} (n : TrackedNote T) : Note T :=
  ⟨n.ctx, n.nf, n.bal⟩

/-- Record of one honest request-signing spend produced by `spendSign` or `present`. -/
structure SignedSpend (T : ActTypes) (SCtx Origin D : Type) where
  /-- Creation identifier of the Credential that signed the request. -/
  id : ℕ
  /-- Credential context. -/
  ctx : T.Ctx
  /-- Nullifier of the signing Credential (`S.nullifier cred`). -/
  nf : T.Nf
  /-- Spend amount. -/
  s : ℕ
  /-- Spend context passed into `spendDigest`. -/
  sctx : SCtx
  /-- Signed (inner) HTTP request. -/
  req : HttpRequest Origin D
  /-- RFC 9421 signature parameters. -/
  params : SignatureParams
  /-- Canonical signature base of `(req, params)`. -/
  sb : SignatureBase Origin D
  /-- Emitted spend presentation. -/
  pres : T.Pres

/-- Record of one request-signed spend accepted by the verifier/Moderator ledger. -/
structure AcceptedSpend (T : ActTypes) (SCtx Origin D : Type) where
  /-- Credential context. -/
  ctx : T.Ctx
  /-- Verified nullifier recorded in `ledger.seen`. -/
  nf : T.Nf
  /-- Verified spend amount. -/
  s : ℕ
  /-- Spend context verified against. -/
  sctx : SCtx
  /-- Accepted (inner) HTTP request. -/
  req : HttpRequest Origin D
  /-- RFC 9421 signature parameters. -/
  params : SignatureParams
  /-- Canonical signature base of `(req, params)`. -/
  sb : SignatureBase Origin D
  /-- Accepted spend presentation. -/
  pres : T.Pres
  /-- `true` if accepted via `submit`, `false` if accepted via atomic honest `present`. -/
  fromSubmit : Bool

/-- Queries of `spendSignGame`. -/
inductive SpendSignQuery (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) where
  /-- Create a new honest Client holding a Credential of balance `c` in context `ctx`. -/
  | issue (ctx : T.Ctx) (c : Balance w)
  /-- Raw Moderator issuance on an adversary-chosen `IssueReq` (disabled in `.honest`). -/
  | rawIssue (ctx : T.Ctx) (c : Balance w) (ireq : T.IssueReq)
  /-- Have honest Client `i` sign `(sctx, req, params)` by spending `s` credits, returning the
  presentation **without** inserting its nullifier into the ledger (allowing interception). -/
  | spendSign (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s : ℕ)
  /-- Atomic honest sign, verify, accept, refund `r`, and finalize for Client `i` (gated on
  `Balance.update s r`), supporting arbitrary-length update and revocation chains. -/
  | present (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
      (s r : ℕ)
  /-- Submit a candidate `(req, params, pres)` for verification and atomic nullifier recording. -/
  | submit (ctx : T.Ctx) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
      (s : ℕ) (pres : T.Pres)
  /-- Issue a replacement update with refund `r` for `submit` handle `sh` (disabled in `.honest`).
  -/
  | refund (sh : ℕ) (r : ℕ)
  /-- Deliver an update `u` to a `.pending` honest Client `i` (disabled in `.honest`). -/
  | finalize (i : ℕ) (u : T.Upd)
  /-- Adaptively corrupt a `.live` honest Client `i`, revealing its `Cred` and marking its `id`. -/
  | corruptClient (i : ℕ)

/-- Reply type of `SpendSignQuery`. -/
abbrev SpendSignQuery.Reply {w : ℕ} {T : ActTypes} {SCtx Origin D : Type} :
    SpendSignQuery w T SCtx Origin D → Type
  | .issue .. => Option (T.IssueReq × T.IssueResp)
  | .rawIssue .. => Option T.IssueResp
  | .spendSign .. => Option T.Pres
  | .present .. => Option (T.Pres × Option T.Upd)
  | .submit .. => Option (T.Nf × ℕ)
  | .refund .. => Option T.Upd
  | .finalize .. => Bool
  | .corruptClient .. => Option T.Cred

/-- Challenger state of `spendSignGame`. -/
structure SpendSignState (T : ActTypes) (SCtx Origin D : Type) where
  /-- Moderator's public key. -/
  pk : T.PK
  /-- Moderator's secret key. -/
  sk : T.SK
  /-- Moderator's quota and nullifier ledger. -/
  ledger : Ledger T
  /-- Mapping from `submit`-returned handles to indices in `ledger.pending`. -/
  subHandles : List ℕ
  /-- Honest Client slots, in order of `issue`. -/
  clients : List (SpendClientSlot T)
  /-- Every Credential ever held by an honest Client, newest first. -/
  notes : List (TrackedNote T)
  /-- Monotonic counter of honest commitment-creation identifiers. -/
  nextId : ℕ
  /-- Creation identifiers of Credentials leaked via `corruptClient`. -/
  revealed : Finset ℕ
  /-- All honest spend-signed requests emitted by `spendSign` or `present`, newest first. -/
  signed : List (SignedSpend T SCtx Origin D)
  /-- All spend-signed requests accepted by `present` or `submit`, newest first. -/
  accepted : List (AcceptedSpend T SCtx Origin D)

/-- Initial `SpendSignState` for a fresh Moderator key pair. -/
def SpendSignState.empty {T : ActTypes} {SCtx Origin D : Type} (pk : T.PK) (sk : T.SK) :
    SpendSignState T SCtx Origin D :=
  ⟨pk, sk, Ledger.empty, [], [], [], 0, ∅, [], []⟩

/-- Plain `Credential.Note` list of a `SpendSignState`. -/
def SpendSignState.plainNotes {T : ActTypes} {SCtx Origin D : Type}
    (st : SpendSignState T SCtx Origin D) : List (Note T) :=
  st.notes.map TrackedNote.toNote

/-- Accepted entries originating from `submit`, projected to `(ctx, nf, s)`. -/
def SpendSignState.submittedAccepted {T : ActTypes} {SCtx Origin D : Type}
    (st : SpendSignState T SCtx Origin D) : List (T.Ctx × T.Nf × ℕ) :=
  (st.accepted.filter AcceptedSpend.fromSubmit).map fun a => (a.ctx, a.nf, a.s)

/-- Total spend value across `st.accepted` in credential context `ctx`. -/
def SpendSignState.acceptedSpendSum {T : ActTypes} {SCtx Origin D : Type} [DecidableEq T.Ctx]
    (st : SpendSignState T SCtx Origin D) (ctx : T.Ctx) : ℕ :=
  (st.accepted.map fun a => if a.ctx = ctx then a.s else 0).sum

/-- Single-Moderator adversary in `spendSignGame`. -/
abbrev SpendSignAdversary (w : ℕ) (T : ActTypes) (SCtx Origin D Out : Type) : Type :=
  T.PP → T.PK → ProbOracleComp
    (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out

/-- `n`-Moderator adversary with adaptive Moderator corruption around `spendSignGame`. -/
abbrev MultiSpendSignAdversary (w : ℕ) (T : ActTypes) (SCtx Origin D Out : Type) (n : ℕ) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n)
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.SK)
    (Fin n × Out)

section Game

variable {w : ℕ} {T : ActTypes} {SCtx Origin D : Type}
  [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D]

/-- Oracle handler for `spendSignGame`. A request is accepted in `submit` iff it passes
`pol.checkReq`, `S.verify` accepts `pres` against `B.spendDigest sctx sb` with the requested spend
`s`, and `(ctx, nf)` is fresh in `ledger.seen` (`present` additionally requires a `.live` slot,
`((S.balance cred).update s r).isSome`, and `S.present` returning `some _`). One shared `pol` gates
`spendSign`, `present`, and `submit` alike; `submit` takes an unauthenticated adversary-chosen
`sctx`; and in `mode = .honest`, `rawIssue`, `refund`, and `finalize` return `none`, making
`spendSign` terminal per slot (leaving the slot in `.pending` and `submit`'s handle unusable). -/
def spendSignOracle (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP) :
    (q : SpendSignQuery w T SCtx Origin D) →
      StateT (SpendSignState T SCtx Origin D) ProbComp q.Reply
  | .issue ctx c => fun st => do
    let id := st.nextId
    let st := { st with nextId := id + 1 }
    let (ist, ireq) ← S.issueReq pp st.pk ctx c
    match ← S.issue pp st.sk ctx c ireq with
    | none => pure (none, st)
    | some resp =>
      let st := { st with ledger := st.ledger.grant ctx c.val }
      match S.finalizeIssue pp st.pk ctx c ist resp with
      | none => pure (some (ireq, resp), { st with clients := st.clients ++ [.empty] })
      | some cred =>
        pure (some (ireq, resp), { st with
          clients := st.clients ++ [.live id ctx cred]
          notes := ⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ :: st.notes })
  | .rawIssue ctx c ireq => fun st =>
    match mode with
    | .honest => pure (none, st)
    | .full => do
      match ← S.issue pp st.sk ctx c ireq with
      | none => pure (none, st)
      | some resp => pure (some resp, { st with ledger := st.ledger.grant ctx c.val })
  | .spendSign i sctx req params s => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if s ≤ (S.balance cred).val then do
          let chal := B.spendDigest sctx sb
          match ← S.present pp st.pk ctx chal cred s with
          | none => pure (none, { st with clients := st.clients.set i .empty })
          | some (ps, pres) =>
            pure (some pres, { st with
              clients := st.clients.set i (.pending ctx ps)
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed })
        else pure (none, st)
      | _ => pure (none, st)
  | .present i sctx req params s r => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if ((S.balance cred).update s r).isSome then do
          let id' := st.nextId
          let st := { st with clients := st.clients.set i .empty, nextId := id' + 1 }
          let chal := B.spendDigest sctx sb
          match ← S.present pp st.pk ctx chal cred s with
          | none => pure (none, st)
          | some (ps, pres) =>
            let st := { st with
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed }
            match S.verify pp st.sk ctx chal pres with
            | none => pure (some (pres, none), st)
            | some (nf, s') =>
              if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then do
                let h := st.ledger.pending.length
                let st := { st with
                  ledger := st.ledger.accept ctx nf s pres
                  accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, false⟩ :: st.accepted }
                match ← S.update pp st.sk ctx pres r with
                | none => pure (some (pres, none), st)
                | some u =>
                  let st := { st with ledger := st.ledger.refund h ctx r }
                  match S.finalizeUpdate pp st.pk ctx ps u with
                  | none => pure (some (pres, some u), st)
                  | some cred' =>
                    pure (some (pres, some u), { st with
                      clients := st.clients.set i (.live id' ctx cred')
                      notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes })
              else pure (some (pres, none), st)
        else pure (none, st)
      | _ => pure (none, st)
  | .submit ctx sctx req params s pres => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      let chal := B.spendDigest sctx sb
      match S.verify pp st.sk ctx chal pres with
      | none => pure (none, st)
      | some (nf, s') =>
        if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then
          let h := st.ledger.pending.length
          let sh := st.subHandles.length
          pure (some (nf, sh), { st with
            ledger := st.ledger.accept ctx nf s pres
            subHandles := st.subHandles ++ [h]
            accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, true⟩ :: st.accepted })
        else pure (none, st)
  | .refund sh r => fun st =>
    match mode with
    | .honest => pure (none, st)
    | .full =>
      match st.subHandles[sh]? with
      | none => pure (none, st)
      | some h =>
        match st.ledger.pending[h]? with
        | some (some (ctx, pres)) => do
          match ← S.update pp st.sk ctx pres r with
          | none => pure (none, st)
          | some u => pure (some u, { st with ledger := st.ledger.refund h ctx r })
        | _ => pure (none, st)
  | .finalize i u => fun st =>
    match mode with
    | .honest => pure (false, st)
    | .full =>
      match st.clients[i]? with
      | some (.pending ctx ps) =>
        let id' := st.nextId
        match S.finalizeUpdate pp st.pk ctx ps u with
        | none => pure (false, { st with clients := st.clients.set i .empty })
        | some cred' =>
          pure (true, { st with
            clients := st.clients.set i (.live id' ctx cred')
            notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes
            nextId := id' + 1 })
      | _ => pure (false, st)
  | .corruptClient i => fun st =>
    match st.clients[i]? with
    | some (.live id _ cred) =>
      pure (some cred, { st with revealed := insert id st.revealed })
    | _ => pure (none, st)

/-- **The MOLE-only Credential spend request-signing game** at one Moderator for fixed `pp`. -/
def spendSignGame {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP)
    (finish : Out → SpendSignState T SCtx Origin D → Bool) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (SpendSignState T SCtx Origin D) T.PK Out where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, SpendSignState.empty pk sk)
  oracle := spendSignOracle S B pol mode pp
  finish := finish

/-- Run `spendSignGame` after sampling honest public parameters from `S.setup`. -/
def spendSignExperiment {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (finish : Out → SpendSignState T SCtx Origin D → Bool)
    (A : SpendSignAdversary w T SCtx Origin D Out) : Experiment :=
  S.setup >>= fun pp => (spendSignGame S B pol mode pp finish).run (A pp)

/-- Run `n` independent copies of `spendSignGame` with adaptive Moderator corruption. -/
def multiSpendSignExperiment {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (n : ℕ) (finish : Out → SpendSignState T SCtx Origin D → Bool)
    (A : MultiSpendSignAdversary w T SCtx Origin D Out n) : Experiment :=
  S.setup >>= fun pp => (multiGame n (spendSignGame S B pol mode pp finish) (·.sk)).run (A pp)

/-- Plant a single `spendSignGame` at Moderator index `m` among `n`. -/
def multiSpendSignReduction {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (n : ℕ) (finish : Out → SpendSignState T SCtx Origin D → Bool) (m : Fin n)
    (A : MultiSpendSignAdversary w T SCtx Origin D Out n) :
    SpendSignAdversary w T SCtx Origin D Out :=
  fun pp => (multiReduction n (spendSignGame S B pol mode pp finish) (·.sk) m).adv (A pp)

/-- `multiSpendSignReduction` preserves the query budget `q`. -/
theorem isQueryBounded_multiSpendSignReduction {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (n : ℕ) (finish : Out → SpendSignState T SCtx Origin D → Bool) (m : Fin n)
    {A : MultiSpendSignAdversary w T SCtx Origin D Out n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (multiSpendSignReduction S B pol mode n finish m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReduction n (spendSignGame S B pol mode pp finish) SpendSignState.sk m
    (hA pp) pk

/-- Generic `n`-Moderator union bound for `multiSpendSignExperiment`. -/
theorem pr_multiSpendSignExperiment_le {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (n : ℕ) (finish : Out → SpendSignState T SCtx Origin D → Bool)
    (A : MultiSpendSignAdversary w T SCtx Origin D Out n) :
    Pr[multiSpendSignExperiment S B pol mode n finish A] ≤
      ∑ m : Fin n, Pr[spendSignExperiment S B pol mode finish
        (multiSpendSignReduction S B pol mode n finish m A)] :=
  pr_le_sum_of_eval_le Finset.univ (eval_bind_true_le_sum Finset.univ S.setup
    fun pp _ => eval_run_multiGame_le n (spendSignGame S B pol mode pp finish) (·.sk) (A pp))

/-! ### State invariants, non-pollution, and `S5` (single-use / replay prevention) -/

/-- A rejected `submit` query leaves the entire `SpendSignState` (including `ledger.seen`)
unchanged. -/
theorem spend_failedVerify_preserves_nullifiers (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (pp : T.PP) (ctx : T.Ctx) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
    (s : ℕ) (pres : T.Pres) (st : SpendSignState T SCtx Origin D)
    {z : Option (T.Nf × ℕ) × SpendSignState T SCtx Origin D}
    (hz : z ∈ (ProbComp.eval
      (spendSignOracle S B pol mode pp (.submit ctx sctx req params s pres) st)).support)
    (hfail : z.1 = none) : z.2 = st := by
  simp only [spendSignOracle] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; rfl
  | some sb =>
    simp only [hchk] at hz
    cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
    | none => simp only [hv] at hz; supp_cases hz; rfl
    | some ns =>
      obtain ⟨nf, s'⟩ := ns
      simp only [hv] at hz
      split_ifs at hz with hc
      · supp_cases hz; cases hfail
      · supp_cases hz; rfl

/-- A revoked honest Client (balance `0`) refuses to sign any positive-spend request (`1 ≤ s`) via
`spendSign`, leaving the state unchanged. -/
theorem revoked_client_cannot_spendSign (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (pp : T.PP) (st : SpendSignState T SCtx Origin D) {i id : ℕ} {ctx : T.Ctx} {cred : T.Cred}
    (hi : st.clients[i]? = some (.live id ctx cred)) (hzero : (S.balance cred).val = 0)
    (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) {s : ℕ} (hs : 1 ≤ s) :
    spendSignOracle S B pol mode pp (.spendSign i sctx req params s) st = pure (none, st) := by
  have hnot : ¬(s ≤ (S.balance cred).val) := by omega
  simp only [spendSignOracle]
  cases pol.checkReq B.bodyHash req params with
  | none => rfl
  | some sb => simp [hi, hnot]

/-- Structural invariant of `SpendSignState` holding on every run of `spendSignGame` in both modes.
-/
structure SpendSignInv (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) (st : SpendSignState T SCtx Origin D) : Prop where
  /-- The Moderator's ledger is well formed (no duplicate `(ctx, nf)` in `seen`). -/
  ledger_wf : st.ledger.WellFormed
  /-- `ledger.seen` equals the exact `(ctx, nf)` list of accepted requests. -/
  seen_eq : st.ledger.seen = st.accepted.map fun a => (a.ctx, a.nf)
  /-- `ledger.spent ctx` equals the sum of `a.s` over all accepted requests in `ctx`. -/
  spent_eq : ∀ ctx, st.ledger.spent ctx = st.acceptedSpendSum ctx
  /-- Every `submit` handle points to a valid index of `ledger.pending`. -/
  subHandles_lt : ∀ h ∈ st.subHandles, h < st.ledger.pending.length
  /-- Every recorded honest `SignedSpend` passed `pol.checkReq`. -/
  signed_ok : ∀ e ∈ st.signed, pol.checkReq B.bodyHash e.req e.params = some e.sb
  /-- Every recorded `AcceptedSpend` passed `pol.checkReq` and `S.verify`. -/
  accepted_ok : ∀ a ∈ st.accepted,
    pol.checkReq B.bodyHash a.req a.params = some a.sb ∧
      S.verify pp st.sk a.ctx (B.spendDigest a.sctx a.sb) a.pres = some (a.nf, a.s)
  /-- Every live Client's Credential is recorded in `st.notes`. -/
  live_in_notes : ∀ id ctx cred, SpendClientSlot.live id ctx cred ∈ st.clients →
    (⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ : TrackedNote T) ∈ st.notes

omit [DecidableEq T.Nf] in
private theorem spendSignInv_empty (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) (pk : T.PK) (sk : T.SK) :
    SpendSignInv S B pol pp (SpendSignState.empty pk sk) :=
  ⟨Ledger.wellFormed_empty, rfl, fun _ => rfl, by simp [SpendSignState.empty],
    by simp [SpendSignState.empty], by simp [SpendSignState.empty],
    by simp [SpendSignState.empty]⟩

omit [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D] in
private theorem spent_eq_accept (st : SpendSignState T SCtx Origin D)
    (hspent : ∀ c, st.ledger.spent c = st.acceptedSpendSum c)
    (a : AcceptedSpend T SCtx Origin D) (c : T.Ctx) :
    (st.ledger.accept a.ctx a.nf a.s a.pres).spent c =
      ({ st with accepted := a :: st.accepted } : SpendSignState T SCtx Origin D).acceptedSpendSum
        c := by
  simp only [Ledger.accept, SpendSignState.acceptedSpendSum, List.map_cons, List.sum_cons]
  by_cases hc : c = a.ctx
  · subst hc
    rw [Function.update_self, hspent, ite_eq_left rfl, Nat.add_comm]
    rfl
  · rw [Function.update_of_ne hc, hspent, ite_eq_right (Ne.symm hc), Nat.zero_add]
    rfl

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem live_in_notes_set_nonlive {S : ActScheme w T}
    {clients : List (SpendClientSlot T)} {notes : List (TrackedNote T)}
    (hl : ∀ id ctx cred, SpendClientSlot.live id ctx cred ∈ clients →
      (⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ : TrackedNote T) ∈ notes)
    (i : ℕ) (v : SpendClientSlot T) (hv : ∀ id ctx cred, v ≠ .live id ctx cred) :
    ∀ id ctx cred, SpendClientSlot.live id ctx cred ∈ clients.set i v →
      (⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ : TrackedNote T) ∈ notes := by
  intro id ctx cred hm
  rcases List.mem_or_eq_of_mem_set hm with hm' | heq
  · exact hl id ctx cred hm'
  · exact absurd heq.symm (hv id ctx cred)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem live_in_notes_set_live {S : ActScheme w T}
    {clients : List (SpendClientSlot T)} {notes : List (TrackedNote T)}
    (hl : ∀ id ctx cred, SpendClientSlot.live id ctx cred ∈ clients →
      (⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ : TrackedNote T) ∈ notes)
    (i id' : ℕ) (ctx' : T.Ctx) (cred' : T.Cred) :
    ∀ id ctx cred, SpendClientSlot.live id ctx cred ∈ clients.set i (.live id' ctx' cred') →
      (⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ : TrackedNote T) ∈
        ⟨id', ctx', S.nullifier cred', (S.balance cred').val⟩ :: notes := by
  intro id ctx cred hm
  rcases List.mem_or_eq_of_mem_set hm with hm' | heq
  · exact List.mem_cons_of_mem _ (hl id ctx cred hm')
  · cases heq; exact List.mem_cons_self

private theorem spendSignInv_step_present (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (pp : T.PP) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
    (s r : ℕ) {st : SpendSignState T SCtx Origin D} (h : SpendSignInv S B pol pp st) :
    ∀ z ∈ (ProbComp.eval
      (spendSignOracle S B pol mode pp (.present i sctx req params s r) st)).support,
      SpendSignInv S B pol pp z.2 := by
  intro z hz
  simp only [spendSignOracle] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; exact h
  | some sb =>
    simp only [hchk] at hz
    split at hz
    next id ctx cred _ =>
      split_ifs at hz with hupd
      · supp_cases hz with ⟨op, -, hz⟩
        have hl0 := live_in_notes_set_nonlive h.live_in_notes i .empty (fun _ _ _ => by simp)
        cases op with
        | none =>
          supp_cases hz
          exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
            hl0⟩
        | some psp =>
          obtain ⟨ps, pres⟩ := psp
          have hsig' : ∀ e ∈ (⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ ::
              st.signed), pol.checkReq B.bodyHash e.req e.params = some e.sb := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hchk
            · exact h.signed_ok e he
          dsimp only at hz
          cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
          | none =>
            simp only [hv] at hz; supp_cases hz
            exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, hsig', h.accepted_ok, hl0⟩
          | some ns =>
            obtain ⟨nf, s'⟩ := ns
            simp only [hv] at hz
            split_ifs at hz with hc
            · obtain ⟨rfl, hfresh⟩ := hc
              let a : AcceptedSpend T SCtx Origin D :=
                ⟨ctx, nf, s', sctx, req, params, sb, pres, false⟩
              have hwf' : (st.ledger.accept ctx nf s' pres).WellFormed :=
                ⟨List.nodup_cons.mpr ⟨hfresh, h.ledger_wf.nodup_seen⟩, by
                  simp [Ledger.accept, h.ledger_wf.length_seen]⟩
              have hseen' : (st.ledger.accept ctx nf s' pres).seen =
                  (a :: st.accepted).map fun x => (x.ctx, x.nf) :=
                congrArg (List.cons (ctx, nf)) h.seen_eq
              have hsp' := spent_eq_accept st h.spent_eq a
              have hsh' : ∀ k ∈ st.subHandles,
                  k < (st.ledger.accept ctx nf s' pres).pending.length := fun k hk => by
                simpa [Ledger.accept] using Nat.lt_succ_of_lt (h.subHandles_lt k hk)
              have hacc' : ∀ x ∈ a :: st.accepted,
                  pol.checkReq B.bodyHash x.req x.params = some x.sb ∧
                    S.verify pp st.sk x.ctx (B.spendDigest x.sctx x.sb) x.pres =
                      some (x.nf, x.s) := by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨hchk, hv⟩
                · exact h.accepted_ok x hx
              supp_cases hz with ⟨ou, -, hz⟩
              cases ou with
              | none =>
                supp_cases hz
                exact ⟨hwf', hseen', hsp', hsh', hsig', hacc', hl0⟩
              | some u =>
                have hwf'' : ((st.ledger.accept ctx nf s' pres).refund
                    st.ledger.pending.length ctx r).WellFormed :=
                  ⟨hwf'.nodup_seen, by simp [Ledger.refund, hwf'.length_seen]⟩
                have hsh'' : ∀ k ∈ st.subHandles,
                    k < ((st.ledger.accept ctx nf s' pres).refund
                      st.ledger.pending.length ctx r).pending.length := fun k hk => by
                  simpa [Ledger.refund] using hsh' k hk
                dsimp only at hz
                cases hfu : S.finalizeUpdate pp st.pk ctx ps u with
                | none =>
                  simp only [hfu] at hz; supp_cases hz
                  exact ⟨hwf'', hseen', hsp', hsh'', hsig', hacc', hl0⟩
                | some cred' =>
                  simp only [hfu] at hz; supp_cases hz
                  exact ⟨hwf'', hseen', hsp', hsh'', hsig', hacc',
                    live_in_notes_set_live hl0 i st.nextId ctx cred'⟩
            · supp_cases hz
              exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, hsig', h.accepted_ok, hl0⟩
      · supp_cases hz; exact h
    next => supp_cases hz; exact h

/-- Every oracle query of `spendSignOracle` preserves `SpendSignInv`. -/
theorem spendSignInv_step (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP)
    (q : SpendSignQuery w T SCtx Origin D) {st : SpendSignState T SCtx Origin D}
    (h : SpendSignInv S B pol pp st) :
    ∀ z ∈ (ProbComp.eval (spendSignOracle S B pol mode pp q st)).support,
      SpendSignInv S B pol pp z.2 := by
  cases q with
  | issue ctx c =>
    intro z hz
    simp only [spendSignOracle] at hz
    supp_cases hz with ⟨ir, -, o, -, hz⟩
    cases o with
    | none =>
      supp_cases hz
      exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
        h.live_in_notes⟩
    | some resp =>
      dsimp only at hz
      cases hfi : S.finalizeIssue pp st.pk ctx c ir.1 resp with
      | none =>
        simp only [hfi] at hz; supp_cases hz
        refine ⟨⟨h.ledger_wf.nodup_seen, h.ledger_wf.length_seen⟩, h.seen_eq, h.spent_eq,
          h.subHandles_lt, h.signed_ok, h.accepted_ok, fun id' c' cr hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h.live_in_notes id' c' cr hm
        · simp at hm
      | some cred =>
        simp only [hfi] at hz; supp_cases hz
        refine ⟨⟨h.ledger_wf.nodup_seen, h.ledger_wf.length_seen⟩, h.seen_eq, h.spent_eq,
          h.subHandles_lt, h.signed_ok, h.accepted_ok, fun id' c' cr hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_cons_of_mem _ (h.live_in_notes id' c' cr hm)
        · simp only [List.mem_singleton, SpendClientSlot.live.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          exact List.mem_cons_self
  | rawIssue ctx c ireq =>
    intro z hz
    cases mode with
    | honest => simp only [spendSignOracle] at hz; supp_cases hz; exact h
    | full =>
      simp only [spendSignOracle] at hz
      supp_cases hz with ⟨o, -, hz⟩
      cases o with
      | none => supp_cases hz; exact h
      | some _ =>
        supp_cases hz
        exact ⟨⟨h.ledger_wf.nodup_seen, h.ledger_wf.length_seen⟩, h.seen_eq, h.spent_eq,
          h.subHandles_lt, h.signed_ok, h.accepted_ok, h.live_in_notes⟩
  | spendSign i sctx req params s =>
    intro z hz
    simp only [spendSignOracle] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      split at hz
      next id ctx cred _ =>
        split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩
          cases op with
          | none =>
            supp_cases hz
            exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
              live_in_notes_set_nonlive h.live_in_notes i .empty (fun _ _ _ => by simp)⟩
          | some psp =>
            supp_cases hz
            refine ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, fun e he => ?_,
              h.accepted_ok,
              live_in_notes_set_nonlive h.live_in_notes i (.pending ctx psp.1)
                (fun _ _ _ => by simp)⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact hchk
            · exact h.signed_ok e he
        · supp_cases hz; exact h
      next => supp_cases hz; exact h
  | present i sctx req params s r =>
    exact spendSignInv_step_present S B pol mode pp i sctx req params s r h
  | submit ctx sctx req params s pres =>
    intro z hz
    simp only [spendSignOracle] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
      | none => simp only [hv] at hz; supp_cases hz; exact h
      | some ns =>
        obtain ⟨nf, s'⟩ := ns
        simp only [hv] at hz
        split_ifs at hz with hc
        · obtain ⟨rfl, hfresh⟩ := hc
          supp_cases hz
          let a : AcceptedSpend T SCtx Origin D :=
            ⟨ctx, nf, s', sctx, req, params, sb, pres, true⟩
          refine ⟨⟨List.nodup_cons.mpr ⟨hfresh, h.ledger_wf.nodup_seen⟩, by
              simp [Ledger.accept, h.ledger_wf.length_seen]⟩,
            congrArg (List.cons (ctx, nf)) h.seen_eq,
            spent_eq_accept st h.spent_eq a, fun k hk => ?_, h.signed_ok, fun x hx => ?_,
            h.live_in_notes⟩
          · rcases List.mem_append.mp hk with hk | hk
            · simpa [Ledger.accept] using Nat.lt_succ_of_lt (h.subHandles_lt k hk)
            · simp only [List.mem_singleton] at hk
              simp [Ledger.accept, hk]
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hchk, hv⟩
            · exact h.accepted_ok x hx
        · supp_cases hz; exact h
  | refund sh r =>
    intro z hz
    cases mode with
    | honest => simp only [spendSignOracle] at hz; supp_cases hz; exact h
    | full =>
      simp only [spendSignOracle] at hz
      cases hsh : st.subHandles[sh]? with
      | none => simp only [hsh] at hz; supp_cases hz; exact h
      | some idx =>
        simp only [hsh] at hz
        split at hz
        · supp_cases hz with ⟨ou, -, hz⟩
          cases ou with
          | none => supp_cases hz; exact h
          | some _ =>
            supp_cases hz
            exact ⟨⟨h.ledger_wf.nodup_seen, by simp [Ledger.refund, h.ledger_wf.length_seen]⟩,
              h.seen_eq, h.spent_eq, fun k hk => by
                simpa [Ledger.refund] using h.subHandles_lt k hk,
              h.signed_ok, h.accepted_ok, h.live_in_notes⟩
        · supp_cases hz; exact h
  | finalize i u =>
    intro z hz
    cases mode with
    | honest => simp only [spendSignOracle] at hz; supp_cases hz; exact h
    | full =>
      simp only [spendSignOracle] at hz
      split at hz
      next ctx ps _ =>
        cases hfu : S.finalizeUpdate pp st.pk ctx ps u with
        | none =>
          simp only [hfu] at hz; supp_cases hz
          exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
            live_in_notes_set_nonlive h.live_in_notes i .empty (fun _ _ _ => by simp)⟩
        | some cred' =>
          simp only [hfu] at hz; supp_cases hz
          exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
            live_in_notes_set_live h.live_in_notes i st.nextId ctx cred'⟩
      next => supp_cases hz; exact h
  | corruptClient i =>
    intro z hz
    simp only [spendSignOracle] at hz
    split at hz <;> supp_cases hz
    · exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok,
        h.live_in_notes⟩
    · exact h

/-- `SpendSignInv` holds on every reachable final state of `spendSignGame`. -/
theorem spendSignGame_inv {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (pp : T.PP) (finish : Out → SpendSignState T SCtx Origin D → Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    ∀ z ∈ ((spendSignGame S B pol mode pp finish).law A).support,
      SpendSignInv S B pol pp z.2 := by
  refine OracleGame.forall_mem_support_law (spendSignGame S B pol mode pp finish)
    (SpendSignInv S B pol pp) (fun ps hps => ?_)
    (fun q _ hs => spendSignInv_step S B pol mode pp q hs) A
  simp only [spendSignGame] at hps
  supp_cases hps with ⟨ks, -, rfl⟩
  exact spendSignInv_empty S B pol pp ks.1 ks.2

/-- **MOLE-only Credential `S5` (one-time presentation / replay prevention).** On the
nullifier-enforcing ledger of `spendSignGame`, in either mode, the probability of a duplicate
`(ctx, nf)` in `ledger.seen` or in `accepted` is `0`. -/
theorem moleOnly_act_S5 {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
      decide (¬st.ledger.seen.Nodup ∨ ¬(st.accepted.map fun a => (a.ctx, a.nf)).Nodup)) A] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [spendSignExperiment, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨pp, -, hb⟩ := hb
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have hinv := spendSignGame_inv S B pol mode pp _ (A pp) z hz
  have hnd := hinv.ledger_wf.nodup_seen
  have hnd' : (z.2.accepted.map fun a => (a.ctx, a.nf)).Nodup := hinv.seen_eq ▸ hnd
  simp [spendSignGame, hnd, hnd']

/-- **`n`-Moderator `S5` (replay prevention with adaptive corruption).** Even after `corrupt` leaks
`sk`, every Moderator's oracle-enforced `spendSignGame` ledger has zero probability of accepting a
duplicate `(ctx, nf)`. (Does not constrain a real-world malicious Moderator that ignores its own
nullifier store.) -/
theorem moleOnly_act_S5_multi {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (n : ℕ) (A : MultiSpendSignAdversary w T SCtx Origin D Out n) :
    Pr[S.setup >>= fun pp =>
      ((multiGame n (spendSignGame S B pol mode pp fun _ _ => false) (·.sk)).withFinish
        fun _ st => decide (∃ m : Fin n,
          ¬(st.inst m).ledger.seen.Nodup ∨
          ¬((st.inst m).accepted.map fun a => (a.ctx, a.nf)).Nodup)).run (A pp)] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨pp, -, hb⟩ := hb
  rw [OracleGame.eval_run, OracleGame.law_withFinish, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  simp only [OracleGame.withFinish, decide_eq_false_iff_not, not_exists, not_or, not_not]
  intro m
  have hinv := forall_mem_support_law_multiGame n
    (spendSignGame S B pol mode pp fun _ _ => false) (·.sk) (SpendSignInv S B pol pp)
    (fun ps hps => by
      simp only [spendSignGame] at hps
      supp_cases hps with ⟨ks, -, rfl⟩
      exact spendSignInv_empty S B pol pp ks.1 ks.2)
    (fun q _ hs => spendSignInv_step S B pol mode pp q hs) (A pp) z hz m
  exact ⟨hinv.ledger_wf.nodup_seen, hinv.seen_eq ▸ hinv.ledger_wf.nodup_seen⟩

/-! ### Quota conservation (`S4`), `H2`, and binary `Standing` -/

/-- Local state of the reduction from `spendSignGame` to `Credential.consGame` / `forgeGame`. -/
structure SpendConsState (T : ActTypes) where
  /-- Moderator's public key. -/
  pk : T.PK
  /-- Mapping from `submit` handles to `ledger.pending` indices. -/
  subHandles : List ℕ
  /-- Simulated honest Client slots. -/
  clients : List (SpendClientSlot T)
  /-- Next creation identifier (matches `SpendSignState.nextId`). -/
  nextId : ℕ

/-- Stateful reduction from `spendSignGame` (any `mode`) to `Credential.ModQuery`. Each query
issues at most `2` `ModQuery` calls (`present` calls `spend` followed by `refund`). -/
def spendConsRed (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (ModQuery.Reply (w := w) (T := T))
      (SpendConsState T) T.PK T.PK T.Ctx T.Ctx where
  init pk := pure (pk, ⟨pk, [], [], 0⟩)
  handler
    | .issue ctx c => fun ρ => do
      let id := ρ.nextId
      let ρ := { ρ with nextId := id + 1 }
      let (ist, ireq) ← ProbOracleComp.sample (S.issueReq pp ρ.pk ctx c)
      match ← ProbOracleComp.query (ModQuery.issue ctx c ireq) with
      | none => pure (none, ρ)
      | some resp =>
        match S.finalizeIssue pp ρ.pk ctx c ist resp with
        | none => pure (some (ireq, resp), { ρ with clients := ρ.clients ++ [.empty] })
        | some cred =>
          pure (some (ireq, resp), { ρ with clients := ρ.clients ++ [.live id ctx cred] })
    | .rawIssue ctx c ireq => fun ρ =>
      match mode with
      | .honest => pure (none, ρ)
      | .full => do
        let r ← ProbOracleComp.query (ModQuery.issue ctx c ireq)
        pure (r, ρ)
    | .spendSign i sctx req params s => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        match ρ.clients[i]? with
        | some (.live _ ctx cred) =>
          if s ≤ (S.balance cred).val then do
            match ← ProbOracleComp.sample
                (S.present pp ρ.pk ctx (B.spendDigest sctx sb) cred s) with
            | none => pure (none, { ρ with clients := ρ.clients.set i .empty })
            | some (ps, pres) =>
              pure (some pres, { ρ with clients := ρ.clients.set i (.pending ctx ps) })
          else pure (none, ρ)
        | _ => pure (none, ρ)
    | .present i sctx req params s r => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        match ρ.clients[i]? with
        | some (.live _ ctx cred) =>
          if ((S.balance cred).update s r).isSome then do
            let id' := ρ.nextId
            let ρ := { ρ with clients := ρ.clients.set i .empty, nextId := id' + 1 }
            let chal := B.spendDigest sctx sb
            match ← ProbOracleComp.sample (S.present pp ρ.pk ctx chal cred s) with
            | none => pure (none, ρ)
            | some (ps, pres) =>
              match ← ProbOracleComp.query (ModQuery.spend (w := w) ctx chal s pres) with
              | none => pure (some (pres, none), ρ)
              | some (_, h) =>
                match ← ProbOracleComp.query (ModQuery.refund (w := w) (T := T) h r) with
                | none => pure (some (pres, none), ρ)
                | some u =>
                  match S.finalizeUpdate pp ρ.pk ctx ps u with
                  | none => pure (some (pres, some u), ρ)
                  | some cred' =>
                    pure (some (pres, some u),
                      { ρ with clients := ρ.clients.set i (.live id' ctx cred') })
          else pure (none, ρ)
        | _ => pure (none, ρ)
    | .submit ctx sctx req params s pres => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb => do
        match ← ProbOracleComp.query
            (ModQuery.spend (w := w) ctx (B.spendDigest sctx sb) s pres) with
        | none => pure (none, ρ)
        | some (nf, h) =>
          pure (some (nf, ρ.subHandles.length), { ρ with subHandles := ρ.subHandles ++ [h] })
    | .refund sh r => fun ρ =>
      match mode with
      | .honest => pure (none, ρ)
      | .full =>
        match ρ.subHandles[sh]? with
        | none => pure (none, ρ)
        | some h => do
          let u ← ProbOracleComp.query (ModQuery.refund (w := w) (T := T) h r)
          pure (u, ρ)
    | .finalize i u => fun ρ =>
      match mode with
      | .honest => pure (false, ρ)
      | .full =>
        match ρ.clients[i]? with
        | some (.pending ctx ps) =>
          let id' := ρ.nextId
          match S.finalizeUpdate pp ρ.pk ctx ps u with
          | none => pure (false, { ρ with clients := ρ.clients.set i .empty })
          | some cred' =>
            pure (true, { ρ with
              clients := ρ.clients.set i (.live id' ctx cred')
              nextId := id' + 1 })
        | _ => pure (false, ρ)
    | .corruptClient i => fun ρ =>
      match ρ.clients[i]? with
      | some (.live _ _ cred) => pure (some cred, ρ)
      | _ => pure (none, ρ)
  out ctx _ := ctx

/-- The `ConsAdversary` induced by a `SpendSignAdversary` via `spendConsRed`. -/
def spendConsAdv (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D T.Ctx) : ConsAdversary w T :=
  fun pp => (spendConsRed S B pol mode pp).adv (A pp)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- `spendConsAdv` makes at most `2 * q` `ModQuery` calls when `A` makes at most `q` queries. -/
theorem isQueryBounded_spendConsAdv (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    {A : SpendSignAdversary w T SCtx Origin D T.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (spendConsAdv S B pol mode A pp pk).IsQueryBounded (2 * q) := by
  refine (spendConsRed S B pol mode pp).isQueryBounded_adv (k := 2) (fun qry ρ => ?_) (hA pp) pk
  cases qry with
  | issue ctx c =>
    refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 1) fun o => ?_
    cases o with
    | none => exact .pure _ 1
    | some _ => dsimp only; split <;> exact .pure _ 1
  | rawIssue =>
    cases mode with
    | honest => exact .pure _ 2
    | full => exact ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => .pure _ 1
  | spendSign =>
    simp only [spendConsRed]
    split
    · exact .pure _ 2
    · split
      · split
        · refine ProbOracleComp.isCostBounded_sample_bind fun o => ?_
          cases o <;> exact .pure _ 2
        · exact .pure _ 2
      · exact .pure _ 2
  | present =>
    simp only [spendConsRed]
    split
    · exact .pure _ 2
    · split
      · split
        · refine ProbOracleComp.isCostBounded_sample_bind fun op => ?_
          cases op with
          | none => exact .pure _ 2
          | some _ =>
            refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun os => ?_
            cases os with
            | none => exact .pure _ 1
            | some _ =>
              refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun ou => ?_
              cases ou with
              | none => exact .pure _ 0
              | some _ => dsimp only; split <;> exact .pure _ 0
        · exact .pure _ 2
      · exact .pure _ 2
  | submit =>
    simp only [spendConsRed]
    split
    · exact .pure _ 2
    · refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun o => ?_
      cases o <;> exact .pure _ 1
  | refund =>
    cases mode with
    | honest => exact .pure _ 2
    | full =>
      simp only [spendConsRed]
      split
      · exact .pure _ 2
      · exact ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => .pure _ 1
  | finalize =>
    cases mode with
    | honest => exact .pure _ 2
    | full =>
      simp only [spendConsRed]
      split
      · split <;> exact .pure _ 2
      · exact .pure _ 2
  | corruptClient _ =>
    simp only [spendConsRed]
    split <;> exact .pure _ 2

private theorem reduction_game_oracle {Q Q' ρ σ Pub Pub' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (R : Reduction spec spec' ρ Pub Pub' Out Out') (P : OracleGame spec' σ Pub' Out')
    (q : Q) (st : ρ × σ) :
    (R.game P).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$> ((R.handler q st.1).runState P.oracle).run st.2 := rfl

private theorem run_modOracle (S : ActScheme w T) (pp : T.PP) (q : ModQuery w T)
    (s : ModState T) : (modOracle S pp q).run s = modOracle S pp q s := rfl

private theorem run_honestOracle (S : ActScheme w T) (pp : T.PP) (q : HonestQuery w T)
    (s : HonestState T) : (honestOracle S pp q).run s = honestOracle S pp q s := rfl

private def consRep (st : SpendSignState T SCtx Origin D) : SpendConsState T × ModState T :=
  (⟨st.pk, st.subHandles, st.clients, st.nextId⟩, ⟨st.sk, st.ledger⟩)

private theorem map_consRep_present (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (pp : T.PP) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
    (s r : ℕ) (st : SpendSignState T SCtx Origin D) :
    (ProbComp.eval (spendSignOracle S B pol mode pp (.present i sctx req params s r) st)).map
        (Prod.map id consRep) =
      ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
        (((spendConsRed S B pol mode pp).handler (.present i sctx req params s r)
          (consRep st).1).runState (modOracle S pp)).run (consRep st).2) := by
  simp only [spendSignOracle, spendConsRed, consRep]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
  | some sb =>
    dsimp only
    rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    · dsimp only
      split_ifs
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
          StateT.run_lift, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun op => ?_)
        cases op with
        | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        | some psp =>
          obtain ⟨ps, pres⟩ := psp
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
            run_modOracle S pp]
          simp only [modOracle]
          cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
          | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
          | some ns =>
            obtain ⟨nf, s'⟩ := ns
            dsimp only
            split_ifs with hc
            · have hpend : (st.ledger.accept ctx nf s pres).pending[st.ledger.pending.length]? =
                  some (some (ctx, pres)) := by
                simp [Ledger.accept]
              simp only [pure_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
                StateT.run_bind, run_modOracle S pp]
              simp only [modOracle, hpend, bind_assoc, map_bind, ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun ou => ?_)
              cases ou with
              | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
              | some u =>
                dsimp only
                cases hfu : S.finalizeUpdate pp st.pk ctx ps u <;>
                  simp [hfu, ProbComp.eval_pure, PMF.pure_map, consRep]
            · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
      · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    · simp [ProbComp.eval_pure, PMF.pure_map, consRep]

private theorem law_map_consRep (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP)
    (f : T.Ctx → SpendSignState T SCtx Origin D → Bool)
    (g : T.Ctx → ModState T → Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.Ctx) :
    ((spendSignGame S B pol mode pp f).law A).map (Prod.map id consRep) =
      ((spendConsRed S B pol mode pp).game ((consGame S pp).withFinish g)).law A := by
  refine OracleGame.law_map_of_represent _ _ consRep ?_ ?_ A
  · simp only [spendSignGame, Reduction.game, spendConsRed, OracleGame.withFinish, consGame,
      bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q st
    cases q with
    | issue ctx c =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
        spendConsRed, OracleGame.withFinish, consGame, consRep,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
        StateT.run_bind, StateT.run_lift, run_modOracle S pp]
      simp only [modOracle, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ist, ireq⟩ => congrArg _ (funext fun o => ?_))
      cases o with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
      | some resp =>
        dsimp only
        cases hfi : S.finalizeIssue pp st.pk ctx c ist resp <;>
          simp [hfi, ProbComp.eval_pure, PMF.pure_map, consRep]
    | rawIssue ctx c ireq =>
      cases mode with
      | honest =>
        simp [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, consRep, PMF.pure_map]
      | full =>
        simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, OracleGame.withFinish, consGame, consRep,
          ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, run_modOracle S pp]
        simp only [modOracle, bind_assoc, map_bind, map_pure, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    | spendSign i sctx req params s =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
        spendConsRed, consRep]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
      | some sb =>
        dsimp only
        rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · dsimp only
          split_ifs
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun op => ?_)
            cases op <;> simp [ProbComp.eval_pure, PMF.pure_map, consRep]
          · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    | present i sctx req params s r =>
      exact map_consRep_present S B pol mode pp i sctx req params s r st
    | submit ctx sctx req params s pres =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
        spendConsRed, OracleGame.withFinish, consGame, consRep]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
      | some sb =>
        simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          run_modOracle S pp]
        simp only [modOracle]
        cases S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
        | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        | some ns =>
          obtain ⟨nf, s'⟩ := ns
          dsimp only
          split_ifs <;> simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    | refund sh r =>
      cases mode with
      | honest =>
        simp [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, consRep, PMF.pure_map]
      | full =>
        simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, OracleGame.withFinish, consGame, consRep]
        cases st.subHandles[sh]? with
        | none => simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        | some h =>
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, run_modOracle S pp]
          simp only [modOracle]
          rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
          · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
          · simp only [bind_assoc, map_bind, map_pure, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ou => ?_)
            cases ou <;> simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    | finalize i u =>
      cases mode with
      | honest =>
        simp [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, consRep, PMF.pure_map]
      | full =>
        simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
          spendConsRed, consRep]
        rcases st.clients[i]? with _ | _ | _ | ⟨ctx, ps⟩
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · simp [ProbComp.eval_pure, PMF.pure_map, consRep]
        · dsimp only
          cases S.finalizeUpdate pp st.pk ctx ps u <;>
            simp [ProbComp.eval_pure, PMF.pure_map, consRep]
    | corruptClient i =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, reduction_game_oracle,
        spendConsRed, consRep]
      rcases st.clients[i]? with _ | _ | _ | _ <;>
        simp [ProbComp.eval_pure, PMF.pure_map, consRep]

/-- **MOLE-only Credential `S4` (quota conservation, single Moderator, all modes).** The probability
that total accepted spend value across all signed requests in the named context `ctx` exceeds
`granted ctx + refunded ctx` equals (hence is at most) `actConservationAdv` of `spendConsAdv`. -/
theorem moleOnly_act_S4 (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D T.Ctx) :
    Pr[spendSignExperiment S B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      actConservationAdv S (spendConsAdv S B pol mode A) := by
  refine le_of_eq ?_
  have heval : ProbComp.eval (spendSignExperiment S B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A) =
      ProbComp.eval (consExperiment S (spendConsAdv S B pol mode A)) := by
    refine eval_bind_congr_of_support S.setup fun pp _ => ?_
    rw [spendConsAdv, ← Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
    have hlaw := law_map_consRep S B pol mode pp
      (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx))
      (consGame S pp).finish (A pp)
    rw [OracleGame.withFinish_finish] at hlaw
    rw [← hlaw, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, st⟩ hz => ?_
    have hsp := (spendSignGame_inv S B pol mode pp _ (A pp) (ctx, st) hz).spent_eq ctx
    dsimp only at hsp
    simp only [Function.comp_apply, Prod.map_apply, id_eq, spendSignGame, Reduction.game,
      spendConsRed, consGame, consRep, Ledger.Conserved, hsp]
  rw [actConservationAdv, heval]

/-- **16-bit (`U16`) specialization of `moleOnly_act_S4`.** -/
theorem moleOnly_act_S4_u16 (S : ActScheme 16 T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary 16 T SCtx Origin D T.Ctx) :
    Pr[spendSignExperiment S B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      actConservationAdv S (spendConsAdv S B pol mode A) :=
  moleOnly_act_S4 S B pol mode A

/-- **`n`-Moderator `S4` with adaptive Moderator corruption (all modes).** Bounds quota violation
at a single adversary-named uncorrupted Moderator `m : Fin n` by the sum of `actConservationAdv`
over `Fin n`. -/
theorem moleOnly_act_S4_multi (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (n : ℕ)
    (A : MultiSpendSignAdversary w T SCtx Origin D T.Ctx n) :
    let fin : T.Ctx → SpendSignState T SCtx Origin D → Bool := fun ctx st =>
      !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)
    Pr[multiSpendSignExperiment S B pol mode n fin A] ≤
      ∑ m : Fin n, actConservationAdv S
        (spendConsAdv S B pol mode (multiSpendSignReduction S B pol mode n fin m A)) :=
  (pr_multiSpendSignExperiment_le S B pol mode n _ A).trans
    (Finset.sum_le_sum fun _ _ => moleOnly_act_S4 S B pol mode _)

/-- **MOLE-only Credential `H2` (unissued-context unforgeability, all modes).** In a named context
with `issuedCount ctx = 0` (note `issuedCount` also counts `c = 0` issuances), the probability that
any request-signed spend is accepted (including `s = 0`) is at most `actForgeAdv` of `spendConsAdv`.
(In `MoleSpec.Credential.Security`, `actForgeAdv` is the `H2` advantage; `actHonestZeroForgeAdv` is
the `S6` revocation advantage.) -/
theorem moleOnly_act_H2 (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D T.Ctx) :
    Pr[spendSignExperiment S B pol mode (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A] ≤
      actForgeAdv S (spendConsAdv S B pol mode A) := by
  refine le_of_eq ?_
  have heval : ProbComp.eval (spendSignExperiment S B pol mode (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A) =
      ProbComp.eval (forgeExperiment S (spendConsAdv S B pol mode A)) := by
    refine eval_bind_congr_of_support S.setup fun pp _ => ?_
    rw [spendConsAdv, ← Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
    have hlaw := law_map_consRep S B pol mode pp
      (fun ctx st => decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx))
      (forgeGame S pp).finish (A pp)
    change _ = ((spendConsRed S B pol mode pp).game (forgeGame S pp)).law (A pp) at hlaw
    rw [← hlaw, PMF.map_comp]
    rfl
  rw [actForgeAdv, heval]

/-- **`n`-Moderator `H2` with adaptive Moderator corruption (all modes).** Bounds unissued-context
acceptance at a single adversary-named uncorrupted Moderator `m : Fin n` by the sum of
`actForgeAdv` over `Fin n`. -/
theorem moleOnly_act_H2_multi (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (n : ℕ)
    (A : MultiSpendSignAdversary w T SCtx Origin D T.Ctx n) :
    let fin : T.Ctx → SpendSignState T SCtx Origin D → Bool := fun ctx st =>
      decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)
    Pr[multiSpendSignExperiment S B pol mode n fin A] ≤
      ∑ m : Fin n, actForgeAdv S
        (spendConsAdv S B pol mode (multiSpendSignReduction S B pol mode n fin m A)) :=
  (pr_multiSpendSignExperiment_le S B pol mode n _ A).trans
    (Finset.sum_le_sum fun _ _ => moleOnly_act_H2 S B pol mode _)

/-! ### Binary `Standing` specialization (`ok = 1`, `blocked = 0`, spend `1`) -/

/-- Queries of the two-valued (`Standing`) request-signing Credential game. -/
inductive BinSpendQuery (T : ActTypes) (SCtx Origin D : Type) where
  /-- Issue a Credential with binary `Standing` (`ok` = 1, `blocked` = 0) to a new honest Client. -/
  | issue (ctx : T.Ctx) (sd : Standing)
  /-- Raw issuance with binary `Standing` (disabled in `.honest`). -/
  | rawIssue (ctx : T.Ctx) (sd : Standing) (ireq : T.IssueReq)
  /-- Honest Client `i` signs `(sctx, req, params)` spending `1` credit. -/
  | spendSign (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
  /-- Atomic honest sign (spend `1`), verify, and replace with standing `sd`. -/
  | present (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
      (sd : Standing)
  /-- Submit a candidate signed request spending `1` credit. -/
  | submit (ctx : T.Ctx) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
      (pres : T.Pres)
  /-- Replace accepted `submit` handle `sh` with standing `sd` (disabled in `.honest`). -/
  | replace (sh : ℕ) (sd : Standing)
  /-- Finalize a pending honest Client `i` (disabled in `.honest`). -/
  | finalize (i : ℕ) (u : T.Upd)
  /-- Corrupt a live honest Client `i`. -/
  | corruptClient (i : ℕ)

/-- Embed a `BinSpendQuery` into a 16-bit `SpendSignQuery` (`ok ↦ 1`, `blocked ↦ 0`, spend `1`). -/
def BinSpendQuery.toSpendSign :
    BinSpendQuery T SCtx Origin D → SpendSignQuery 16 T SCtx Origin D
  | .issue ctx sd => .issue ctx sd.toBalance
  | .rawIssue ctx sd ireq => .rawIssue ctx sd.toBalance ireq
  | .spendSign i sctx req params => .spendSign i sctx req params 1
  | .present i sctx req params sd => .present i sctx req params 1 sd.toBalance.val
  | .submit ctx sctx req params pres => .submit ctx sctx req params 1 pres
  | .replace sh sd => .refund sh sd.toBalance.val
  | .finalize i u => .finalize i u
  | .corruptClient i => .corruptClient i

/-- Reply type of `BinSpendQuery`. -/
abbrev BinSpendQuery.Reply (q : BinSpendQuery T SCtx Origin D) : Type :=
  q.toSpendSign.Reply

/-- Two-valued `spendSignGame` over 16-bit `U16` balances: `blocked` adds `0`, `ok` adds `1`, and
every spend-signed request consumes `1`. -/
def binSpendSignGame (S : ActScheme 16 T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP) :
    OracleGame
      (BinSpendQuery.Reply (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (SpendSignState T SCtx Origin D) T.PK T.Ctx :=
  (spendSignGame S B pol mode pp fun ctx st =>
    !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)).comap
    fun q => ProbOracleComp.query q.toSpendSign

/-- Translate a binary `Standing` adversary into a 16-bit `SpendSignAdversary`. -/
def binSpendToSpendSign
    (A : T.PP → T.PK → ProbOracleComp
      (BinSpendQuery.Reply (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.Ctx) :
    SpendSignAdversary 16 T SCtx Origin D T.Ctx :=
  fun pp pk => ProbOracleComp.simulate
    (fun (q : BinSpendQuery T SCtx Origin D) => ProbOracleComp.query q.toSpendSign) (A pp pk)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D] in
/-- `binSpendToSpendSign` preserves the query budget `q`. -/
theorem isQueryBounded_binSpendToSpendSign
    {A : T.PP → T.PK → ProbOracleComp
      (BinSpendQuery.Reply (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.Ctx}
    {q : ℕ} (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (binSpendToSpendSign A pp pk).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun qry => ProbOracleComp.IsQueryBounded.query qry.toSpendSign) (hA pp pk)

/-- **Binary `Standing` `S4` for MOLE-only Credential spend signing.** Accepted `1`-credit
request-signed spends cannot exceed total `ok` grants and replacements (`blocked` adds `0`), up to
`actConservationAdv`. -/
theorem moleOnly_act_S4_binary (S : ActScheme 16 T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : T.PP → T.PK → ProbOracleComp
      (BinSpendQuery.Reply (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.Ctx) :
    Pr[S.setup >>= fun pp => (binSpendSignGame S B pol mode pp).run (A pp)] ≤
      actConservationAdv S (spendConsAdv S B pol mode (binSpendToSpendSign A)) := by
  have heval : ProbComp.eval (S.setup >>= fun pp => (binSpendSignGame S B pol mode pp).run (A pp)) =
      ProbComp.eval (spendSignExperiment S B pol mode
        (fun ctx st =>
          !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx))
        (binSpendToSpendSign A)) :=
    eval_bind_congr_of_support S.setup fun pp _ => OracleGame.eval_run_comap _ _ (A pp)
  rw [heval]
  exact moleOnly_act_S4 S B pol mode (binSpendToSpendSign A)

/-! ### Revocation and honest-Credential coverage (`S6`, `mode = .honest`) -/

/-- Local state of the reduction from `spendSignGame` (`.honest`) to `Credential.honestGame`. -/
structure SpendHonestState (T : ActTypes) where
  /-- Moderator's public key. -/
  pk : T.PK
  /-- Context of each created Client slot (in order of `issue`). -/
  ctxOf : List T.Ctx
  /-- Client slots already consumed by `spendSign` (cannot be reused in `.honest`). -/
  spent : Finset ℕ
  /-- Number of accepted `submit` queries so far (matches `subHandles.length`). -/
  subCount : ℕ

/-- Stateful reduction from `spendSignGame` (`.honest`) to `Credential.HonestQuery`. Uses
`HonestQuery.reveal` plus local `S.present` to answer `spendSign`, and `PublicNullifier` to return
the accepted nullifier from `submit`. Makes at most `1` `HonestQuery` per query. -/
def spendHonestRed {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (HonestQuery.Reply (w := w) (T := T))
      (SpendHonestState T) T.PK T.PK Out Unit where
  init pk := pure (pk, ⟨pk, [], ∅, 0⟩)
  handler
    | .issue ctx c => fun ρ => do
      match ← ProbOracleComp.query (HonestQuery.issue ctx c) with
      | none => pure (none, ρ)
      | some ir => pure (some ir, { ρ with ctxOf := ρ.ctxOf ++ [ctx] })
    | .rawIssue .. => fun ρ => pure (none, ρ)
    | .spendSign i sctx req params s => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        if i ∈ ρ.spent then pure (none, ρ)
        else
          match ρ.ctxOf[i]? with
          | none => pure (none, ρ)
          | some ctx => do
            match ← ProbOracleComp.query (HonestQuery.reveal (w := w) (T := T) i) with
            | none => pure (none, ρ)
            | some cred =>
              if s ≤ (S.balance cred).val then do
                let ρ' := { ρ with spent := insert i ρ.spent }
                match ← ProbOracleComp.sample
                    (S.present pp ρ.pk ctx (B.spendDigest sctx sb) cred s) with
                | none => pure (none, ρ')
                | some (_, pres) => pure (some pres, ρ')
              else pure (none, ρ)
    | .present i sctx req params s r => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        if i ∈ ρ.spent then pure (none, ρ)
        else do
          let ans ← ProbOracleComp.query
            (HonestQuery.present (w := w) i (B.spendDigest sctx sb) s r)
          pure (ans, ρ)
    | .submit ctx sctx req params s pres => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb => do
        let ok ← ProbOracleComp.query
          (HonestQuery.submit (w := w) ctx (B.spendDigest sctx sb) s pres)
        if ok then pure (some (pub.parseNf pres, ρ.subCount), { ρ with subCount := ρ.subCount + 1 })
        else pure (none, ρ)
    | .refund .. => fun ρ => pure (none, ρ)
    | .finalize .. => fun ρ => pure (false, ρ)
    | .corruptClient i => fun ρ =>
      if i ∈ ρ.spent then pure (none, ρ)
      else do
        let c ← ProbOracleComp.query (HonestQuery.reveal (w := w) (T := T) i)
        pure (c, ρ)
  out _ _ := ()

/-- The `HonestAdversary` induced by a `SpendSignAdversary` via `spendHonestRed`. -/
def spendHonestAdv {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) : HonestAdversary w T :=
  fun pp => (spendHonestRed S pub B pol pp).adv (A pp)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- `spendHonestAdv` makes at most `q` `HonestQuery` calls when `A` makes at most `q` queries. -/
theorem isQueryBounded_spendHonestAdv {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w T SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (spendHonestAdv S pub B pol A pp pk).IsQueryBounded q := by
  have h := (spendHonestRed (Out := Out) S pub B pol pp).isQueryBounded_adv (k := 1)
    (fun qry ρ => by
      cases qry with
      | issue =>
        refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun o => ?_
        cases o <;> exact .pure _ 0
      | rawIssue | refund | finalize => exact .pure _ 1
      | spendSign =>
        simp only [spendHonestRed]
        split
        · exact .pure _ 1
        · split
          · exact .pure _ 1
          · split
            · exact .pure _ 1
            · refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun oc => ?_
              cases oc with
              | none => exact .pure _ 0
              | some _ =>
                dsimp only
                split
                · refine ProbOracleComp.isCostBounded_sample_bind fun op => ?_
                  cases op <;> exact .pure _ 0
                · exact .pure _ 0
      | present =>
        simp only [spendHonestRed]
        split
        · exact .pure _ 1
        · split
          · exact .pure _ 1
          · exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
      | submit =>
        simp only [spendHonestRed]
        split
        · exact .pure _ 1
        · refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun ok => ?_
          cases ok <;> exact .pure _ 0
      | corruptClient _ =>
        simp only [spendHonestRed]
        split
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0)
    (hA pp) pk
  rwa [Nat.one_mul] at h

/-- Common quotient view linking `SpendSignState` (in `.honest`) and
`SpendHonestState × HonestState`. -/
private structure S6View (T : ActTypes) where
  pk : T.PK
  sk : T.SK
  seen : List (T.Ctx × T.Nf)
  live : List (Option (T.Ctx × T.Cred))
  notes : List (Note T)
  subAcc : List (T.Ctx × T.Nf × ℕ)
  subCount : ℕ

private def slotToOpt : SpendClientSlot T → Option (T.Ctx × T.Cred)
  | .live _ ctx cred => some (ctx, cred)
  | _ => none

private def s6ViewOfSign (st : SpendSignState T SCtx Origin D) : S6View T :=
  ⟨st.pk, st.sk, st.ledger.seen, st.clients.map slotToOpt, st.plainNotes,
    st.submittedAccepted, st.subHandles.length⟩

private def maskSpent (spent : Finset ℕ) (cs : List (Option (T.Ctx × T.Cred))) :
    List (Option (T.Ctx × T.Cred)) :=
  (List.range cs.length).map fun i => if i ∈ spent then none else cs[i]?.join

private def s6ViewOfRed (rs : SpendHonestState T × HonestState T) : S6View T :=
  ⟨rs.2.pk, rs.2.sk, rs.2.seen, maskSpent rs.1.spent rs.2.clients, rs.2.notes,
    rs.2.accepted, rs.1.subCount⟩

private structure S6RedInv (rs : SpendHonestState T × HonestState T) : Prop where
  pk_eq : rs.1.pk = rs.2.pk
  len_eq : rs.1.ctxOf.length = rs.2.clients.length
  ctx_eq : ∀ (i : ℕ) ctx cred,
    rs.2.clients[i]? = some (some (ctx, cred)) → rs.1.ctxOf[i]? = some ctx
  spent_lt : ∀ i ∈ rs.1.spent, i < rs.2.clients.length

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem maskSpent_getElem? (spent : Finset ℕ) (cs : List (Option (T.Ctx × T.Cred)))
    (i : ℕ) :
    (maskSpent spent cs)[i]? =
      if i < cs.length then some (if i ∈ spent then none else cs[i]?.join) else none := by
  by_cases hi : i < cs.length
  · simp [maskSpent, hi]
  · simp [maskSpent, hi]

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem maskSpent_append_singleton (spent : Finset ℕ)
    (cs : List (Option (T.Ctx × T.Cred))) (v : Option (T.Ctx × T.Cred))
    (hlt : ∀ i ∈ spent, i < cs.length) :
    maskSpent spent (cs ++ [v]) = maskSpent spent cs ++ [v] := by
  apply List.ext_getElem?
  intro i
  rw [maskSpent_getElem?, List.length_append, List.length_singleton]
  have hlen : (maskSpent spent cs).length = cs.length := by simp [maskSpent]
  by_cases hi : i < cs.length
  · have hi' : i < (maskSpent spent cs).length := hlen.symm ▸ hi
    simp only [ite_eq_left (Nat.lt_succ_of_lt hi), List.getElem?_append_left hi,
      List.getElem?_append_left hi', maskSpent_getElem?, ite_eq_left hi]
  · by_cases heq : i = cs.length
    · subst heq
      have hns : cs.length ∉ spent := fun hm => Nat.lt_irrefl _ (hlt _ hm)
      simp only [ite_eq_left (Nat.lt_succ_self _), ite_eq_right hns,
        List.getElem?_append_right (le_of_eq hlen), List.getElem?_append_right le_rfl,
        hlen, Nat.sub_self, List.getElem?_cons_zero, Option.join_some]
    · have hgt : ¬(i < cs.length + 1) := by omega
      rw [ite_eq_right hgt, List.getElem?_append_right (by omega), hlen,
        List.getElem?_eq_none (by simp; omega)]

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem maskSpent_set (spent : Finset ℕ) (cs : List (Option (T.Ctx × T.Cred)))
    (i : ℕ) (v : Option (T.Ctx × T.Cred)) (hni : i ∉ spent) :
    maskSpent spent (cs.set i v) = (maskSpent spent cs).set i v := by
  apply List.ext_getElem?
  intro j
  have hlen : (maskSpent spent cs).length = cs.length := by simp [maskSpent]
  simp only [maskSpent_getElem?, List.length_set, List.getElem?_set, hlen]
  by_cases hj : j < cs.length
  · by_cases hij : i = j
    · subst hij; simp [hni, hj]
    · simp [hij, hj]
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij, hj]

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem maskSpent_insert (spent : Finset ℕ) (cs : List (Option (T.Ctx × T.Cred)))
    (i : ℕ) :
    maskSpent (insert i spent) cs = (maskSpent spent cs).set i none := by
  apply List.ext_getElem?
  intro j
  have hlen : (maskSpent spent cs).length = cs.length := by simp [maskSpent]
  simp only [maskSpent_getElem?, List.getElem?_set, hlen]
  by_cases hj : j < cs.length
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij, Ne.symm hij, hj]
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij, hj]

private def s6ViewOracle (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) :
    (q : SpendSignQuery w T SCtx Origin D) → StateT (S6View T) ProbComp q.Reply
  | .issue ctx c => fun v => do
    let (ist, ireq) ← S.issueReq pp v.pk ctx c
    match ← S.issue pp v.sk ctx c ireq with
    | none => pure (none, v)
    | some resp =>
      match S.finalizeIssue pp v.pk ctx c ist resp with
      | none => pure (some (ireq, resp), { v with live := v.live ++ [none] })
      | some cred =>
        pure (some (ireq, resp), { v with
          live := v.live ++ [some (ctx, cred)]
          notes := ⟨ctx, S.nullifier cred, (S.balance cred).val⟩ :: v.notes })
  | .rawIssue .. => fun v => pure (none, v)
  | .spendSign i sctx req params s => fun v =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, v)
    | some sb =>
      match v.live[i]? with
      | some (some (ctx, cred)) =>
        if s ≤ (S.balance cred).val then do
          match ← S.present pp v.pk ctx (B.spendDigest sctx sb) cred s with
          | none => pure (none, { v with live := v.live.set i none })
          | some (_, pres) => pure (some pres, { v with live := v.live.set i none })
        else pure (none, v)
      | _ => pure (none, v)
  | .present i sctx req params s r => fun v =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, v)
    | some sb =>
      match v.live[i]? with
      | some (some (ctx, cred)) =>
        if ((S.balance cred).update s r).isSome then do
          let v := { v with live := v.live.set i none }
          let chal := B.spendDigest sctx sb
          match ← S.present pp v.pk ctx chal cred s with
          | none => pure (none, v)
          | some (ps, pres) =>
            match S.verify pp v.sk ctx chal pres with
            | none => pure (some (pres, none), v)
            | some (nf, s') =>
              if s' = s ∧ (ctx, nf) ∉ v.seen then do
                let v := { v with seen := (ctx, nf) :: v.seen }
                match ← S.update pp v.sk ctx pres r with
                | none => pure (some (pres, none), v)
                | some u =>
                  match S.finalizeUpdate pp v.pk ctx ps u with
                  | none => pure (some (pres, some u), v)
                  | some cred' =>
                    pure (some (pres, some u), { v with
                      live := v.live.set i (some (ctx, cred'))
                      notes := ⟨ctx, S.nullifier cred', (S.balance cred').val⟩ :: v.notes })
              else pure (some (pres, none), v)
        else pure (none, v)
      | _ => pure (none, v)
  | .submit ctx sctx req params s pres => fun v =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, v)
    | some sb =>
      match S.verify pp v.sk ctx (B.spendDigest sctx sb) pres with
      | none => pure (none, v)
      | some (nf, s') =>
        if s' = s ∧ (ctx, nf) ∉ v.seen then
          pure (some (nf, v.subCount), { v with
            seen := (ctx, nf) :: v.seen
            subAcc := (ctx, nf, s) :: v.subAcc
            subCount := v.subCount + 1 })
        else pure (none, v)
  | .refund .. => fun v => pure (none, v)
  | .finalize .. => fun v => pure (false, v)
  | .corruptClient i => fun v =>
    match v.live[i]? with
    | some (some (_, cred)) => pure (some cred, v)
    | _ => pure (none, v)

private def s6ViewGame {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) (zero : Bool) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (S6View T) T.PK Out where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, ⟨pk, sk, [], [], [], [], 0⟩)
  oracle := s6ViewOracle S B pol pp
  finish _ v :=
    if zero then decide (∃ a ∈ v.subAcc, SpendsRevoked v.notes a.1 a.2.1 a.2.2)
    else decide (∃ a ∈ v.subAcc, ¬Covered v.notes a.1 a.2.1 a.2.2)

/-- `Finalize` predicate for `S6` over `submit`-accepted entries of `spendSignGame`. -/
def spendS6Finish (zero : Bool) {Out : Type} (_ : Out)
    (st : SpendSignState T SCtx Origin D) : Bool :=
  if zero then decide (∃ a ∈ st.submittedAccepted, SpendsRevoked st.plainNotes a.1 a.2.1 a.2.2)
  else decide (∃ a ∈ st.submittedAccepted, ¬Covered st.plainNotes a.1 a.2.1 a.2.2)

private theorem eval_spendSign_eq_s6View {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (zero : Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    ProbComp.eval ((spendSignGame S B pol .honest pp (spendS6Finish zero)).run A) =
      ProbComp.eval ((s6ViewGame S B pol pp zero).run A) := by
  refine OracleGame.eval_run_eq_of_represent _ _ s6ViewOfSign ?_ ?_ (fun _ _ => rfl) A
  · simp only [spendSignGame, s6ViewGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rfl
  · intro q st
    cases q with
    | issue ctx c =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        s6ViewOfSign, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ist, ireq⟩ => congrArg _ (funext fun o => ?_))
      cases o with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, SpendSignState.plainNotes,
          SpendSignState.submittedAccepted]
      | some resp =>
        dsimp only
        cases S.finalizeIssue pp st.pk ctx c ist resp <;>
          simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, Ledger.grant, slotToOpt,
            SpendSignState.plainNotes, TrackedNote.toNote, SpendSignState.submittedAccepted]
    | rawIssue | refund | finalize =>
      simp [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        s6ViewOfSign, List.getElem?_map]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
      | some sb =>
        dsimp only
        rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, slotToOpt]
        · simp only [Option.map_some, slotToOpt]
          split_ifs
          · simp only [ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun op => ?_)
            cases op <;> simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set,
              slotToOpt, SpendSignState.plainNotes, SpendSignState.submittedAccepted]
          · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, slotToOpt]
    | present i sctx req params s r =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        s6ViewOfSign, List.getElem?_map]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
      | some sb =>
        dsimp only
        rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, slotToOpt]
        · simp only [Option.map_some, slotToOpt]
          split_ifs
          · simp only [ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun op => ?_)
            cases op with
            | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set, slotToOpt,
                SpendSignState.plainNotes, SpendSignState.submittedAccepted]
            | some psp =>
              obtain ⟨ps, pres⟩ := psp
              dsimp only
              cases S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
              | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set,
                  slotToOpt, SpendSignState.plainNotes, SpendSignState.submittedAccepted]
              | some ns =>
                obtain ⟨nf, s'⟩ := ns
                dsimp only
                split_ifs
                · simp only [ProbComp.eval_bind, PMF.map_bind]
                  refine congrArg _ (funext fun ou => ?_)
                  cases ou with
                  | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set,
                      slotToOpt, Ledger.accept, SpendSignState.plainNotes,
                      SpendSignState.submittedAccepted]
                  | some u =>
                    dsimp only
                    cases S.finalizeUpdate pp st.pk ctx ps u <;>
                      simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set,
                        slotToOpt, Ledger.accept, Ledger.refund, SpendSignState.plainNotes,
                        TrackedNote.toNote, SpendSignState.submittedAccepted]
                · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, List.map_set, slotToOpt,
                    SpendSignState.plainNotes, SpendSignState.submittedAccepted]
          · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
        · simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, slotToOpt]
    | submit ctx sctx req params s pres =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        s6ViewOfSign]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
      | some sb =>
        dsimp only
        cases S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
        | none => simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign]
        | some ns =>
          obtain ⟨nf, s'⟩ := ns
          dsimp only
          split_ifs <;> simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, Ledger.accept,
            SpendSignState.plainNotes, SpendSignState.submittedAccepted]
    | corruptClient i =>
      simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle, s6ViewGame, s6ViewOracle,
        s6ViewOfSign, List.getElem?_map]
      rcases st.clients[i]? with _ | _ | _ | _ <;>
        simp [ProbComp.eval_pure, PMF.pure_map, s6ViewOfSign, slotToOpt, SpendSignState.plainNotes,
          SpendSignState.submittedAccepted]

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem s6RedInv_set_none {rs : SpendHonestState T × HonestState T} (h : S6RedInv rs)
    (i : ℕ) (seen' : List (T.Ctx × T.Nf)) :
    S6RedInv (rs.1, { rs.2 with seen := seen', clients := rs.2.clients.set i none }) := by
  refine ⟨h.pk_eq, by simp [h.len_eq], fun j c cr hj => ?_, fun j hj => by
    simpa using h.spent_lt j hj⟩
  by_cases hij : i = j
  · subst hij; simp [List.getElem?_set] at hj
  · rw [List.getElem?_set_ne hij] at hj; exact h.ctx_eq j c cr hj

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem s6RedInv_set_same {rs : SpendHonestState T × HonestState T} (h : S6RedInv rs)
    {i : ℕ} {ctx : T.Ctx} (hctx : rs.1.ctxOf[i]? = some ctx) (cred' : T.Cred)
    (seen' : List (T.Ctx × T.Nf)) (notes' : List (Note T)) :
    S6RedInv (rs.1, { rs.2 with
      seen := seen', clients := (rs.2.clients.set i none).set i (some (ctx, cred')),
      notes := notes' }) := by
  refine ⟨h.pk_eq, by simp [h.len_eq], fun j c cr hj => ?_, fun j hj => by
    simpa using h.spent_lt j hj⟩
  by_cases hij : i = j
  · subst hij
    simp only [List.getElem?_set, ↓reduceIte, List.length_set] at hj
    split_ifs at hj
    cases hj; exact hctx
  · rw [List.getElem?_set_ne hij, List.getElem?_set_ne hij] at hj
    exact h.ctx_eq j c cr hj

private theorem s6Red_step_present {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (zero : Bool) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
    (s r : ℕ) (rs : SpendHonestState T × HonestState T) (hrs : S6RedInv rs) :
    let G := (spendHonestRed (Out := Out) S pub B pol pp).game (honestGame S pp zero)
    (G.oracleLaw (.present i sctx req params s r) rs).map (Prod.map id s6ViewOfRed) =
        (s6ViewGame (Out := Out) S B pol pp zero).oracleLaw (.present i sctx req params s r)
          (s6ViewOfRed rs) ∧
      ∀ z ∈ (G.oracleLaw (.present i sctx req params s r) rs).support, S6RedInv z.2 := by
  simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, honestGame, s6ViewGame,
    s6ViewOracle]
  cases pol.checkReq B.bodyHash req params with
  | none =>
    refine ⟨by simp [PMF.pure_map], fun z hz => ?_⟩
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz; exact hrs
  | some sb =>
    dsimp only
    by_cases hsp : i ∈ rs.1.spent
    · have hlt := hrs.spent_lt i hsp
      have hget : (s6ViewOfRed rs).live[i]? = some none := by
        simp [s6ViewOfRed, maskSpent_getElem?, hlt, hsp]
      refine ⟨by simp [hsp, hget, PMF.pure_map], fun z hz => ?_⟩
      simp only [hsp, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz; exact hrs
    · have hget : (s6ViewOfRed rs).live[i]? = rs.2.clients[i]? := by
        simp only [s6ViewOfRed, maskSpent_getElem?, hsp, ↓reduceIte]
        by_cases hlt : i < rs.2.clients.length
        · rw [ite_eq_left hlt, List.getElem?_eq_getElem hlt, Option.join_some]
        · rw [ite_eq_right hlt, List.getElem?_eq_none (Nat.not_lt.mp hlt)]
      simp only [hsp, ↓reduceIte, hget, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, run_honestOracle S pp]
      simp only [honestOracle]
      rcases hci : rs.2.clients[i]? with _ | _ | ⟨ctx, cred⟩
      · refine ⟨by simp [PMF.pure_map], fun z hz => by
          simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz; exact hrs⟩
      · refine ⟨by simp [PMF.pure_map], fun z hz => by
          simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz; exact hrs⟩
      · have hctx := hrs.ctx_eq i ctx cred hci
        dsimp only
        split_ifs
        · constructor
          · simp only [bind_assoc, map_bind, ProbComp.eval_bind, PMF.map_bind, s6ViewOfRed]
            refine congrArg _ (funext fun op => ?_)
            cases op with
            | none => simp [PMF.pure_map, s6ViewOfRed, maskSpent_set _ _ _ _ hsp]
            | some psp =>
              obtain ⟨ps, pres⟩ := psp
              dsimp only
              cases S.verify pp rs.2.sk ctx (B.spendDigest sctx sb) pres with
              | none => simp [PMF.pure_map, s6ViewOfRed, maskSpent_set _ _ _ _ hsp]
              | some ns =>
                obtain ⟨nf, s'⟩ := ns
                dsimp only
                by_cases hc : s' = s ∧ (ctx, nf) ∉ rs.2.seen
                · simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte,
                    ProbComp.eval_bind, PMF.bind_bind]
                  refine congrArg _ (funext fun ou => ?_)
                  cases ou with
                  | none => simp [PMF.pure_map, s6ViewOfRed, maskSpent_set _ _ _ _ hsp]
                  | some u =>
                    dsimp only
                    cases S.finalizeUpdate pp rs.2.pk ctx ps u <;>
                      simp [PMF.pure_map, s6ViewOfRed, maskSpent_set _ _ _ _ hsp,
                        HonestState.addNote]
                · simp [hc, PMF.pure_map, s6ViewOfRed, maskSpent_set _ _ _ _ hsp]
          · intro z hz
            simp only [bind_assoc, map_bind] at hz
            supp_cases hz with ⟨op, -, a, ha, rfl⟩
            cases op with
            | none =>
              supp_cases ha
              exact s6RedInv_set_none hrs i rs.2.seen
            | some psp =>
              obtain ⟨ps, pres⟩ := psp
              dsimp only at ha
              cases hv : S.verify pp rs.2.sk ctx (B.spendDigest sctx sb) pres with
              | none =>
                simp only [hv] at ha; supp_cases ha
                exact s6RedInv_set_none hrs i rs.2.seen
              | some ns =>
                obtain ⟨nf, s'⟩ := ns
                simp only [hv] at ha
                split_ifs at ha
                · supp_cases ha with ⟨ou, -, ha⟩
                  cases ou with
                  | none =>
                    supp_cases ha
                    exact s6RedInv_set_none hrs i ((ctx, nf) :: rs.2.seen)
                  | some u =>
                    dsimp only at ha
                    cases hfu : S.finalizeUpdate pp rs.2.pk ctx ps u with
                    | none =>
                      simp only [hfu] at ha; supp_cases ha
                      exact s6RedInv_set_none hrs i ((ctx, nf) :: rs.2.seen)
                    | some cred' =>
                      simp only [hfu, HonestState.addNote] at ha; supp_cases ha
                      exact s6RedInv_set_same hrs hctx cred' _ _
                · supp_cases ha
                  exact s6RedInv_set_none hrs i rs.2.seen
        · refine ⟨by simp [PMF.pure_map], fun z hz => by
            simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hrs⟩

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem s6ViewOfRed_live_of_not_mem (rs : SpendHonestState T × HonestState T)
    {i : ℕ} (hsp : i ∉ rs.1.spent) : (s6ViewOfRed rs).live[i]? = rs.2.clients[i]? := by
  simp only [s6ViewOfRed, maskSpent_getElem?, hsp, ↓reduceIte]
  by_cases hlt : i < rs.2.clients.length
  · rw [ite_eq_left hlt, List.getElem?_eq_getElem hlt, Option.join_some]
  · rw [ite_eq_right hlt, List.getElem?_eq_none (Nat.not_lt.mp hlt)]

private theorem eval_s6Red_eq_s6View {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (zero : Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    ProbComp.eval (((spendHonestRed S pub B pol pp).game (honestGame S pp zero)).run A) =
      ProbComp.eval ((s6ViewGame S B pol pp zero).run A) := by
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    ((spendHonestRed (Out := Out) S pub B pol pp).game (honestGame S pp zero))
    (s6ViewGame S B pol pp zero) s6ViewOfRed S6RedInv ?_ ?_ ?_ A
  · rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]; rfl
  · simp only [Reduction.game, spendHonestRed, honestGame, s6ViewGame, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro ps hps
    simp only [Reduction.game, spendHonestRed, honestGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨ks, -, rfl⟩
    exact ⟨rfl, rfl, by simp, by simp⟩
  · intro q rs hrs
    cases q with
    | issue ctx c =>
      simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, honestGame,
        s6ViewGame, s6ViewOracle, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
        StateT.run_bind, run_honestOracle S pp]
      simp only [honestOracle, bind_assoc, map_bind]
      constructor
      · simp only [ProbComp.eval_bind, PMF.map_bind, s6ViewOfRed]
        refine congrArg _ (funext fun ⟨ist, ireq⟩ => congrArg _ (funext fun o => ?_))
        cases o with
        | none => simp [PMF.pure_map, s6ViewOfRed]
        | some resp =>
          dsimp only
          cases S.finalizeIssue pp rs.2.pk ctx c ist resp <;>
            simp [PMF.pure_map, s6ViewOfRed, maskSpent_append_singleton _ _ _ hrs.spent_lt,
              HonestState.addNote]
      · intro z hz
        supp_cases hz with ⟨ir, -, o, -, a, ha, a₁, ha₁, rfl⟩
        cases o with
        | none =>
          supp_cases ha
          simp only [ProbOracleComp.runState_pure, StateT.run_pure] at ha₁
          supp_cases ha₁; exact hrs
        | some resp =>
          have happ (v : Option (T.Ctx × T.Cred)) (hv : ∀ c' cr, v = some (c', cr) → c' = ctx) :
              ∀ (j : ℕ) c' cr, (rs.2.clients ++ [v])[j]? = some (some (c', cr)) →
                (rs.1.ctxOf ++ [ctx])[j]? = some c' := by
            intro j c' cr hj
            by_cases hlt : j < rs.2.clients.length
            · rw [List.getElem?_append_left hlt] at hj
              rw [List.getElem?_append_left (hrs.len_eq ▸ hlt)]
              exact hrs.ctx_eq j c' cr hj
            · rw [List.getElem?_append_right (Nat.not_lt.mp hlt)] at hj
              by_cases heq : j = rs.2.clients.length
              · subst heq
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
                rw [List.getElem?_append_right (le_of_eq hrs.len_eq), hrs.len_eq, Nat.sub_self,
                  List.getElem?_cons_zero, hv c' cr hj]
              · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
          dsimp only at ha
          cases hfi : S.finalizeIssue pp rs.2.pk ctx c ir.1 resp with
          | none =>
            simp only [hfi] at ha; supp_cases ha
            simp only [ProbOracleComp.runState_pure, StateT.run_pure] at ha₁
            supp_cases ha₁
            exact ⟨hrs.pk_eq, by simp [hrs.len_eq], happ none (by simp),
              fun j hj => by simpa using Nat.lt_succ_of_lt (hrs.spent_lt j hj)⟩
          | some cred =>
            simp only [hfi, HonestState.addNote] at ha; supp_cases ha
            simp only [ProbOracleComp.runState_pure, StateT.run_pure] at ha₁
            supp_cases ha₁
            exact ⟨hrs.pk_eq, by simp [hrs.len_eq],
              happ (some (ctx, cred)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).1.symm),
              fun j hj => by simpa using Nat.lt_succ_of_lt (hrs.spent_lt j hj)⟩
    | rawIssue | refund | finalize =>
      refine ⟨by simp [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, s6ViewGame,
        s6ViewOracle, PMF.pure_map], fun z hz => ?_⟩
      simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed,
        ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz; exact hrs
    | spendSign i sctx req params s =>
      simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, honestGame,
        s6ViewGame, s6ViewOracle]
      cases pol.checkReq B.bodyHash req params with
      | none =>
        refine ⟨by simp [PMF.pure_map], fun z hz => by
          simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
      | some sb =>
        dsimp only
        by_cases hsp : i ∈ rs.1.spent
        · have hget : (s6ViewOfRed rs).live[i]? = some none := by
            simp [s6ViewOfRed, maskSpent_getElem?, hrs.spent_lt i hsp, hsp]
          refine ⟨by simp [hsp, hget, PMF.pure_map], fun z hz => by
            simp only [hsp, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
        · have hget := s6ViewOfRed_live_of_not_mem rs hsp
          simp only [hsp, ↓reduceIte, hget]
          cases hco : rs.1.ctxOf[i]? with
          | none =>
            have hnone : rs.2.clients[i]? = none := by
              rw [List.getElem?_eq_none_iff] at hco ⊢; have := hrs.len_eq; omega
            refine ⟨by simp [hnone, PMF.pure_map], fun z hz => by
              simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
                ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
          | some ctx₀ =>
            simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
              run_honestOracle S pp]
            simp only [honestOracle]
            rcases hci : rs.2.clients[i]? with _ | _ | ⟨ctx, cred⟩
            · refine ⟨by simp [PMF.pure_map], fun z hz => by
                simp only [pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
                  ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
            · refine ⟨by simp [PMF.pure_map], fun z hz => by
                simp only [pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
                  ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
            · have hceq : ctx₀ = ctx := Option.some.inj (hco.symm.trans (hrs.ctx_eq i ctx cred hci))
              subst hceq
              have hilt : i < rs.2.clients.length :=
                List.getElem?_eq_some_iff.mp hci |>.1
              simp only [pure_bind]
              split_ifs
              · constructor
                · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
                    ProbComp.eval_bind, PMF.map_bind, s6ViewOfRed, hrs.pk_eq]
                  refine congrArg _ (funext fun op => ?_)
                  cases op <;> simp [PMF.pure_map, s6ViewOfRed, maskSpent_insert]
                · intro z hz
                  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind] at hz
                  supp_cases hz with ⟨op, -, a, ha, rfl⟩
                  have hinv' : S6RedInv ({ rs.1 with spent := insert i rs.1.spent }, rs.2) :=
                    ⟨hrs.pk_eq, hrs.len_eq, hrs.ctx_eq, fun j hj => by
                      rcases Finset.mem_insert.mp hj with rfl | hj
                      · exact hilt
                      · exact hrs.spent_lt j hj⟩
                  cases op <;>
                    (simp only [ProbOracleComp.runState_pure, StateT.run_pure] at ha;
                     supp_cases ha; exact hinv')
              · refine ⟨by simp [PMF.pure_map], fun z hz => by
                  simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
                    ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
    | present i sctx req params s r =>
      exact s6Red_step_present S pub B pol pp zero i sctx req params s r rs hrs
    | submit ctx sctx req params s pres =>
      simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, honestGame,
        s6ViewGame, s6ViewOracle]
      cases pol.checkReq B.bodyHash req params with
      | none =>
        refine ⟨by simp [PMF.pure_map], fun z hz => by
          simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
      | some sb =>
        simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          run_honestOracle S pp]
        simp only [honestOracle]
        cases hv : S.verify pp rs.2.sk ctx (B.spendDigest sctx sb) pres with
        | none =>
          refine ⟨by simp [s6ViewOfRed, hv, PMF.pure_map], fun z hz => by
            simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
              StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hrs⟩
        | some ns =>
          obtain ⟨nf, s'⟩ := ns
          have hnf := pub.verify_nf pp rs.2.sk ctx (B.spendDigest sctx sb) pres nf s' hv
          dsimp only
          split_ifs with hc
          · have hns : (ctx, pub.parseNf pres) ∉ rs.2.seen := hnf ▸ hc.2
            refine ⟨by simp [s6ViewOfRed, hv, hc.1, hns, hnf, PMF.pure_map], fun z hz => by
              simp only [pure_bind, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
                map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
              subst hz; exact ⟨hrs.pk_eq, hrs.len_eq, hrs.ctx_eq, hrs.spent_lt⟩⟩
          · refine ⟨by simp [s6ViewOfRed, hv, hc, PMF.pure_map], fun z hz => by
              simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
                StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
              subst hz; exact hrs⟩
    | corruptClient i =>
      simp only [OracleGame.oracleLaw, reduction_game_oracle, spendHonestRed, honestGame,
        s6ViewGame, s6ViewOracle]
      by_cases hsp : i ∈ rs.1.spent
      · have hget : (s6ViewOfRed rs).live[i]? = some none := by
          simp [s6ViewOfRed, maskSpent_getElem?, hrs.spent_lt i hsp, hsp]
        refine ⟨by simp [hsp, hget, PMF.pure_map], fun z hz => by
          simp only [hsp, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hrs⟩
      · have hget := s6ViewOfRed_live_of_not_mem rs hsp
        simp only [hsp, ↓reduceIte, hget, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_pure, run_honestOracle S pp]
        simp only [honestOracle]
        rcases rs.2.clients[i]? with _ | _ | _ <;>
          refine ⟨by simp [PMF.pure_map], fun z hz => by
            simp only [pure_bind, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hrs⟩

private theorem eval_spendS6_eq_honest {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (zero : Bool)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    ProbComp.eval (spendSignExperiment S B pol .honest (spendS6Finish zero) A) =
      ProbComp.eval (honestExperiment S zero (spendHonestAdv S pub B pol A)) :=
  eval_bind_congr_of_support S.setup fun pp _ => by
    rw [eval_spendSign_eq_s6View, ← eval_s6Red_eq_s6View S pub, Reduction.run_game, spendHonestAdv]

/-- **MOLE-only Credential `S6` (revocation sticks, `mode = .honest`).** Given `PublicNullifier S`,
the probability that an accepted `submit` request spends `≥ 1` credit under a `(ctx, nf)` whose
matching honest Credentials in the final `notes` are nonempty and all have balance `0` (excluding
fresh nullifiers; see `moleOnly_act_S6_cover`) is at most `actHonestZeroForgeAdv`. -/
theorem moleOnly_act_S6 {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol .honest (spendS6Finish true) A] ≤
      actHonestZeroForgeAdv S (spendHonestAdv S pub B pol A) := by
  rw [actHonestZeroForgeAdv, eval_spendS6_eq_honest S pub B pol true A]

/-- **Stronger `S6` (honest-Credential coverage, `mode = .honest`).** Given `PublicNullifier S`,
the probability that an accepted `submit` request is not covered by any honest Credential in the
final `notes` (same context, same nullifier, balance `≥ s`) is at most `actHonestForgeAdv`. -/
theorem moleOnly_act_S6_cover {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol .honest (spendS6Finish false) A] ≤
      actHonestForgeAdv S (spendHonestAdv S pub B pol A) := by
  rw [actHonestForgeAdv, eval_spendS6_eq_honest S pub B pol false A]

/-- **`n`-Moderator `S6` with adaptive Moderator corruption (`mode = .honest`).** Given
`PublicNullifier S`, bounds `spendS6Finish true` at a single adversary-named uncorrupted Moderator
`m : Fin n` by the sum of `actHonestZeroForgeAdv` over `Fin n`. -/
theorem moleOnly_act_S6_multi {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (n : ℕ)
    (A : MultiSpendSignAdversary w T SCtx Origin D Out n) :
    Pr[multiSpendSignExperiment S B pol .honest n (spendS6Finish true) A] ≤
      ∑ m : Fin n, actHonestZeroForgeAdv S
        (spendHonestAdv S pub B pol
          (multiSpendSignReduction S B pol .honest n (spendS6Finish true) m A)) :=
  (pr_multiSpendSignExperiment_le S B pol .honest n _ A).trans
    (Finset.sum_le_sum fun _ _ => moleOnly_act_S6 S pub B pol _)

/-- **`S6` over all `st.accepted` (both `submit` and `present`, `mode = .honest`).** Given
`PublicNullifier S`, whenever honest `S.present` emits the signing Credential's own `parseNf`
(which holds for `voleAct`), every `present`-accepted entry is already covered by its
`TrackedNote`, so `¬Covered` against final-state `st.plainNotes` over all of `st.accepted` reduces
to `actHonestForgeAdv`. -/
theorem moleOnly_act_S6_all {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (hpres : ∀ pp pk ctx chal cred s ps pres,
      some (ps, pres) ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support →
      pub.parseNf pres = S.nullifier cred)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (∃ a ∈ st.accepted, ¬Covered st.plainNotes a.ctx a.nf a.s)) A] ≤
      actHonestForgeAdv S (spendHonestAdv S pub B pol A) := by
  refine le_trans ?_ (moleOnly_act_S6_cover S pub B pol A)
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol .honest pp fun _ st =>
      decide (∃ a ∈ st.accepted, ¬Covered st.plainNotes a.ctx a.nf a.s)).run (A pp))
    (Y := fun _ pp => (spendSignGame S B pol .honest pp (spendS6Finish false)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      let Inv (st : SpendSignState T SCtx Origin D) : Prop :=
        SpendSignInv S B pol pp st ∧
          ∀ a ∈ st.accepted, a.fromSubmit = false → Covered st.plainNotes a.ctx a.nf a.s
      have hcov_mono : ∀ {ns : List (TrackedNote T)} {n : TrackedNote T} {c nf s},
          Covered (ns.map TrackedNote.toNote) c nf s →
          Covered ((n :: ns).map TrackedNote.toNote) c nf s := by
        rintro ns n c nf s ⟨m, hm, h1, h2, h3⟩
        exact ⟨m, List.mem_cons_of_mem _ hm, h1, h2, h3⟩
      have hinv : ∀ z ∈ ((spendSignGame S B pol .honest pp (spendS6Finish false)).law
          (A pp)).support, Inv z.2 := by
        refine OracleGame.forall_mem_support_law _ Inv (fun ps hps => ?_) (fun q st hs z hz => ?_)
          (A pp)
        · simp only [spendSignGame] at hps
          supp_cases hps with ⟨ks, -, rfl⟩
          exact ⟨spendSignInv_empty S B pol pp ks.1 ks.2, by simp [SpendSignState.empty]⟩
        · refine ⟨spendSignInv_step S B pol .honest pp q hs.1 z hz, ?_⟩
          cases q with
          | issue ctx c =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            supp_cases hz with ⟨ir, -, o, -, hz⟩
            cases o with
            | none => supp_cases hz; exact hs.2
            | some resp =>
              dsimp only at hz
              cases hfi : S.finalizeIssue pp st.pk ctx c ir.1 resp with
              | none => simp only [hfi] at hz; supp_cases hz; exact hs.2
              | some _ =>
                simp only [hfi] at hz; supp_cases hz; exact fun a ha hf => hcov_mono (hs.2 a ha hf)
          | rawIssue | refund | finalize =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            supp_cases hz; exact hs.2
          | spendSign =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            split at hz
            · supp_cases hz; exact hs.2
            · split at hz
              · split_ifs at hz
                · supp_cases hz with ⟨op, -, hz⟩
                  cases op <;> supp_cases hz <;> exact hs.2
                · supp_cases hz; exact hs.2
              · supp_cases hz; exact hs.2
          | present i sctx req params s r =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            cases hchk : pol.checkReq B.bodyHash req params with
            | none => simp only [hchk] at hz; supp_cases hz; exact hs.2
            | some sb =>
              simp only [hchk] at hz
              split at hz
              next id ctx cred hci =>
                split_ifs at hz with hupd
                · supp_cases hz with ⟨op, hop, hz⟩
                  cases op with
                  | none => supp_cases hz; exact hs.2
                  | some psp =>
                    obtain ⟨ps, pres⟩ := psp
                    dsimp only at hz
                    cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
                    | none => simp only [hv] at hz; supp_cases hz; exact hs.2
                    | some ns =>
                      obtain ⟨nf, s'⟩ := ns
                      simp only [hv] at hz
                      split_ifs at hz with hc
                      · obtain ⟨rfl, -⟩ := hc
                        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hupd
                        have hsle := (Balance.update_eq_some_iff.mp hc').1
                        have hnf : nf = S.nullifier cred :=
                          (pub.verify_nf _ _ _ _ _ _ _ hv).trans (hpres _ _ _ _ _ _ _ _ hop)
                        have hnote := hs.1.live_in_notes id ctx cred (List.mem_of_getElem? hci)
                        have hnew : Covered st.plainNotes ctx nf s' :=
                          ⟨⟨ctx, S.nullifier cred, (S.balance cred).val⟩,
                            List.mem_map.mpr ⟨_, hnote, rfl⟩, rfl, hnf.symm, hsle⟩
                        have hstep : ∀ a ∈ (⟨ctx, nf, s', sctx, req, params, sb, pres, false⟩ ::
                            st.accepted), a.fromSubmit = false →
                            Covered st.plainNotes a.ctx a.nf a.s := by
                          intro a ha hf
                          rcases List.mem_cons.mp ha with rfl | ha
                          · exact hnew
                          · exact hs.2 a ha hf
                        supp_cases hz with ⟨ou, -, hz⟩
                        cases ou with
                        | none => supp_cases hz; exact hstep
                        | some u =>
                          dsimp only at hz
                          cases hfu : S.finalizeUpdate pp st.pk ctx ps u with
                          | none => simp only [hfu] at hz; supp_cases hz; exact hstep
                          | some _ =>
                            simp only [hfu] at hz; supp_cases hz
                            exact fun a ha hf => hcov_mono (hstep a ha hf)
                      · supp_cases hz; exact hs.2
                · supp_cases hz; exact hs.2
              next => supp_cases hz; exact hs.2
          | submit =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            split at hz
            · supp_cases hz; exact hs.2
            · split at hz
              · supp_cases hz; exact hs.2
              · split_ifs at hz
                · supp_cases hz
                  intro a ha hf
                  rcases List.mem_cons.mp ha with rfl | ha
                  · cases hf
                  · exact hs.2 a ha hf
                · supp_cases hz; exact hs.2
          | corruptClient _ =>
            simp only [OracleGame.oracleLaw, spendSignGame, spendSignOracle] at hz
            split at hz <;> supp_cases hz <;> exact hs.2
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol .honest pp (spendS6Finish false)) _ _ (A pp) fun z hz hw => by
          obtain ⟨a, ha, hunc⟩ := of_decide_eq_true hw
          cases hfs : a.fromSubmit with
          | false => exact absurd ((hinv z hz).2 a ha hfs) hunc
          | true =>
            simp only [spendS6Finish, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            exact ⟨(a.ctx, a.nf, a.s),
              List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hfs⟩, rfl⟩, hunc⟩
  exact pr_le_of_eval_le (by simpa [spendSignExperiment] using hsum)

/-! ### Request binding and non-transplantability -/

/-- `(ctx, nf)` belongs to at least one honest Credential in `st.notes`, and **no** honest
Credential in `st.notes` with `(ctx, nf)` has been leaked via `corruptClient`. Evaluated on the
final state, matching `Credential.SpendsRevoked`. -/
def UnrevealedHonestNf (st : SpendSignState T SCtx Origin D) (ctx : T.Ctx) (nf : T.Nf) : Prop :=
  (∃ n ∈ st.notes, n.ctx = ctx ∧ n.nf = nf) ∧
    ∀ n ∈ st.notes, n.ctx = ctx → n.nf = nf → n.id ∉ st.revealed

/-- Decidability of `UnrevealedHonestNf`. -/
instance instDecidableUnrevealedHonestNf (st : SpendSignState T SCtx Origin D) (ctx : T.Ctx)
    (nf : T.Nf) : Decidable (UnrevealedHonestNf st ctx nf) :=
  inferInstanceAs (Decidable ((∃ n ∈ st.notes, _) ∧ ∀ n ∈ st.notes, _))

/-- Accepted spend `a` carries an unrevealed honest `(ctx, nf)` and differs in `challenge_digest`
or spend amount `s` from every honest spend recorded in `st.signed` under `(a.ctx, a.nf)` (including
when no honest spend was ever emitted for `(a.ctx, a.nf)`). Does not check the change commitment
`com'` or proof `π`, so swapping `com'` alone is not captured. -/
def SpendChangedAt (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  UnrevealedHonestNf st a.ctx a.nf ∧
    ∀ e ∈ st.signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨ e.s ≠ a.s

/-- Decidability of `SpendChangedAt`. -/
instance instDecidableSpendChangedAt [DecidableEq T.Chal]
    (B : SpendReqBinding SCtx Origin D T.Chal) (st : SpendSignState T SCtx Origin D)
    (a : AcceptedSpend T SCtx Origin D) : Decidable (SpendChangedAt B st a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ st.signed, _))

/-- Some accepted spend in `st.accepted` satisfies `SpendChangedAt`. -/
def SpendChanged (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) : Prop :=
  ∃ a ∈ st.accepted, SpendChangedAt B st a

/-- Decidability of `SpendChanged`. -/
instance instDecidableSpendChanged [DecidableEq T.Chal]
    (B : SpendReqBinding SCtx Origin D T.Chal) (st : SpendSignState T SCtx Origin D) :
    Decidable (SpendChanged B st) :=
  inferInstanceAs (Decidable (∃ a ∈ st.accepted, _))

/-- **The Credential spend-binding advantage** of `A` in `spendSignGame`: the probability of getting
an unrevealed honest-nullifier spend accepted with a `challenge_digest` (or spend amount `s`) that
no honest spend-signing of `(ctx, nf)` used. Discharged to VOLE-ACT primitives in
`CredentialSpendBind.Discharge` for `mode = .honest`. -/
noncomputable def actBindAdv [DecidableEq T.Chal] {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[spendSignExperiment S B pol mode (fun _ st => decide (SpendChanged B st)) A]

/-- Request-level transplant event: some accepted spend `a` carries an unrevealed honest `(ctx, nf)`
and satisfies `diff e a` against every honest spend `e ∈ st.signed` sharing `(a.ctx, a.nf)`
(including when no honest spend was ever emitted for `(a.ctx, a.nf)`). -/
def FieldTransplanted (st : SpendSignState T SCtx Origin D)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool) : Prop :=
  ∃ a ∈ st.accepted, UnrevealedHonestNf st a.ctx a.nf ∧
    ∀ e ∈ st.signed, e.ctx = a.ctx → e.nf = a.nf → diff e a = true

/-- Decidability of `FieldTransplanted`. -/
instance instDecidableFieldTransplanted (st : SpendSignState T SCtx Origin D)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool) :
    Decidable (FieldTransplanted st diff) :=
  inferInstanceAs (Decidable (∃ a ∈ st.accepted, _ ∧ ∀ e ∈ st.signed, _))

/-- Stronger transplant event requiring at least one honest `SignedSpend` under `(a.ctx, a.nf)`
(used by `Necessity` to confirm genuine transplantation of an intercepted honest spend, not an
unsigned-nullifier forgery). -/
def SignedTransplanted (st : SpendSignState T SCtx Origin D)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool) : Prop :=
  ∃ a ∈ st.accepted, UnrevealedHonestNf st a.ctx a.nf ∧
    (∃ e ∈ st.signed, e.ctx = a.ctx ∧ e.nf = a.nf) ∧
    ∀ e ∈ st.signed, e.ctx = a.ctx → e.nf = a.nf → diff e a = true

/-- Decidability of `SignedTransplanted`. -/
instance instDecidableSignedTransplanted (st : SpendSignState T SCtx Origin D)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool) :
    Decidable (SignedTransplanted st diff) :=
  inferInstanceAs (Decidable (∃ a ∈ st.accepted, _ ∧ (∃ e ∈ st.signed, _) ∧ ∀ e ∈ st.signed, _))

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D] in
/-- Every `SignedTransplanted` trace satisfies `FieldTransplanted`. -/
theorem FieldTransplanted.of_signed {st : SpendSignState T SCtx Origin D}
    {diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool}
    (h : SignedTransplanted st diff) : FieldTransplanted st diff := by
  obtain ⟨a, ha, hu, -, hall⟩ := h
  exact ⟨a, ha, hu, hall⟩

/-- Scan a `SpendSignState` for the first `(signed, accepted)` pair colliding under
`B.pairDigest`, returning a trivial non-colliding fallback if none exists. -/
def findSpendDigestColl [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    (B : SpendReqBinding SCtx Origin D T.Chal) (st : SpendSignState T SCtx Origin D) :
    (SCtx × SignatureBase Origin D) × (SCtx × SignatureBase Origin D) :=
  match (st.signed.product st.accepted).find? fun ea =>
      decide ((ea.1.sctx, ea.1.sb) ≠ (ea.2.sctx, ea.2.sb) ∧
        B.spendDigest ea.1.sctx ea.1.sb = B.spendDigest ea.2.sctx ea.2.sb) with
  | some (e, a) => ((e.sctx, e.sb), (a.sctx, a.sb))
  | none => ((default, default), (default, default))

/-- Scan a `SpendSignState` for the first `(signed, accepted)` pair whose HTTP bodies collide under
`B.bodyHash`, returning `([], [])` if none exists. -/
def findSpendBodyColl (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) : OctetString × OctetString :=
  match (st.signed.product st.accepted).find? fun ea =>
      decide (ea.1.req.body ≠ ea.2.req.body ∧
        B.bodyHash ea.1.req.body = B.bodyHash ea.2.req.body) with
  | some (e, a) => (e.req.body, a.req.body)
  | none => ([], [])

/-- Explicit `B.pairDigest` collision finder built from one execution of `spendSignGame`. -/
def spendDigestCollFinder [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx] {Out : Type}
    (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (mode : SpendSignMode) (A : SpendSignAdversary w T SCtx Origin D Out) :
    ProbComp ((SCtx × SignatureBase Origin D) × (SCtx × SignatureBase Origin D)) :=
  S.setup >>= fun pp =>
    (spendSignGame S B pol mode pp fun _ _ => false).exec (A pp) >>= fun z =>
      pure (findSpendDigestColl B z.2)

/-- Explicit `B.bodyHash` collision finder built from one execution of `spendSignGame`. -/
def spendBodyCollFinder {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ProbComp (OctetString × OctetString) :=
  S.setup >>= fun pp =>
    (spendSignGame S B pol mode pp fun _ _ => false).exec (A pp) >>= fun z =>
      pure (findSpendBodyColl B z.2)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
private theorem findSpendDigestColl_wins [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    (B : SpendReqBinding SCtx Origin D T.Chal) {st : SpendSignState T SCtx Origin D}
    {e : SignedSpend T SCtx Origin D} {a : AcceptedSpend T SCtx Origin D}
    (he : e ∈ st.signed) (ha : a ∈ st.accepted)
    (hne : (e.sctx, e.sb) ≠ (a.sctx, a.sb))
    (heq : B.spendDigest e.sctx e.sb = B.spendDigest a.sctx a.sb) :
    let p := findSpendDigestColl B st
    p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2 := by
  dsimp only [findSpendDigestColl]
  cases hf : (st.signed.product st.accepted).find? fun ea =>
      decide ((ea.1.sctx, ea.1.sb) ≠ (ea.2.sctx, ea.2.sb) ∧
        B.spendDigest ea.1.sctx ea.1.sb = B.spendDigest ea.2.sctx ea.2.sb) with
  | none =>
    have h := List.find?_eq_none.mp hf (e, a) (List.mem_product.mpr ⟨he, ha⟩)
    simp [hne, heq] at h
  | some ea =>
    have h := List.find?_some hf
    exact of_decide_eq_true h

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] in
private theorem findSpendBodyColl_wins (B : SpendReqBinding SCtx Origin D T.Chal)
    {st : SpendSignState T SCtx Origin D}
    {e : SignedSpend T SCtx Origin D} {a : AcceptedSpend T SCtx Origin D}
    (he : e ∈ st.signed) (ha : a ∈ st.accepted)
    (hne : e.req.body ≠ a.req.body) (heq : B.bodyHash e.req.body = B.bodyHash a.req.body) :
    let p := findSpendBodyColl B st
    p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2 := by
  dsimp only [findSpendBodyColl]
  cases hf : (st.signed.product st.accepted).find? fun ea =>
      decide (ea.1.req.body ≠ ea.2.req.body ∧
        B.bodyHash ea.1.req.body = B.bodyHash ea.2.req.body) with
  | none =>
    have h := List.find?_eq_none.mp hf (e, a) (List.mem_product.mpr ⟨he, ha⟩)
    simp [hne, heq] at h
  | some ea =>
    have h := List.find?_some hf
    exact of_decide_eq_true h

section ReqBind

variable [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]

/-- General two-term request-binding lemma: any `diff` forcing `(e.sctx, e.sb) ≠ (a.sctx, a.sb)`
or `e.s ≠ a.s` is bounded by `actBindAdv + digestCollAdv B.pairDigest`. -/
theorem moleOnly_act_reqBind_of_pair_ne {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool)
    (hdiff : ∀ e a,
      pol.checkReq B.bodyHash e.req e.params = some e.sb →
      pol.checkReq B.bodyHash a.req a.params = some a.sb →
      diff e a = true → (e.sctx, e.sb) ≠ (a.sctx, a.sb) ∨ e.s ≠ a.s) :
    Pr[spendSignExperiment S B pol mode (fun _ st => decide (FieldTransplanted st diff)) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) := by
  let G (pp : T.PP) := spendSignGame S B pol mode pp (fun (_ : Out) _ => false)
  let g₀ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st => decide (SpendChanged B st)
  let g₁ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendDigestColl B st
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 2))
    (eval_bind_true_le_sum Finset.univ S.setup
      (X := fun pp => ((G pp).withFinish fun _ st =>
        decide (FieldTransplanted st diff)).run (A pp))
      (Y := fun i pp => match i with
        | 0 => ((G pp).withFinish g₀).run (A pp)
        | 1 => ((G pp).withFinish g₁).run (A pp))
      fun pp _ => by
        refine OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin 2)) (G pp) _
          (fun i : Fin 2 => match i with | 0 => g₀ | 1 => g₁) (A pp) fun z hz hw => ?_
        have hinv := spendSignGame_inv S B pol mode pp _ (A pp) z hz
        obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
        by_cases hch : SpendChangedAt B z.2 a
        · exact ⟨0, Finset.mem_univ _, decide_eq_true ⟨a, ha, hch⟩⟩
        · simp only [SpendChangedAt, hu, true_and, not_forall, not_or, not_not] at hch
          obtain ⟨e, he, hctx, hnf, hdeq, hseq⟩ := hch
          have hd := hdiff e a (hinv.signed_ok e he) (hinv.accepted_ok a ha).1 (hall e he hctx hnf)
          rcases hd with hpne | hsne
          · exact ⟨1, Finset.mem_univ _,
              decide_eq_true (findSpendDigestColl_wins B he ha hpne hdeq)⟩
          · exact absurd hseq hsne)
  rw [Fin.sum_univ_two] at hsum
  have hcoll : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (spendDigestCollFinder S B pol mode A) := by
    simp only [collExperiment, spendDigestCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    refine bind_congr fun pp => ?_
    exact OracleGame.run_eq_exec _ _
  dsimp only at hsum
  rw [hcoll] at hsum
  exact hsum

/-- General three-term request-binding lemma allowing a `bodyHash` collision when
`(e.sctx, e.sb) = (a.sctx, a.sb)`. -/
private theorem act_reqBind_of_pair_or_body {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool)
    (hdiff : ∀ e a,
      pol.checkReq B.bodyHash e.req e.params = some e.sb →
      pol.checkReq B.bodyHash a.req a.params = some a.sb →
      diff e a = true →
      (e.sctx, e.sb) ≠ (a.sctx, a.sb) ∨ e.s ≠ a.s ∨
        (e.req.body ≠ a.req.body ∧ B.bodyHash e.req.body = B.bodyHash a.req.body)) :
    Pr[spendSignExperiment S B pol mode (fun _ st => decide (FieldTransplanted st diff)) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) := by
  let G (pp : T.PP) := spendSignGame S B pol mode pp (fun (_ : Out) _ => false)
  let g₀ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st => decide (SpendChanged B st)
  let g₁ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendDigestColl B st
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  let g₂ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendBodyColl B st
    decide (p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2)
  have hthree := pr_bind_le_three S.setup
    (X := fun pp => ((G pp).withFinish fun _ st => decide (FieldTransplanted st diff)).run (A pp))
    (Y₀ := fun pp => ((G pp).withFinish g₀).run (A pp))
    (Y₁ := fun pp => ((G pp).withFinish g₁).run (A pp))
    (Y₂ := fun pp => ((G pp).withFinish g₂).run (A pp))
    fun pp => eval_run_true_le_three (G pp) _ g₀ g₁ g₂ (A pp) fun z hz hw => by
      have hinv := spendSignGame_inv S B pol mode pp _ (A pp) z hz
      obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
      by_cases hch : SpendChangedAt B z.2 a
      · exact .inl (decide_eq_true ⟨a, ha, hch⟩)
      · simp only [SpendChangedAt, hu, true_and, not_forall, not_or, not_not] at hch
        obtain ⟨e, he, hctx, hnf, hdeq, hseq⟩ := hch
        rcases hdiff e a (hinv.signed_ok e he) (hinv.accepted_ok a ha).1 (hall e he hctx hnf) with
          hpne | hsne | ⟨hbne, hbeq⟩
        · exact .inr (.inl (decide_eq_true (findSpendDigestColl_wins B he ha hpne hdeq)))
        · exact absurd hseq hsne
        · exact .inr (.inr (decide_eq_true (findSpendBodyColl_wins B he ha hbne hbeq)))
  have hc₁ : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (spendDigestCollFinder S B pol mode A) := by
    simp only [collExperiment, spendDigestCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  have hc₂ : (S.setup >>= fun pp => ((G pp).withFinish g₂).run (A pp)) =
      collExperiment B.bodyHash (spendBodyCollFinder S B pol mode A) := by
    simp only [collExperiment, spendBodyCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  rw [hc₁, hc₂] at hthree
  exact hthree

/-- **Signature-base binding for MOLE-only Credential spends.** -/
theorem moleOnly_act_reqBind_sigBase {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.sb ≠ a.sb))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) :=
  moleOnly_act_reqBind_of_pair_ne S B pol mode A _ fun _ _ _ _ h =>
    .inl fun hp => of_decide_eq_true h (congrArg Prod.snd hp)

/-- **Spend-context binding for MOLE-only Credential spends.** -/
theorem moleOnly_act_reqBind_spendCtx {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.sctx ≠ a.sctx))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) :=
  moleOnly_act_reqBind_of_pair_ne S B pol mode A _ fun _ _ _ _ h =>
    .inl fun hp => of_decide_eq_true h (congrArg Prod.fst hp)

/-- **Origin binding via `@authority` for MOLE-only Credential spends.** Requires
`pol.requireAuthority = true`; `Origin` models a canonicalized `host[:port]` under a fixed `https`
scheme (no `@scheme` component). Because one shared `pol` gates honest signers and `submit`,
cross-origin transplant of a signed request is non-trivial only when `pol.expectedOrigin = none`
(where `submit` does not pin `req.origin` to one RP). -/
theorem moleOnly_act_reqBind_origin {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hauth : pol.requireAuthority = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.req.origin ≠ a.req.origin))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) :=
  moleOnly_act_reqBind_of_pair_ne S B pol mode A _ fun _ _ he ha hd =>
    .inl fun hp => by
      have hsb := congrArg Prod.snd hp
      dsimp only at hsb
      exact of_decide_eq_true hd (origin_eq_of_sigBase_eq
        (VerifyPolicy.checkReq_eq_some_iff.mp he).2
        (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp ha).2)
        (VerifyPolicy.authority_mem_of_checkReq hauth he))

/-- **Covered-component binding for MOLE-only Credential spends.** Checks agreement on the honest
signed request's `e.params.components` only (same `ctx`, final-state logs). -/
theorem moleOnly_act_reqBind_covered {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (¬AgreeOnCovered e.req a.req e.params.components))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) :=
  moleOnly_act_reqBind_of_pair_ne S B pol mode A _ fun _ _ he ha hd =>
    .inl fun hp => by
      have hsb := congrArg Prod.snd hp
      dsimp only at hsb
      exact of_decide_eq_true hd (eq_params_and_agree_of_sigBase_eq
        (VerifyPolicy.checkReq_eq_some_iff.mp he).2
        (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp ha).2)).2

/-- **Carrier-mode binding (header vs. `;body` downgrade rejection) for Credential spends.**
Because one shared `pol` gates honest signers and `submit`, cross-carrier transplant of a signed
request is non-trivial only when `pol.expectedCarrier = none`. -/
theorem moleOnly_act_carrier_bind {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.params.carrier ≠ a.params.carrier))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) :=
  moleOnly_act_reqBind_of_pair_ne S B pol mode A _ fun _ _ he ha hd =>
    .inl fun hp => sigBase_carrier_ne
      (VerifyPolicy.checkReq_eq_some_iff.mp he).2
      (VerifyPolicy.checkReq_eq_some_iff.mp ha).2
      (of_decide_eq_true hd) (congrArg Prod.snd hp)

omit [DecidableEq SCtx] [Inhabited SCtx] in
/-- **Spend-amount binding (no hash-collision term).** Altering `s` on an unrevealed honest
nullifier is bounded directly by `actBindAdv`. -/
theorem moleOnly_act_reqBind_amount {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.s ≠ a.s))) A] ≤
      actBindAdv S B pol mode A := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (FieldTransplanted st fun e a => decide (e.s ≠ a.s))).run (A pp))
    (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChanged B st)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol mode pp fun _ _ => false) _ _ (A pp) fun z _ hw => by
          obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
          exact decide_eq_true ⟨a, ha, hu, fun e he hc hn =>
            .inr (of_decide_eq_true (hall e he hc hn))⟩
  exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindAdv] using hsum)

/-- **Body-tampering resistance for MOLE-only Credential spends.** When
`pol.requireContentDigest = true`, swapping the HTTP body under an unrevealed honest nullifier is
bounded by `actBindAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash`. Note that
`requireContentDigest = true` rejects bodyless `;body` requests (whose reconstructed
`contentDigest` is `none`); see `moleOnly_act_reqBind_body_strict` for bodyless `;body` support. -/
theorem moleOnly_act_reqBind_body {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hcd : pol.requireContentDigest = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.req.body ≠ a.req.body))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) :=
  act_reqBind_of_pair_or_body S B pol mode A _ fun e a he ha hd => by
    by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
    · have hsb : e.sb = a.sb := congrArg Prod.snd hp
      exact .inr (.inr ⟨of_decide_eq_true hd, bodyHash_eq_of_sigBase_eq
        (VerifyPolicy.checkReq_eq_some_iff.mp he).2
        (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp ha).2)
        (VerifyPolicy.contentDigest_mem_of_checkReq hcd he)
        (VerifyPolicy.contentDigestOk_of_checkReq he)
        (VerifyPolicy.contentDigestOk_of_checkReq ha)⟩)
    · exact .inl hp

/-- **Body-tampering resistance for MOLE-only Credential spends (including bodyless `;body`
requests).** When `pol.requireStrictBodyBound = true` (even with `requireContentDigest = false` and
`requireFullCoverage = false`, permitting uncovered headers and bodyless `;body` requests),
swapping the HTTP body under an unrevealed honest nullifier (same `ctx`, final-state logs) is
bounded by `actBindAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash`. -/
theorem moleOnly_act_reqBind_body_strict {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hsbb : pol.requireStrictBodyBound = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.req.body ≠ a.req.body))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) :=
  act_reqBind_of_pair_or_body S B pol mode A _ fun e a he ha hd => by
    by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
    · have hsb : e.sb = a.sb := congrArg Prod.snd hp
      rcases body_eq_or_coll_of_sigBase_eq
          (VerifyPolicy.checkReq_eq_some_iff.mp he).2
          (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp ha).2)
          (VerifyPolicy.strictBodyBound_of_checkReq hsbb he)
          (VerifyPolicy.strictBodyBound_of_checkReq hsbb ha) with hbeq | hcol
      · exact absurd hbeq (of_decide_eq_true hd)
      · exact .inr (.inr hcol)
    · exact .inl hp

/-- **MOLE-only Credential spend request binding (full request, spend context, signature base, and
spend amount).** When `pol.requireFullCoverage = true`, getting any distinct request `req' ≠ req`,
spend context `sctx' ≠ sctx`, signature base `sb' ≠ sb`, or spend amount `s' ≠ s` accepted under an
unrevealed honest `(ctx, nf)` (same `ctx`, final-state logs) is bounded by
`actBindAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash`. Does not bind the change
commitment `com'` or proof `π`, and does not authenticate `sctx`. -/
theorem moleOnly_act_reqBind {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) :=
  act_reqBind_of_pair_or_body S B pol mode A _ fun e a he ha hd => by
    by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
    · obtain ⟨hsc, hsb⟩ := Prod.mk.inj hp
      rcases eq_or_body_coll_of_sigBase_eq
          (VerifyPolicy.checkReq_eq_some_iff.mp he).2
          (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp ha).2)
          (VerifyPolicy.fullyCovered_of_checkReq hfc he)
          (VerifyPolicy.fullyCovered_of_checkReq hfc ha) with hreq | hcol
      · rcases of_decide_eq_true hd with h | h | h | h
        · exact absurd hreq h
        · exact absurd hsc h
        · exact absurd hsb h
        · exact .inr (.inl h)
      · exact .inr (.inr hcol)
    · exact .inl hp

/-- When `pol.requireFullCoverage = true` and `bodyHash` is injective, `moleOnly_act_reqBind`
simplifies to `actBindAdv + digestCollAdv B.pairDigest`. Note `Function.Injective B.bodyHash` is
vacuous for any finite `D` (including `Octets 32`). -/
theorem moleOnly_act_reqBind_of_bodyHash_inj {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (hbody : Function.Injective B.bodyHash)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) := by
  simpa only [digestCollAdv_eq_zero_of_injective hbody, NNReal.coe_zero, add_zero] using
    moleOnly_act_reqBind S B pol hfc mode A

/-- **`n`-Moderator `moleOnly_act_reqBind` with adaptive corruption of other Moderators.** Assuming
`pol.requireFullCoverage = true`, bounds full-request / `sctx` / `sb` / `s` transplant at a single
adversary-named uncorrupted Moderator `m : Fin n` by the sum over `Fin n`. -/
theorem moleOnly_act_reqBind_multi {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode) (n : ℕ)
    (A : MultiSpendSignAdversary w T SCtx Origin D Out n) :
    let fin : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
      decide (FieldTransplanted st fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))
    Pr[multiSpendSignExperiment S B pol mode n fin A] ≤
      ∑ m : Fin n,
        let Am := multiSpendSignReduction S B pol mode n fin m A
        (actBindAdv S B pol mode Am +
          (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode Am) : ℝ) +
          (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode Am) : ℝ)) :=
  (pr_multiSpendSignExperiment_le S B pol mode n _ A).trans
    (Finset.sum_le_sum fun _ _ => moleOnly_act_reqBind S B pol hfc mode _)

/-- **Setup-parameterized (keyed) `sigBase`-only `moleOnly_act_reqBind_sigBase` (in `ℝ≥0`).**
Averaging over `d ← setup n` (given to `A n d`) bounds `e.sb ≠ a.sb` only (omitting `req`, `sctx`,
`s`, and `body`) by undischarged `SpendChanged` plus `Cslib.Crypto.collisionGameFor` (not
`collisionGame`). Keeps `bodyHash` unkeyed, requires globally injective `hChal.encode` (so
`formatRfc9421` cannot be wrapped directly), and fixes `valid := fun _ _ _ => true` and
non-dependent `Digest := fun _ => T.Chal` (meaningful only as a concrete single-`n` bound when
`T.Chal` is fixed and finite, such as `ChallengeDigest`). -/
theorem moleOnly_act_reqBind_keyed {Param Out : Type} (S : ActScheme w T)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) T.Chal)
    (bodyHash : OctetString → D) (setup : ℕ → PMF Param) (pol : VerifyPolicy Origin)
    (mode : SpendSignMode) (A : ℕ → Param → SpendSignAdversary w T SCtx Origin D Out) (n : ℕ) :
    let Bd (d : Param) : SpendReqBinding SCtx Origin D T.Chal :=
      ⟨fun sctx sb => hChal.eval d (sctx, sb), bodyHash⟩
    Game.succProbability (Game.withSetup (setup n) fun d =>
        spendSignExperiment S (Bd d) pol mode (fun _ st =>
          decide (FieldTransplanted st fun e a => decide (e.sb ≠ a.sb))) (A n d)) ≤
      Game.succProbability (Game.withSetup (setup n) fun d =>
        spendSignExperiment S (Bd d) pol mode (fun _ st =>
          decide (SpendChanged (Bd d) st)) (A n d)) +
      Game.succProbability (collisionGameFor (Digest := fun _ => T.Chal) setup hChal.evalBits
        (fun _ _ _ => true)
        (hChal.toFinder fun m d =>
          spendDigestCollFinder S (Bd d) pol mode (A m d)) n) := by
  dsimp only
  rw [← hChal.keyedCollAdv_eq_collisionGameFor]
  let Bd (d : Param) : SpendReqBinding SCtx Origin D T.Chal :=
    ⟨fun sctx sb => hChal.eval d (sctx, sb), bodyHash⟩
  have hle : (Game.withSetup (setup n) fun d =>
        spendSignExperiment S (Bd d) pol mode (fun _ st =>
          decide (FieldTransplanted st fun e a => decide (e.sb ≠ a.sb))) (A n d)) true ≤
      (Game.withSetup (setup n) fun d =>
        spendSignExperiment S (Bd d) pol mode (fun _ st =>
          decide (SpendChanged (Bd d) st)) (A n d)) true +
      (Game.withSetup (setup n) fun d =>
        collExperiment (hChal.eval d)
          (spendDigestCollFinder S (Bd d) pol mode (A n d))) true := by
    simp only [Game.withSetup, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hd := moleOnly_act_reqBind_sigBase S (Bd d) pol mode (A n d)
    have hof := ENNReal.ofReal_le_ofReal hd
    have hpd : (Bd d).pairDigest = hChal.eval d := rfl
    rw [actBindAdv, hpd, ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg _)] at hof
    simpa only [coe_digestCollAdv, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using hof
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle
  rwa [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hnn

end ReqBind

/-! ### Wire-level wrapper (`R_wire`, header-carried or `;body`) -/

/-- Wire-level `spendSignGame` queries: `submitWire` extracts `(R_inner, params, pres)` via
`extractAny`, `spendSignWire` checks `canWrapByCarrier` before signing and wraps the emitted spend
proof into `R_wire` via `wrapByCarrier`, and `inner` forwards any raw `SpendSignQuery`. -/
inductive SpendWireQuery (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) where
  /-- Forward **every** inner `SpendSignQuery`, including unwrapped `.spendSign` and `.submit`
  (bypassing `wrapByCarrier`, `extractAny`, and `maxBodyBytes`; conservative for upper bounds). -/
  | inner (q : SpendSignQuery w T SCtx Origin D)
  /-- Sign `(sctx, req, params)` as Client `i` and wrap the proof into a `WireRequest`. -/
  | spendSignWire (i : ℕ) (label : String) (sctx : SCtx) (req : HttpRequest Origin D)
      (params : SignatureParams) (s : ℕ)
  /-- Submit a header-carried or `;body` `WireRequest` and extract `label` via `extractAny`. -/
  | submitWire (ctx : T.Ctx) (sctx : SCtx) (label : String) (s : ℕ)
      (wire : WireRequest Origin D T.Pres)

/-- Reply type of `SpendWireQuery`. -/
abbrev SpendWireQuery.Reply : SpendWireQuery w T SCtx Origin D → Type
  | .inner q => q.Reply
  | .spendSignWire .. => Option (WireRequest Origin D T.Pres)
  | .submitWire .. => Option (T.Nf × ℕ)

/-- Stateless handler translating `SpendWireQuery` into `SpendSignQuery`. -/
def spendWireHandler (codec : DeterministicEnvelopeCodec T.Pres) (bodyHash : OctetString → D)
    (maxBodyBytes : Option ℕ) :
    (q : SpendWireQuery w T SCtx Origin D) →
      ProbOracleComp
        (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
        q.Reply
  | .inner q => ProbOracleComp.query q
  | .spendSignWire i label sctx req params s =>
    if canWrapByCarrier bodyHash req params then do
      match ← ProbOracleComp.query (SpendSignQuery.spendSign i sctx req params s) with
      | none => pure none
      | some pres => pure (wrapByCarrier codec bodyHash req label params pres)
    else pure none
  | .submitWire ctx sctx label s wire =>
    match extractAny codec bodyHash maxBodyBytes label wire with
    | none => pure none
    | some (req, params, pres) =>
      ProbOracleComp.query (SpendSignQuery.submit ctx sctx req params s pres)

/-- Translate a wire-level adversary into a `SpendSignAdversary`. -/
def spendWireToInner {Out : Type} (codec : DeterministicEnvelopeCodec T.Pres)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ)
    (A : T.PP → T.PK → ProbOracleComp
      (SpendWireQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    SpendSignAdversary w T SCtx Origin D Out :=
  fun pp pk => ProbOracleComp.simulate (spendWireHandler codec bodyHash maxBodyBytes) (A pp pk)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] in
/-- `spendWireToInner` preserves the query budget `q`. -/
theorem isQueryBounded_spendWireToInner {Out : Type} (codec : DeterministicEnvelopeCodec T.Pres)
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ)
    {A : T.PP → T.PK → ProbOracleComp
      (SpendWireQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out}
    {q : ℕ} (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (spendWireToInner codec bodyHash maxBodyBytes A pp pk).IsQueryBounded q :=
  OracleGame.isQueryBounded_simulate (fun qry => by
    cases qry with
    | inner _ => exact ProbOracleComp.IsQueryBounded.query _
    | spendSignWire =>
      simp only [spendWireHandler]
      split
      · refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun o => ?_
        cases o <;> exact .pure _ 0
      · exact .pure _ 1
    | submitWire _ _ label _ wire =>
      simp only [spendWireHandler]
      cases extractAny codec bodyHash maxBodyBytes label wire with
      | none => exact .pure _ 1
      | some _ => exact ProbOracleComp.IsQueryBounded.query _) (hA pp) pk

/-- Wire-level `spendSignGame`, wrapping/unwrapping header-carried and `;body` requests. -/
def spendSignWireGame {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (codec : DeterministicEnvelopeCodec T.Pres) (maxBodyBytes : Option ℕ)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode) (pp : T.PP)
    (finish : Out → SpendSignState T SCtx Origin D → Bool) :
    OracleGame
      (SpendWireQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (SpendSignState T SCtx Origin D) T.PK Out :=
  (spendSignGame S B pol mode pp finish).comap (spendWireHandler codec B.bodyHash maxBodyBytes)

/-- **Wire-level `moleOnly_act_reqBind`** across header-carried and `;body` requests. Assuming
`pol.requireFullCoverage = true`, winning is bounded by
`actBindAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash` on `spendWireToInner`.
`submitWire` enforces `maxBodyBytes` on both carriers via `extractAny`, while `SpendWireQuery.inner`
still allows raw `SpendSignQuery` calls (bypassing `wrapByCarrier`, `extractAny`, and
`maxBodyBytes`, which only strengthens the adversary). Binds only the extracted `R_inner`, `sctx`,
`sb`, and `s` — not `label`, sibling signatures, outer wire `Content-Digest`, `com'`, or `π`;
`ctx`, `sctx`, `label`, and `s` are passed out-of-band. -/
theorem moleOnly_act_reqBind_wire [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (codec : DeterministicEnvelopeCodec T.Pres) (maxBodyBytes : Option ℕ)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : T.PP → T.PK → ProbOracleComp
      (SpendWireQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    let A' := spendWireToInner codec B.bodyHash maxBodyBytes A
    Pr[S.setup >>= fun pp => (spendSignWireGame S B codec maxBodyBytes pol mode pp fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))).run (A pp)] ≤
      actBindAdv S B pol mode A' +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A') : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A') : ℝ) := by
  have heval : ProbComp.eval (S.setup >>= fun pp =>
        (spendSignWireGame S B codec maxBodyBytes pol mode pp fun _ st =>
          decide (FieldTransplanted st fun e a =>
            decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))).run (A pp)) =
      ProbComp.eval (spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s)))
        (spendWireToInner codec B.bodyHash maxBodyBytes A)) :=
    eval_bind_congr_of_support S.setup fun pp _ => OracleGame.eval_run_comap _ _ (A pp)
  rw [heval]
  exact moleOnly_act_reqBind S B pol hfc mode _

end Game

/-! ### VOLE-ACT primitive discharges for `S4`, `H2`, and `S6` -/

section VoleActQuota

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq Origin] [DecidableEq D]

/-- Proof-count bound for `consKsReduction` in `moleOnly_act_S4_voleAct` and
`moleOnly_act_H2_voleAct`: at most `2 * q` proofs when `A` makes at most `q` queries. -/
theorem length_le_spendCons_ksReduction (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (consKsReduction w P
      (spendConsAdv (voleAct w .full P).toActScheme B pol mode A) crs)).support,
      proofs.length ≤ 2 * q :=
  length_le_of_mem_support_consKsReduction w P
    (isQueryBounded_spendConsAdv (voleAct w .full P).toActScheme B pol mode hA) crs

/-- Proof-count bound for `revKsReduction` in `moleOnly_act_S6_voleAct`: at most `q` proofs. -/
theorem length_le_spendHonest_ksReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (revKsReduction w P
      (spendHonestAdv (voleAct w .full P).toActScheme
        (voleActPublicNullifier w .full P) B pol A) crs)).support,
      proofs.length ≤ q :=
  length_le_of_mem_support_revKsReduction w P
    (isQueryBounded_spendHonestAdv (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol hA) crs

omit [DecidableEq V.Ctx] [DecidableEq V.Nf] in
/-- Honest `voleAct.present` always outputs the signing Credential's own nullifier. -/
theorem voleAct_present_nf (w : ℕ) (b : Credential.Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ)
    (ps : VPresState V) (pres : VPres V)
    (h : some (ps, pres) ∈ (ProbComp.eval
      ((voleAct w b P).toActScheme.present pp pk ctx chal cred s)).support) :
    (voleActPublicNullifier w b P).parseNf pres = (voleAct w b P).toActScheme.nullifier cred := by
  simp only [voleAct] at h
  split_ifs at h
  · supp_cases h with ⟨_, _, -, _, -, rfl, rfl⟩; rfl
  · simp [ProbComp.eval_pure] at h

variable {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]

/-- Signing-query bound for `consSigReduction` in `moleOnly_act_S4_voleAct` (`≤ 2 * q`). -/
theorem isQueryBounded_spendCons_sigReduction (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction w P extSetup E
      (spendConsAdv (voleAct w .full P).toActScheme B pol mode A) pk).IsQueryBounded (2 * q) :=
  isQueryBounded_consSigReduction w P extSetup E
    (isQueryBounded_spendConsAdv (voleAct w .full P).toActScheme B pol mode hA) pk

/-- Signing-query bound for `forgeSigReduction` in `moleOnly_act_H2_voleAct` (`≤ 2 * q`). -/
theorem isQueryBounded_spendForge_sigReduction (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (forgeSigReduction w P extSetup E
      (spendConsAdv (voleAct w .full P).toActScheme B pol mode A) pk).IsQueryBounded (2 * q) :=
  isQueryBounded_forgeSigReduction w P extSetup E
    (isQueryBounded_spendConsAdv (voleAct w .full P).toActScheme B pol mode hA) pk

/-- Signing-query bound for `revSigReduction` in `moleOnly_act_S6_voleAct` (`≤ q`). -/
theorem isQueryBounded_spendHonest_sigReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (revSigReduction w P extSetup E
      (spendHonestAdv (voleAct w .full P).toActScheme
        (voleActPublicNullifier w .full P) B pol A) pk).IsQueryBounded q :=
  isQueryBounded_revSigReduction w P extSetup E
    (isQueryBounded_spendHonestAdv (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol hA) pk

/-- **VOLE-ACT primitive discharge of `moleOnly_act_S4`** (all modes, `1 < 2 ^ w`, extraction CRS
`extSetup`) to `distAdvantage`, `ksAdv`, `Signature.Scheme.eufCmaExperiment`, and
`Commitment.Scheme.bindingExperiment`. -/
theorem moleOnly_act_S4_voleAct (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx) :
    let R := spendConsAdv (voleAct w .full P).toActScheme B pol mode A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist w P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P R) +
        Pr[P.sig.eufCmaExperiment (consSigReduction w P extSetup E R)] +
        Pr[(P.com.toScheme (comMsg_nontrivial w hw V)).bindingExperiment
          (consBindReduction w P extSetup E R)] :=
  (moleOnly_act_S4 (voleAct w .full P).toActScheme B pol mode A).trans
    (actConservationAdv_voleAct_le_eufCma w hw P extSetup E
      (spendConsAdv (voleAct w .full P).toActScheme B pol mode A))

/-- **VOLE-ACT `S4` discharge with single-proof `ksOneAdv` (`2 * q` factor).** Holds in all modes
assuming `1 < 2 ^ w`, extraction CRS `extSetup`, and `q`-query-bounded `A` (`hA`); stated with
`distAdvantage`, `ksOneAdv`, `sigUfAdv`, and `bindAdv`. -/
theorem moleOnly_act_S4_voleAct_ksOne (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let R := spendConsAdv (voleAct w .full P).toActScheme B pol mode A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist w P R) : ℝ) +
        ((2 * q : ℕ) : ℝ) * ksOneAdv P.nizk extSetup E (spendRel w .full P)
          (guessProof (2 * q) (consKsReduction w P R)) +
        sigUfAdv P.sig (consSigReduction w P extSetup E R) +
        bindAdv P.com (comMsg_nontrivial w hw V) (consBindReduction w P extSetup E R) :=
  (moleOnly_act_S4 (voleAct w .full P).toActScheme B pol mode A).trans
    (actConservationAdv_voleAct_le_ksOne w hw P extSetup E
      (isQueryBounded_spendConsAdv (voleAct w .full P).toActScheme B pol mode hA))

/-- **16-bit (`U16`) VOLE-ACT discharge of `moleOnly_act_S4`.** -/
theorem moleOnly_act_S4_voleAct_u16 (P : VoleActPrims 16 V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary 16 (voleActTypes V) SCtx Origin D V.Ctx) :
    let R := spendConsAdv (voleAct 16 .full P).toActScheme B pol mode A
    Pr[spendSignExperiment (voleAct 16 .full P).toActScheme B pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist 16 P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel 16 .full P) (consKsReduction 16 P R) +
        Pr[P.sig.eufCmaExperiment (consSigReduction 16 P extSetup E R)] +
        Pr[(P.com.toScheme (comMsg_nontrivial 16 (by decide) V)).bindingExperiment
          (consBindReduction 16 P extSetup E R)] :=
  moleOnly_act_S4_voleAct 16 (by decide) P extSetup E B pol mode A

/-- **VOLE-ACT primitive discharge of `moleOnly_act_S4_binary` (`Standing` over `U16`).** -/
theorem moleOnly_act_S4_binary_voleAct (P : VoleActPrims 16 V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : V.CK × V.CRS → V.SPK → ProbOracleComp
      (BinSpendQuery.Reply (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin) (D := D))
      V.Ctx) :
    let R := spendConsAdv (voleAct 16 .full P).toActScheme B pol mode (binSpendToSpendSign A)
    Pr[(voleAct 16 .full P).setup >>= fun pp =>
        (binSpendSignGame (voleAct 16 .full P).toActScheme B pol mode pp).run (A pp)] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist 16 P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel 16 .full P) (consKsReduction 16 P R) +
        Pr[P.sig.eufCmaExperiment (consSigReduction 16 P extSetup E R)] +
        Pr[(P.com.toScheme (comMsg_nontrivial 16 (by decide) V)).bindingExperiment
          (consBindReduction 16 P extSetup E R)] :=
  (moleOnly_act_S4_binary (voleAct 16 .full P).toActScheme B pol mode A).trans
    (actConservationAdv_voleAct_le_eufCma 16 (by decide) P extSetup E
      (spendConsAdv (voleAct 16 .full P).toActScheme B pol mode (binSpendToSpendSign A)))

/-- **VOLE-ACT primitive discharge of `moleOnly_act_H2`** directly to `distAdvantage`, `ksAdv`, and
`Signature.Scheme.eufCmaExperiment` (all modes, any `w`). -/
theorem moleOnly_act_H2_voleAct (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D V.Ctx) :
    let R := spendConsAdv (voleAct w .full P).toActScheme B pol mode A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol mode (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (forgeCrsDist w P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P R) +
        Pr[P.sig.eufCmaExperiment (forgeSigReduction w P extSetup E R)] :=
  (moleOnly_act_H2 (voleAct w .full P).toActScheme B pol mode A).trans
    (actForgeAdv_voleAct_le_eufCma w P extSetup E
      (spendConsAdv (voleAct w .full P).toActScheme B pol mode A))

/-- **VOLE-ACT primitive discharge of `moleOnly_act_S6`** (`mode = .honest`, `1 < 2 ^ w`,
`P.sig.Correct`) directly to `distAdvantage`, `ksAdv`, `eufCmaExperiment`, and
`bindingExperiment`. -/
theorem moleOnly_act_S6_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    let R := spendHonestAdv (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .honest (spendS6Finish true) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (revKsReduction w P R) +
        Pr[P.sig.eufCmaExperiment (revSigReduction w P extSetup E R)] +
        Pr[(P.com.toScheme (comMsg_nontrivial w hw V)).bindingExperiment
          (revBindReduction w P extSetup E R)] :=
  (moleOnly_act_S6 _ (voleActPublicNullifier w .full P) B pol A).trans
    (actHonestZeroForgeAdv_voleAct_le_eufCma w hw P hsig extSetup E _)

/-- **VOLE-ACT `S6` discharge with single-proof `ksOneAdv` (`q` factor).** Requires
`mode = .honest`, `1 < 2 ^ w`, `P.sig.Correct`, extraction CRS `extSetup`, and `q`-query-bounded
`A` (`hA`); stated with `distAdvantage`, `ksOneAdv`, `sigUfAdv`, and `bindAdv`. -/
theorem moleOnly_act_S6_voleAct_ksOne {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let R := spendHonestAdv (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .honest (spendS6Finish true) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P R) : ℝ) +
        (q : ℝ) * ksOneAdv P.nizk extSetup E (spendRel w .full P)
          (guessProof q (revKsReduction w P R)) +
        sigUfAdv P.sig (revSigReduction w P extSetup E R) +
        bindAdv P.com (comMsg_nontrivial w hw V) (revBindReduction w P extSetup E R) :=
  (moleOnly_act_S6 (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol A).trans
    (actHonestZeroForgeAdv_voleAct_le_ksOne w hw P hsig extSetup E
      (isQueryBounded_spendHonestAdv (voleAct w .full P).toActScheme
        (voleActPublicNullifier w .full P) B pol hA))

/-- **16-bit (`U16`) VOLE-ACT discharge of `moleOnly_act_S6`** (`mode = .honest`, `P.sig.Correct`,
extraction CRS `extSetup`) to `distAdvantage`, `ksAdv`, `eufCmaExperiment`, and
`bindingExperiment`. -/
theorem moleOnly_act_S6_voleAct_u16 {Out : Type} (P : VoleActPrims 16 V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary 16 (voleActTypes V) SCtx Origin D Out) :
    let R := spendHonestAdv (voleAct 16 .full P).toActScheme
      (voleActPublicNullifier 16 .full P) B pol A
    Pr[spendSignExperiment (voleAct 16 .full P).toActScheme B pol .honest (spendS6Finish true) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist 16 P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel 16 .full P) (revKsReduction 16 P R) +
        Pr[P.sig.eufCmaExperiment (revSigReduction 16 P extSetup E R)] +
        Pr[(P.com.toScheme (comMsg_nontrivial 16 (by decide) V)).bindingExperiment
          (revBindReduction 16 P extSetup E R)] :=
  moleOnly_act_S6_voleAct 16 (by decide) P hsig extSetup E B pol A

/-- **VOLE-ACT `S6` coverage over all `st.accepted` (both `submit` and `present`).** Requires
`mode = .honest`, `1 < 2 ^ w`, `P.sig.Correct`, and extraction CRS `extSetup`; checks `¬Covered`
against final-state `st.plainNotes` and is stated with `distAdvantage`, `ksAdv`, `sigUfAdv`, and
`bindAdv`. -/
theorem moleOnly_act_S6_all_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    let R := spendHonestAdv (voleAct w .full P).toActScheme
      (voleActPublicNullifier w .full P) B pol A
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .honest (fun _ st =>
        decide (∃ a ∈ st.accepted, ¬Covered st.plainNotes a.ctx a.nf a.s)) A] ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P R) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (revKsReduction w P R) +
        sigUfAdv P.sig (revSigReduction w P extSetup E R) +
        bindAdv P.com (comMsg_nontrivial w hw V) (revBindReduction w P extSetup E R) :=
  (moleOnly_act_S6_all _ (voleActPublicNullifier w .full P)
    (voleAct_present_nf w .full P) B pol A).trans
    (actHonestForgeAdv_voleAct_le w hw P hsig extSetup E _)

end VoleActQuota

/-! ### Unlinkability of spend-signed HTTP requests (`P_CRED`) -/

/-- Queries of a malicious Moderator against `k` honest Clients signing HTTP requests by spending
Credentials, wrapping `Credential.PrivQuery` (shared `(sctx, req, params)` per `presentPair`,
supporting both `PairRule.joint` and `PairRule.retire`). -/
inductive SpendPrivQuery (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) (k : ℕ) where
  /-- Have Client `i` request a Credential of balance `c` under `(pk, ctx)`. -/
  | issue (i : Fin k) (pk : T.PK) (ctx : T.Ctx) (c : Balance w)
  /-- Answer Client `i`'s issuance request. -/
  | issueDone (i : Fin k) (resp : T.IssueResp)
  /-- Have Client `i` sign `(sctx, req, params)` spending `s` credits. -/
  | sign (i : Fin k) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s : ℕ)
  /-- Answer Client `i`'s update request (or decline with `none`). -/
  | update (i : Fin k) (upd : Option T.Upd)
  /-- Have distinct Clients `i` and `j` both sign `(sctx, req, params)` spending `s` credits,
  returned in order `(i, j)` if `b = false` or `(j, i)` if `b = true`. -/
  | signPair (i j : Fin k) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams)
      (s : ℕ)
  /-- Answer the two replacement requests of the pending pair, in received order. -/
  | updatePair (u₁ u₂ : Option T.Upd)

/-- Reply type of `SpendPrivQuery`. -/
abbrev SpendPrivQuery.Reply {w : ℕ} {T : ActTypes} {SCtx Origin D : Type} {k : ℕ} :
    SpendPrivQuery w T SCtx Origin D k → Type
  | .issue .. => Option T.IssueReq
  | .issueDone .. => Bool
  | .sign .. => Option T.Pres
  | .update .. => Bool
  | .signPair .. => Option (T.Pres × T.Pres)
  | .updatePair .. => Bool

/-- Adversary against spend-signed request unlinkability. -/
abbrev SpendPrivAdversary (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) (k : ℕ) : Type :=
  T.PP → ProbOracleComp
    (SpendPrivQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D) (k := k))
    Bool

section Unlink

variable {w k : ℕ} {T : ActTypes} {SCtx Origin D : Type} [DecidableEq Origin] [DecidableEq D]

/-- Stateless handler compiling `SpendPrivQuery` into `Credential.PrivQuery` by checking `pol` and
computing `B.spendDigest sctx sb`. -/
def spendPrivHandler (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) :
    (q : SpendPrivQuery w T SCtx Origin D k) →
      ProbOracleComp (PrivQuery.Reply (w := w) (T := T) (k := k)) q.Reply
  | .issue i pk ctx c => ProbOracleComp.query (PrivQuery.issue i pk ctx c)
  | .issueDone i resp => ProbOracleComp.query (PrivQuery.issueDone i resp)
  | .sign i sctx req params s =>
    match pol.checkReq B.bodyHash req params with
    | none => pure none
    | some sb => ProbOracleComp.query (PrivQuery.present i (B.spendDigest sctx sb) s)
  | .update i u => ProbOracleComp.query (PrivQuery.update i u)
  | .signPair i j sctx req params s =>
    match pol.checkReq B.bodyHash req params with
    | none => pure none
    | some sb => ProbOracleComp.query (PrivQuery.presentPair i j (B.spendDigest sctx sb) s)
  | .updatePair u₁ u₂ => ProbOracleComp.query (PrivQuery.updatePair u₁ u₂)

/-- Translate a `SpendPrivAdversary` into a `Credential.PrivAdversary`. -/
def spendPrivToAct (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendPrivAdversary w T SCtx Origin D k) : PrivAdversary w T k :=
  fun pp => ProbOracleComp.simulate (spendPrivHandler B pol) (A pp)

/-- `spendPrivToAct` preserves the query budget `q`. -/
theorem isQueryBounded_spendPrivToAct (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) {A : SpendPrivAdversary w T SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (pp : T.PP) :
    (spendPrivToAct B pol A pp).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate (fun qry => by
    cases qry with
    | sign _ _ req params _ | signPair _ _ _ req params _ =>
      simp only [spendPrivHandler]
      cases pol.checkReq B.bodyHash req params with
      | none => exact .pure _ 1
      | some _ => exact ProbOracleComp.IsQueryBounded.query _
    | _ => exact ProbOracleComp.IsQueryBounded.query _) (hA pp)

variable [DecidableEq T.PK] [DecidableEq T.Ctx]

/-- Spend-signed request unlinkability experiment with hidden bit `b`. -/
def spendPrivExperiment (S : ActPrivScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (rule : PairRule) (k : ℕ) (b : Bool)
    (A : SpendPrivAdversary w T SCtx Origin D k) : Experiment :=
  S.setup >>= fun pp =>
    (((privRealGame S.toActScheme rule k pp).comap (lrHandler b)).comap
      (spendPrivHandler B pol)).run fun _ => A pp

/-- Spend-signed request unlinkability advantage (shared request per `signPair`). -/
noncomputable def spendPrivAdv (S : ActPrivScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (rule : PairRule) (k : ℕ)
    (A : SpendPrivAdversary w T SCtx Origin D k) : ℝ≥0 :=
  Adv[spendPrivExperiment S B pol rule k false A, spendPrivExperiment S B pol rule k true A]

/-- `spendPrivAdv` equals `Credential.pCredAdv` of `spendPrivToAct B pol A`. -/
theorem spendPrivAdv_eq_pCredAdv (S : ActPrivScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (rule : PairRule) (k : ℕ)
    (A : SpendPrivAdversary w T SCtx Origin D k) :
    spendPrivAdv S B pol rule k A = pCredAdv S rule k (spendPrivToAct B pol A) := by
  have heq (b : Bool) : ProbComp.eval (spendPrivExperiment S B pol rule k b A) =
      ProbComp.eval (pCredExperiment S rule k b (spendPrivToAct B pol A)) :=
    eval_bind_congr_of_support S.setup fun pp _ => OracleGame.eval_run_comap _ _ _
  unfold spendPrivAdv pCredAdv
  rw [heq false, heq true]

/-- **MOLE-only Credential spend-signed request unlinkability.** Assuming `rule ≠ .individual`
(`PairRule.joint`, a game-level admissibility restriction, or `PairRule.retire`), `spendPrivAdv` is
at most the sum of `actSimAdv` on the two `lrAdv` branches (each making at most `q` queries when
`A` makes at most `q`). Inherits honest `pp`, no-`reveal`, sequential single-pending-pair, and
shared-`(pk, ctx, s, chal)` (same request per pair) from `Credential.pCredAdv`; does not cover
distinct requests (even distinct `nonce`/`created`) on continuing update chains. -/
theorem moleOnly_act_unlink (S : ActPrivScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : SpendPrivAdversary w T SCtx Origin D k) :
    spendPrivAdv S B pol rule k A ≤
      actSimAdv S rule k (lrAdv false (spendPrivToAct B pol A)) +
        actSimAdv S rule k (lrAdv true (spendPrivToAct B pol A)) := by
  rw [spendPrivAdv_eq_pCredAdv]
  exact pCredAdv_le S rule hrule k _

/-- Uniform `2 * ε` form of `moleOnly_act_unlink` over an `lrAdv`-closed adversary class `Adm`. -/
theorem moleOnly_act_unlink_two_mul_of_class (S : ActPrivScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (rule : PairRule)
    (hrule : rule ≠ .individual) (k q : ℕ) (Adm : PrivAdversary w T k → Prop)
    (hclosed : ∀ b C, Adm C → Adm (lrAdv b C)) (ε : ℝ≥0)
    (hsim : ∀ C, Adm C → (∀ pp, (C pp).IsQueryBounded q) → actSimAdv S rule k C ≤ ε)
    (A : SpendPrivAdversary w T SCtx Origin D k) (hAdm : Adm (spendPrivToAct B pol A))
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    spendPrivAdv S B pol rule k A ≤ 2 * ε := by
  rw [spendPrivAdv_eq_pCredAdv]
  exact pCredAdv_le_two_mul_of_class S rule hrule k q Adm hclosed ε hsim _ hAdm
    (isQueryBounded_spendPrivToAct B pol hA)

/-- Information-theoretic `2 * ε` form of `moleOnly_act_unlink` over all `q`-query adversaries. -/
theorem moleOnly_act_unlink_two_mul (S : ActPrivScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (rule : PairRule)
    (hrule : rule ≠ .individual) (k q : ℕ) (ε : ℝ≥0)
    (hsim : ∀ C : PrivAdversary w T k, (∀ pp, (C pp).IsQueryBounded q) →
      actSimAdv S rule k C ≤ ε)
    (A : SpendPrivAdversary w T SCtx Origin D k) (hA : ∀ pp, (A pp).IsQueryBounded q) :
    spendPrivAdv S B pol rule k A ≤ 2 * ε := by
  rw [spendPrivAdv_eq_pCredAdv]
  exact pCredAdv_le_two_mul S rule hrule k q ε hsim _ (isQueryBounded_spendPrivToAct B pol hA)

/-- **Distinct-request retiring-pair unlinkability queries.** Lifts `PrivQuery.presentPair`'s
shared-challenge restriction: `signPairDistinct` lets two distinct Clients sign two *different*
HTTP requests `(sctx₁, req₁, p₁)` and `(sctx₂, req₂, p₂)` (with the same spend `s`, retiring both
Credentials afterward), while the hidden bit swaps which Client signs which request. -/
inductive SpendPrivDistinctQuery (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) (k : ℕ) where
  /-- Have Client `i` request a Credential of balance `c` under `(pk, ctx)`. -/
  | issue (i : Fin k) (pk : T.PK) (ctx : T.Ctx) (c : Balance w)
  /-- Answer Client `i`'s issuance request. -/
  | issueDone (i : Fin k) (resp : T.IssueResp)
  /-- Have Client `i` sign `(sctx, req, params)` spending `s` credits. -/
  | sign (i : Fin k) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s : ℕ)
  /-- Answer Client `i`'s update request (or decline with `none`). -/
  | update (i : Fin k) (upd : Option T.Upd)
  /-- Have distinct live Clients `i, j` (same `pk, ctx`, both covering `s`) sign two distinct
  requests and retire both Credentials; `b = false` assigns `(i ↦ req₁, j ↦ req₂)` and `b = true`
  assigns `(j ↦ req₁, i ↦ req₂)`. -/
  | signPairDistinct (i j : Fin k)
      (sctx₁ : SCtx) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams)
      (sctx₂ : SCtx) (req₂ : HttpRequest Origin D) (p₂ : SignatureParams) (s : ℕ)

/-- Reply type of `SpendPrivDistinctQuery`. -/
abbrev SpendPrivDistinctQuery.Reply : SpendPrivDistinctQuery w T SCtx Origin D k → Type
  | .issue .. => Option T.IssueReq
  | .issueDone .. => Bool
  | .sign .. => Option T.Pres
  | .update .. => Bool
  | .signPairDistinct .. => Option (T.Pres × T.Pres)

/-- Publicly tracked status of one Client in `distinctPairRed`. -/
inductive ShadowClient (w : ℕ) (T : ActTypes) where
  /-- Client holds no Credential. -/
  | idle
  /-- Client awaits an issuance response for `(pk, ctx, c)`. -/
  | issuing (pk : T.PK) (ctx : T.Ctx) (c : Balance w)
  /-- Client holds a live Credential of tracked balance `bal`. -/
  | live (pk : T.PK) (ctx : T.Ctx) (bal : Balance w)
  /-- Client awaits an update with remaining balance `rem`. -/
  | presenting (pk : T.PK) (ctx : T.Ctx) (rem : ℕ)

/-- Stateful wrapper executing `SpendPrivDistinctQuery` against `Credential.PrivQuery` under hidden
bit `b`, retiring both paired Clients via `update · none`. Makes at most `4` `PrivQuery` calls per
query. -/
def distinctPairRed (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (b : Bool) :
    Reduction
      (SpendPrivDistinctQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)
        (k := k))
      (PrivQuery.Reply (w := w) (T := T) (k := k))
      (Fin k → ShadowClient w T) Unit Unit Bool Bool where
  init _ := pure ((), fun _ => .idle)
  handler
    | .issue i pk ctx c => fun sh => do
      match ← ProbOracleComp.query (PrivQuery.issue i pk ctx c) with
      | none => pure (none, sh)
      | some r => pure (some r, Function.update sh i (.issuing pk ctx c))
    | .issueDone i resp => fun sh => do
      let ok ← ProbOracleComp.query (PrivQuery.issueDone (w := w) i resp)
      let next : ShadowClient w T :=
        match sh i with
        | .issuing pk ctx c => if ok then .live pk ctx c else .idle
        | other => other
      pure (ok, Function.update sh i next)
    | .sign i sctx req params s => fun sh =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, sh)
      | some sb => do
        match ← ProbOracleComp.query (PrivQuery.present (w := w) i (B.spendDigest sctx sb) s) with
        | some pres =>
          let next : ShadowClient w T :=
            match sh i with
            | .live pk ctx bal => .presenting pk ctx (bal.val - s)
            | other => other
          pure (some pres, Function.update sh i next)
        | none =>
          let next : ShadowClient w T :=
            match sh i with
            | .live _ _ bal => if s ≤ bal.val then .idle else sh i
            | other => other
          pure (none, Function.update sh i next)
    | .update i u => fun sh => do
      let ok ← ProbOracleComp.query (PrivQuery.update (w := w) i u)
      let next : ShadowClient w T :=
        match sh i, u with
        | .presenting pk ctx rem, some v =>
          if h : ok = true ∧ rem + S.refundOf v < 2 ^ w then
            .live pk ctx ⟨rem + S.refundOf v, h.2⟩
          else .idle
        | .presenting .., none => .idle
        | other, _ => other
      pure (ok, Function.update sh i next)
    | .signPairDistinct i j sctx₁ req₁ p₁ sctx₂ req₂ p₂ s => fun sh =>
      match pol.checkReq B.bodyHash req₁ p₁, pol.checkReq B.bodyHash req₂ p₂, sh i, sh j with
      | some sb₁, some sb₂, .live pk ctx bal, .live pk' ctx' bal' =>
        if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val then do
          let a := if b then j else i
          let d := if b then i else j
          let o₁ ← ProbOracleComp.query (PrivQuery.present (w := w) a (B.spendDigest sctx₁ sb₁) s)
          let o₂ ← ProbOracleComp.query (PrivQuery.present (w := w) d (B.spendDigest sctx₂ sb₂) s)
          let _ ← ProbOracleComp.query (PrivQuery.update (w := w) (T := T) a none)
          let _ ← ProbOracleComp.query (PrivQuery.update (w := w) (T := T) d none)
          let sh' := Function.update (Function.update sh i .idle) j .idle
          match o₁, o₂ with
          | some pr₁, some pr₂ => pure (some (pr₁, pr₂), sh')
          | _, _ => pure (none, sh')
        else pure (none, sh)
      | _, _, _, _ => pure (none, sh)
  out ans _ := ans

/-- Adversary against distinct-request retiring-pair unlinkability. -/
abbrev SpendPrivDistinctAdversary (w : ℕ) (T : ActTypes) (SCtx Origin D : Type) (k : ℕ) : Type :=
  T.PP → ProbOracleComp
    (SpendPrivDistinctQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)
      (k := k)) Bool

/-- The `PrivAdversary` induced by `distinctPairRed` for hidden bit `b`. -/
def distinctPairAdv (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (b : Bool)
    (A : SpendPrivDistinctAdversary w T SCtx Origin D k) : PrivAdversary w T k :=
  fun pp => (distinctPairRed S B pol b).adv (fun _ => A pp) ()

/-- `distinctPairAdv` makes at most `4 * q` `PrivQuery` calls when `A` makes at most `q` queries. -/
theorem isQueryBounded_distinctPairAdv (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (b : Bool)
    {A : SpendPrivDistinctAdversary w T SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (pp : T.PP) :
    (distinctPairAdv S B pol b A pp).IsQueryBounded (4 * q) := by
  refine (distinctPairRed S B pol b).isQueryBounded_adv (k := 4) (fun qry sh => ?_)
    (fun _ => hA pp) ()
  cases qry with
  | issue =>
    refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun o => ?_
    cases o <;> exact .pure _ 3
  | issueDone | update =>
    exact ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => .pure _ 3
  | sign =>
    simp only [distinctPairRed]
    split
    · exact .pure _ 4
    · refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun o => ?_
      cases o <;> exact .pure _ 3
  | signPairDistinct =>
    simp only [distinctPairRed]
    split
    · split
      · refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun o₁ =>
          ProbOracleComp.isCostBounded_query_bind (n := 2) fun o₂ =>
            ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
        cases o₁ <;> cases o₂ <;> exact .pure _ 0
      · exact .pure _ 4
    · exact .pure _ 4

/-- Distinct-request retiring-pair unlinkability experiment for hidden bit `b`, defined by running
`distinctPairRed` against `privRealGame S.toActScheme .retire k pp`. On `.sign` returning `none`
with `s ≤ bal.val`, `ShadowClient` resets to `.idle` to match `privRealOracle.present`; however,
for an abstract `S` whose `finalizeUpdate` does not enforce `balance = rem + S.refundOf v < 2 ^ w`,
`ShadowClient` can still desync from `RealState.clients` (no direct `RealState` equivalence lemma is
mechanized). -/
def spendPrivDistinctExperiment (S : ActPrivScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (k : ℕ) (b : Bool)
    (A : SpendPrivDistinctAdversary w T SCtx Origin D k) : Experiment :=
  S.setup >>= fun pp =>
    ((distinctPairRed S.toActScheme B pol b).game
      (privRealGame S.toActScheme .retire k pp)).run fun _ => A pp

/-- Distinct-request retiring-pair unlinkability advantage. -/
noncomputable def spendPrivDistinctAdv (S : ActPrivScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (k : ℕ)
    (A : SpendPrivDistinctAdversary w T SCtx Origin D k) : ℝ≥0 :=
  Adv[spendPrivDistinctExperiment S B pol k false A,
    spendPrivDistinctExperiment S B pol k true A]

private def shadowMatches : ShadowClient w T → IdealClient w T → Prop
  | .idle, .idle => True
  | .issuing pk ctx c, .issuing pk' ctx' c' _ => pk = pk' ∧ ctx = ctx' ∧ c = c'
  | .live pk ctx bal, .live pk' ctx' bal' => pk = pk' ∧ ctx = ctx' ∧ bal = bal'
  | .presenting pk ctx rem, .presenting pk' ctx' rem' _ => pk = pk' ∧ ctx = ctx' ∧ rem = rem'
  | _, _ => False

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
private theorem shadowMatches_update {sh : Fin k → ShadowClient w T} {cl : Fin k → IdealClient w T}
    (h : ∀ x, shadowMatches (sh x) (cl x)) (i : Fin k) {sv : ShadowClient w T}
    {iv : IdealClient w T} (hv : shadowMatches sv iv) (x : Fin k) :
    shadowMatches (Function.update sh i sv x) (Function.update cl i iv x) := by
  by_cases hx : x = i
  · subst hx; simpa using hv
  · simpa [hx] using h x

private theorem eval_distinctPair_ideal_eq (S : ActPrivScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (k : ℕ)
    (A : SpendPrivDistinctAdversary w T SCtx Origin D k) :
    ProbComp.eval (privIdealExperiment S .retire k (distinctPairAdv S.toActScheme B pol false A)) =
      ProbComp.eval (privIdealExperiment S .retire k
        (distinctPairAdv S.toActScheme B pol true A)) := by
  refine eval_bind_congr_of_support S.simSetup fun ppt _ => ?_
  have hrun (b : Bool) :
      (privIdealGame S .retire k ppt.1 ppt.2).run
          (fun _ => distinctPairAdv S.toActScheme B pol b A ppt.1) =
        ((distinctPairRed S.toActScheme B pol b).game
          (privIdealGame S .retire k ppt.1 ppt.2)).run (fun _ => A ppt.1) :=
    (Reduction.run_game _ _ _).symm
  rw [hrun false, hrun true, OracleGame.eval_run, OracleGame.eval_run]
  let Inv : (Fin k → ShadowClient w T) × IdealState w T k → Prop :=
    fun st => ∀ x, shadowMatches (st.1 x) (st.2.clients x)
  have hrunIdeal (q : PrivQuery w T k) (s : IdealState w T k) :
      (privIdealOracle S .retire ppt.1 ppt.2 q).run s =
        privIdealOracle S .retire ppt.1 ppt.2 q s := rfl
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    ((distinctPairRed S.toActScheme B pol false).game (privIdealGame S .retire k ppt.1 ppt.2))
    ((distinctPairRed S.toActScheme B pol true).game (privIdealGame S .retire k ppt.1 ppt.2))
    id Inv ?_ ?_ ?_ (fun _ => A ppt.1)
  · rw [← hlaw, PMF.map_comp]; rfl
  · simp [Reduction.game, distinctPairRed, privIdealGame, Prod.map_id]
  · intro ps hps
    simp only [Reduction.game, distinctPairRed, privIdealGame, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps; exact fun _ => trivial
  · intro q st hst
    cases q with
    | issue i pk ctx c =>
      refine ⟨by
          simp [OracleGame.oracleLaw, Reduction.game, distinctPairRed, Prod.map_id, PMF.map_id],
        fun z hz => ?_⟩
      simp only [OracleGame.oracleLaw, reduction_game_oracle, distinctPairRed, privIdealGame,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
        hrunIdeal] at hz
      simp only [privIdealOracle] at hz
      cases hci : st.2.clients i with
      | idle =>
        simp only [hci, bind_assoc, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure,
          map_bind, map_pure] at hz
        supp_cases hz with ⟨_, -, rfl⟩
        exact shadowMatches_update hst i ⟨rfl, rfl, rfl⟩
      | _ =>
        simp only [hci, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz; exact hst
    | issueDone i resp =>
      refine ⟨by
          simp [OracleGame.oracleLaw, Reduction.game, distinctPairRed, Prod.map_id, PMF.map_id],
        fun z hz => ?_⟩
      simp only [OracleGame.oracleLaw, reduction_game_oracle, distinctPairRed, privIdealGame,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_pure, hrunIdeal] at hz
      simp only [privIdealOracle] at hz
      have hi := hst i
      cases hsi : st.1 i <;> cases hci : st.2.clients i <;>
        simp only [hsi, hci, shadowMatches] at hi
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
      · obtain ⟨rfl, rfl, rfl⟩ := hi
        simp only [hci] at hz
        split_ifs at hz with hv <;>
          (simp only [pure_bind, hsi, ↓reduceIte, Bool.false_eq_true, map_pure] at hz;
           supp_cases hz)
        · exact shadowMatches_update hst i ⟨rfl, rfl, rfl⟩
        · exact shadowMatches_update hst i trivial
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
    | sign i sctx req params s =>
      refine ⟨by
          simp [OracleGame.oracleLaw, Reduction.game, distinctPairRed, Prod.map_id, PMF.map_id],
        fun z hz => ?_⟩
      simp only [OracleGame.oracleLaw, reduction_game_oracle, distinctPairRed, privIdealGame] at hz
      cases hchk : pol.checkReq B.bodyHash req params with
      | none =>
        simp only [hchk, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz; exact hst
      | some sb =>
        simp only [hchk, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          StateT.run_bind, hrunIdeal] at hz
        simp only [privIdealOracle] at hz
        have hi := hst i
        cases hsi : st.1 i <;> cases hci : st.2.clients i <;>
          simp only [hsi, hci, shadowMatches] at hi
        · simp only [hci, pure_bind, hsi, ProbOracleComp.runState_pure, StateT.run_pure,
            map_pure] at hz
          supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
        · simp only [hci, pure_bind, hsi, ProbOracleComp.runState_pure, StateT.run_pure,
            map_pure] at hz
          supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
        · obtain ⟨rfl, rfl, rfl⟩ := hi
          simp only [hci] at hz
          split_ifs at hz with hs
          · simp only [bind_assoc, pure_bind, hsi, ProbOracleComp.runState_pure, StateT.run_pure,
              map_bind, map_pure] at hz
            supp_cases hz with ⟨_, -, rfl⟩
            exact shadowMatches_update hst i ⟨rfl, rfl, rfl⟩
          · simp only [pure_bind, hsi, hs, ↓reduceIte, ProbOracleComp.runState_pure,
              StateT.run_pure, map_pure] at hz
            supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
        · simp only [hci, pure_bind, hsi, ProbOracleComp.runState_pure, StateT.run_pure,
            map_pure] at hz
          supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
    | update i u =>
      refine ⟨by
          simp [OracleGame.oracleLaw, Reduction.game, distinctPairRed, Prod.map_id, PMF.map_id],
        fun z hz => ?_⟩
      simp only [OracleGame.oracleLaw, reduction_game_oracle, distinctPairRed, privIdealGame,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_pure, hrunIdeal] at hz
      simp only [privIdealOracle] at hz
      have hi := hst i
      cases hsi : st.1 i <;> cases hci : st.2.clients i <;>
        simp only [hsi, hci, shadowMatches] at hi
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
      · simp only [hci, pure_bind, hsi, map_pure] at hz
        supp_cases hz; dsimp only; rw [← hsi, Function.update_eq_self]; exact hst
      · obtain ⟨rfl, rfl, rfl⟩ := hi
        cases u with
        | none =>
          simp only [hci, idealFinalize, pure_bind, hsi, map_pure] at hz
          supp_cases hz; exact shadowMatches_update hst i trivial
        | some v =>
          simp only [hci, idealFinalize] at hz
          split_ifs at hz with hv
          · simp only [IdealClient.isLive, pure_bind, hsi, hv.2, and_self, ↓reduceDIte,
              map_pure] at hz
            supp_cases hz; exact shadowMatches_update hst i ⟨rfl, rfl, rfl⟩
          · simp only [IdealClient.isLive, pure_bind, hsi, Bool.false_eq_true, false_and,
              ↓reduceDIte, map_pure] at hz
            supp_cases hz; exact shadowMatches_update hst i trivial
    | signPairDistinct i j sctx₁ req₁ p₁ sctx₂ req₂ p₂ s =>
      simp only [OracleGame.oracleLaw, reduction_game_oracle, distinctPairRed, privIdealGame,
        Prod.map_id, PMF.map_id, id_eq]
      split
      next sb₁ sb₂ pk ctx bal pk' ctx' bal' hc₁ hc₂ hsi hsj =>
        by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val
        · obtain ⟨hij, rfl, rfl, hbi, hbj⟩ := hg
          have hi := hst i; have hj := hst j
          cases hci : st.2.clients i <;> simp only [hsi, hci, shadowMatches] at hi
          cases hcj : st.2.clients j <;> simp only [hsj, hcj, shadowMatches] at hj
          obtain ⟨rfl, rfl, rfl⟩ := hi
          obtain ⟨rfl, rfl, rfl⟩ := hj
          simp only [ne_eq, hij, not_false_eq_true, hbi, hbj, and_self, ↓reduceIte,
            ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
            StateT.run_bind, hrunIdeal]
          simp only [privIdealOracle, Bool.false_eq_true, ↓reduceIte, hci, hcj, hbi, hbj,
            Function.update_of_ne hij.symm, Function.update_of_ne hij, Function.update_self,
            idealFinalize, bind_assoc, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure,
            map_bind, map_pure]
          have hupdL (v₁ v₂ : IdealClient w T) :
              Function.update (Function.update (Function.update (Function.update st.2.clients i v₁)
                j v₂) i .idle) j .idle =
              Function.update (Function.update st.2.clients i .idle) j .idle := by
            funext x
            by_cases hxj : x = j
            · subst hxj; simp
            · by_cases hxi : x = i
              · subst hxi; simp [hxj]
              · simp [hxi, hxj]
          have hupdR (v₁ v₂ : IdealClient w T) :
              Function.update (Function.update (Function.update (Function.update st.2.clients j v₁)
                i v₂) j .idle) i .idle =
              Function.update (Function.update st.2.clients i .idle) j .idle := by
            funext x
            by_cases hxj : x = j
            · subst hxj; simp [hij.symm]
            · by_cases hxi : x = i
              · subst hxi; simp [hxj]
              · simp [hxi, hxj]
          constructor
          · simp only [hupdL, hupdR]
          · intro z hz
            supp_cases hz with ⟨_, -, _, -, rfl⟩
            dsimp only [Inv]
            rw [hupdL]
            exact shadowMatches_update
              (shadowMatches_update (sv := .idle) (iv := .idle) hst i trivial) j trivial
        · simp only [hg, ↓reduceIte]
          refine ⟨trivial, fun z hz => by
            simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hst⟩
      next hneg =>
        constructor
        · rfl
        · intro z hz
          simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact hst

/-- **Distinct-request spend-signing unlinkability (`PairRule.retire`).** Two honest Clients under
the same `(pk, ctx)` signing two *distinct* HTTP requests `(sctx₁, req₁, p₁)` and
`(sctx₂, req₂, p₂)` with the same spend `s` (and retiring both Credentials) are unlinkable up to
the sum of `actSimAdv` on the two `distinctPairAdv` branches (each making at most `4 * q` queries
when `A` makes at most `q`). Assumes honest `pp` and no-`reveal`; does not cover continuing update
chains (`PairRule.joint`); and inherits `spendPrivDistinctExperiment`'s `ShadowClient` gating (no
direct `RealState` equivalence lemma is mechanized for abstract `S` whose `finalizeUpdate` does not
enforce `balance = rem + S.refundOf v < 2 ^ w`). -/
theorem moleOnly_act_unlink_distinct (S : ActPrivScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (k : ℕ)
    (A : SpendPrivDistinctAdversary w T SCtx Origin D k) :
    spendPrivDistinctAdv S B pol k A ≤
      actSimAdv S .retire k (distinctPairAdv S.toActScheme B pol false A) +
        actSimAdv S .retire k (distinctPairAdv S.toActScheme B pol true A) := by
  have hreal (b : Bool) : ProbComp.eval (spendPrivDistinctExperiment S B pol k b A) =
      ProbComp.eval (privRealExperiment S .retire k (distinctPairAdv S.toActScheme B pol b A)) :=
    eval_bind_congr_of_support S.setup fun pp _ =>
      congrArg ProbComp.eval (Reduction.run_game _ _ _)
  have hideal : Adv[privIdealExperiment S .retire k (distinctPairAdv S.toActScheme B pol false A),
      privRealExperiment S .retire k (distinctPairAdv S.toActScheme B pol true A)] =
      actSimAdv S .retire k (distinctPairAdv S.toActScheme B pol true A) := by
    rw [eval_distinctPair_ideal_eq S B pol k A]
    exact Game.advantage_comm _ _
  unfold spendPrivDistinctAdv actSimAdv at hideal ⊢
  rw [hreal false, hreal true, ← hideal]
  exact advantage_triangle _ _ _

end Unlink

/-! ### VOLE-ACT primitive discharges for unlinkability -/

section VoleActUnlink

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]
  [DecidableEq Origin] [DecidableEq D]

/-- **VOLE-ACT primitive discharge of `moleOnly_act_unlink`** to `MoleSpec.Credential.Prims`'s
multi-theorem adaptive `zkAdv` and multi-challenge `hideAdv` (assuming `rule ≠ .individual`, i.e.
`PairRule.joint` or `PairRule.retire`; honest `pp`, no-`reveal`, sequential single-pending-pair,
shared `(pk, ctx, s, chal)` per pair). -/
theorem moleOnly_act_unlink_voleAct (w : ℕ) (b : Credential.Binding) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : SpendPrivAdversary w (voleActTypes V) SCtx Origin D k) :
    let A' := spendPrivToAct B pol A
    spendPrivAdv (voleAct w b P) B pol rule k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv false A')) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv false A'))) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv true A')) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv true A'))) := by
  dsimp only
  rw [spendPrivAdv_eq_pCredAdv]
  exact pCredAdv_voleAct_le w b P rule hrule k _

/-- **VOLE-ACT `moleOnly_act_unlink` against single-commitment `hidingExperiment`.** Assuming
`1 < 2 ^ w`, `rule ≠ .individual`, and `q`-query-bounded `A` (`hA`), bounds `spendPrivAdv` by two
`MoleSpec.Credential.Prims` `zkAdv` terms plus `2 * q * Adv[R₀] + 2 * q * Adv[R₁]` (at most
`4 * q * max` of the two single-commitment `hidingExperiment` advantages). Inherits honest `pp`,
no-`reveal`, sequential single-pending-pair, and shared `(pk, ctx, s, chal)` per pair. -/
theorem moleOnly_act_unlink_voleAct_hiding (w : ℕ) (hw : 1 < 2 ^ w) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    {A : SpendPrivAdversary w (voleActTypes V) SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let A' := spendPrivToAct B pol A
    let R₀ := hideOneReduction P.com hM (dummyMsg w V) (2 * q)
      (hideReduction w b P rule k (lrAdv false A'))
    let R₁ := hideOneReduction P.com hM (dummyMsg w V) (2 * q)
      (hideReduction w b P rule k (lrAdv true A'))
    spendPrivAdv (voleAct w b P) B pol rule k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv false A')) +
          ((2 * q : ℕ) : ℝ≥0) *
            Adv[(P.com.toScheme hM).hidingExperiment R₀ false,
              (P.com.toScheme hM).hidingExperiment R₀ true]) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv true A')) +
          ((2 * q : ℕ) : ℝ≥0) *
            Adv[(P.com.toScheme hM).hidingExperiment R₁ false,
              (P.com.toScheme hM).hidingExperiment R₁ true]) := by
  dsimp only
  rw [spendPrivAdv_eq_pCredAdv]
  exact pCredAdv_voleAct_le_hiding w hw b P rule hrule k
    (isQueryBounded_spendPrivToAct (T := voleActTypes V) B pol hA)

/-- **16-bit (`U16`) VOLE-ACT discharge of `moleOnly_act_unlink` with full bindings** (assuming
`rule ≠ .individual`; honest `pp`, no-`reveal`, sequential single-pending-pair, shared
`(pk, ctx, s, chal)` per pair) to `MoleSpec.Credential.Prims`'s `zkAdv` and `hideAdv`. -/
theorem moleOnly_act_unlink_voleAct_u16 (P : VoleActPrims 16 V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : SpendPrivAdversary 16 (voleActTypes V) SCtx Origin D k) :
    let A' := spendPrivToAct B pol A
    spendPrivAdv (voleAct 16 .full P) B pol rule k A ≤
      (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv false A')) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv false A'))) +
        (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv true A')) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv true A'))) :=
  moleOnly_act_unlink_voleAct 16 .full P B pol rule hrule k A

/-- **VOLE-ACT primitive discharge of `moleOnly_act_unlink_distinct`** (distinct requests per pair,
`PairRule.retire`, shared `(pk, ctx, s)`, honest `pp`, no-`reveal`, no continuing-chain variant) to
`MoleSpec.Credential.Prims`'s `zkAdv` and `hideAdv` on the two `distinctPairAdv` branches. -/
theorem moleOnly_act_unlink_distinct_voleAct (w : ℕ) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (k : ℕ) (A : SpendPrivDistinctAdversary w (voleActTypes V) SCtx Origin D k) :
    let A₀ := distinctPairAdv (voleAct w b P).toActScheme B pol false A
    let A₁ := distinctPairAdv (voleAct w b P).toActScheme B pol true A
    spendPrivDistinctAdv (voleAct w b P) B pol k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P .retire k A₀) +
          hideAdv P.com (hideReduction w b P .retire k A₀)) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P .retire k A₁) +
          hideAdv P.com (hideReduction w b P .retire k A₁)) :=
  (moleOnly_act_unlink_distinct (voleAct w b P) B pol k A).trans
    (add_le_add (actSimAdv_voleAct_le w b P .retire k _) (actSimAdv_voleAct_le w b P .retire k _))

omit [Inhabited V.Opn] in
/-- Each ZK reduction of `moleOnly_act_unlink_voleAct` makes at most `2 * q` proving queries. -/
theorem isQueryBounded_spendPriv_zkReduction (w : ℕ) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (rule : PairRule) (k : ℕ) (bit : Bool)
    {A : SpendPrivAdversary w (voleActTypes V) SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (crs : V.CRS) :
    (zkReduction w b P rule k (lrAdv bit (spendPrivToAct B pol A)) crs).IsQueryBounded (2 * q) :=
  isQueryBounded_zkReduction_lrAdv w b P rule k bit
    (isQueryBounded_spendPrivToAct (T := voleActTypes V) B pol hA) crs

/-- Each hiding reduction of `moleOnly_act_unlink_voleAct` makes at most `2 * q` queries. -/
theorem isQueryBounded_spendPriv_hideReduction (w : ℕ) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (rule : PairRule) (k : ℕ) (bit : Bool)
    {A : SpendPrivAdversary w (voleActTypes V) SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (ck : V.CK) :
    (hideReduction w b P rule k (lrAdv bit (spendPrivToAct B pol A)) ck).IsQueryBounded (2 * q) :=
  isQueryBounded_hideReduction_lrAdv w b P rule k bit
    (isQueryBounded_spendPrivToAct (T := voleActTypes V) B pol hA) ck

omit [Inhabited V.Opn] in
/-- Each ZK reduction of `moleOnly_act_unlink_distinct_voleAct` makes at most `8 * q` queries. -/
theorem isQueryBounded_spendPrivDistinct_zkReduction (w : ℕ) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (k : ℕ) (bit : Bool)
    {A : SpendPrivDistinctAdversary w (voleActTypes V) SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (crs : V.CRS) :
    (zkReduction w b P .retire k
      (distinctPairAdv (voleAct w b P).toActScheme B pol bit A) crs).IsQueryBounded (8 * q) := by
  have h := isQueryBounded_zkReduction w b P .retire k _
    (isQueryBounded_distinctPairAdv (voleAct w b P).toActScheme B pol bit hA) crs
  rwa [← Nat.mul_assoc] at h

/-- Each hiding reduction of `moleOnly_act_unlink_distinct_voleAct` makes at most `8 * q` queries.
-/
theorem isQueryBounded_spendPrivDistinct_hideReduction (w : ℕ) (b : Credential.Binding)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (k : ℕ) (bit : Bool)
    {A : SpendPrivDistinctAdversary w (voleActTypes V) SCtx Origin D k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (ck : V.CK) :
    (hideReduction w b P .retire k
      (distinctPairAdv (voleAct w b P).toActScheme B pol bit A) ck).IsQueryBounded (8 * q) := by
  have h := isQueryBounded_hideReduction w b P .retire k _
    (isQueryBounded_distinctPairAdv (voleAct w b P).toActScheme B pol bit hA) ck
  rwa [← Nat.mul_assoc] at h

end VoleActUnlink

/-! ### Additive spend-binding extensions: commitment binding (`com'`) and full presentation -/

section SpendBindExtensions

variable {w : ℕ} {T : ActTypes} {SCtx Origin D : Type}
  [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D]

/-- Extract the change commitment `com'` from a VOLE-ACT wire presentation `VPres V`. -/
def voleActPresCom {V : VoleActTypes} (pres : VPres V) : V.Com :=
  pres.2.2.1

/-- Cost function counting only note-creating queries of `SpendSignQuery` (`.issue`, `.present`,
and `.finalize`). In `SpendSignMode.honest`, `.finalize` is disabled so only `.issue` and
`.present` increment `nextId`. -/
def spendNoteCreateCost {w : ℕ} {T : ActTypes} {SCtx Origin D : Type} :
    SpendSignQuery w T SCtx Origin D → ℕ
  | .issue .. => 1
  | .present .. => 1
  | .finalize .. => 1
  | _ => 0

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D] in
/-- Every query-bounded adversary with total budget `q` has note-creating query cost at most `q`. -/
theorem isCostBounded_spendNoteCreateCost_of_queryBounded {Out : Type}
    {p : ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out}
    {q : ℕ} (hp : p.IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) spendNoteCreateCost) p q :=
  hp.of_le fun
    | .inl _ => le_rfl
    | .inr qry => by cases qry <;> simp [spendNoteCreateCost]

/-- Accepted spend `a` carries an unrevealed honest `(ctx, nf)` and differs from every honest
spend `e ∈ st.signed` under `(a.ctx, a.nf)` in `challenge_digest`, spend amount `s`, or the
projected commitment `presCom pres` (for VOLE-ACT, the change commitment `com'`). -/
def SpendChangedComAt {Com : Type} (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  UnrevealedHonestNf st a.ctx a.nf ∧
    ∀ e ∈ st.signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨
        e.s ≠ a.s ∨ presCom e.pres ≠ presCom a.pres

/-- Decidability of `SpendChangedComAt`. -/
instance instDecidableSpendChangedComAt {Com : Type} [DecidableEq Com] [DecidableEq T.Chal]
    (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) (a : AcceptedSpend T SCtx Origin D) :
    Decidable (SpendChangedComAt presCom B st a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ st.signed, _))

/-- Some accepted spend in `st.accepted` satisfies `SpendChangedComAt`. -/
def SpendChangedCom {Com : Type} (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) : Prop :=
  ∃ a ∈ st.accepted, SpendChangedComAt presCom B st a

/-- Decidability of `SpendChangedCom`. -/
instance instDecidableSpendChangedCom {Com : Type} [DecidableEq Com] [DecidableEq T.Chal]
    (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) : Decidable (SpendChangedCom presCom B st) :=
  inferInstanceAs (Decidable (∃ a ∈ st.accepted, _))

/-- **Commitment-aware spend-binding advantage** in `spendSignGame`: winning requires an accepted
spend carrying an unrevealed honest `(ctx, nf)` that changes `(chal, s)` or the projected
commitment `presCom pres` (for VOLE-ACT, `com'`, protecting Client change and refunds). Discharged
for VOLE-ACT under fresh-statement (weak) `crsSimExtractAdv` in `CredentialSpendBind.Discharge`. -/
noncomputable def actBindComAdv {Com : Type} [DecidableEq Com] [DecidableEq T.Chal] {Out : Type}
    (S : ActScheme w T) (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[spendSignExperiment S B pol mode (fun _ st => decide (SpendChangedCom presCom B st)) A]

/-- `actBindComAdv` dominates `actBindAdv`: every `(chal, s)` change is also a `(chal, s, com')`
change. -/
theorem actBindAdv_le_actBindComAdv {Com : Type} [DecidableEq Com] [DecidableEq T.Chal] {Out : Type}
    (S : ActScheme w T) (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    actBindAdv S B pol mode A ≤ actBindComAdv S presCom B pol mode A := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChanged B st)).run (A pp))
    (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChangedCom presCom B st)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol mode pp fun _ _ => false) _ _ (A pp) fun z _ hw => by
          obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
          refine decide_eq_true ⟨a, ha, hu, fun e he hc hn => ?_⟩
          rcases hall e he hc hn with h1 | h2
          · exact .inl h1
          · exact .inr (.inl h2)
  exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindAdv, actBindComAdv] using hsum)

/-- **Change-commitment binding (no hash-collision term).** Altering `presCom pres` (for VOLE-ACT,
`com'`) on an unrevealed honest nullifier is bounded directly by `actBindComAdv`. -/
theorem moleOnly_act_reqBind_comOnly {Com : Type} [DecidableEq Com] [DecidableEq T.Chal]
    {Out : Type} (S : ActScheme w T) (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (presCom e.pres ≠ presCom a.pres))) A] ≤
      actBindComAdv S presCom B pol mode A := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (FieldTransplanted st fun e a => decide (presCom e.pres ≠ presCom a.pres))).run
        (A pp))
    (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChangedCom presCom B st)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol mode pp fun _ _ => false) _ _ (A pp) fun z _ hw => by
          obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
          exact decide_eq_true ⟨a, ha, hu, fun e he hc hn =>
            .inr (.inr (of_decide_eq_true (hall e he hc hn)))⟩
  exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindComAdv] using hsum)

/-- **Full request + `sctx` + `sb` + `s` + `presCom` binding.** Under `pol.requireFullCoverage`,
swapping any of `req`, `sctx`, `sb`, `s`, or `presCom pres` under an unrevealed honest `(ctx, nf)`
is bounded by `actBindComAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash`. -/
theorem moleOnly_act_reqBind_com {Com : Type} [DecidableEq Com] [DecidableEq SCtx]
    [DecidableEq T.Chal] [Inhabited SCtx] {Out : Type} (S : ActScheme w T)
    (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            presCom e.pres ≠ presCom a.pres))) A] ≤
      actBindComAdv S presCom B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) := by
  let G (pp : T.PP) := spendSignGame S B pol mode pp (fun (_ : Out) _ => false)
  let g₀ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    decide (SpendChangedCom presCom B st)
  let g₁ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendDigestColl B st
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  let g₂ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendBodyColl B st
    decide (p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2)
  have hthree := pr_bind_le_three S.setup
    (X := fun pp => ((G pp).withFinish fun _ st =>
      decide (FieldTransplanted st fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          presCom e.pres ≠ presCom a.pres))).run (A pp))
    (Y₀ := fun pp => ((G pp).withFinish g₀).run (A pp))
    (Y₁ := fun pp => ((G pp).withFinish g₁).run (A pp))
    (Y₂ := fun pp => ((G pp).withFinish g₂).run (A pp))
    fun pp => eval_run_true_le_three (G pp) _ g₀ g₁ g₂ (A pp) fun z hz hw => by
      have hinv := spendSignGame_inv S B pol mode pp _ (A pp) z hz
      obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
      by_cases hch : SpendChangedComAt presCom B z.2 a
      · exact .inl (decide_eq_true ⟨a, ha, hch⟩)
      · simp only [SpendChangedComAt, hu, true_and, not_forall, not_or, not_not] at hch
        obtain ⟨e, he, hctx, hnf, hdeq, hseq, hceq⟩ := hch
        by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
        · obtain ⟨hsc, hsb⟩ := Prod.mk.inj hp
          rcases eq_or_body_coll_of_sigBase_eq
              (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.signed_ok e he)).2
              (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.accepted_ok a ha).1).2)
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.signed_ok e he))
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.accepted_ok a ha).1) with
              hreq | hcol
          · rcases of_decide_eq_true (hall e he hctx hnf) with h | h | h | h | h
            · exact absurd hreq h
            · exact absurd hsc h
            · exact absurd hsb h
            · exact absurd hseq h
            · exact absurd hceq h
          · exact .inr (.inr (decide_eq_true (findSpendBodyColl_wins B he ha hcol.1 hcol.2)))
        · exact .inr (.inl (decide_eq_true (findSpendDigestColl_wins B he ha hp hdeq)))
  have hc₁ : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (spendDigestCollFinder S B pol mode A) := by
    simp only [collExperiment, spendDigestCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  have hc₂ : (S.setup >>= fun pp => ((G pp).withFinish g₂).run (A pp)) =
      collExperiment B.bodyHash (spendBodyCollFinder S B pol mode A) := by
    simp only [collExperiment, spendBodyCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  rw [hc₁, hc₂] at hthree
  exact hthree

/-- Full-presentation change: accepted spend `a` carries an unrevealed honest `(ctx, nf)` and
differs from every honest spend `e ∈ st.signed` under `(a.ctx, a.nf)` in `challenge_digest`, spend
amount `s`, or any part of the wire presentation `pres` (including `com'` and the proof `π`). -/
def SpendChangedPresAt (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  UnrevealedHonestNf st a.ctx a.nf ∧
    ∀ e ∈ st.signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨ e.s ≠ a.s ∨ e.pres ≠ a.pres

/-- Decidability of `SpendChangedPresAt`. -/
instance instDecidableSpendChangedPresAt [DecidableEq T.Chal] [DecidableEq T.Pres]
    (B : SpendReqBinding SCtx Origin D T.Chal) (st : SpendSignState T SCtx Origin D)
    (a : AcceptedSpend T SCtx Origin D) : Decidable (SpendChangedPresAt B st a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ st.signed, _))

/-- Some accepted spend in `st.accepted` satisfies `SpendChangedPresAt`. -/
def SpendChangedPres (B : SpendReqBinding SCtx Origin D T.Chal)
    (st : SpendSignState T SCtx Origin D) : Prop :=
  ∃ a ∈ st.accepted, SpendChangedPresAt B st a

/-- Decidability of `SpendChangedPres`. -/
instance instDecidableSpendChangedPres [DecidableEq T.Chal] [DecidableEq T.Pres]
    (B : SpendReqBinding SCtx Origin D T.Chal) (st : SpendSignState T SCtx Origin D) :
    Decidable (SpendChangedPres B st) :=
  inferInstanceAs (Decidable (∃ a ∈ st.accepted, _))

/-- **Full-presentation spend-binding advantage** in `spendSignGame`: changing any part of the
accepted presentation (`e.pres ≠ a.pres`, including `com'` and proof `π`), `challenge_digest`, or
`s` counts as a win. Discharged for VOLE-ACT in `CredentialSpendBind.Discharge` under explicit
strong simulation-extractability (`strongCrsSimExtractAdv`). -/
noncomputable def actBindPresAdv [DecidableEq T.Chal] [DecidableEq T.Pres] {Out : Type}
    (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[spendSignExperiment S B pol mode (fun _ st => decide (SpendChangedPres B st)) A]

/-- `actBindPresAdv` dominates `actBindComAdv` for every commitment projection `presCom`. -/
theorem actBindComAdv_le_actBindPresAdv {Com : Type} [DecidableEq Com] [DecidableEq T.Chal]
    [DecidableEq T.Pres] {Out : Type} (S : ActScheme w T) (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    actBindComAdv S presCom B pol mode A ≤ actBindPresAdv S B pol mode A := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChangedCom presCom B st)).run (A pp))
    (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChangedPres B st)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol mode pp fun _ _ => false) _ _ (A pp) fun z _ hw => by
          obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
          refine decide_eq_true ⟨a, ha, hu, fun e he hc hn => ?_⟩
          rcases hall e he hc hn with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr fun hpeq => h3 (congrArg presCom hpeq))
  exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindComAdv, actBindPresAdv] using hsum)

/-- **Full-presentation non-malleability (no hash-collision term).** Altering any part of `pres`
(including `com'` or proof `π`) on an unrevealed honest nullifier is bounded directly by
`actBindPresAdv`. -/
theorem moleOnly_act_reqBind_presOnly [DecidableEq T.Chal] [DecidableEq T.Pres] {Out : Type}
    (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (mode : SpendSignMode) (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.pres ≠ a.pres))) A] ≤
      actBindPresAdv S B pol mode A := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
    (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (FieldTransplanted st fun e a => decide (e.pres ≠ a.pres))).run (A pp))
    (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
      decide (SpendChangedPres B st)).run (A pp))
    fun pp _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact OracleGame.eval_run_true_le_of_imp
        (spendSignGame S B pol mode pp fun _ _ => false) _ _ (A pp) fun z _ hw => by
          obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
          exact decide_eq_true ⟨a, ha, hu, fun e he hc hn =>
            .inr (.inr (of_decide_eq_true (hall e he hc hn)))⟩
  exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindPresAdv] using hsum)

/-- **Full request + `sctx` + `sb` + `s` + full `pres` binding.** Under `pol.requireFullCoverage`,
swapping any of `req`, `sctx`, `sb`, `s`, or any part of `pres` (including `com'` and proof `π`) is
bounded by `actBindPresAdv + digestCollAdv B.pairDigest + digestCollAdv B.bodyHash`. -/
theorem moleOnly_act_reqBind_pres [DecidableEq SCtx] [DecidableEq T.Chal] [DecidableEq T.Pres]
    [Inhabited SCtx] {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[spendSignExperiment S B pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            e.pres ≠ a.pres))) A] ≤
      actBindPresAdv S B pol mode A +
        (digestCollAdv B.pairDigest (spendDigestCollFinder S B pol mode A) : ℝ) +
        (digestCollAdv B.bodyHash (spendBodyCollFinder S B pol mode A) : ℝ) := by
  let G (pp : T.PP) := spendSignGame S B pol mode pp (fun (_ : Out) _ => false)
  let g₀ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    decide (SpendChangedPres B st)
  let g₁ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendDigestColl B st
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  let g₂ : Out → SpendSignState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendBodyColl B st
    decide (p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2)
  have hthree := pr_bind_le_three S.setup
    (X := fun pp => ((G pp).withFinish fun _ st =>
      decide (FieldTransplanted st fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          e.pres ≠ a.pres))).run (A pp))
    (Y₀ := fun pp => ((G pp).withFinish g₀).run (A pp))
    (Y₁ := fun pp => ((G pp).withFinish g₁).run (A pp))
    (Y₂ := fun pp => ((G pp).withFinish g₂).run (A pp))
    fun pp => eval_run_true_le_three (G pp) _ g₀ g₁ g₂ (A pp) fun z hz hw => by
      have hinv := spendSignGame_inv S B pol mode pp _ (A pp) z hz
      obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
      by_cases hch : SpendChangedPresAt B z.2 a
      · exact .inl (decide_eq_true ⟨a, ha, hch⟩)
      · simp only [SpendChangedPresAt, hu, true_and, not_forall, not_or, not_not] at hch
        obtain ⟨e, he, hctx, hnf, hdeq, hseq, hpeq⟩ := hch
        by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
        · obtain ⟨hsc, hsb⟩ := Prod.mk.inj hp
          rcases eq_or_body_coll_of_sigBase_eq
              (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.signed_ok e he)).2
              (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.accepted_ok a ha).1).2)
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.signed_ok e he))
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.accepted_ok a ha).1) with
              hreq | hcol
          · rcases of_decide_eq_true (hall e he hctx hnf) with h | h | h | h | h
            · exact absurd hreq h
            · exact absurd hsc h
            · exact absurd hsb h
            · exact absurd hseq h
            · exact absurd hpeq h
          · exact .inr (.inr (decide_eq_true (findSpendBodyColl_wins B he ha hcol.1 hcol.2)))
        · exact .inr (.inl (decide_eq_true (findSpendDigestColl_wins B he ha hp hdeq)))
  have hc₁ : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (spendDigestCollFinder S B pol mode A) := by
    simp only [collExperiment, spendDigestCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  have hc₂ : (S.setup >>= fun pp => ((G pp).withFinish g₂).run (A pp)) =
      collExperiment B.bodyHash (spendBodyCollFinder S B pol mode A) := by
    simp only [collExperiment, spendBodyCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  rw [hc₁, hc₂] at hthree
  exact hthree

end SpendBindExtensions

end MoleSpec.RequestBinding.MoleOnly
