module

public import MoleSpec.RequestBinding.MoleOnly.Rfc9421
public import MoleSpec.Endorsement.Discharge
public import MoleSpec.Endorsement.Target
public import MoleSpec.Endorsement.Privacy
public import MoleSpec.Credential.Reduction
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# MOLE-only Endorsement request signing

This module layers MOLE-only HTTP request signing directly on `MoleSpec.Endorsement` (Anchor
Protocol `{#presentation-creation}`, `{#presentation-verification}`; VOLE-IHAT `{#redemption}`; see
`MoleSpec.Endorsement.Defs` and `Scope boundaries` below for draft divergences). The Client
computes the canonical RFC 9421 Section 2.5 `SignatureBase` of its request (over `R_inner` in
candidate `;body` mode, or `wire.http` excluding `Signature` and `Signature-Input` in header mode),
sets `challenge_digest = challengeDigest sb` (for example a domain-separated digest
`SHA-256(dst || Signature-Base)`), and derives `ctx_red = red orig` from the verifying Relying
Party's canonical authority `orig` (`host[:port]` under a fixed `https` scheme). A single
Endorsement redemption proof both authorizes and signs the request.

## Main results

* **Pre-verification nullifier fast path:** `fastPath_equiv` (in sequential/atomic execution,
  checking the unverified nullifier `rreq.nf` in `seen` after `acceptsMeta` and before `sigBase` or
  `verifyRedeem` yields the exact same `Option C.Nullifier` outcome distribution as verifying
  first), `fastPath_replay_skips_verify` (zero proof-verification calls on replayed nullifiers),
  `failedVerify_preserves_nullifiers` and `failedVerify_preserves_nullifiers_pr` (failed
  verifications never pollute the nullifier store; probability `0` of an unverified nullifier in
  `seen`), and `moleOnly_ihat_single_use_pr` (no duplicate nullifier in `seen`).
* **Zero-grant unforgeability and bounded multishow:** `moleOnly_ihat_S1`, `moleOnly_ihat_S2` (for
  `order ≠ .polluting`, plus wire-level `moleOnly_ihat_wire_S1` and `moleOnly_ihat_wire_S2`), and
  primitive discharges `moleOnly_ihat_S1_discharge`, `moleOnly_ihat_S2_discharge` via
  `Endorsement.ihatOneMoreAdv_le` to `cslib-frontier`'s `eufCmaExperiment` (with factor `N`),
  `ihatTagCollisionExperiment`, `bindingExperiment`, and `multiExtractFailExperiment`, with
  explicit `IsQueryBounded` and proof-batch-length bounds.
* **Request binding / non-transplantability:** `moleOnly_ihat_reqBind_sigBase`,
  `moleOnly_ihat_reqBind_origin` (and `moleOnly_ihat_reqBind_origin_ctxRed`),
  `moleOnly_ihat_reqBind_covered`, `moleOnly_ihat_carrier_bind` (header vs. `;body` downgrade),
  `moleOnly_ihat_reqBind_body` (`requireContentDigest = true`) and
  `moleOnly_ihat_reqBind_body_strict` (`requireStrictBodyBound = true`, supporting bodyless `;body`
  requests), `moleOnly_ihat_reqBind` (full request + origin + signature base under
  `requireFullCoverage`), `moleOnly_ihat_reqBind_wire` (`R_inner`-only, for wrappable `T`), and
  primitive discharge `moleOnly_ihat_reqBind_discharge` (chaining
  `Endorsement.malleability_discharge` and `HashCR.digestCollAdv_eq_collisionExperiment` at a fixed
  shared `d : Param`), plus the setup-parameterized `sigBase`-only `moleOnly_ihat_reqBind_keyed`
  (unkeyed `bodyHash`, `collisionGameFor` only, undischarged `Endorsement.changed`) and 1-query
  bounds on all three oracle-bearing primitive reductions (out of 7 RHS terms).
* **Unlinkability:** `moleOnly_ihat_unlink`, `moleOnly_ihat_unlink_grant`,
  `moleOnly_ihat_unlink_multishow` (distinct `showIndex` at one origin),
  `moleOnly_ihat_unlink_cross` (distinct origins with separated `ctx_red`, even at equal
  `showIndex`), `moleOnly_ihat_unlink_wire` (wrapped `WireRequest` view), and
  `moleOnly_ihat_unlink_discharge` (`2 * max` over `b = false, true` via
  `Endorsement.ihatSimAdv_le`).

## Scope boundaries

* **Draft divergences, wire framing, and domain separation:** `Endorsement.IhatScheme` models the
  late-binding, multishow, proof-free-issuance, salted-signature variant (see
  `MoleSpec.Endorsement.Defs`), whereas `draft-authors-mole-vole-ihat.md` `{#redemption}` is
  early-binding, single-show, proof-bearing, and unsalted. This module omits
  `draft-authors-mole-anchor-protocol.md`'s `Token { token_type = 0x7014, challenge_digest[32],
  presentation }` wrapper and fallible wire-length parsing (`parseUnverifiedIhatNf` is total on an
  already-parsed `IhatRedeemRequest`). The `;body` / `application/http-signed-body+cbor` framing is
  candidate/prototype (not yet standardized). Concrete domain-separation-tag (DST) framing for
  `challengeDigest` and cross-protocol replay (against other protocols sharing `(ctx_iss, ctx_red)`)
  are outside this model.
* **Sequential/atomic execution and uniform reject for `fastPath_equiv`:** `ihatVerifyStep` runs
  sequentially and atomically: `.fastPath` checks `seen` before `verifyRedeem` and inserts `nf`
  afterward without re-checking. A concurrent HTTP verifier must perform an atomic post-verify
  insert-if-absent to avoid a time-of-check-to-time-of-use (TOCTOU) double-spend. `ihatVerifyStep`
  also returns `Option C.Nullifier` (accept vs. reject), not distinct replayed-nullifier and
  invalid-proof error codes; returning distinct error codes or leaking verification timing (or
  `calledProofVerify`) distinguishes `.fastPath` from `.verifyFirst` on an invalid proof carrying a
  seen nullifier and turns `.fastPath` into an unauthenticated nullifier-membership oracle. Also,
  `acceptsMeta` (including `B.bodyHash req.body`) — and `extractAny` decoding/hashing in
  `ihatWireGame` — still execute *before* the `seen` lookup.
* **`HashCR` and keyed-binding scope:** `moleOnly_ihat_reqBind_discharge` uses `HashCR` (requiring
  globally injective `encode`, so it cannot directly wrap `SignatureBase.formatRfc9421`; see
  `digestCollAdv_le_collisionExperiment_on`), fixes a single shared `d : Param` for both `hChal` and
  `hBody`, and sets `valid := fun _ _ _ => true` (no `< 2^64`-bit limit) with non-dependent
  `Digest`. `moleOnly_ihat_reqBind_keyed` bounds `sb ≠ sb'` only (not `req`, `orig`, or `body`),
  keeps `bodyHash` unkeyed, targets `collisionGameFor` only (meaningful only at a concrete `n` for
  fixed finite `C.Challenge`), lets `T` depend on `d` (not `n`), and leaves `Endorsement.changed`
  undischarged.
* **Inherited `MoleSpec.Endorsement` scope:** `S1`/`S2` cover a fixed origin `orig`, a single
  `pks`-determined policy (gated by `p.WellFormed` in `ihatReqRateFinish`), and static honest
  Anchors (`S1` is zero-grant unforgeability, not per-presentation traceability when `grants ≥ 1`).
  `moleOnly_ihat_reqBind*` inherits `Endorsement.bindingTrace`'s fixed-target, single-show (no
  sibling presentations of the same `nfKey`), same-nullifier, and stored-`pk` scope (with abortable,
  possibly malicious Anchors), and shares one `pol` (with `pol.withOrigin` applied per origin)
  across `T.orig` and `sub.orig`. `moleOnly_ihat_unlink*` inherits `Endorsement.Schedule`'s
  static-batch, all-or-nothing abort, and stored-`pk` scope; the HTTP request, `SignatureParams`,
  carrier mode, and (in `moleOnly_ihat_unlink_wire`) `labels` at each position are public and
  shared across both challenge worlds.
* **Plain-model extraction and running time:** `Endorsement.IhatScheme` packs the commit-and-prove
  primitives directly in `S.cfg`. `Extractor` is deterministic, stateless, and plain-model with no
  running-time bound (invoked inside `ihatOmufSingleKeyForger`, `ihatOmufTagCollider`,
  `ihatOmufComBinder`, `targetHider`, `targetPRF`, and `uniformReduction`); bridging to Fiat-Shamir
  VOLEitH and raw UOV requires a separate random-oracle analysis and an efficient extractor.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal
open scoped MoleSpec.Endorsement

/-! ### Binding configuration and unverified-nullifier parsing -/

/-- Hash functions binding an HTTP request to a MOLE-only Endorsement redemption: `red` derives
`ctx_red` from the verifying Relying Party's canonical authority `orig` (`host[:port]` under a
fixed `https` scheme), `challengeDigest` hashes the canonical RFC 9421 `SignatureBase` (for example
a domain-separated digest `SHA-256(dst || Signature-Base)`; concrete DST framing and cross-protocol
replay are outside this model), and `bodyHash` computes RFC 9530 `Content-Digest` values. None of
the three is assumed injective. -/
structure IhatReqBinding (C : IhatCarriers) (Origin D : Type) where
  /-- Redemption-context derivation `origin ↦ ctx_red`. -/
  red : Origin → C.Context
  /-- Challenge-digest derivation `SignatureBase ↦ challenge_digest`. -/
  challengeDigest : SignatureBase Origin D → C.Challenge
  /-- Body-digest function for RFC 9530 `Content-Digest`. -/
  bodyHash : OctetString → D

namespace IhatReqBinding

variable {C : IhatCarriers} {Origin D : Type}

/-- View an `IhatReqBinding` as an `Endorsement.Binding` over `(Origin, SignatureBase Origin D)`.
Unlike the Moderator Protocol's `DeriveChallengeDigest`, `challengeDigest` hashes `SignatureBase`
directly (the origin is bound via `ctx_red = red orig` and, when covered, `@authority`). -/
def toEndorsementBinding (B : IhatReqBinding C Origin D) :
    Endorsement.Binding C Origin (SignatureBase Origin D) where
  red := B.red
  digest _ sb := B.challengeDigest sb

/-- Instantiate an `IhatReqBinding` from `HashCR` families at a public parameter `d`. -/
def ofHashCR {Param : Type} (red : Origin → C.Context)
    (hChal : HashCR Param (SignatureBase Origin D) C.Challenge)
    (hBody : HashCR Param OctetString D) (d : Param) : IhatReqBinding C Origin D where
  red := red
  challengeDigest := hChal.eval d
  bodyHash := hBody.eval d

/-- `Endorsement.crAdv` is definitionally `digestCollAdv` on `B.toEndorsementBinding.bind`. -/
theorem crAdv_eq_digestCollAdv [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq Origin] [DecidableEq D] (B : IhatReqBinding C Origin D)
    (F : ProbComp ((Origin × SignatureBase Origin D) × (Origin × SignatureBase Origin D))) :
    Endorsement.crAdv B.toEndorsementBinding F =
      digestCollAdv B.toEndorsementBinding.bind F := rfl

end IhatReqBinding

/-- Read the unverified public nullifier prefix of an already-parsed `IhatRedeemRequest` without
invoking the proof verifier, modeling the Anchor Protocol `{#presentation-verification}`
implementation note. Total on `IhatRedeemRequest`; fallible wire-length parsing and the Anchor
Protocol's `0x7014` `Token` wrapper are omitted. -/
def parseUnverifiedIhatNf {C : IhatCarriers}
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) : C.Nullifier :=
  rreq.nf

/-- Whenever `S.scheme.verifyRedeem` accepts `rreq`, the returned nullifier equals the unverified
nullifier parsed from `rreq`. -/
theorem verifyRedeem_eq_some_nf {C : IhatCarriers} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) (rp : IHAT.RedeemParams (ihatTypes C))
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) {nf : C.Nullifier}
    (h : S.scheme.verifyRedeem rp rreq = some nf) : nf = parseUnverifiedIhatNf rreq := by
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-! ### Verifier nullifier-check ordering and stateful RP game -/

/-- Order in which a verifier checks and updates its nullifier store relative to proof
verification. -/
inductive VerifyOrder where
  /-- Compute `sigBase` and verify the proof first; then check freshness and insert `nf`. -/
  | verifyFirst
  /-- Check `parseUnverifiedIhatNf rreq ∈ seen` before `sigBase` and proof verification; insert
  `nf` only after proof verification succeeds. -/
  | fastPath
  /-- Broken ordering (used only in `Necessity`): insert `parseUnverifiedIhatNf rreq` into `seen`
  *before* verifying the proof, allowing invalid proofs to poison honest nullifiers. -/
  | polluting
  deriving DecidableEq, Repr

/-- Record of one accepted Endorsement-signed HTTP request. -/
structure IhatAccepted (C : IhatCarriers) (Origin D : Type) where
  /-- The accepted (inner) HTTP request. -/
  req : HttpRequest Origin D
  /-- The RFC 9421 signature parameters checked for the request. -/
  params : SignatureParams
  /-- The canonical signature base reconstructed from `(req, params)`. -/
  sb : SignatureBase Origin D
  /-- The accepted redemption request `(nf, proof)`. -/
  rreq : IhatRedeemRequest C.Nullifier C.RedeemProof
  /-- The verified nullifier recorded in the store. -/
  nf : C.Nullifier

/-- The verifying Relying Party's replay store and log of accepted signed requests. -/
structure IhatRpState (C : IhatCarriers) (Origin D : Type) where
  /-- Recorded nullifiers, most recent first. -/
  seen : List C.Nullifier
  /-- Accepted signed requests, most recent first. -/
  accepted : List (IhatAccepted C Origin D)

/-- Initial empty Relying Party state. -/
def IhatRpState.empty (C : IhatCarriers) (Origin D : Type) : IhatRpState C Origin D := ⟨[], []⟩

section VerifyStep

variable {C : IhatCarriers} {Origin D : Type} [DecidableEq C.PK] [DecidableEq C.Nullifier]
  [DecidableEq Origin] [DecidableEq D]

/-- One sequential, atomic, deterministic verification step at origin `orig` under policy `p` and
request policy `pol` (with `pol.withOrigin orig` overwriting `pol.expectedOrigin`). Returns
`(acceptedNf?, nextState, calledProofVerify)`. Note that `acceptsMeta` (including `B.bodyHash`)
runs before the `seen` lookup in all three orderings, and `.fastPath` does not re-check `seen`
after `verifyRedeem` (concurrent verifiers must perform an atomic post-verify insert-if-absent). -/
def ihatVerifyStep (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin) (p : EndorsementPolicy C.PK C.Context)
    (order : VerifyOrder) (req : HttpRequest Origin D) (params : SignatureParams)
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) (rp : IhatRpState C Origin D) :
    Option C.Nullifier × IhatRpState C Origin D × Bool :=
  let pol' := pol.withOrigin orig
  if pol'.acceptsMeta B.bodyHash req params then
    match order with
    | .verifyFirst =>
      match sigBase req params with
      | none => (none, rp, false)
      | some sb =>
        match S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
        | none => (none, rp, true)
        | some nf =>
          if nf ∈ rp.seen then (none, rp, true)
          else (some nf, ⟨nf :: rp.seen, ⟨req, params, sb, rreq, nf⟩ :: rp.accepted⟩, true)
    | .fastPath =>
      if parseUnverifiedIhatNf rreq ∈ rp.seen then (none, rp, false)
      else
        match sigBase req params with
        | none => (none, rp, false)
        | some sb =>
          match S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
          | none => (none, rp, true)
          | some nf =>
            (some nf, ⟨nf :: rp.seen, ⟨req, params, sb, rreq, nf⟩ :: rp.accepted⟩, true)
    | .polluting =>
      if parseUnverifiedIhatNf rreq ∈ rp.seen then (none, rp, false)
      else
        match sigBase req params with
        | none => (none, rp, false)
        | some sb =>
          let seen' := parseUnverifiedIhatNf rreq :: rp.seen
          match S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
          | none => (none, ⟨seen', rp.accepted⟩, true)
          | some nf =>
            (some nf, ⟨nf :: rp.seen, ⟨req, params, sb, rreq, nf⟩ :: rp.accepted⟩, true)
  else (none, rp, false)

/-- **Fast-path skips proof verification on replays.** When `rreq.nf` is already in `rp.seen`,
`.fastPath` returns `none`, leaves `rp` unchanged, and never calls `verifyRedeem`. -/
theorem fastPath_replay_skips_verify (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (p : EndorsementPolicy C.PK C.Context) (req : HttpRequest Origin D) (params : SignatureParams)
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) (rp : IhatRpState C Origin D)
    (hseen : parseUnverifiedIhatNf rreq ∈ rp.seen) :
    ihatVerifyStep S B pol orig p .fastPath req params rreq rp = (none, rp, false) := by
  simp [ihatVerifyStep, hseen]

/-- Pointwise equivalence of `.fastPath` and `.verifyFirst` for a single sequential, atomic step:
both return the same uniform `Option C.Nullifier` accept/reject outcome and the same next
`IhatRpState`, while `.fastPath` skips `sigBase` and `verifyRedeem` (changing `calledProofVerify`)
on a replayed nullifier. Assumes no concurrent interleaving (concurrent verifiers need an atomic
post-verify insert-if-absent to prevent TOCTOU double-spends) and hides distinct error codes and
timing (which otherwise act as an unauthenticated nullifier-membership oracle); `acceptsMeta`
(including `B.bodyHash req.body`) still runs before the `seen` lookup. -/
theorem ihatVerifyStep_fastPath_eq_verifyFirst (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (p : EndorsementPolicy C.PK C.Context) (req : HttpRequest Origin D) (params : SignatureParams)
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) (rp : IhatRpState C Origin D) :
    let rF := ihatVerifyStep S B pol orig p .fastPath req params rreq rp
    let rV := ihatVerifyStep S B pol orig p .verifyFirst req params rreq rp
    rF.1 = rV.1 ∧ rF.2.1 = rV.2.1 := by
  simp only [ihatVerifyStep]
  by_cases hmeta : (pol.withOrigin orig).acceptsMeta B.bodyHash req params = true
  · simp only [hmeta, ↓reduceIte]
    by_cases hseen : parseUnverifiedIhatNf rreq ∈ rp.seen
    · simp only [hseen, ↓reduceIte]
      cases hsb : sigBase req params with
      | none => exact ⟨rfl, rfl⟩
      | some sb =>
        dsimp only
        cases hv : S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
        | none => exact ⟨rfl, rfl⟩
        | some nf =>
          have hnf := verifyRedeem_eq_some_nf S _ rreq hv
          simp [hnf, hseen]
    · simp only [hseen, ↓reduceIte]
      cases hsb : sigBase req params with
      | none => exact ⟨rfl, rfl⟩
      | some sb =>
        dsimp only
        cases hv : S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
        | none => exact ⟨rfl, rfl⟩
        | some nf =>
          have hnf := verifyRedeem_eq_some_nf S _ rreq hv
          simp [hnf, hseen]
  · simp [hmeta]

/-- **Failed verification never pollutes the nullifier store (step level).** Under both
`.verifyFirst` and `.fastPath`, any rejected submission leaves both `seen` and `accepted`
unchanged. -/
theorem failedVerify_preserves_nullifiers (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (p : EndorsementPolicy C.PK C.Context) {order : VerifyOrder} (horder : order ≠ .polluting)
    (req : HttpRequest Origin D) (params : SignatureParams)
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) (rp : IhatRpState C Origin D)
    (hfail : (ihatVerifyStep S B pol orig p order req params rreq rp).1 = none) :
    (ihatVerifyStep S B pol orig p order req params rreq rp).2.1 = rp := by
  have hvf : ∀ (hf : (ihatVerifyStep S B pol orig p .verifyFirst req params rreq rp).1 = none),
      (ihatVerifyStep S B pol orig p .verifyFirst req params rreq rp).2.1 = rp := by
    intro hf
    simp only [ihatVerifyStep] at hf ⊢
    by_cases hmeta : (pol.withOrigin orig).acceptsMeta B.bodyHash req params = true
    · simp only [hmeta, ↓reduceIte] at hf ⊢
      cases hsb : sigBase req params with
      | none => rfl
      | some sb =>
        simp only [hsb] at hf ⊢
        cases hv : S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
        | none => rfl
        | some nf =>
          simp only [hv] at hf ⊢
          by_cases hseen : nf ∈ rp.seen <;> simp [hseen] at hf ⊢
    · simp [hmeta]
  cases order with
  | verifyFirst => exact hvf hfail
  | fastPath =>
    obtain ⟨h1, h2⟩ := ihatVerifyStep_fastPath_eq_verifyFirst S B pol orig p req params rreq rp
    exact h2.trans (hvf (h1.symm.trans hfail))
  | polluting => exact absurd rfl horder

/-- Integrity invariant of `IhatRpState` under non-polluting verification: `seen` is the exact
duplicate-free list of nullifiers of accepted requests, and every accepted entry passes `checkReq`
and `verifyRedeem`. -/
structure IhatRpState.Sound (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin) (p : EndorsementPolicy C.PK C.Context)
    (rp : IhatRpState C Origin D) : Prop where
  /-- The nullifier store contains precisely the nullifiers of accepted requests, in order. -/
  seen_eq : rp.seen = rp.accepted.map IhatAccepted.nf
  /-- No nullifier appears twice in `seen`. -/
  nodup_seen : rp.seen.Nodup
  /-- Every accepted entry passed `checkReq` and `verifyRedeem` with its recorded nullifier. -/
  all_verified : ∀ a ∈ rp.accepted,
    (pol.withOrigin orig).checkReq B.bodyHash a.req a.params = some a.sb ∧
      S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, a.sb)) a.rreq = some a.nf

/-- Non-polluting `ihatVerifyStep` preserves `IhatRpState.Sound`. -/
theorem ihatVerifyStep_sound (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin) (p : EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting) (req : HttpRequest Origin D)
    (params : SignatureParams) (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof)
    {rp : IhatRpState C Origin D} (hs : rp.Sound S B pol orig p) :
    (ihatVerifyStep S B pol orig p order req params rreq rp).2.1.Sound S B pol orig p := by
  have hvf : (ihatVerifyStep S B pol orig p .verifyFirst req params rreq rp).2.1.Sound
      S B pol orig p := by
    simp only [ihatVerifyStep]
    by_cases hmeta : (pol.withOrigin orig).acceptsMeta B.bodyHash req params = true
    · simp only [hmeta, ↓reduceIte]
      cases hsb : sigBase req params with
      | none => exact hs
      | some sb =>
        dsimp only
        cases hv : S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
        | none => exact hs
        | some nf =>
          dsimp only
          split_ifs with hseen
          · exact hs
          · refine ⟨congrArg (List.cons nf) hs.seen_eq,
              List.nodup_cons.mpr ⟨hseen, hs.nodup_seen⟩, fun a ha => ?_⟩
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨VerifyPolicy.checkReq_eq_some_iff.mpr ⟨hmeta, hsb⟩, hv⟩
            · exact hs.all_verified a ha
    · simpa [hmeta] using hs
  cases order with
  | verifyFirst => exact hvf
  | fastPath =>
    rw [(ihatVerifyStep_fastPath_eq_verifyFirst S B pol orig p req params rreq rp).2]
    exact hvf
  | polluting => exact absurd rfl horder

omit [DecidableEq Origin] [DecidableEq D] in
/-- Replaying the accepted entries of a `Sound` `IhatRpState` through `Endorsement.evidence` keeps
every single entry, so `redemptions.length = rp.accepted.length`. -/
private theorem replay_of_sound (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (orig : Origin) (p : EndorsementPolicy C.PK C.Context) :
    ∀ (acc : List (IhatAccepted C Origin D)),
      (acc.map IhatAccepted.nf).Nodup →
      (∀ a ∈ acc, S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, a.sb)) a.rreq =
        some a.nf) →
      let check : Endorsement.Verify (ihatTypes C) := fun r =>
        S.scheme.verifyRedeem
          ⟨p.anchorSet, p.issuanceContext, B.red orig, r.chal, p.presentationLimit⟩ r.req
      Endorsement.replay check
          (Endorsement.candidates B.toEndorsementBinding orig (acc.map fun a => (a.sb, a.rreq))) =
        ⟨acc.map fun a => ⟨a.rreq, B.challengeDigest a.sb⟩, acc.map IhatAccepted.nf⟩
  | [], _, _ => rfl
  | a :: acc, hnd, hall => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := replay_of_sound S B orig p acc hnd.2
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have ha := hall a List.mem_cons_self
    dsimp only at ih ⊢
    simp only [Endorsement.replay, Endorsement.candidates, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    have hchal : (B.toEndorsementBinding.bind (orig, a.sb)).2 = B.challengeDigest a.sb := rfl
    have ha' : S.scheme.verifyRedeem
        ⟨p.anchorSet, p.issuanceContext, B.red orig, B.challengeDigest a.sb, p.presentationLimit⟩
        a.rreq = some a.nf := ha
    simp [Endorsement.record, hchal, ha', hnd.1]

end VerifyStep

/-! ### Stateful `OracleGame` for Endorsement-signed HTTP requests -/

/-- Oracle queries in the MOLE-only Endorsement request-signing game: adaptive issuance against `N`
honest Anchors, and submission of signed HTTP requests to the verifying Relying Party. -/
inductive IhatReqQuery (C : IhatCarriers) (N : ℕ) (Origin D : Type) where
  /-- Request an Endorsement grant from one of the `N` honest Anchors. -/
  | issue (q : IHAT.OmufQuery (ihatTypes C) N)
  /-- Submit a signed (inner) HTTP request, its `SignatureParams`, and an `IhatRedeemRequest`. -/
  | submit (req : HttpRequest Origin D) (params : SignatureParams)
      (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof)

/-- Reply type of `IhatReqQuery`. -/
abbrev IhatReqQuery.Reply {C : IhatCarriers} {N : ℕ} {Origin D : Type} :
    IhatReqQuery C N Origin D → Type
  | .issue q => Endorsement.Issue C N q
  | .submit .. => Option C.Nullifier

/-- Challenger state of `ihatReqGame`. -/
structure IhatReqState (C : IhatCarriers) (N : ℕ) (Origin D : Type) where
  /-- Key pairs of the `N` honest Anchors. -/
  keys : Fin N → IHAT.KeyPair C.PK C.SK
  /-- Issuance-oracle log of successful grants. -/
  omuf : IHAT.OmufState (ihatTypes C) N
  /-- Verifying Relying Party's nullifier store and accepted-request log. -/
  rp : IhatRpState C Origin D

/-- Adversary in `ihatReqGame`. -/
abbrev IhatReqAdversary (C : IhatCarriers) (N : ℕ) (Origin D Out : Type) : Type :=
  (Fin N → C.PK) → ProbOracleComp (IhatReqQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D))
    Out

section ReqGame

variable {C : IhatCarriers} {N : ℕ} {Origin D : Type} [DecidableEq C.PK] [DecidableEq C.Nullifier]
  [DecidableEq Origin] [DecidableEq D]

/-- Oracle handler for `ihatReqGame`. -/
def ihatReqOracle (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (order : VerifyOrder) :
    (q : IhatReqQuery C N Origin D) → StateT (IhatReqState C N Origin D) ProbComp q.Reply
  | .issue q => fun st => do
    let z ← (IHAT.omufOracle S.scheme st.keys q).run st.omuf
    pure (z.1, { st with omuf := z.2 })
  | .submit req params rreq => fun st =>
    let p := policy fun k => (st.keys k).pk
    let res := ihatVerifyStep S B pol orig p order req params rreq st.rp
    pure (res.1, { st with rp := res.2.1 })

/-- **The MOLE-only Endorsement request-signing game** at fixed origin `orig` and
`pks`-determined policy `policy`, parameterized by `order : VerifyOrder` and `finish`. -/
def ihatReqGame {Out : Type} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (order : VerifyOrder)
    (finish : Out → IhatReqState C N Origin D → Bool) :
    OracleGame (IhatReqQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D))
      (IhatReqState C N Origin D) (Fin N → C.PK) Out where
  init := do
    let keys ← OracleComp.replicateFin N S.scheme.keyGen
    pure (fun k => (keys k).pk, ⟨keys, ⟨[]⟩, IhatRpState.empty C Origin D⟩)
  oracle := ihatReqOracle S B pol orig policy order
  finish := finish

/-- **Pre-verification nullifier fast-path equivalence.** In sequential, atomic execution, checking
the nullifier store before running `sigBase` and proof verification is distributionally identical to
verifying first, for every `finish` predicate and every adversary. Caveats: holds only for uniform
`Option C.Nullifier` replies (distinct replayed-nullifier vs. invalid-proof error codes, timing, or
`calledProofVerify` can distinguish the two and expose an unauthenticated nullifier-membership
oracle); assumes no concurrency (concurrent verifiers require an atomic post-verify
insert-if-absent to prevent TOCTOU double-spends); and `acceptsMeta` (including
`B.bodyHash req.body`) still executes before the `seen` lookup. -/
theorem fastPath_equiv {Out : Type} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (finish : Out → IhatReqState C N Origin D → Bool)
    (A : IhatReqAdversary C N Origin D Out) :
    ProbComp.eval ((ihatReqGame S B pol orig policy .fastPath finish).run A) =
      ProbComp.eval ((ihatReqGame S B pol orig policy .verifyFirst finish).run A) := by
  refine OracleGame.eval_run_eq_of_represent
    (ihatReqGame S B pol orig policy .fastPath finish)
    (ihatReqGame S B pol orig policy .verifyFirst finish) id ?_ ?_ (fun _ _ => rfl) A
  · simp [ihatReqGame, Prod.map_id, PMF.map_id]
  · intro q st
    cases q with
    | issue iq =>
      simp [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle, Prod.map_id, PMF.map_id]
    | submit req params rreq =>
      obtain ⟨h1, h2⟩ := ihatVerifyStep_fastPath_eq_verifyFirst S B pol orig
        (policy fun k => (st.keys k).pk) req params rreq st.rp
      simp only [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle, Prod.map_id, PMF.map_id,
        id_eq, h1, h2]

/-- Every reachable state of `ihatReqGame` under `.verifyFirst` or `.fastPath` satisfies
`IhatRpState.Sound`. -/
theorem ihatReqGame_sound {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (finish : Out → IhatReqState C N Origin D → Bool)
    (A : IhatReqAdversary C N Origin D Out) :
    ∀ z ∈ ((ihatReqGame S B pol orig policy order finish).law A).support,
      z.2.rp.Sound S B pol orig (policy fun k => (z.2.keys k).pk) := by
  refine OracleGame.forall_mem_support_law
    (ihatReqGame S B pol orig policy order finish)
    (fun st => st.rp.Sound S B pol orig (policy fun k => (st.keys k).pk)) ?_ ?_ A
  · intro ps hps
    simp only [ihatReqGame] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    exact ⟨rfl, List.nodup_nil, by simp [IhatRpState.empty]⟩
  · intro q st hs z hz
    cases q with
    | issue iq =>
      simp only [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle] at hz
      supp_cases hz with ⟨_, -, rfl⟩
      exact hs
    | submit req params rreq =>
      simp only [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz
      exact ihatVerifyStep_sound S B pol orig _ horder req params rreq hs

/-- **Failed verification never pollutes the nullifier store (probability `0`).** Under
`.verifyFirst` or `.fastPath`, the probability that `seen` diverges from the verified accepted
nullifiers (or contains any nullifier without a matching verified accepted request) is `0`. -/
theorem failedVerify_preserves_nullifiers_pr {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    Pr[(ihatReqGame S B pol orig policy order fun _ st =>
      decide (st.rp.seen ≠ st.rp.accepted.map IhatAccepted.nf ∨
        ∃ nf ∈ st.rp.seen, ∀ a ∈ st.rp.accepted, a.nf ≠ nf ∨
          S.scheme.verifyRedeem
            (B.toEndorsementBinding.params (policy fun k => (st.keys k).pk) (orig, a.sb))
            a.rreq ≠ some nf)).run A] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have hs := ihatReqGame_sound S B pol orig policy horder _ A z hz
  simp only [ihatReqGame, decide_eq_false_iff_not, not_or, not_not, not_exists, not_and,
    not_forall]
  refine ⟨hs.seen_eq, fun nf hnf => ?_⟩
  rw [hs.seen_eq] at hnf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hnf
  exact ⟨a, ha, rfl, (hs.all_verified a ha).2⟩

/-- **Single-use nullifier store (probability `0`).** Under `.verifyFirst` or `.fastPath`, the
probability that `ihatReqGame` accepts the same nullifier twice is `0`. -/
theorem moleOnly_ihat_single_use_pr {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    Pr[(ihatReqGame S B pol orig policy order fun _ st =>
      decide (¬st.rp.seen.Nodup)).run A] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have hs := ihatReqGame_sound S B pol orig policy horder _ A z hz
  simp [ihatReqGame, hs.nodup_seen]

/-! ### Reduction to `Endorsement.rateGame` (`S1` and `S2`) -/

/-- `Endorsement.grantTrace` packaged as an `OracleGame` over `Endorsement.Issue C N`. -/
private def ihatIssueGame (S : Endorsement.IhatScheme C) {R : Type}
    (finish : Endorsement.Attempts C R →
      (Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N → Bool) :
    OracleGame (Endorsement.Issue C N)
      ((Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N)
      (Fin N → C.PK) (Endorsement.Attempts C R) where
  init := do
    let keys ← OracleComp.replicateFin N S.scheme.keyGen
    pure (fun k => (keys k).pk, (keys, ⟨[]⟩))
  oracle q := fun st => do
    let z ← (IHAT.omufOracle S.scheme st.1 q).run st.2
    pure (z.1, (st.1, z.2))
  finish := finish

/-- Stateful reduction from `ihatReqGame` (under `.verifyFirst`) to `Endorsement.Issue C N`:
forwards `.issue` queries to the honest Anchors and evaluates `.submit` locally using the public
`verifyRedeem`, outputting the accepted `(sb, rreq)` pairs. -/
def ihatReqGrantRed {Out : Type} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) :
    Credential.Reduction
      (IhatReqQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D))
      (Endorsement.Issue C N)
      ((Fin N → C.PK) × IhatRpState C Origin D)
      (Fin N → C.PK) (Fin N → C.PK)
      Out (Endorsement.Attempts C (SignatureBase Origin D)) where
  init pks := pure (pks, (pks, IhatRpState.empty C Origin D))
  handler
    | .issue q => fun ρ => ProbOracleComp.query q >>= fun r => pure (r, ρ)
    | .submit req params rreq => fun ρ =>
      let res := ihatVerifyStep S B pol orig (policy ρ.1) .verifyFirst req params rreq ρ.2
      pure (res.1, (ρ.1, res.2.1))
  out _ ρ := ρ.2.accepted.map fun a => (a.sb, a.rreq)

/-- The `Endorsement.GrantAdversary` induced by an `IhatReqAdversary`. -/
def ihatReqGrantAdv {Out : Type} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (A : IhatReqAdversary C N Origin D Out) :
    Endorsement.GrantAdversary C N (SignatureBase Origin D) :=
  (ihatReqGrantRed S B pol orig policy).adv A

/-- `ihatReqGrantAdv` makes at most `q` issuance queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_ihatReqGrantAdv {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : IhatReqAdversary C N Origin D Out} {q : ℕ}
    (hA : ∀ pks, (A pks).IsQueryBounded q) (pks : Fin N → C.PK) :
    (ihatReqGrantAdv S B pol orig policy A pks).IsQueryBounded q := by
  have h := (ihatReqGrantRed S B pol orig policy).isQueryBounded_adv (k := 1)
    (fun qry ρ => by
      cases qry with
      | issue iq => exact (ProbOracleComp.IsQueryBounded.query iq).bind_pure
      | submit => exact OracleComp.IsCostBounded.pure _ 1) hA pks
  rwa [Nat.one_mul] at h

/-- The composed `IHAT-OMUF` adversary makes at most `q` issuance queries. -/
theorem isQueryBounded_ihatReqOneMore {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : IhatReqAdversary C N Origin D Out} {q : ℕ}
    (hA : ∀ pks, (A pks).IsQueryBounded q) (pks : Fin N → C.PK) :
    (Endorsement.oneMoreReduction S B.toEndorsementBinding orig policy
      (ihatReqGrantAdv S B pol orig policy A) pks).IsQueryBounded q :=
  Endorsement.oneMoreReduction_queries S B.toEndorsementBinding orig policy _
    (isQueryBounded_ihatReqGrantAdv S B pol orig policy hA) pks

/-- The single-Anchor EUF-CMA forger from `moleOnly_ihat_S1_discharge` /
`moleOnly_ihat_S2_discharge` makes at most `q` signing queries. -/
theorem isQueryBounded_ihatReqSingleKeyForger {Out : Type} [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig] (S : Endorsement.IhatScheme C)
    (ext : Endorsement.Extractor C) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (orig : Origin) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : IhatReqAdversary C N Origin D Out} {q : ℕ}
    (hA : ∀ pks, (A pks).IsQueryBounded q) (pk : C.PK) :
    (ihatOmufSingleKeyForger S.cfg N ext
      (Endorsement.oneMoreReduction S B.toEndorsementBinding orig policy
        (ihatReqGrantAdv S B pol orig policy A)) pk).IsQueryBounded q :=
  Endorsement.signing_queries S ext B.toEndorsementBinding orig policy _
    (isQueryBounded_ihatReqGrantAdv S B pol orig policy hA) pk

/-- One `ihatVerifyStep` adds at most one accepted entry. -/
private theorem ihatVerifyStep_accepted_length_le (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (p : EndorsementPolicy C.PK C.Context) (req : HttpRequest Origin D) (params : SignatureParams)
    (rreq : IhatRedeemRequest C.Nullifier C.RedeemProof) (rp : IhatRpState C Origin D) :
    (ihatVerifyStep S B pol orig p .verifyFirst req params rreq rp).2.1.accepted.length ≤
      rp.accepted.length + 1 := by
  simp only [ihatVerifyStep]
  by_cases hmeta : (pol.withOrigin orig).acceptsMeta B.bodyHash req params = true
  · simp only [hmeta, ↓reduceIte]
    cases sigBase req params with
    | none => exact Nat.le_succ _
    | some sb =>
      dsimp only
      cases S.scheme.verifyRedeem (B.toEndorsementBinding.params p (orig, sb)) rreq with
      | none => exact Nat.le_succ _
      | some nf =>
        dsimp only
        split_ifs
        · exact Nat.le_succ _
        · exact le_rfl
  · simp [hmeta]

/-- Every proof batch passed to `multiExtractFailExperiment` in `moleOnly_ihat_S1_discharge` /
`moleOnly_ihat_S2_discharge` has length at most `q` when `A` makes at most `q` queries. -/
theorem length_le_ihatReqRedeemExtract {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {A : IhatReqAdversary C N Origin D Out} {q : ℕ}
    (hA : ∀ pks, (A pks).IsQueryBounded q)
    {pairs : List (Endorsement.Statement C × C.RedeemProof)}
    (hp : pairs ∈ (ihatOmufRedeemExtractAdv S.cfg N
      (Endorsement.oneMoreReduction S B.toEndorsementBinding orig policy
        (ihatReqGrantAdv S B pol orig policy A))).eval.support) :
    pairs.length ≤ q := by
  refine Endorsement.redeemExtract_length_le S _ (fun tr htr => ?_) hp
  simp only [runIhatOmufTranscript, ProbOracleComp.run_simulateState, Endorsement.oneMoreReduction,
    ihatReqGrantAdv, Credential.Reduction.adv, ihatReqGrantRed,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    ProbOracleComp.runState_simulateState, ← bind_pure_comp, bind_assoc, pure_bind] at htr
  supp_cases htr with ⟨keys, -, w, hw, rfl⟩
  let pks : Fin N → C.PK := fun k => (keys k).1
  let R := ihatReqGrantRed (Out := Out) S B pol orig policy
  let Oiss : (q : IHAT.OmufQuery (ihatTypes C) N) →
      StateT (List (IhatIssueRecord C N)) ProbComp (Endorsement.Issue C N q) :=
    fun q log => ((ihatOmufSignHandler S.cfg N q).run log).run
      (fun sq => S.cfg.mint.sig.sign (keys sq.slot).2 sq.msg)
  let O : (qry : IhatReqQuery C N Origin D) →
      StateT (((Fin N → C.PK) × IhatRpState C Origin D) × List (IhatIssueRecord C N))
        ProbComp qry.Reply :=
    fun qry st => (((R.handler qry).run st.1).runState Oiss).run st.2 >>=
      fun x => pure (x.1.1, x.1.2, x.2)
  have hmeas := ProbOracleComp.measure_runState_le (hA pks) O
    (fun st => st.1.2.accepted.length) (fun qry st y hy => by
      change y ∈ (O qry st).eval.support at hy
      cases qry with
      | issue iq =>
        have hrun : (R.handler (.issue iq)).run st.1 =
            ProbOracleComp.query iq >>= fun r => pure (r, st.1) := rfl
        simp only [O, hrun, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
          pure_bind] at hy
        supp_cases hy with ⟨_, -, rfl⟩
        exact Nat.le_succ _
      | submit req params rreq =>
        have hrun : (R.handler (.submit req params rreq)).run st.1 =
            pure ((ihatVerifyStep S B pol orig (policy st.1.1) .verifyFirst req params rreq
              st.1.2).1, (st.1.1, (ihatVerifyStep S B pol orig (policy st.1.1) .verifyFirst req
              params rreq st.1.2).2.1)) := rfl
        simp only [O, hrun, ProbOracleComp.runState_pure, StateT.run_pure, pure_bind,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
        subst hy
        exact ihatVerifyStep_accepted_length_le S B pol orig (policy st.1.1) req params rreq st.1.2)
    ((pks, IhatRpState.empty C Origin D), [])
  have hlen : w.2.1.2.accepted.length ≤ q := by
    simpa [IhatRpState.empty] using hmeas w hw
  refine (Endorsement.evidence_length_le _ _ _ _).trans ?_
  simpa [Endorsement.candidates] using hlen

omit [DecidableEq Origin] [DecidableEq D] in
/-- Running `ihatIssueGame` matches `Endorsement.rateGame` on the same `GrantAdversary`. -/
private theorem eval_run_ihatIssueGame [DecidableEq C.Context] (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (bad : ℕ → ℕ → ℕ → Prop) (G : Endorsement.GrantAdversary C N (SignatureBase Origin D)) :
    ProbComp.eval ((ihatIssueGame S fun att st =>
      Endorsement.rateEvent S B.toEndorsementBinding orig policy bad
        ⟨fun k => (st.1 k).pk, att, st.2⟩).run G) =
      ProbComp.eval (Endorsement.rateGame S B.toEndorsementBinding orig policy G bad) := by
  simp only [OracleGame.run, ihatIssueGame, Endorsement.rateGame, Endorsement.grantTrace,
    ← bind_pure_comp, bind_assoc, pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun keys => ?_)
  let G₀ : OracleGame (Endorsement.Issue C N) (IHAT.OmufState (ihatTypes C) N) (Fin N → C.PK)
      (Endorsement.Attempts C (SignatureBase Origin D)) :=
    { init := pure (fun k => (keys k).pk, ⟨[]⟩)
      oracle := IHAT.omufOracle S.scheme keys
      finish := fun att om =>
        Endorsement.rateEvent S B.toEndorsementBinding orig policy bad
          ⟨fun k => (keys k).pk, att, om⟩ }
  let G₁ : OracleGame (Endorsement.Issue C N)
      ((Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N) (Fin N → C.PK)
      (Endorsement.Attempts C (SignatureBase Origin D)) :=
    { init := pure (fun k => (keys k).pk, (keys, ⟨[]⟩))
      oracle := fun q st => do
        let z ← (IHAT.omufOracle S.scheme st.1 q).run st.2
        pure (z.1, (st.1, z.2))
      finish := fun att st =>
        Endorsement.rateEvent S B.toEndorsementBinding orig policy bad
          ⟨fun k => (st.1 k).pk, att, st.2⟩ }
  have h := OracleGame.eval_run_eq_of_represent G₀ G₁ (fun om => (keys, om))
    (by simp [G₀, G₁, PMF.pure_map])
    (fun q om => by
      simp only [OracleGame.oracleLaw, G₀, G₁, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl)
    (fun _ _ => rfl) G
  simpa only [OracleGame.run, G₀, G₁, pure_bind, ProbComp.eval_bind] using h.symm

/-- Rate-violation `Finalize` predicate on `ihatReqGame`, testing `bad L grants accepted` for a
well-formed policy whose Anchor Set lies entirely in the `N` honest Anchors. -/
def ihatReqRateFinish [DecidableEq C.Context]
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (bad : ℕ → ℕ → ℕ → Bool) {Out : Type} (_ : Out) (st : IhatReqState C N Origin D) : Bool :=
  let pks := fun k => (st.keys k).pk
  let p := policy pks
  decide p.WellFormed && IHAT.allHonestAnchors pks p.anchorSet &&
    bad p.presentationLimit (st.omuf.budgetOn pks p.anchorSet p.issuanceContext)
      st.rp.accepted.length

/-- The rate game on `ihatReqGame` (under `.verifyFirst` or `.fastPath`) has the exact same outcome
distribution as `Endorsement.rateGame` against `ihatReqGrantAdv`. -/
theorem eval_ihatReqRateGame_eq [DecidableEq C.Context] {Out : Type}
    (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (orig : Origin) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting) (bad : ℕ → ℕ → ℕ → Bool)
    (A : IhatReqAdversary C N Origin D Out) :
    ProbComp.eval ((ihatReqGame S B pol orig policy order
        (ihatReqRateFinish policy bad)).run A) =
      ProbComp.eval (Endorsement.rateGame S B.toEndorsementBinding orig policy
        (ihatReqGrantAdv S B pol orig policy A) (fun l g a => bad l g a = true)) := by
  have hord : ProbComp.eval ((ihatReqGame S B pol orig policy order
      (ihatReqRateFinish policy bad)).run A) =
      ProbComp.eval ((ihatReqGame S B pol orig policy .verifyFirst
        (ihatReqRateFinish policy bad)).run A) := by
    cases order with
    | verifyFirst => rfl
    | fastPath => exact fastPath_equiv S B pol orig policy _ A
    | polluting => exact absurd rfl horder
  rw [hord, ← eval_run_ihatIssueGame, ihatReqGrantAdv, ← Credential.Reduction.run_game]
  let P := ihatIssueGame S (N := N) (R := SignatureBase Origin D) fun att st =>
    Endorsement.rateEvent S B.toEndorsementBinding orig policy (fun l g a => bad l g a = true)
      ⟨fun k => (st.1 k).pk, att, st.2⟩
  let R := ihatReqGrantRed (Out := Out) S B pol orig policy
  let rep : IhatReqState C N Origin D →
      ((Fin N → C.PK) × IhatRpState C Origin D) ×
        ((Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N) :=
    fun st => ((fun k => (st.keys k).pk, st.rp), (st.keys, st.omuf))
  have hlaw : ((ihatReqGame S B pol orig policy .verifyFirst
      (ihatReqRateFinish policy bad)).law A).map (Prod.map id rep) = (R.game P).law A := by
    refine OracleGame.law_map_of_represent _ _ rep ?_ ?_ A
    · simp only [ihatReqGame, Credential.Reduction.game, R, P, ihatReqGrantRed, ihatIssueGame,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.bind_bind, PMF.pure_bind]
      rfl
    · intro q st
      cases q with
      | issue iq =>
        have hrun : (R.handler (.issue iq)).run (rep st).1 =
            ProbOracleComp.query iq >>= fun r => pure (r, (rep st).1) := rfl
        have hP : (P.oracle iq).run (rep st).2 =
            ((IHAT.omufOracle S.scheme st.keys iq).run st.omuf >>= fun z =>
              pure (z.1, (st.keys, z.2))) := rfl
        simp only [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle, Credential.Reduction.game,
          hrun, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, hP, map_bind, map_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rfl
      | submit req params rreq =>
        have hrun : (R.handler (.submit req params rreq)).run (rep st).1 =
            pure ((ihatVerifyStep S B pol orig (policy fun k => (st.keys k).pk) .verifyFirst
              req params rreq st.rp).1,
              ((fun k => (st.keys k).pk), (ihatVerifyStep S B pol orig
                (policy fun k => (st.keys k).pk) .verifyFirst req params rreq st.rp).2.1)) := rfl
        simp only [OracleGame.oracleLaw, ihatReqGame, ihatReqOracle, Credential.Reduction.game,
          hrun, ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
  rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨o, st⟩ hz => ?_
  have hs := ihatReqGame_sound S B pol orig policy (by decide) _ A (o, st) hz
  have hrep := replay_of_sound S B orig (policy fun k => (st.keys k).pk) st.rp.accepted
    (hs.seen_eq ▸ hs.nodup_seen) (fun a ha => (hs.all_verified a ha).2)
  have hlen : (Endorsement.evidence S.scheme (policy fun k => (st.keys k).pk)
      (B.toEndorsementBinding.red orig)
      (Endorsement.candidates B.toEndorsementBinding orig
        (st.rp.accepted.map fun a => (a.sb, a.rreq)))).redemptions.length =
      st.rp.accepted.length :=
    (congrArg (fun l => l.accepted.length) hrep).trans (List.length_map _)
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Prod.map_apply, id_eq, ihatReqGame, ihatReqRateFinish,
    Credential.Reduction.game, ihatReqGrantRed, ihatIssueGame, rep, Endorsement.rateEvent,
    Bool.and_eq_true, decide_eq_true_eq, hlen, and_assoc]

/-- **MOLE-only Endorsement `S1` (zero-grant unforgeability).** Under `order ≠ .polluting`
(`.verifyFirst` or `.fastPath`), with zero grants issued for the target policy's Anchor Set and
issuance context, the probability that `ihatReqRateFinish` fires (requiring
`(policy pks).WellFormed`
and at least one accepted request-signed redemption at `orig`) is at most
`Endorsement.ihatOneMoreAdv`. (Fixed origin, single `pks`-determined policy, static honest
Anchors; a special case of `moleOnly_ihat_S2`, not per-presentation traceability for
`grants ≥ 1`.) -/
theorem moleOnly_ihat_S1 [DecidableEq C.Context] {Out : Type}
    (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (orig : Origin) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    Experiment.succProbability ((ihatReqGame S B pol orig policy order
        (ihatReqRateFinish policy fun _ g a => decide (g = 0 ∧ 0 < a))).run A) ≤
      Endorsement.ihatOneMoreAdv S (Endorsement.oneMoreReduction S B.toEndorsementBinding orig
        policy (ihatReqGrantAdv S B pol orig policy A)) := by
  unfold Experiment.succProbability
  rw [eval_ihatReqRateGame_eq S B pol orig policy horder _ A]
  exact Endorsement.rateGame_le S B.toEndorsementBinding orig policy _ _ fun _ _ _ h => by
    obtain ⟨rfl, ha⟩ := of_decide_eq_true h
    simpa using ha

/-- **MOLE-only Endorsement `S2` (bounded multishow).** Under `order ≠ .polluting` (`.verifyFirst`
or `.fastPath`), the probability that `ihatReqRateFinish` fires (requiring `(policy pks).WellFormed`
and accepted request-signed redemptions at `orig` exceeding `presentationLimit * grants`) is at most
`Endorsement.ihatOneMoreAdv`. (Fixed origin, single `pks`-determined policy, static honest
Anchors; `presentationLimit ≤ 65535` is enforced by `WellFormed`, while `verifyRedeem` checks
`S.cfg.maxShowsCap`.) -/
theorem moleOnly_ihat_S2 [DecidableEq C.Context] {Out : Type}
    (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (orig : Origin) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    Experiment.succProbability ((ihatReqGame S B pol orig policy order
        (ihatReqRateFinish policy fun l g a => decide (l * g < a))).run A) ≤
      Endorsement.ihatOneMoreAdv S (Endorsement.oneMoreReduction S B.toEndorsementBinding orig
        policy (ihatReqGrantAdv S B pol orig policy A)) := by
  unfold Experiment.succProbability
  rw [eval_ihatReqRateGame_eq S B pol orig policy horder _ A]
  exact Endorsement.rateGame_le S B.toEndorsementBinding orig policy _ _
    fun _ _ _ h => of_decide_eq_true h

/-- **Primitive discharge of `moleOnly_ihat_S1`** (for `order ≠ .polluting`, via
`Endorsement.ihatOneMoreAdv_le`) to `cslib-frontier`'s `N * eufCmaExperiment` (factor `N` over the
`N` static honest Anchors), `ihatTagCollisionExperiment`, `bindingExperiment`, and
`multiExtractFailExperiment`. Inherits `moleOnly_ihat_S1`'s fixed-origin, single-policy,
`WellFormed`-gated scope. `ihatOmufSingleKeyForger`, `ihatOmufTagCollider`, and `ihatOmufComBinder`
invoke the plain-model deterministic `ext` internally without a running-time bound; see
`isQueryBounded_ihatReqSingleKeyForger` (`≤ q`) and `length_le_ihatReqRedeemExtract` (`≤ q`). -/
theorem moleOnly_ihat_S1_discharge [DecidableEq C.Context] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig] [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] {Out : Type}
    (S : Endorsement.IhatScheme C) (ext : Endorsement.Extractor C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    let R := Endorsement.oneMoreReduction S B.toEndorsementBinding orig policy
      (ihatReqGrantAdv S B pol orig policy A)
    Experiment.succProbability ((ihatReqGame S B pol orig policy order
        (ihatReqRateFinish policy fun _ g a => decide (g = 0 ∧ 0 < a))).run A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment (ihatOmufSingleKeyForger S.cfg N ext R)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg (ihatOmufTagCollider S.cfg N ext R)) +
      Experiment.succProbability (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder S.cfg N (fun _ _ => none) ext R)) +
      Experiment.succProbability (multiExtractFailExperiment S.cfg.redeemSys ext
        (ihatOmufRedeemExtractAdv S.cfg N R)) :=
  (moleOnly_ihat_S1 S B pol orig policy horder A).trans (Endorsement.ihatOneMoreAdv_le S ext _)

/-- **Primitive discharge of `moleOnly_ihat_S2`** (for `order ≠ .polluting`, via
`Endorsement.ihatOneMoreAdv_le`) to `cslib-frontier`'s `N * eufCmaExperiment` (factor `N` over the
`N` static honest Anchors), `ihatTagCollisionExperiment`, `bindingExperiment`, and
`multiExtractFailExperiment`. Inherits `moleOnly_ihat_S2`'s fixed-origin, single-policy,
`WellFormed`-gated scope. `ihatOmufSingleKeyForger`, `ihatOmufTagCollider`, and `ihatOmufComBinder`
invoke the plain-model deterministic `ext` internally without a running-time bound; see
`isQueryBounded_ihatReqSingleKeyForger` (`≤ q`) and `length_le_ihatReqRedeemExtract` (`≤ q`). -/
theorem moleOnly_ihat_S2_discharge [DecidableEq C.Context] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig] [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] {Out : Type}
    (S : Endorsement.IhatScheme C) (ext : Endorsement.Extractor C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary C N Origin D Out) :
    let R := Endorsement.oneMoreReduction S B.toEndorsementBinding orig policy
      (ihatReqGrantAdv S B pol orig policy A)
    Experiment.succProbability ((ihatReqGame S B pol orig policy order
        (ihatReqRateFinish policy fun l g a => decide (l * g < a))).run A) ≤
      (N : ℝ≥0) * Experiment.succProbability
        (S.cfg.mint.sig.eufCmaExperiment (ihatOmufSingleKeyForger S.cfg N ext R)) +
      Experiment.succProbability
        (ihatTagCollisionExperiment S.cfg (ihatOmufTagCollider S.cfg N ext R)) +
      Experiment.succProbability (S.cfg.mint.com.toCommitmentScheme.bindingExperiment
        (ihatOmufComBinder S.cfg N (fun _ _ => none) ext R)) +
      Experiment.succProbability (multiExtractFailExperiment S.cfg.redeemSys ext
        (ihatOmufRedeemExtractAdv S.cfg N R)) :=
  (moleOnly_ihat_S2 S B pol orig policy horder A).trans (Endorsement.ihatOneMoreAdv_le S ext _)

/-! ### Wire-level wrapper (`R_wire`, header-carried or `;body`) -/

/-- Wire-level queries accepting either header-carried or `;body` CBOR-wrapped `WireRequest`s. -/
inductive IhatWireQuery (C : IhatCarriers) (N : ℕ) (Origin D : Type) where
  /-- Request an Endorsement grant from one of the `N` honest Anchors. -/
  | issue (q : IHAT.OmufQuery (ihatTypes C) N)
  /-- Submit a `WireRequest` and the signature label to extract via `extractAny`. -/
  | submitWire (label : String)
      (wire : WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof))

/-- Reply type of `IhatWireQuery`. -/
abbrev IhatWireQuery.Reply {C : IhatCarriers} {N : ℕ} {Origin D : Type} :
    IhatWireQuery C N Origin D → Type
  | .issue q => Endorsement.Issue C N q
  | .submitWire .. => Option C.Nullifier

/-- Stateless handler translating `IhatWireQuery` into `IhatReqQuery` via `extractAny`. -/
def ihatWireHandler
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ) :
    (q : IhatWireQuery C N Origin D) →
      ProbOracleComp (IhatReqQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) q.Reply
  | .issue q => ProbOracleComp.query (IhatReqQuery.issue q)
  | .submitWire label wire =>
    match extractAny codec bodyHash maxBodyBytes label wire with
    | none => pure none
    | some (req, params, rreq) => ProbOracleComp.query (IhatReqQuery.submit req params rreq)

/-- Translate a wire-level adversary into an `IhatReqAdversary`. -/
def ihatWireToReq {Out : Type}
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ)
    (A : (Fin N → C.PK) →
      ProbOracleComp (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) Out) :
    IhatReqAdversary C N Origin D Out :=
  fun pks => ProbOracleComp.simulate (ihatWireHandler codec bodyHash maxBodyBytes) (A pks)

omit [DecidableEq C.PK] [DecidableEq C.Nullifier] [DecidableEq Origin] in
/-- `ihatWireToReq` preserves the query budget `q`. -/
theorem isQueryBounded_ihatWireToReq {Out : Type}
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (bodyHash : OctetString → D) (maxBodyBytes : Option ℕ)
    {A : (Fin N → C.PK) →
      ProbOracleComp (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) Out}
    {q : ℕ} (hA : ∀ pks, (A pks).IsQueryBounded q) (pks : Fin N → C.PK) :
    (ihatWireToReq codec bodyHash maxBodyBytes A pks).IsQueryBounded q :=
  OracleGame.isQueryBounded_simulate (fun qry => by
    cases qry with
    | issue _ => exact ProbOracleComp.IsQueryBounded.query _
    | submitWire label wire =>
      simp only [ihatWireHandler]
      cases extractAny codec bodyHash maxBodyBytes label wire with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some _ => exact ProbOracleComp.IsQueryBounded.query _) hA pks

/-- Wire-level `ihatReqGame`, unwrapping each `WireRequest` via `extractAny`. -/
def ihatWireGame {Out : Type} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (order : VerifyOrder)
    (finish : Out → IhatReqState C N Origin D → Bool) :
    OracleGame (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D))
      (IhatReqState C N Origin D) (Fin N → C.PK) Out :=
  (ihatReqGame S B pol orig policy order finish).comap
    (ihatWireHandler codec B.bodyHash maxBodyBytes)

/-- **Wire-level fast-path equivalence** in `ihatWireGame` (header-carried and `;body` requests).
Holds under the same caveats as `fastPath_equiv`: sequential, atomic execution (concurrent
verifiers need an atomic post-verify insert-if-absent to prevent TOCTOU double-spends) and uniform
`Option C.Nullifier` replies (distinct error codes, timing, or `calledProofVerify` can distinguish
`.fastPath` from `.verifyFirst` and expose an unauthenticated nullifier-membership oracle). Both
`extractAny` (envelope decoding, wire-digest check, and `maxBodyBytes` check) and `acceptsMeta`
(including `B.bodyHash`) still run before the `seen` lookup. -/
theorem ihatWire_fastPath_equiv {Out : Type} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (finish : Out → IhatReqState C N Origin D → Bool)
    (A : (Fin N → C.PK) →
      ProbOracleComp (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) Out) :
    ProbComp.eval ((ihatWireGame S B codec maxBodyBytes pol orig policy .fastPath finish).run A) =
      ProbComp.eval
        ((ihatWireGame S B codec maxBodyBytes pol orig policy .verifyFirst finish).run A) := by
  simp only [ihatWireGame, OracleGame.eval_run_comap]
  exact fastPath_equiv S B pol orig policy finish (ihatWireToReq codec B.bodyHash maxBodyBytes A)

/-- **Wire-level `S1` (zero-grant unforgeability)** across header-carried and `;body` requests for
`order ≠ .polluting`, bounded by `Endorsement.ihatOneMoreAdv` on the `ihatWireToReq`-adapted
adversary (preserving query bound `q` via `isQueryBounded_ihatWireToReq`; `maxBodyBytes` is
enforced on both carriers by `extractAny`). Inherits `moleOnly_ihat_S1`'s scope. -/
theorem moleOnly_ihat_wire_S1 [DecidableEq C.Context] {Out : Type}
    (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : (Fin N → C.PK) →
      ProbOracleComp (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) Out) :
    Experiment.succProbability ((ihatWireGame S B codec maxBodyBytes pol orig policy order
        (ihatReqRateFinish policy fun _ g a => decide (g = 0 ∧ 0 < a))).run A) ≤
      Endorsement.ihatOneMoreAdv S (Endorsement.oneMoreReduction S B.toEndorsementBinding orig
        policy (ihatReqGrantAdv S B pol orig policy
          (ihatWireToReq codec B.bodyHash maxBodyBytes A))) := by
  unfold Experiment.succProbability ihatWireGame
  rw [OracleGame.eval_run_comap]
  exact moleOnly_ihat_S1 S B pol orig policy horder _

/-- **Wire-level `S2` (bounded multishow)** across header-carried and `;body` requests for
`order ≠ .polluting`, bounded by `Endorsement.ihatOneMoreAdv` on the `ihatWireToReq`-adapted
adversary (preserving query bound `q` via `isQueryBounded_ihatWireToReq`; `maxBodyBytes` is
enforced on both carriers by `extractAny`). Inherits `moleOnly_ihat_S2`'s scope. -/
theorem moleOnly_ihat_wire_S2 [DecidableEq C.Context] {Out : Type}
    (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : (Fin N → C.PK) →
      ProbOracleComp (IhatWireQuery.Reply (C := C) (N := N) (Origin := Origin) (D := D)) Out) :
    Experiment.succProbability ((ihatWireGame S B codec maxBodyBytes pol orig policy order
        (ihatReqRateFinish policy fun l g a => decide (l * g < a))).run A) ≤
      Endorsement.ihatOneMoreAdv S (Endorsement.oneMoreReduction S B.toEndorsementBinding orig
        policy (ihatReqGrantAdv S B pol orig policy
          (ihatWireToReq codec B.bodyHash maxBodyBytes A))) := by
  unfold Experiment.succProbability ihatWireGame
  rw [OracleGame.eval_run_comap]
  exact moleOnly_ihat_S2 S B pol orig policy horder _

end ReqGame

/-! ### Request binding and non-transplantability -/

/-- A fixed honest Endorsement-signed HTTP request to be protected against transplantation. -/
structure IhatReqTarget {C : IhatCarriers} {Origin D : Type} [DecidableEq C.PK]
    [DecidableEq Origin] [DecidableEq D] (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) where
  /-- Intended verifying Relying Party origin. -/
  orig : Origin
  /-- Intended (inner) HTTP request. -/
  req : HttpRequest Origin D
  /-- Intended RFC 9421 signature parameters. -/
  params : SignatureParams
  /-- Canonical signature base of `(req, params)`. -/
  sb : SignatureBase Origin D
  /-- The intended request passes the verifier's policy at `orig` and produces `sb`. -/
  reqOk : (pol.withOrigin orig).checkReq B.bodyHash req params = some sb
  /-- Endorsement policy under which the honest Client redeems. -/
  policy : EndorsementPolicy C.PK C.Context
  /-- Position of the issuing Anchor in `policy.anchorSet`. -/
  issuer : Fin policy.anchorSet.length
  /-- Private multishow index strictly below `policy.presentationLimit`. -/
  index : Fin policy.presentationLimit
  /-- Well-formedness of `policy`. -/
  valid : policy.WellFormed
  /-- `policy.presentationLimit` satisfies `S.cfg.maxShowsCap`. -/
  showCap : withinCap S.cfg.maxShowsCap policy.presentationLimit = true
  /-- `policy.anchorSet.length` satisfies `S.cfg.maxAnchorsCap`. -/
  anchorCap : withinCap S.cfg.maxAnchorsCap policy.anchorSet.length = true

/-- Project an `IhatReqTarget` to an `Endorsement.Target` over `SignatureBase Origin D`. -/
def IhatReqTarget.toTarget {C : IhatCarriers} {Origin D : Type} [DecidableEq C.PK]
    [DecidableEq Origin] [DecidableEq D] {S : Endorsement.IhatScheme C}
    {B : IhatReqBinding C Origin D} {pol : VerifyPolicy Origin}
    (T : IhatReqTarget S B pol) : Endorsement.Target S Origin (SignatureBase Origin D) :=
  ⟨(T.orig, T.sb), T.policy, T.issuer, T.index, T.valid, T.showCap, T.anchorCap⟩

/-- Candidate signed-request submission paired with the honest target's nullifier. -/
structure IhatReqSubmission (C : IhatCarriers) (Origin D : Type) where
  /-- Purported verifying Relying Party origin. -/
  orig : Origin
  /-- Purported (inner) HTTP request. -/
  req : HttpRequest Origin D
  /-- Purported RFC 9421 signature parameters. -/
  params : SignatureParams
  /-- Endorsement policy claimed for verification. -/
  policy : EndorsementPolicy C.PK C.Context
  /-- Candidate redemption proof paired with the target's nullifier. -/
  proof : C.RedeemProof

/-- Network adversary (with abortable, possibly malicious issuing Anchor) attempting to transplant
or maul an honest Endorsement-signed HTTP request under the same nullifier. -/
structure IhatReqBinder {C : IhatCarriers} {Origin D : Type} [DecidableEq C.PK]
    [DecidableEq Origin] [DecidableEq D] (S : Endorsement.IhatScheme C)
    {B : IhatReqBinding C Origin D} {pol : VerifyPolicy Origin}
    (T : IhatReqTarget S B pol) (σ : Type) where
  /-- Respond to the blinded issuance commitment with retained state and a verified signature, or
  `none` to abort issuance. -/
  issue : (c : C.Com) → ProbComp (σ × Option {s : C.Sig // S.cfg.mint.sig.verify
    (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
  /-- Produce a candidate `IhatReqSubmission` from the retained state and honest `(nf, pf)`. -/
  finish : σ → C.Nullifier → C.RedeemProof → ProbComp (IhatReqSubmission C Origin D)

section ReqBind

variable {C : IhatCarriers} {Origin D σ : Type} [DecidableEq C.PK] [DecidableEq Origin]
  [DecidableEq D]

/-- Convert an `IhatReqBinder` into an `Endorsement.Binder` over `SignatureBase Origin D`,
falling back to `T.sb` when the candidate request fails `checkReq` (in which case the HTTP
verifier rejects the submission). -/
def IhatReqBinder.toBinder {S : Endorsement.IhatScheme C} {B : IhatReqBinding C Origin D}
    {pol : VerifyPolicy Origin} {T : IhatReqTarget S B pol} (A : IhatReqBinder S T σ) :
    Endorsement.Binder S T.toTarget σ where
  issue := A.issue
  finish st nf pf := (fun sub =>
    ⟨(sub.orig, ((pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params).getD T.sb),
      sub.policy, sub.proof⟩) <$> A.finish st nf pf

/-- Real transcript of the Endorsement request-binding experiment, returning `none` if issuance
aborts. -/
def ihatReqBindTrace (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    ProbComp (Option (C.Nullifier × IhatReqSubmission C Origin D)) := do
  let z ← Endorsement.prepare S B.toEndorsementBinding T.toTarget A.toBinder
  match z.2 with
  | none => return none
  | some q =>
    let p := q.val
    let pf ← S.cfg.redeemSys.prove p.1 p.2
    return some (p.1.nf, ← A.finish z.1 p.1.nf pf)

/-- Projecting `ihatReqBindTrace` through `checkReq` yields `Endorsement.bindingTrace` for
`A.toBinder`. -/
private theorem map_ihatReqBindTrace (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    Option.map (fun t : C.Nullifier × IhatReqSubmission C Origin D =>
      (t.1, (⟨(t.2.orig,
          ((pol.withOrigin t.2.orig).checkReq B.bodyHash t.2.req t.2.params).getD T.sb),
        t.2.policy, t.2.proof⟩ : Endorsement.Submission C Origin (SignatureBase Origin D)))) <$>
      ihatReqBindTrace S B pol T A =
    Endorsement.bindingTrace S B.toEndorsementBinding T.toTarget A.toBinder false := by
  simp only [ihatReqBindTrace, Endorsement.bindingTrace, IhatReqBinder.toBinder,
    Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr fun ⟨st, q?⟩ => ?_
  cases q? with
  | none => simp
  | some q => simp

/-- Whether a completed request-binding trace is accepted by the verifier and satisfies `diff`. -/
def ihatReqBindWin (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin)
    (diff : IhatReqSubmission C Origin D → SignatureBase Origin D → Bool) :
    Option (C.Nullifier × IhatReqSubmission C Origin D) → Bool
  | none => false
  | some (nf, sub) =>
    match (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params with
    | none => false
    | some sb' =>
      decide sub.policy.WellFormed &&
        (S.scheme.verifyRedeem (B.toEndorsementBinding.params sub.policy (sub.orig, sb'))
          ⟨nf, sub.proof⟩).isSome &&
        diff sub sb'

/-- **The MOLE-only Endorsement request-binding experiment** for a mismatch predicate `diff`. -/
def ihatReqBindGame (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ)
    (diff : IhatReqSubmission C Origin D → SignatureBase Origin D → Bool) : Experiment :=
  ihatReqBindWin S B pol diff <$> ihatReqBindTrace S B pol T A

/-- Explicit `challengeDigest` collision finder on `SignatureBase` built from one run of `A`. -/
def ihatSigBaseCollFinder (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    ProbComp (SignatureBase Origin D × SignatureBase Origin D) :=
  (fun t? => match t? with
    | none => (T.sb, T.sb)
    | some (_, sub) =>
      match (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params with
      | none => (T.sb, T.sb)
      | some sb' => (T.sb, sb')) <$> ihatReqBindTrace S B pol T A

/-- Explicit `red` (`ctx_red`) collision finder on `Origin` built from one run of `A`. -/
def ihatOriginCollFinder (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    ProbComp (Origin × Origin) :=
  (fun t? => match t? with
    | none => (T.orig, T.orig)
    | some (_, sub) => (T.orig, sub.orig)) <$> ihatReqBindTrace S B pol T A

/-- Explicit `bodyHash` collision finder on `OctetString` built from one run of `A`. -/
def ihatBodyCollFinder (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    ProbComp (OctetString × OctetString) :=
  (fun t? => match t? with
    | none => ([], [])
    | some (_, sub) => (T.req.body, sub.req.body)) <$> ihatReqBindTrace S B pol T A

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- **Signature-base binding for MOLE-only Endorsements.** Any mismatch predicate forcing
`T.sb ≠ sb'` succeeds with probability at most `ihatMalleateAdv + digestCollAdv challengeDigest`.
(Fixed target, single show, same nullifier, stored-`pk` rule.) -/
theorem moleOnly_ihat_reqBind_of_sb_ne (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ)
    (diff : IhatReqSubmission C Origin D → SignatureBase Origin D → Bool)
    (hdiff : ∀ sub sb', (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params =
      some sb' → diff sub sb' = true → T.sb ≠ sb') :
    Experiment.succProbability (ihatReqBindGame S B pol T A diff) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) := by
  unfold ihatReqBindGame Endorsement.ihatMalleateAdv digestCollAdv collExperiment
    ihatSigBaseCollFinder
  rw [← map_ihatReqBindTrace, Functor.map_map, Functor.map_map]
  apply Endorsement.test_union
  rintro (_ | ⟨nf, sub⟩) hwin
  · cases hwin
  · simp only [ihatReqBindWin] at hwin
    cases hchk : (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params with
    | none => simp [hchk] at hwin
    | some sb' =>
      simp only [hchk, Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hwf, hvr⟩, hd⟩ := hwin
      have hne := hdiff sub sb' hchk hd
      by_cases hcd : B.challengeDigest T.sb = B.challengeDigest sb'
      · right
        simp [hchk, hne, hcd]
      · left
        have hbne : B.toEndorsementBinding.bind T.toTarget.intent ≠
            B.toEndorsementBinding.bind (sub.orig, sb') := fun he =>
          hcd (congrArg Prod.snd he)
        simp [Endorsement.changed, Endorsement.accepts, hchk, hwf, hvr, hbne]

/-- **Signature-base binding (`sb' ≠ sb`)**, bounded by
`ihatMalleateAdv + digestCollAdv B.challengeDigest`. Inherits `Endorsement.bindingTrace`'s
fixed-target, single-show, same-nullifier, stored-`pk` scope (with shared `pol` and
`pol.withOrigin` applied per origin). -/
theorem moleOnly_ihat_reqBind_sigBase (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability
        (ihatReqBindGame S B pol T A fun _ sb' => decide (T.sb ≠ sb')) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) :=
  moleOnly_ihat_reqBind_of_sb_ne S B pol T A _ fun _ _ _ h => of_decide_eq_true h

/-- **Origin binding via `@authority` (no truncated `ctx_red` collision term).** When
`pol.requireAuthority = true`, transplanting to a distinct `orig' ≠ orig` requires changing
`SignatureBase`, so it is bounded by `ihatMalleateAdv + digestCollAdv B.challengeDigest`. `Origin`
models a canonicalized `host[:port]` authority under a fixed `https` scheme (not separating
`http://` from `https://` or unnormalized `:443`). Inherits `Endorsement.bindingTrace`'s
fixed-target, single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_origin (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (hauth : pol.requireAuthority = true) (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    Experiment.succProbability
        (ihatReqBindGame S B pol T A fun sub _ => decide (T.orig ≠ sub.orig)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) := by
  refine moleOnly_ihat_reqBind_of_sb_ne S B pol T A _ fun sub sb' hchk hd heq => ?_
  subst heq
  have ho₀ := VerifyPolicy.origin_eq_of_checkReq (orig := T.orig) rfl T.reqOk
  have ho₁ := VerifyPolicy.origin_eq_of_checkReq (orig := sub.orig) rfl hchk
  have ha := VerifyPolicy.authority_mem_of_checkReq (by exact hauth) T.reqOk
  have hsb₀ := (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
  have hsb₁ := (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2
  exact of_decide_eq_true hd (ho₀.symm.trans ((origin_eq_of_sigBase_eq hsb₀ hsb₁ ha).trans ho₁))

/-- **Origin binding via `ctx_red` (without requiring `requireAuthority`).** Bounded by
`ihatMalleateAdv + digestCollAdv B.red` (note that a truncated 16-octet `ctx_red` gives roughly
64-bit birthday collision resistance). Inherits `Endorsement.bindingTrace`'s fixed-target,
single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_origin_ctxRed (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability
        (ihatReqBindGame S B pol T A fun sub _ => decide (T.orig ≠ sub.orig)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.red (ihatOriginCollFinder S B pol T A) := by
  unfold ihatReqBindGame Endorsement.ihatMalleateAdv digestCollAdv collExperiment
    ihatOriginCollFinder
  rw [← map_ihatReqBindTrace, Functor.map_map, Functor.map_map]
  apply Endorsement.test_union
  rintro (_ | ⟨nf, sub⟩) hwin
  · cases hwin
  · simp only [ihatReqBindWin] at hwin
    cases hchk : (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params with
    | none => simp [hchk] at hwin
    | some sb' =>
      simp only [hchk, Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hwf, hvr⟩, hne⟩ := hwin
      by_cases hr : B.red T.orig = B.red sub.orig
      · right; simp [hne, hr]
      · left
        have hbne : B.toEndorsementBinding.bind T.toTarget.intent ≠
            B.toEndorsementBinding.bind (sub.orig, sb') := fun he =>
          hr (congrArg Prod.fst he)
        simp [Endorsement.changed, Endorsement.accepts, hchk, hwf, hvr, hbne]

/-- **Covered-component binding.** Altering any component listed in `T.params.components` is
bounded by `ihatMalleateAdv + digestCollAdv B.challengeDigest`. Inherits
`Endorsement.bindingTrace`'s fixed-target, single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_covered (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub _ =>
        decide (¬AgreeOnCovered T.req sub.req T.params.components)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) := by
  refine moleOnly_ihat_reqBind_of_sb_ne S B pol T A _ fun sub sb' hchk hd heq => ?_
  subst heq
  have hsb₀ := (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
  have hsb₁ := (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2
  exact of_decide_eq_true hd (eq_params_and_agree_of_sigBase_eq hsb₀ hsb₁).2

/-- **Carrier-mode binding (header ↔ `;body` downgrade rejection).** Moving an honest proof
between header-carried and body-carried mode while flipping `params.carrier` is bounded by
`ihatMalleateAdv + digestCollAdv B.challengeDigest` (non-trivial when
`pol.expectedCarrier = none`, since `pol` gates both `T` and `sub`). Inherits
`Endorsement.bindingTrace`'s fixed-target, single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_carrier_bind (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub _ =>
        decide (T.params.carrier ≠ sub.params.carrier)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) := by
  refine moleOnly_ihat_reqBind_of_sb_ne S B pol T A _ fun sub sb' hchk hd => ?_
  exact sigBase_carrier_ne (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
    (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2 (of_decide_eq_true hd)

/-- General helper splitting a mismatch into `T.sb ≠ sb'` or a `bodyHash` collision. -/
private theorem ihat_reqBind_of_sb_or_body (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ)
    (diff : IhatReqSubmission C Origin D → SignatureBase Origin D → Bool)
    (hdiff : ∀ sub sb', (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params =
      some sb' → diff sub sb' = true →
      T.sb ≠ sb' ∨ (T.req.body ≠ sub.req.body ∧ B.bodyHash T.req.body = B.bodyHash sub.req.body)) :
    Experiment.succProbability (ihatReqBindGame S B pol T A diff) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) := by
  have hsplit : Experiment.succProbability (ihatReqBindGame S B pol T A diff) ≤
      Experiment.succProbability (ihatReqBindGame S B pol T A fun _ sb' => decide (T.sb ≠ sb')) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) := by
    unfold ihatReqBindGame digestCollAdv collExperiment ihatBodyCollFinder
    rw [Functor.map_map]
    apply Endorsement.test_union
    rintro (_ | ⟨nf, sub⟩) hwin
    · cases hwin
    · simp only [ihatReqBindWin] at hwin
      cases hchk : (pol.withOrigin sub.orig).checkReq B.bodyHash sub.req sub.params with
      | none => simp [hchk] at hwin
      | some sb' =>
        simp only [hchk, Bool.and_eq_true, decide_eq_true_eq] at hwin
        obtain ⟨⟨hwf, hvr⟩, hd⟩ := hwin
        rcases hdiff sub sb' hchk hd with hne | ⟨hbne, hbeq⟩
        · left; simp [ihatReqBindWin, hchk, hwf, hvr, hne]
        · right; simp [hbne, hbeq]
  exact hsplit.trans (add_le_add (moleOnly_ihat_reqBind_sigBase S B pol T A) le_rfl)

/-- **Body-tampering resistance for MOLE-only Endorsements (`requireContentDigest`).** When
`pol.requireContentDigest = true`, swapping the HTTP body is bounded by
`ihatMalleateAdv + digestCollAdv B.challengeDigest + digestCollAdv B.bodyHash`, even if uncovered
headers are permitted. Note that `requireContentDigest = true` rejects bodyless `;body` requests;
see `moleOnly_ihat_reqBind_body_strict` for `requireStrictBodyBound = true`. Inherits
`Endorsement.bindingTrace`'s fixed-target, single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_body (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (hcd : pol.requireContentDigest = true) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub _ =>
        decide (T.req.body ≠ sub.req.body)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) := by
  refine ihat_reqBind_of_sb_or_body S B pol T A _ fun sub sb' hchk hd => ?_
  by_cases hsb : T.sb = sb'
  · subst hsb
    right
    refine ⟨of_decide_eq_true hd, bodyHash_eq_of_sigBase_eq
      (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
      (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2
      (VerifyPolicy.contentDigest_mem_of_checkReq (by exact hcd) T.reqOk)
      (VerifyPolicy.contentDigestOk_of_checkReq T.reqOk)
      (VerifyPolicy.contentDigestOk_of_checkReq hchk)⟩
  · exact .inl hsb

/-- **Body-tampering resistance for MOLE-only Endorsements (`requireStrictBodyBound`).** When
`pol.requireStrictBodyBound = true`, swapping the HTTP body (including attaching a body to a
bodyless `;body` request with `content-digest` omitted, while permitting uncovered headers) is
bounded by `ihatMalleateAdv + digestCollAdv B.challengeDigest + digestCollAdv B.bodyHash`. Inherits
`Endorsement.bindingTrace`'s fixed-target, single-show, same-nullifier, stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_body_strict (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (hsbb : pol.requireStrictBodyBound = true) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub _ =>
        decide (T.req.body ≠ sub.req.body)) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) := by
  refine ihat_reqBind_of_sb_or_body S B pol T A _ fun sub sb' hchk hd => ?_
  by_cases hsb : T.sb = sb'
  · subst hsb
    rcases body_eq_or_coll_of_sigBase_eq
        (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
        (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2
        (VerifyPolicy.strictBodyBound_of_checkReq (by exact hsbb) T.reqOk)
        (VerifyPolicy.strictBodyBound_of_checkReq (by exact hsbb) hchk) with heq | hcol
    · exact absurd heq (of_decide_eq_true hd)
    · exact .inr hcol
  · exact .inl hsb

/-- **MOLE-only Endorsement request binding (full request, origin, and signature base).** When
`pol.requireFullCoverage = true`, getting any distinct request `req' ≠ req`, distinct origin
`orig' ≠ orig`, or distinct signature base `sb' ≠ sb` accepted under the honest target's nullifier
succeeds with probability at most
`ihatMalleateAdv + digestCollAdv B.challengeDigest + digestCollAdv B.bodyHash`. Does not treat
`sub.policy ≠ T.policy` or `sub.proof ≠ pf` alone as a win. (Fixed target, single show, same
nullifier, stored-`pk` rule; `Origin` is canonicalized `host[:port]` under fixed `https`.) -/
theorem moleOnly_ihat_reqBind (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub sb' =>
        decide (T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb')) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) := by
  refine ihat_reqBind_of_sb_or_body S B pol T A _ fun sub sb' hchk hd => ?_
  by_cases hsb : T.sb = sb'
  · subst hsb
    have hfc₀ := VerifyPolicy.fullyCovered_of_checkReq (by exact hfc) T.reqOk
    have hfc₁ := VerifyPolicy.fullyCovered_of_checkReq (by exact hfc) hchk
    rcases eq_or_body_coll_of_sigBase_eq (VerifyPolicy.checkReq_eq_some_iff.mp T.reqOk).2
        (VerifyPolicy.checkReq_eq_some_iff.mp hchk).2 hfc₀ hfc₁ with hreq | hcol
    · exfalso
      have ho₀ := VerifyPolicy.origin_eq_of_checkReq (orig := T.orig) rfl T.reqOk
      have ho₁ := VerifyPolicy.origin_eq_of_checkReq (orig := sub.orig) rfl hchk
      have horig : T.orig = sub.orig :=
        ho₀.symm.trans ((congrArg HttpRequest.origin hreq).trans ho₁)
      rcases of_decide_eq_true hd with h | h | h
      · exact h hreq
      · exact h horig
      · exact h rfl
    · exact .inr hcol
  · exact .inl hsb

/-- When `pol.requireFullCoverage = true` and `B.bodyHash` is injective (vacuous for any finite `D`
such as `Octets 32`, since `OctetString` is infinite), `moleOnly_ihat_reqBind` simplifies to
`ihatMalleateAdv + digestCollAdv B.challengeDigest`. -/
theorem moleOnly_ihat_reqBind_of_bodyHash_inj (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (hbody : Function.Injective B.bodyHash)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    (T : IhatReqTarget S B pol) (A : IhatReqBinder S T σ) :
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub sb' =>
        decide (T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb')) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) := by
  simpa only [digestCollAdv_eq_zero_of_injective hbody, add_zero] using
    moleOnly_ihat_reqBind S B pol hfc T A

/-- **Primitive discharge of `moleOnly_ihat_reqBind`** for an `Endorsement.IhatPrivScheme` and
`pol.requireFullCoverage = true`, chaining `Endorsement.malleability_discharge` and
`HashCR.digestCollAdv_eq_collisionExperiment`. The 7 RHS terms are `cslib-frontier`'s
`simExtractFailExperiment` (1 query), `PRF.advantage` (1 query), and **two** `collisionExperiment`
terms (for `hChal` and `hBody`, at a single fixed shared `d : Param` via `toConstFinder`, with
`valid := fun _ _ _ => true`, non-dependent `Digest`, and globally injective `HashCR.encode`, so
`formatRfc9421` cannot be wrapped directly), together with `MoleSpec.Endorsement`'s `uniformTarget`,
`targetHideCost` (wrapping `Commitment.Scheme.hidingExperiment`), and plain-model `zkAdv`
(1 query). `targetHider`, `targetPRF`, and `uniformReduction` invoke `simProve` and the plain-model
`ext` internally (no running-time bound). Inherits `Endorsement.bindingTrace`'s fixed-target,
single-show, same-nullifier, stored-`pk` scope; see `isQueryBounded_ihatBind_{extract,zk,prf}`. -/
theorem moleOnly_ihat_reqBind_discharge {Param : Type} [DecidableEq C.Nullifier]
    [Fintype C.NfKey] [Nonempty C.NfKey] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)] [Fintype C.Context]
    (S : Endorsement.IhatPrivScheme C) (ext : Endorsement.Extractor C)
    (red : Origin → C.Context)
    (hChal : HashCR Param (SignatureBase Origin D) C.Challenge)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    (T : IhatReqTarget S.toIhatScheme (IhatReqBinding.ofHashCR red hChal hBody d) pol)
    (A : IhatReqBinder S.toIhatScheme T σ) :
    let B := IhatReqBinding.ofHashCR red hChal hBody d
    let H := B.toEndorsementBinding
    let I := Endorsement.preimageReduction S.toIhatScheme H T.toTarget A.toBinder ext
    Experiment.succProbability (ihatReqBindGame S.toIhatScheme B pol T A fun sub sb' =>
        decide (T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb')) ≤
      (Experiment.succProbability (simExtractFailExperiment S.cfg.redeemSys ext
          (Endorsement.extractReduction S.toIhatScheme H T.toTarget A.toBinder)) +
        (Experiment.succProbability (Endorsement.uniformTarget S
            (Endorsement.uniformReduction S I)) +
          (Endorsement.targetHideCost S H T.toTarget I +
            PRF.advantage (Endorsement.deriveAt S.toIhatScheme)
              (Endorsement.targetPRF S H T.toTarget I))) +
        Endorsement.zkAdv S.toIhatScheme
          (Endorsement.bindingZK S.toIhatScheme H T.toTarget A.toBinder)) +
      Experiment.succProbability (collisionExperiment (Digest := fun _ => C.Challenge)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (ihatSigBaseCollFinder S.toIhatScheme B pol T A)) n d) +
      Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (ihatBodyCollFinder S.toIhatScheme B pol T A)) n d) := by
  dsimp only
  have hbase := moleOnly_ihat_reqBind S.toIhatScheme
    (IhatReqBinding.ofHashCR red hChal hBody d) pol hfc T A
  have hmal := Endorsement.malleability_discharge S
    (IhatReqBinding.ofHashCR red hChal hBody d).toEndorsementBinding T.toTarget A.toBinder ext
  rw [show (IhatReqBinding.ofHashCR red hChal hBody d).challengeDigest = hChal.eval d from rfl,
    show (IhatReqBinding.ofHashCR red hChal hBody d).bodyHash = hBody.eval d from rfl,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  exact hbase.trans (add_le_add (add_le_add hmal le_rfl) le_rfl)

/-- **Setup-parameterized (keyed) `moleOnly_ihat_reqBind_sigBase` (`sigBase`-only).** Averaging over
a public hash parameter `d ← setup n` (given to `A n d`, with `T` indexed by `d` rather than `n`)
bounds `sb ≠ sb'` only (omitting `req`, `orig`, and `body`) by the undischarged
`Endorsement.changed` probability plus `Cslib.Crypto.collisionGameFor` on `hChal` (keeping
`bodyHash` unkeyed; `valid := fun _ _ _ => true`, non-dependent `Digest := fun _ => C.Challenge`,
globally injective `hChal.encode`; does not target `collisionGame`). For fixed finite
`C.Challenge`, asymptotic `CollisionResistantFor` is false, so this is meaningful only as a
concrete single-`n` bound. -/
theorem moleOnly_ihat_reqBind_keyed {Param : Type} (S : Endorsement.IhatScheme C)
    (red : Origin → C.Context) (hChal : HashCR Param (SignatureBase Origin D) C.Challenge)
    (bodyHash : OctetString → D) (setup : ℕ → PMF Param) (pol : VerifyPolicy Origin)
    (T : ∀ d, IhatReqTarget S ⟨red, hChal.eval d, bodyHash⟩ pol)
    (A : ∀ _ : ℕ, ∀ d, IhatReqBinder S (T d) σ) (n : ℕ) :
    Game.succProbability (Game.withSetup (setup n) fun d =>
        ihatReqBindGame S ⟨red, hChal.eval d, bodyHash⟩ pol (T d) (A n d)
          fun _ sb' => decide ((T d).sb ≠ sb')) ≤
      Game.succProbability (Game.withSetup (setup n) fun d =>
        Endorsement.changed S (IhatReqBinding.toEndorsementBinding ⟨red, hChal.eval d, bodyHash⟩)
          (T d).toTarget <$>
          Endorsement.bindingTrace S
            (IhatReqBinding.toEndorsementBinding ⟨red, hChal.eval d, bodyHash⟩)
            (T d).toTarget (A n d).toBinder false) +
      Game.succProbability (collisionGameFor (Digest := fun _ => C.Challenge) setup hChal.evalBits
        (fun _ _ _ => true)
        (hChal.toFinder fun m d =>
          ihatSigBaseCollFinder S ⟨red, hChal.eval d, bodyHash⟩ pol (T d) (A m d)) n) := by
  rw [← hChal.keyedCollAdv_eq_collisionGameFor]
  have hle : (Game.withSetup (setup n) fun d =>
        ihatReqBindGame S ⟨red, hChal.eval d, bodyHash⟩ pol (T d) (A n d)
          fun _ sb' => decide ((T d).sb ≠ sb')) true ≤
      (Game.withSetup (setup n) fun d =>
        Endorsement.changed S (IhatReqBinding.toEndorsementBinding ⟨red, hChal.eval d, bodyHash⟩)
          (T d).toTarget <$>
          Endorsement.bindingTrace S
            (IhatReqBinding.toEndorsementBinding ⟨red, hChal.eval d, bodyHash⟩)
            (T d).toTarget (A n d).toBinder false) true +
      (Game.withSetup (setup n) fun d =>
        collExperiment (hChal.eval d)
          (ihatSigBaseCollFinder S ⟨red, hChal.eval d, bodyHash⟩ pol (T d) (A n d))) true := by
    simp only [Game.withSetup, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hd := moleOnly_ihat_reqBind_sigBase S ⟨red, hChal.eval d, bodyHash⟩ pol (T d) (A n d)
    have hde : ((Experiment.succProbability _ : ℝ≥0) : ENNReal) ≤ _ :=
      ENNReal.coe_le_coe.mpr hd
    simpa only [Experiment.succProbability, Game.succProbability, Endorsement.ihatMalleateAdv,
      digestCollAdv, ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hde
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle
  rwa [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hnn

omit [DecidableEq C.Context] [DecidableEq C.Challenge] in
/-- The simulation-extractability reduction of `moleOnly_ihat_reqBind_discharge` makes at most `1`
simulator query. -/
theorem isQueryBounded_ihatBind_extract (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    (Endorsement.extractReduction S B.toEndorsementBinding T.toTarget A.toBinder).IsQueryBounded
      1 :=
  Endorsement.extractReduction_queries _ _ _ _

/-- The zero-knowledge reduction of `moleOnly_ihat_reqBind_discharge` makes at most `1` proving
query. -/
theorem isQueryBounded_ihatBind_zk (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (A : IhatReqBinder S T σ) :
    (Endorsement.bindingZK S B.toEndorsementBinding T.toTarget A.toBinder).IsQueryBounded 1 :=
  Endorsement.bindingZK_queries _ _ _ _

omit [DecidableEq C.Context] [DecidableEq C.Challenge] in
/-- The PRF reduction of `moleOnly_ihat_reqBind_discharge` makes at most `1` query to `deriveAt`. -/
theorem isQueryBounded_ihatBind_prf [DecidableEq C.Nullifier] [Fintype C.NfKey] [Nonempty C.NfKey]
    (S : Endorsement.IhatPrivScheme C) (ext : Endorsement.Extractor C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (T : IhatReqTarget S.toIhatScheme B pol) (A : IhatReqBinder S.toIhatScheme T σ) :
    (Endorsement.targetPRF S B.toEndorsementBinding T.toTarget
      (Endorsement.preimageReduction S.toIhatScheme B.toEndorsementBinding T.toTarget
        A.toBinder ext)).IsQueryBounded 1 :=
  Endorsement.targetPRF_queries _ _ _ _

/-- A wire-level candidate submission: target origin, signature label, `WireRequest`, and policy. -/
structure IhatWireSubmission (C : IhatCarriers) (Origin D : Type) where
  /-- Purported verifying Relying Party origin. -/
  orig : Origin
  /-- Signature label to extract from `wire`. -/
  label : String
  /-- Candidate `WireRequest` (header-carried or `;body`). -/
  wire : WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof)
  /-- Endorsement policy claimed for verification. -/
  policy : EndorsementPolicy C.PK C.Context

/-- Lift a wire-level adversary (receiving the wrapped honest `WireRequest` and returning an
`IhatWireSubmission`) to an `IhatReqBinder`. Requires `hwrap : canWrapByCarrier B.bodyHash T.req
T.params = true` so the honest `(nf, pf)` is always wrapped and delivered (never silently withheld
as `none`). If `extractAny` rejects the candidate (including `maxBodyBytes` on either carrier) or
its nullifier differs from the honest `nf`, the adapter returns the trivial target submission (which
never wins any irreflexive mismatch predicate). -/
def ihatWireBinder [DecidableEq C.Nullifier] {S : Endorsement.IhatScheme C}
    {B : IhatReqBinding C Origin D} {pol : VerifyPolicy Origin} (T : IhatReqTarget S B pol)
    (hwrap : canWrapByCarrier B.bodyHash T.req T.params = true)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (label : String)
    (issue : (c : C.Com) → ProbComp (σ × Option {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true}))
    (finishWire : σ → WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof) →
      ProbComp (IhatWireSubmission C Origin D)) :
    IhatReqBinder S T σ where
  issue := issue
  finish st nf pf := do
    let hw : (wrapByCarrier codec B.bodyHash T.req label T.params ⟨nf, pf⟩).isSome = true :=
      (isSome_wrapByCarrier codec B.bodyHash T.req label T.params ⟨nf, pf⟩).trans hwrap
    let wsub ← finishWire st ((wrapByCarrier codec B.bodyHash T.req label T.params ⟨nf, pf⟩).get hw)
    match extractAny codec B.bodyHash maxBodyBytes wsub.label wsub.wire with
    | some (req', params', rreq') =>
      if rreq'.nf = nf then pure ⟨wsub.orig, req', params', wsub.policy, rreq'.proof⟩
      else pure ⟨T.orig, T.req, T.params, T.policy, pf⟩
    | none => pure ⟨T.orig, T.req, T.params, T.policy, pf⟩

/-- **Wire-level MOLE-only Endorsement request binding** (including cross-carrier downgrade
attempts between header-carried and `;body` envelopes). Assuming `pol.requireFullCoverage = true`
and `canWrapByCarrier B.bodyHash T.req T.params = true`, winning is bounded by
`ihatMalleateAdv + digestCollAdv B.challengeDigest + digestCollAdv B.bodyHash` on the adapted
`ihatWireBinder`. Binds only the extracted inner request `R_inner`, `orig`, and `sb` — not `label`,
sibling signatures, outer wire `Content-Digest`, `policy`, or `proof` (`label` and `orig` are
out-of-band). Inherits `Endorsement.bindingTrace`'s fixed-target, single-show, same-nullifier,
stored-`pk` scope. -/
theorem moleOnly_ihat_reqBind_wire [DecidableEq C.Nullifier] (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (T : IhatReqTarget S B pol)
    (hwrap : canWrapByCarrier B.bodyHash T.req T.params = true)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (maxBodyBytes : Option ℕ) (label : String)
    (issue : (c : C.Com) → ProbComp (σ × Option {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true}))
    (finishWire : σ → WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof) →
      ProbComp (IhatWireSubmission C Origin D)) :
    let A := ihatWireBinder T hwrap codec maxBodyBytes label issue finishWire
    Experiment.succProbability (ihatReqBindGame S B pol T A fun sub sb' =>
        decide (T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb')) ≤
      Endorsement.ihatMalleateAdv S B.toEndorsementBinding T.toTarget A.toBinder +
        digestCollAdv B.challengeDigest (ihatSigBaseCollFinder S B pol T A) +
        digestCollAdv B.bodyHash (ihatBodyCollFinder S B pol T A) :=
  moleOnly_ihat_reqBind S B pol hfc T _

end ReqBind

/-! ### Unlinkability of Endorsement-signed HTTP requests -/

section Unlinkability

variable {C : IhatCarriers} [DecidableEq C.PK] [Fintype C.NfKey] [Nonempty C.NfKey]
  {Origin D σ : Type} {u v : ℕ}

/-- Build an `Endorsement.MultiChallenge` for `v ≥ 2` request-signed redemptions at the same
origin, deriving `Schedule.fresh` directly from pairwise distinct `showIndex` values on the reuse
side (`false`) and pairwise distinct token slots on the independent side (`true`). -/
def mkMultiShowChallenge (S : Endorsement.IhatPrivScheme C) (B : IhatReqBinding C Origin D)
    (P : Endorsement.Plan S.toIhatScheme B.toEndorsementBinding u v)
    (hmult : 2 ≤ v) (hsameOrig : ∀ i j, (P.intent i).1 = (P.intent j).1)
    (hsameGrant : ∀ i j, P.slot false i = P.slot false j)
    (hdistinctIdx : Function.Injective (P.index false))
    (hdiffGrant : Function.Injective (P.slot true)) :
    Endorsement.MultiChallenge S B.toEndorsementBinding u v where
  plan := P.toSchedule fun b i j h => by
    cases b with
    | false => exact hdistinctIdx (congrArg (fun t => t.2.2) h)
    | true => exact hdiffGrant (congrArg Prod.fst h)
  multiple := hmult
  sameModerator := hsameOrig
  sameGrant := hsameGrant
  different := hdiffGrant

/-- Build an `Endorsement.CrossChallenge` for two request-signed redemptions across distinct
origins with separated `ctx_red`, deriving `Schedule.fresh` directly from `B.red` separation
(even when both presentations use the exact same `showIndex`, such as `0`). -/
def mkCrossOriginChallenge (S : Endorsement.IhatPrivScheme C) (B : IhatReqBinding C Origin D)
    (P : Endorsement.Plan S.toIhatScheme B.toEndorsementBinding u 2)
    (hsep : B.red (P.intent 0).1 ≠ B.red (P.intent 1).1)
    (hsame : P.slot false 0 = P.slot false 1)
    (hdiff : P.slot true 0 ≠ P.slot true 1) :
    Endorsement.CrossChallenge S B.toEndorsementBinding u where
  plan := P.toSchedule fun b i j h => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg (fun t => t.2.1) h) hsep
    · exact absurd (congrArg (fun t => t.2.1) h).symm hsep
    · rfl
  distinct := fun heq => hsep (congrArg B.red heq)
  same := hsame
  different := hdiff

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- **MOLE-only Endorsement request-signing unlinkability (general schedule).** For any admissible
static batch of request-signed redemptions (with public `(origin, SignatureBase)` shared across
both worlds, stored-`pk`, and all-or-nothing issuance abort), distinguishing the two schedules is
bounded by `2 * ihatSimAdv`. -/
theorem moleOnly_ihat_unlink (S : Endorsement.IhatPrivScheme C) (B : IhatReqBinding C Origin D)
    (P : Endorsement.Schedule S.toIhatScheme B.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View C v σ → Experiment) :
    Endorsement.unlinkAdv S P A E ≤ 2 * Endorsement.ihatSimAdv S P A E :=
  Endorsement.unlinkability S P A E

/-- **Grant-to-request unlinkability (`P_GRANT`).** Single-presentation (`v = 1`) specialization
of `moleOnly_ihat_unlink`, bounded by `2 * ihatSimAdv` (static batch, all-or-nothing abort,
stored-`pk`, public `(origin, SignatureBase)` shared across both worlds). -/
theorem moleOnly_ihat_unlink_grant (S : Endorsement.IhatPrivScheme C)
    (B : IhatReqBinding C Origin D)
    (P : Endorsement.Schedule S.toIhatScheme B.toEndorsementBinding u 1)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View C 1 σ → Experiment) :
    Endorsement.unlinkAdv S P A E ≤ 2 * Endorsement.ihatSimAdv S P A E :=
  Endorsement.P_GRANT S P A E

/-- **Same-origin multishow unlinkability (`P_MULTI`).** `v ≥ 2` HTTP requests (distinct or equal
`SignatureBase`s) signed with distinct `showIndex` values under one Endorsement at one origin are
unlinkable from requests signed under independent Endorsements, up to `2 * ihatSimAdv` (static
batch, all-or-nothing abort, stored-`pk`, public `P.intent` shared across both worlds). -/
theorem moleOnly_ihat_unlink_multishow (S : Endorsement.IhatPrivScheme C)
    (B : IhatReqBinding C Origin D)
    (P : Endorsement.Plan S.toIhatScheme B.toEndorsementBinding u v)
    (hmult : 2 ≤ v) (hsameOrig : ∀ i j, (P.intent i).1 = (P.intent j).1)
    (hsameGrant : ∀ i j, P.slot false i = P.slot false j)
    (hdistinctIdx : Function.Injective (P.index false))
    (hdiffGrant : Function.Injective (P.slot true))
    (A : Endorsement.PlanIssuers P σ) (E : Endorsement.View C v σ → Experiment) :
    let Q := mkMultiShowChallenge S B P hmult hsameOrig hsameGrant hdistinctIdx hdiffGrant
    Endorsement.unlinkAdv S Q.plan A E ≤ 2 * Endorsement.ihatSimAdv S Q.plan A E := by
  intro Q
  exact Endorsement.P_MULTI S Q A E

/-- **Cross-origin unlinkability (`P_CROSS`).** Requests signed across two origins with separated
`ctx_red` (`B.red orig₀ ≠ B.red orig₁`) are unlinkable from requests signed under independent
Endorsements (even with equal `showIndex`), up to `2 * ihatSimAdv` (static batch, all-or-nothing
abort, stored-`pk`, public `P.intent` shared across both worlds). -/
theorem moleOnly_ihat_unlink_cross (S : Endorsement.IhatPrivScheme C)
    (B : IhatReqBinding C Origin D)
    (P : Endorsement.Plan S.toIhatScheme B.toEndorsementBinding u 2)
    (hsep : B.red (P.intent 0).1 ≠ B.red (P.intent 1).1)
    (hsame : P.slot false 0 = P.slot false 1)
    (hdiff : P.slot true 0 ≠ P.slot true 1)
    (A : Endorsement.PlanIssuers P σ) (E : Endorsement.View C 2 σ → Experiment) :
    let Q := mkCrossOriginChallenge S B P hsep hsame hdiff
    Endorsement.unlinkAdv S Q.plan A E ≤ 2 * Endorsement.ihatSimAdv S Q.plan A E := by
  intro Q
  exact Endorsement.P_CROSS S Q A E

/-- **Primitive discharge of `moleOnly_ihat_unlink`** via `Endorsement.ihatSimAdv_le`: bounds
`unlinkAdv` by `2 * max (primitiveCost ... false ...) (primitiveCost ... true ...)`. Each
`Endorsement.primitiveCost` sums `MoleSpec.Endorsement`'s plain-model `zkAdv` (`≤ v` queries,
`Endorsement.privacyZK_queries`), `commitmentCost` (`u` times single-commitment hiding, from the
`u`-query `Endorsement.hideReduction_queries`), and `rfCost` (a sum over `u` keys of `PRF.advantage`
on `deriveAt`, each `≤ v` queries via `Endorsement.rfCost_queries`). Inherits static-batch,
all-or-nothing abort, and stored-`pk` scope, with no running-time bound. -/
theorem moleOnly_ihat_unlink_discharge [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] [Fintype C.Context] [DecidableEq C.Context]
    (S : Endorsement.IhatPrivScheme C) (B : IhatReqBinding C Origin D)
    (P : Endorsement.Schedule S.toIhatScheme B.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View C v σ → Experiment) :
    Endorsement.unlinkAdv S P A E ≤
      2 * max (Endorsement.primitiveCost S P A false (P.direct false) (fun _ => E))
        (Endorsement.primitiveCost S P A true (P.direct true) (fun _ => E)) :=
  (moleOnly_ihat_unlink S B P A E).trans
    (mul_le_mul_of_nonneg_left (Endorsement.ihatSimAdv_le S P A E) zero_le)

/-- Post-process an `Endorsement.View` into header-carried or `;body` `WireRequest`s using public,
bit-independent `(reqs i, labels i, params i)` metadata. Any slot failing
`canWrapByCarrier bodyHash (reqs i) (params i)` maps to `none` (see `isSome_wrapByCarrier`), and
`(reqs i, params i)` is not constrained by the type to match a schedule's `P.intent i`. -/
def wrapIhatView [DecidableEq D]
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (bodyHash : OctetString → D) (reqs : Fin v → HttpRequest Origin D)
    (labels : Fin v → String) (params : Fin v → SignatureParams)
    (vw : Endorsement.View C v σ) :
    σ × Option (Fin v →
      Option (WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof))) :=
  (vw.1, vw.2.map fun rreqs i => wrapByCarrier codec bodyHash (reqs i) (labels i) (params i)
    (rreqs i))

/-- **Wire-level unlinkability.** An observer receiving `wrapIhatView`-wrapped `WireRequest`s
(header or `;body`) for public, bit-independent `reqs`, `labels`, and `params` has advantage at
most `2 * ihatSimAdv` against the composed observer. Callers must ensure
`canWrapByCarrier B.bodyHash (reqs i) (params i) = true` (otherwise slot `i` is `none`) and that
`(reqs i, params i)` matches `P.intent i` (neither is enforced by the type). Inherits static-batch,
all-or-nothing abort, and stored-`pk` scope. -/
theorem moleOnly_ihat_unlink_wire [DecidableEq D] (S : Endorsement.IhatPrivScheme C)
    (B : IhatReqBinding C Origin D)
    (codec : DeterministicEnvelopeCodec (IhatRedeemRequest C.Nullifier C.RedeemProof))
    (reqs : Fin v → HttpRequest Origin D) (labels : Fin v → String)
    (params : Fin v → SignatureParams)
    (P : Endorsement.Schedule S.toIhatScheme B.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ)
    (E : σ × Option (Fin v →
      Option (WireRequest Origin D (IhatRedeemRequest C.Nullifier C.RedeemProof))) → Experiment) :
    Endorsement.unlinkAdv S P A (E ∘ wrapIhatView codec B.bodyHash reqs labels params) ≤
      2 * Endorsement.ihatSimAdv S P A (E ∘ wrapIhatView codec B.bodyHash reqs labels params) :=
  moleOnly_ihat_unlink S B P A _

end Unlinkability

end MoleSpec.RequestBinding.MoleOnly
