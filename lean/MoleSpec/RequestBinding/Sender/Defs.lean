module

public import MoleSpec.Auth.Adv
public import MoleSpec.Credential.Prims
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Probability.PMF.Event

/-!
# Binding a MOLE spend to the sender of a request: definitions and game

When a Relying Party (RP) receives both a MOLE Receipt and separate evidence of who sends an HTTP
request (for example, an RFC 9421 HTTP Message Signature as in Web Bot Auth, a DPoP proof, a
client TLS certificate, a TLS exporter value, a cookie, or a bearer token) and attributes the spend
to that sender, the two proofs must be tied together. Without binding, another party that obtains
a Receipt can deliver it to `response_url` under its own credentials. (When a MOLE proof itself
authenticates the request and no separate sender credential is present, there is only one proof
and this model does not apply.)

This module formalizes the proposed sender-binding section ("Binding a Spend to the Sender of a
Request", proposed anchor `sender-binding`) as a concrete `MoleSpec.OracleGame` over
`MoleSpec.AuthScheme` and `MoleSpec.Credential.HashCommitment`.

## Binding modes

* `Mode.keep` (stateful): the RP stores the challenged sender identifier (or `none` for an
  unauthenticated request) alongside the spend nonce. The spend context carries `none` — nothing
  about the sender. On receipt delivery, the RP requires the nonce to have been issued and the
  request's derived sender identifier (as an `Option`) to match the stored one.
* `Mode.commit` (stateless with respect to the sender): for **every** request — authenticated
  (`some p`) or unauthenticated (`none`) — the RP obtains a per-nonce secret salt from `SaltSource`,
  commits to `who.map ident : Option SenderId` (where `none` models the single reserved
  unauthenticated sender identifier, such as `"none" || 0x00` in `Encoding.lean`) with
  `HashCommitment.com`, and puts `some c` in the spend context. On receipt delivery, the RP rejects
  any spend context with a missing commitment (`com = none`), recomputes the expected commitment
  from the delivering request's verified `Option SenderId`, compares it to the body's `com`, and
  verifies the spend-context and receipt authenticators. It does **not** inspect `RpState.chal`
  (which is pure ghost state in `Mode.commit`, used only to state `Bound` and log collisions in
  `coll`); it checks only the spent-nonce replay list `used`. An RP that additionally checks a
  pending-nonce table only rejects more requests.
* `Mode.commitOmitUnauth` (ablated pre-fix variant, kept for necessity proofs): commits only for
  authenticated requests (`some p`) and emits `none` for unauthenticated requests. This leaks the
  1-bit authentication status to the Moderator (`omission_leaks_computeCom`) and lets a malicious
  Moderator holding the shared key `k` strip an authenticated challenge's commitment when
  `allowUnauth = true` (`malMod_strip_omitUnauth` in `Moderator.lean`).
* `Mode.unbound` (baseline): the spend context carries `none` and the RP does not compare senders,
  modeling the challenge flow prior to sender binding (used for `unbound_resign` and
  `unbound_strip_unauth`).

In every mode, `RpConfig.allowUnauth` controls whether `response_url` accepts unauthenticated
(`none`) receipt deliveries at all (default `false`). In addition, every spend and receipt carries
an opaque 32-octet `PresentationBinding` (proposed section `presentation-binding`): `Msg.receipt`
authenticates `(nonce, com, sc, pb)`, and when `RpConfig.checkPresBind = true` (the default),
`postOracle` recomputes `rp.computePresBind req.hdr` from the non-receipt parts of the request and
rejects unless `req.body.pb` matches it.

## Parties, identifiers, and adversary

Authenticated senders are `Principal J E`: `.honest j` (whose credentials are held by the
challenger via `SenderAuth.scheme`) and `.corrupt e` (whose authentication the adversary controls,
so the RP accepts any delivery claiming `.corrupt e`). Unauthenticated requests are `none :
Option (Principal J E)`. `SenderAuth.ident` maps each `Principal J E` to the RP's derived
`SenderId`; `SenderAuth.DistinctIds` and `MethodSeparated` capture the requirement that
identifiers differ both across senders and across authentication mechanisms.

The adversary receives `(ck, authPub, senderPub)` and drives four oracles:

* `challenge who`: the RP issues a fresh counter nonce `n` and a spend context for `who` (which
  may be an honest sender, modeling a challenge triggered by a replayed request, so the proofs do
  not assume challenge-time freshness).
* `moderate n com sc pb`: the Moderator verifies `Msg.spend n com` against `sc` and, if valid,
  issues a receipt tag on `Msg.receipt n com sc pb` (covering the full spend context and the
  32-octet `presentation_binding`). The adversary may pay for any valid spend context, modeling
  delegation of payment to an arbitrary Credential holder.
* `authn j req`: honest sender `j` authenticates a receipt-delivery request `req` of the
  adversary's choosing and returns the evidence over `covers req`.
* `post who req ev`: delivers a receipt POST to `response_url` as `who` with optional evidence
  `ev`.

## Scope boundaries

* **Who paid is not proved.** A sender may pass a spend challenge to any Client holding a suitable
  Credential and deliver the resulting Receipt itself; `Query.moderate` allows exactly that.
* **Static sender partition.** Corrupt or stolen-credential senders live in `E`; there is no
  adaptive sender-corruption query. (For bearer credentials, `bearer_swap` shows a single observed
  `authn` already breaks vouching without corrupting `j`.)
* **Static, key-independent `SenderAuth.ident`:** `ident : Principal J E → SenderId` does not depend
  on the keys or tokens sampled by `sa.scheme.keyGen`, and `Query.post` supplies `who` explicitly
  rather than resolving `who` from `ev`. Consequently, the binding theorems carry no `keyGen`,
  key-thumbprint, certificate-hash, or cookie-hash collision term; deployments deriving `sender_id`
  from a credential must justify `SenderAuth.DistinctIds` (or add the corresponding collision
  probability) separately.
* **Honest vs. malicious Moderator:** `game` exposes no corruption oracle for `rp.msch` and uses a
  single `Unit`-indexed key for both `Msg.spend` and `Msg.receipt`, modeling an honest Moderator
  (under which `Mode.commit` needs only `rp.msch` unforgeability plus commitment binding, and
  `PresBound` needs only `rp.msch` unforgeability). For a **malicious Moderator** holding the
  shared key `k` (and able to forge arbitrary `Msg.spend` and `Msg.receipt` tags, while not knowing
  `k_rp`), see `MoleSpec.RequestBinding.Sender.Moderator`: `Mode.keep` preserves `Bound` with
  probability `0` violation, and `Mode.commit` (with mandatory commitments on every spend context)
  preserves `Bound` up to unforgeability of `rp.commit` viewed as a MAC keyed by the secret
  per-nonce salt (plus a PRF term when salts come from `SaltSource.prf`). By contrast, a malicious
  Moderator holding `k` *can* strip commitments in the ablated `Mode.commitOmitUnauth` when
  `allowUnauth = true`, and *can* forge a receipt for an arbitrary `presentation_binding`
  (`malMod_forges_presBind`).
* **Single RP and abstract `Msg` (no `comap` bridge):** `game` models a single RP (cross-RP and
  origin binding live in `MoleSpec.Moderation`). `Msg` omits `SpendParams` (`spend`, `max_top_up`,
  `moderator_url`, `origin`) and the presentation `nullifier`, and no `AuthScheme.comap` bridge
  connecting `Msg` to `Encoding.lean` is proved here; `Msg.spend n (some c) ≠ Msg.spend n none` and
  `Msg.spend ≠ Msg.receipt` rely on the typed sum. Bridging via `comap` to `Deploy.taggedEnc` and
  `boundSpendContextInput` additionally requires `c ≠ []`, `Deploy.Field`-bounded nonces and tags
  (`< 2 ^ 16`), and fixed-length `nonce` and `tag` to separate `nonce || c || tag` from
  `nonce || tag` (`boundSpendContext_ne_unbound`).
* **Observed sender evidence (`authn`):** `Query.authn` returns `Ev` directly to the adversary,
  modeling an attacker that can observe or intercept sender proofs (such as a proxy or a leaked
  token), rather than an off-path attacker outside TLS.
* **Whole-POST forwarding and final-state `Vouched`:** `Vouched` and `VouchedBody` check only that
  the honest sender authenticated the request (or body); they do not forbid an on-path attacker
  from forwarding an honest sender's *entire* already-authenticated POST before `j` delivers it.
  Both predicates are evaluated on the final `s.sent`, so an adversary that forges and later queries
  `authn j req` masks its own win (dropping the trailing query preserves the supremum over
  adversaries).
* **Counter nonces.** Challenges use unbounded counter nonces `0, 1, 2, ... : ℕ` to isolate sender
  binding from 32-octet nonce wrap-around or birthday collisions; see `Hiding.lean` for arbitrary
  nonce types including `OctetString` and `FixedBytes 32`.
* **Session continuation and TLS.** The game stops when the RP accepts a receipt POST. Later
  requests in the opened session and the internals of TLS (for client certificates and exporter
  values) are outside this model.
* **Unkeyed hashes.** Setting `CK = Unit` models a fixed public hash such as SHA-256; as in
  `MoleSpec.Credential.HashCommitment`, concrete binding is meaningful against the explicit
  reduction (or for a keyed hash family `CK`), since an unbounded adversary can hardcode a
  collision of a fixed compressing function.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Senders, identifiers, and binding modes -/

/-- An authenticated sender: either an honest sender whose credential is held by the challenger,
or a sender the adversary can authenticate as directly. Unauthenticated requests are represented
as `none : Option (Principal J E)`. -/
inductive Principal (J E : Type) where
  /-- An honest sender indexed by `j` in the sender authenticator. -/
  | honest (j : J)
  /-- A sender the adversary can authenticate as (its own key or a learned bearer token). -/
  | corrupt (e : E)
  deriving DecidableEq, Repr

/-- A sender identifier pairing an authentication-method tag with a method-local identifier (such
as a key thumbprint, certificate hash, TLS exporter value, or session-cookie hash). -/
structure TaggedId (Method Raw : Type) where
  /-- The authentication method from which the identifier was derived. -/
  method : Method
  /-- The identifier derived within that authentication method. -/
  raw : Raw
  deriving DecidableEq, Repr

/-- Distinctness of derived identifiers across both authentication methods and senders within each
method. -/
structure MethodSeparated {J E Method Raw : Type}
    (methodOf : Principal J E → Method) (rawOf : Principal J E → Raw) : Prop where
  /-- Two senders verified by the same method with the same raw identifier are equal. -/
  inj_within : ∀ p₁ p₂, methodOf p₁ = methodOf p₂ → rawOf p₁ = rawOf p₂ → p₁ = p₂

/-- A `MethodSeparated` assignment yields an injective `TaggedId` map across all senders and
authentication methods. -/
theorem MethodSeparated.injective_taggedId {J E Method Raw : Type}
    {methodOf : Principal J E → Method} {rawOf : Principal J E → Raw}
    (h : MethodSeparated methodOf rawOf) :
    Function.Injective fun p => TaggedId.mk (methodOf p) (rawOf p) := by
  intro p₁ p₂ heq
  simp only [TaggedId.mk.injEq] at heq
  exact h.inj_within p₁ p₂ heq.1 heq.2

/-- How the Relying Party binds a spend challenge to the sender of the request. -/
inductive Mode where
  /-- Stateful binding: store the challenged sender identifier alongside the nonce; the spend
  context carries no commitment (`none`). -/
  | keep
  /-- Stateless binding: place a salted commitment to `Option SenderId` (using `none` for the
  reserved unauthenticated sender identifier) in **every** spend context, reject any delivery
  without a commitment, and recompute it from the delivering request. -/
  | commit
  /-- Ablated pre-fix stateless binding (for necessity proofs only): commit only for authenticated
  requests and omit the commitment (`none`) for unauthenticated requests. -/
  | commitOmitUnauth
  /-- No sender binding (baseline before sender binding): the spend context carries `none`
  and the Relying Party does not compare senders. -/
  | unbound
  deriving DecidableEq, Repr

/-- `Option α` has at least two distinct elements whenever `α` has at least one element. -/
theorem option_nontrivial_of {α : Type} (x : α) : ∃ x₀ x₁ : Option α, x₀ ≠ x₁ :=
  ⟨none, some x, by simp⟩

/-- `Option α` has at least two distinct elements whenever `Nonempty α`. -/
theorem option_nontrivial {α : Type} [Nonempty α] : ∃ x₀ x₁ : Option α, x₀ ≠ x₁ :=
  let ⟨x⟩ := ‹Nonempty α›
  option_nontrivial_of x

/-- Pull a `Credential.HashCommitment` back along a message-encoding function `f : M → M'`. -/
def commitComap {CK M M' C O : Type} (H : Credential.HashCommitment CK M' C O) (f : M → M') :
    Credential.HashCommitment CK M C O where
  keyGen := H.keyGen
  com ck m r := H.com ck (f m) r
  openGen := H.openGen

/-! ### Messages and requests -/

/-- Values authenticated between the Relying Party and the Moderator in the sender-binding game.
This typed sum omits `SpendParams` and the presentation `nullifier` and is not bridged to
`Encoding.lean` via `AuthScheme.comap`; see the module's scope boundaries (and
`MoleSpec.Moderation.PresentationBinding` for the multi-RP `Deploy.PresWireMsg` receipt bridge). -/
inductive Msg (C T : Type) where
  /-- A spend context covering the challenge nonce and optional sender commitment. -/
  | spend (nonce : ℕ) (com : Option C)
  /-- A receipt covering the full spend context (nonce, optional commitment, and spend-context tag)
  and the 32-octet `presentation_binding` verified by the Moderator. -/
  | receipt (nonce : ℕ) (com : Option C) (sc : T) (pb : PresentationBinding)
  deriving DecidableEq

/-- The `AuthRole` of a sender-binding protocol message. -/
def Msg.role {C T : Type} : Msg C T → AuthRole
  | .spend _ _ => .spendContext
  | .receipt _ _ _ _ => .receipt

/-- The body of a receipt-delivery POST to `response_url`. -/
structure Body (C T : Type) where
  /-- The spend-challenge nonce. -/
  nonce : ℕ
  /-- The optional sender commitment carried in the spend context (mandatory in `Mode.commit`). -/
  com : Option C
  /-- The authenticator tag on the spend context. -/
  sc : T
  /-- The 32-octet `presentation_binding` carried in the receipt. -/
  pb : PresentationBinding
  /-- The Moderator's receipt tag covering `(nonce, com, sc, pb)`. -/
  rc : T
  deriving DecidableEq

/-- A receipt-delivery request: non-body components (method, target URI, headers) and body. -/
structure Request (Hdr C T : Type) where
  /-- Non-body components of the request. -/
  hdr : Hdr
  /-- The receipt-delivery body. -/
  body : Body C T
  deriving DecidableEq

/-! ### Salt sources -/

/-- A stateful source of per-nonce salts for the Relying Party. Parameterizing over `SaltSt`
covers both stateless PRF-derived salts (`SaltSource.prf`, holding only `k_rp`) and lazily
sampled independent fresh salts (`SaltSource.fresh`, holding a memoization cache) without
restricting the nonce type to be finite. -/
structure SaltSource (Nonce SaltSt Salt : Type) where
  /-- Sample the initial private state of the salt source (for example, `k_rp` or `[]`). -/
  init : ProbComp SaltSt
  /-- Obtain the salt for `nonce`, updating the private state if needed. -/
  get : Nonce → StateT SaltSt ProbComp Salt

namespace SaltSource

variable {Nonce SaltSt Salt K In : Type}

/-- A salt source backed by a randomly sampled deterministic function `Nonce → Salt`. -/
def ofFn (gen : ProbComp (Nonce → Salt)) : SaltSource Nonce (Nonce → Salt) Salt where
  init := gen
  get n f := pure (f n, f)

/-- A salt source that derives each salt as `F k_rp (enc nonce)` under a secret key `k_rp` sampled
from `keyGen`. -/
def prf (keyGen : ProbComp K) (F : K → In → Salt) (enc : Nonce → In) :
    SaltSource Nonce K Salt where
  init := keyGen
  get n k := pure (F k (enc n), k)

/-- A salt source that samples a single secret salt once and reuses it across every nonce (used to
show in `repeated_salt_breaks_hiding` that a reused secret salt still leaks sender equality). -/
def fixed (saltGen : ProbComp Salt) : SaltSource Nonce Salt Salt where
  init := saltGen
  get _ r := pure (r, r)

/-- A salt source that always returns the fixed public salt `r`. -/
def const (r : Salt) : SaltSource Nonce Unit Salt where
  init := pure ()
  get _ _ := pure (r, ())

/-- A salt source that samples a fresh salt from `openGen` on the first query for each nonce and
replays the cached salt on subsequent queries for the same nonce. -/
def fresh [DecidableEq Nonce] (openGen : ProbComp Salt) :
    SaltSource Nonce (List (Nonce × Salt)) Salt where
  init := pure []
  get := memoize fun _ => openGen

/-- A salt source is consistent when repeated calls to `get` on the same nonce always return the
same salt, witnessed by an inductive invariant relating `SaltSt` to the partial table of salts
returned so far. -/
def Consistent [DecidableEq Nonce] (ss : SaltSource Nonce SaltSt Salt) : Prop :=
  ∃ Inv : SaltSt → (Nonce → Option Salt) → Prop,
    (∀ st ∈ (ProbComp.eval ss.init).support, Inv st fun _ => none) ∧
    ∀ st tbl n, Inv st tbl → ∀ z ∈ (ProbComp.eval (ss.get n st)).support,
      (∀ r₀, tbl n = some r₀ → z.1 = r₀) ∧ Inv z.2 (Function.update tbl n (some z.1))

/-- Every function-backed salt source is consistent. -/
theorem consistent_ofFn [DecidableEq Nonce] (gen : ProbComp (Nonce → Salt)) :
    (ofFn gen).Consistent := by
  refine ⟨fun f tbl => ∀ n r, tbl n = some r → r = f n, ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · intro f tbl n hinv z hz
    simp only [ofFn, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨fun r₀ hr₀ => (hinv n r₀ hr₀).symm, fun m r hm => ?_⟩
    by_cases hmn : m = n
    · subst hmn; simpa using hm.symm
    · rw [Function.update_of_ne hmn] at hm; exact hinv m r hm

/-- Every PRF-backed salt source is consistent. -/
theorem consistent_prf [DecidableEq Nonce] (keyGen : ProbComp K) (F : K → In → Salt)
    (enc : Nonce → In) : (prf keyGen F enc).Consistent := by
  refine ⟨fun k tbl => ∀ n r, tbl n = some r → r = F k (enc n), ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · intro k tbl n hinv z hz
    simp only [prf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨fun r₀ hr₀ => (hinv n r₀ hr₀).symm, fun m r hm => ?_⟩
    by_cases hmn : m = n
    · subst hmn; simpa using hm.symm
    · rw [Function.update_of_ne hmn] at hm; exact hinv m r hm

/-- Every constant salt source is consistent. -/
theorem consistent_const [DecidableEq Nonce] (r : Salt) :
    (const (Nonce := Nonce) r).Consistent := by
  refine ⟨fun _ tbl => ∀ n r', tbl n = some r' → r' = r, ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · intro _ tbl n hinv z hz
    simp only [const, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨fun r₀ hr₀ => (hinv n r₀ hr₀).symm, fun m r' hm => ?_⟩
    by_cases hmn : m = n
    · subst hmn; simpa using hm.symm
    · rw [Function.update_of_ne hmn] at hm; exact hinv m r' hm

/-- Every fixed-salt source is consistent. -/
theorem consistent_fixed [DecidableEq Nonce] (saltGen : ProbComp Salt) :
    (fixed (Nonce := Nonce) saltGen).Consistent := by
  refine ⟨fun r tbl => ∀ n r', tbl n = some r' → r' = r, ?_, ?_⟩
  · intro _ _ _ _ h; cases h
  · intro r tbl n hinv z hz
    simp only [fixed, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨fun r₀ hr₀ => (hinv n r₀ hr₀).symm, fun m r' hm => ?_⟩
    by_cases hmn : m = n
    · subst hmn; simpa using hm.symm
    · rw [Function.update_of_ne hmn] at hm; exact hinv m r' hm

/-- The lazily memoized fresh-salt source is consistent. -/
theorem consistent_fresh [DecidableEq Nonce] (openGen : ProbComp Salt) :
    (fresh (Nonce := Nonce) openGen).Consistent := by
  refine ⟨fun cache tbl => ∀ n, cache.lookup n = tbl n, ?_, ?_⟩
  · intro st hst n
    simp only [fresh, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst
    subst hst; rfl
  · intro cache tbl n hinv z hz
    simp only [fresh, memoize] at hz
    cases hlk : cache.lookup n with
    | some r =>
      rw [hlk, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      have htn : tbl n = some r := (hinv n).symm.trans hlk
      refine ⟨fun r₀ hr₀ => Option.some.inj (htn.symm.trans hr₀), fun m => ?_⟩
      by_cases hmn : m = n
      · subst hmn; simp [hlk]
      · rw [Function.update_of_ne hmn]; exact hinv m
    | none =>
      rw [hlk, ProbComp.eval_bind] at hz
      obtain ⟨r, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      have htn : tbl n = none := (hinv n).symm.trans hlk
      refine ⟨fun r₀ hr₀ => (by rw [htn] at hr₀; cases hr₀), fun m => ?_⟩
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [List.lookup_cons, beq_false_of_ne hmn, Function.update_of_ne hmn, hinv m]

end SaltSource

/-! ### Abstract sender authenticator and Relying Party configuration -/

/-- Carrier types for the Relying Party, Moderator, commitment, and request side of the
sender-binding game. The sender-authenticator types remain separate so concrete mechanisms can be
plugged into the same `RpConfig`. -/
structure RpTypes where
  /-- Derived sender identifiers. -/
  SenderId : Type
  /-- Non-body request components (method, target URI, selected headers). -/
  Hdr : Type
  /-- Commitment public key (`Unit` for an unkeyed hash such as SHA-256). -/
  CK : Type
  /-- Commitment salt (opening). -/
  Salt : Type
  /-- Private state of the Relying Party's salt source. -/
  SaltSt : Type
  /-- Commitment output. -/
  Com : Type
  /-- Relying Party–Moderator authenticator key. -/
  AuthKey : Type
  /-- Relying Party–Moderator authenticator public parameters. -/
  AuthPub : Type
  /-- Relying Party–Moderator authenticator tag. -/
  Tag : Type

/-- The Relying Party and Moderator configuration for the sender-binding game. -/
structure RpConfig (R : RpTypes) where
  /-- The Relying Party–Moderator authenticator for spend contexts and receipts (MAC, signature,
  or out-of-band lookup). -/
  msch : AuthScheme Unit R.AuthKey R.AuthPub (Msg R.Com R.Tag) R.Tag
  /-- The salted commitment used in `Mode.commit` (and `Mode.commitOmitUnauth`) to bind
  `Option SenderId` into the spend context, with `none` representing the reserved unauthenticated
  sender identifier. -/
  commit : Credential.HashCommitment R.CK (Option R.SenderId) R.Com R.Salt
  /-- The Relying Party's per-nonce salt source (used in `Mode.commit` and `Mode.commitOmitUnauth`).
  -/
  salts : SaltSource ℕ R.SaltSt R.Salt
  /-- The binding mode in force (`keep`, `commit`, `commitOmitUnauth`, or `unbound`). -/
  mode : Mode
  /-- Whether `response_url` also accepts unauthenticated (`none`) receipt deliveries. -/
  allowUnauth : Bool := false
  /-- How the Relying Party recomputes the expected 32-octet `presentation_binding` from the
  non-receipt parts `R.Hdr` of a received delivery request (including any Client-sent blinding
  value and, for platform-signed requests, `Signature-Agent`). Because it depends only on `R.Hdr`,
  it cannot depend on the receipt `Body` (which does not exist when the Client presents). -/
  computePresBind : R.Hdr → PresentationBinding := fun _ => PresentationBinding.zero
  /-- Whether the Relying Party checks `req.body.pb = computePresBind req.hdr` on receipt delivery
  (mandatory in the proposed `presentation-binding` section; set to `false` only in necessity
  counterexamples). -/
  checkPresBind : Bool := true

/-- An abstract sender-authentication mechanism (message signature, DPoP, client TLS certificate,
TLS exporter value, cookie, or bearer token). -/
structure SenderAuth (J E SK PS SenderId Hdr C T Covered Ev : Type) where
  /-- The underlying authenticator for honest senders, indexed by `J`, producing and verifying
  evidence `Ev` over the covered projection `Covered`. -/
  scheme : AuthScheme J SK PS Covered Ev
  /-- The sender identifier the Relying Party derives from verified authentication of a sender.
  Modeled as static and independent of the keys/tokens sampled by `scheme.keyGen` (so no key,
  thumbprint-hash, certificate-hash, or cookie-hash collision term is charged), while `Query.post`
  passes `who` explicitly. -/
  ident : Principal J E → SenderId
  /-- The portion of a receipt-delivery request covered by the sender's proof. -/
  covers : Request Hdr C T → Covered

/-- Shorthand for a `SenderAuth` matching the Relying Party carrier types `R`. -/
abbrev RpTypes.SenderAuth (R : RpTypes) (J E SK PS Covered Ev : Type) : Type :=
  MoleSpec.RequestBinding.Sender.SenderAuth J E SK PS R.SenderId R.Hdr R.Com R.Tag Covered Ev

/-- A sender authenticator has distinct identifiers when `ident` assigns different identifiers to
different senders (including across authentication mechanisms). -/
def SenderAuth.DistinctIds {J E SK PS SenderId Hdr C T Covered Ev : Type}
    (sa : SenderAuth J E SK PS SenderId Hdr C T Covered Ev) : Prop :=
  Function.Injective sa.ident

/-! ### Game state, queries, and oracle procedures -/

/-- A receipt-delivery POST accepted by the Relying Party. -/
structure Accepted (R : RpTypes) (J E : Type) where
  /-- The sender the POST was accepted for (`none` if unauthenticated). -/
  sender : Option (Principal J E)
  /-- The accepted request (headers and receipt body). -/
  req : Request R.Hdr R.Com R.Tag

/-- The Relying Party's bookkeeping and the game's specification-level logs. -/
structure RpState (R : RpTypes) (J E : Type) where
  /-- The next fresh challenge nonce. -/
  next : ℕ := 0
  /-- The sender (or `none` for unauthenticated) each issued nonce was challenged to. Read by the
  RP in `Mode.keep` (only via `Option.map ident`); pure ghost state in `Mode.commit` and
  `Mode.unbound`. -/
  chal : ℕ → Option (Option (Principal J E)) := fun _ => none
  /-- Ghost record of the salt used when committing each authenticated `Mode.commit` challenge. -/
  chalSalt : ℕ → Option R.Salt := fun _ => none
  /-- Nonces already redeemed at `response_url`. -/
  used : List ℕ := []
  /-- Accepted receipt-delivery POSTs, newest first. -/
  log : List (Accepted R J E) := []
  /-- Requests authenticated by honest senders via `Query.authn`, newest first. -/
  sent : List (J × Request R.Hdr R.Com R.Tag) := []
  /-- Spend contexts and presentation bindings `(nonce, com, sc, pb)` for which the Moderator
  issued a receipt, newest first. -/
  moderated : List (ℕ × Option R.Com × R.Tag × PresentationBinding) := []
  /-- Ghost log of commitment collisions over `Option R.SenderId` encountered on accepted POSTs,
  newest first. -/
  coll : List (Commitment.BindingCollision (Option R.SenderId) R.Com R.Salt) := []

/-- The initial `RpState`. -/
def RpState.init (R : RpTypes) (J E : Type) : RpState R J E := {}

/-- The full challenger state of the sender-binding `OracleGame`. -/
structure GameState (R : RpTypes) (J E SK Covered Ev : Type) where
  /-- The sampled commitment public key. -/
  ck : R.CK
  /-- The private state of the Relying Party's salt source. -/
  saltSt : R.SaltSt
  /-- The Relying Party's bookkeeping and ghost logs. -/
  rp : RpState R J E
  /-- The challenger state of the Relying Party–Moderator authenticator. -/
  auth : Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag
  /-- The challenger state of the honest senders' authenticator. -/
  senderAuth : Auth.State J SK Covered Ev

/-- The public input handed to the adversary: commitment key, RP–Moderator authenticator public
parameters, and sender-authenticator public parameters (such as honest verification keys). -/
abbrev Pub (R : RpTypes) (PS : Type) : Type := R.CK × R.AuthPub × PS

/-- The adversary's queries in the sender-binding game. -/
inductive Query (R : RpTypes) (J E Ev : Type) where
  /-- Trigger a spend challenge from the RP for sender `who` (`none` if unauthenticated). -/
  | challenge (who : Option (Principal J E))
  /-- Ask the Moderator to verify `(nonce, com, sc)` and issue a receipt covering `(nonce, com, sc)`
  and the 32-octet `presentation_binding` `pb`. -/
  | moderate (nonce : ℕ) (com : Option R.Com) (sc : R.Tag) (pb : PresentationBinding)
  /-- Ask honest sender `j` to authenticate the receipt-delivery request `req`. -/
  | authn (j : J) (req : Request R.Hdr R.Com R.Tag)
  /-- Deliver a receipt POST `req` to `response_url` as `who` with optional evidence `ev`. -/
  | post (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev)

/-- The response type of each sender-binding query. -/
@[reducible] def Query.Resp (R : RpTypes) (Ev : Type) {J E : Type} : Query R J E Ev → Type
  | .challenge _ => ℕ × Option R.Com × R.Tag
  | .moderate _ _ _ _ => Option R.Tag
  | .authn _ _ => Ev
  | .post _ _ _ => Bool

/-- The oracle interface of the sender-binding game. -/
abbrev Spec (R : RpTypes) (J E Ev : Type) : Query R J E Ev → Type := Query.Resp R Ev

/-- An adversary against the sender-binding game returning an output of type `β`. -/
abbrev Adversary (R : RpTypes) (J E PS Ev β : Type) : Type :=
  Pub R PS → ProbOracleComp (Spec R J E Ev) β

section Oracle

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Compute the optional sender commitment (and optional salt used) for nonce `n` and sender `who`
in the configured `Mode`. In `Mode.commit`, **every** request (including `none`, the reserved
unauthenticated sender identifier) receives a salted commitment `some c`. In the ablated
`Mode.commitOmitUnauth`, only `some p` receives a commitment. In `Mode.keep` and `Mode.unbound`,
no commitment is computed and the salt source is untouched. -/
def computeCom (rp : RpConfig R) (ident : Principal J E → R.SenderId) (ck : R.CK)
    (n : ℕ) (who : Option (Principal J E)) (saltSt : R.SaltSt) :
    ProbComp (Option R.Com × Option R.Salt × R.SaltSt) :=
  match rp.mode with
  | .commit => do
    let (r, saltSt') ← rp.salts.get n saltSt
    pure (some (rp.commit.com ck (who.map ident) r), some r, saltSt')
  | .commitOmitUnauth =>
    match who with
    | some p => do
      let (r, saltSt') ← rp.salts.get n saltSt
      pure (some (rp.commit.com ck (some (ident p)) r), some r, saltSt')
    | none => pure (none, none, saltSt)
  | .keep | .unbound => pure (none, none, saltSt)

/-- In `Mode.keep`, `computeCom` always returns `(none, none, saltSt)` regardless of `who`
(including `some _` versus `none`), leaving the salt source untouched. -/
theorem computeCom_keep (rp : RpConfig R) (ident : Principal J E → R.SenderId)
    (hmode : rp.mode = .keep) (ck : R.CK) (n : ℕ) (who : Option (Principal J E))
    (saltSt : R.SaltSt) :
    computeCom rp ident ck n who saltSt = pure (none, none, saltSt) := by
  simp [computeCom, hmode]

/-- In `Mode.commit`, every outcome of `computeCom` carries a commitment (`isSome = true`),
including when `who = none`. -/
theorem computeCom_commit_isSome {rp : RpConfig R} {ident : Principal J E → R.SenderId}
    (hmode : rp.mode = .commit) {ck : R.CK} {n : ℕ} {who : Option (Principal J E)}
    {saltSt : R.SaltSt} {z : Option R.Com × Option R.Salt × R.SaltSt}
    (hz : z ∈ (ProbComp.eval (computeCom rp ident ck n who saltSt)).support) :
    z.1.isSome = true := by
  simp only [computeCom, hmode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
  rfl

/-- The stateful `Mode.keep` guard: the nonce must have been issued and the delivering request's
optional derived sender identifier must equal the stored one. In `Mode.commit`,
`Mode.commitOmitUnauth`, and `Mode.unbound`, this guard always passes without reading `s.chal`. -/
def keepGuard [DecidableEq R.SenderId] (mode : Mode) (ident : Principal J E → R.SenderId)
    (s : RpState R J E) (n : ℕ) (who : Option (Principal J E)) : Bool :=
  match mode with
  | .keep =>
    match s.chal n with
    | some orig => decide (who.map ident = orig.map ident)
    | none => false
  | .commit | .commitOmitUnauth | .unbound => true

/-- In `Mode.commit`, `keepGuard` ignores `s.chal` completely. -/
@[simp] theorem keepGuard_commit [DecidableEq R.SenderId] (ident : Principal J E → R.SenderId)
    (s : RpState R J E) (n : ℕ) (who : Option (Principal J E)) :
    keepGuard .commit ident s n who = true := rfl

/-- In `Mode.commitOmitUnauth`, `keepGuard` ignores `s.chal` completely. -/
@[simp] theorem keepGuard_commitOmitUnauth [DecidableEq R.SenderId]
    (ident : Principal J E → R.SenderId) (s : RpState R J E) (n : ℕ)
    (who : Option (Principal J E)) :
    keepGuard .commitOmitUnauth ident s n who = true := rfl

/-- Deterministic early-rejection guard for `postOracle`: rejects a replayed nonce, a disallowed
unauthenticated delivery, a failed `keepGuard`, a missing commitment (`com = none`) in
`Mode.commit`, or a `presentation_binding` mismatch when `rp.checkPresBind = true`. -/
def postEarlyReject [DecidableEq R.SenderId] (rp : RpConfig R)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) : Bool :=
  let b := req.body
  decide (b.nonce ∈ s.used) || !(rp.allowUnauth || who.isSome) ||
    !keepGuard rp.mode ident s b.nonce who ||
    (rp.mode == .commit && b.com.isNone) ||
    (rp.checkPresBind && decide (b.pb ≠ rp.computePresBind req.hdr))

/-- Characterization of when `postEarlyReject` allows `postOracle` to proceed. -/
theorem postEarlyReject_eq_false_iff [DecidableEq R.SenderId] (rp : RpConfig R)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) :
    postEarlyReject rp ident s who req = false ↔
      req.body.nonce ∉ s.used ∧
      (rp.allowUnauth || who.isSome) = true ∧
      keepGuard rp.mode ident s req.body.nonce who = true ∧
      (rp.mode = .commit → req.body.com.isSome = true) ∧
      (rp.checkPresBind = true → req.body.pb = rp.computePresBind req.hdr) := by
  simp only [postEarlyReject, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, Option.isNone_eq_false_iff, not_not]
  constructor
  · rintro ⟨⟨⟨⟨hu, ha⟩, hk⟩, hc⟩, hp⟩
    exact ⟨hu, ha, hk, fun hm => hc.resolve_left (not_not.mpr hm),
      fun hcp => hp.resolve_left (by simp [hcp])⟩
  · rintro ⟨hu, ha, hk, hc, hp⟩
    refine ⟨⟨⟨⟨hu, ha⟩, hk⟩, ?_⟩, ?_⟩
    · by_cases hm : rp.mode = .commit
      · exact Or.inr (hc hm)
      · exact Or.inl hm
    · by_cases hcp : rp.checkPresBind = true
      · exact Or.inr (hp hcp)
      · exact Or.inl (Bool.eq_false_iff.mpr hcp)

/-- Record a commitment collision in the ghost log `s.coll` when a POST's optional derived
identifier differs from the challenged optional identifier at nonce `n` (including `some _` versus
`none` in either direction) yet produces the same commitment. -/
def recordColl [DecidableEq R.SenderId] [DecidableEq R.Com]
    (com : R.CK → Option R.SenderId → R.Salt → R.Com) (ck : R.CK)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (n : ℕ) (who : Option (Principal J E)) (r? : Option R.Salt) :
    List (Commitment.BindingCollision (Option R.SenderId) R.Com R.Salt) :=
  match s.chal n, s.chalSalt n, r? with
  | some orig, some r₀, some r₁ =>
    let id₀ := orig.map ident
    let id₁ := who.map ident
    let c₀ := com ck id₀ r₀
    if id₀ ≠ id₁ ∧ c₀ = com ck id₁ r₁ then ⟨c₀, id₀, r₀, id₁, r₁⟩ :: s.coll else s.coll
  | _, _, _ => s.coll

/-- Update `RpState` after issuing a challenge for `who` with optional salt `r?`. -/
def RpState.afterChallenge (s : RpState R J E) (who : Option (Principal J E))
    (r? : Option R.Salt) : RpState R J E :=
  { s with
    next := s.next + 1
    chal := Function.update s.chal s.next (some who)
    chalSalt := Function.update s.chalSalt s.next r? }

/-- Update `RpState` after accepting a receipt POST for `who` with request `req` and optional
recomputed salt `r?`. -/
def RpState.afterAccept [DecidableEq R.SenderId] [DecidableEq R.Com]
    (com : R.CK → Option R.SenderId → R.Salt → R.Com) (ck : R.CK)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag)
    (r? : Option R.Salt) : RpState R J E :=
  { s with
    used := req.body.nonce :: s.used
    log := ⟨who, req⟩ :: s.log
    coll := recordColl com ck ident s req.body.nonce who r? }

/-- Verify the sender's evidence for `who` on covered value `m`: honest senders are checked through
`sa.scheme` (requiring `some σ`); corrupt senders and unauthenticated requests pass trivially. -/
def verifySender [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (scheme : AuthScheme J SK PS Covered Ev) (who : Option (Principal J E))
    (m : Covered) (ev : Option Ev) (sAuth : Auth.State J SK Covered Ev) :
    ProbComp (Bool × Auth.State J SK Covered Ev) :=
  match who with
  | some (.honest j) =>
    match ev with
    | some σ => Auth.verifyOracle scheme j m σ sAuth
    | none => pure (false, sAuth)
  | some (.corrupt _) | none => pure (true, sAuth)

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Handle `Query.challenge`: pick `s.next`, optionally compute a salted commitment, and issue the
spend-context tag. -/
def challengeOracle (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (who : Option (Principal J E)) :
    StateT (GameState R J E SK Covered Ev) ProbComp (ℕ × Option R.Com × R.Tag) := fun st => do
  let n := st.rp.next
  let (c?, r?, saltSt') ← computeCom rp sa.ident st.ck n who st.saltSt
  let (sc, auth') ← Auth.issueOracle rp.msch () (.spend n c?) st.auth
  pure ((n, c?, sc),
    { st with saltSt := saltSt', rp := st.rp.afterChallenge who r?, auth := auth' })

/-- Handle `Query.moderate`: verify the spend context and, if valid, issue a receipt tag covering
`(nonce, com, sc, pb)`. -/
def moderateOracle (rp : RpConfig R) (nonce : ℕ) (com : Option R.Com) (sc : R.Tag)
    (pb : PresentationBinding) :
    StateT (GameState R J E SK Covered Ev) ProbComp (Option R.Tag) := fun st => do
  let (ok, auth₁) ← Auth.verifyOracle rp.msch () (.spend nonce com) sc st.auth
  if ok then do
    let (rc, auth₂) ← Auth.issueOracle rp.msch () (.receipt nonce com sc pb) auth₁
    pure (some rc, { st with
      rp := { st.rp with moderated := (nonce, com, sc, pb) :: st.rp.moderated }
      auth := auth₂ })
  else
    pure (none, { st with auth := auth₁ })

/-- Handle `Query.authn`: honest sender `j` authenticates `sa.covers req`, logs `(j, req)`, and
returns the resulting evidence `Ev` directly to the adversary (modeling an attacker that can
observe or intercept proofs). -/
def authnOracle (sa : R.SenderAuth J E SK PS Covered Ev) (j : J)
    (req : Request R.Hdr R.Com R.Tag) :
    StateT (GameState R J E SK Covered Ev) ProbComp Ev := fun st => do
  let (σ, sAuth') ← Auth.issueOracle sa.scheme j (sa.covers req) st.senderAuth
  pure (σ, { st with rp := { st.rp with sent := (j, req) :: st.rp.sent }, senderAuth := sAuth' })

/-- Handle `Query.post`: enforce `postEarlyReject` (single-use nonce, unauthenticated-request
policy, `keepGuard`, mandatory commitment in `Mode.commit`, and `presentation_binding` equality when
`rp.checkPresBind = true`), recomputed commitment equality, spend-context and receipt verification
(covering `b.pb`), and sender evidence. Note that `Mode.commit` still updates `used` (on accept),
`saltSt` (e.g. for `SaltSource.fresh`), and `auth` (for stateful `AuthScheme`s such as
`Deploy.lookup`). Once the commitment matches, this procedure verifies *both* `Msg.spend` and
`Msg.receipt` and invokes `verifySender` even if `ok1` or `ok2` is `false` (sound; at most enlarges
`sa.scheme.eufAdv` on rejected POSTs). -/
def postOracle (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev) :
    StateT (GameState R J E SK Covered Ev) ProbComp Bool := fun st =>
  let b := req.body
  if postEarlyReject rp sa.ident st.rp who req then
    pure (false, st)
  else do
    let (expectedCom, r?, saltSt') ← computeCom rp sa.ident st.ck b.nonce who st.saltSt
    if b.com = expectedCom then do
      let (ok1, auth₁) ← Auth.verifyOracle rp.msch () (.spend b.nonce b.com) b.sc st.auth
      let (ok2, auth₂) ← Auth.verifyOracle rp.msch () (.receipt b.nonce b.com b.sc b.pb) b.rc auth₁
      let (ok3, sAuth') ← verifySender sa.scheme who (sa.covers req) ev st.senderAuth
      if ok1 && ok2 && ok3 then
        pure (true, { st with
          saltSt := saltSt'
          rp := st.rp.afterAccept rp.commit.com st.ck sa.ident who req r?
          auth := auth₂
          senderAuth := sAuth' })
      else
        pure (false, { st with saltSt := saltSt', auth := auth₂, senderAuth := sAuth' })
    else
      pure (false, { st with saltSt := saltSt' })

/-- The oracle procedures of the sender-binding game. -/
def oracle (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) :
    (q : Query R J E Ev) → StateT (GameState R J E SK Covered Ev) ProbComp (q.Resp R Ev)
  | .challenge who => challengeOracle rp sa who
  | .moderate n c sc pb => moderateOracle rp n c sc pb
  | .authn j req => authnOracle sa j req
  | .post who req ev => postOracle rp sa who req ev

/-- Sample the initial public input and challenger state for a fixed commitment key `ck`. -/
def initAt (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK) :
    ProbComp (Pub R PS × GameState R J E SK Covered Ev) := do
  let ak ← rp.msch.keyGen
  let sk ← sa.scheme.keyGen
  let saltSt ← rp.salts.init
  pure ((ck, ak.1, sk.1), ⟨ck, saltSt, RpState.init R J E, Auth.State.init ak.2,
    Auth.State.init sk.2⟩)

/-- The sender-binding `OracleGame` with a fixed commitment key `ck`. -/
def gameAt {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK)
    (win : β → GameState R J E SK Covered Ev → Bool) :
    OracleGame (Spec R J E Ev) (GameState R J E SK Covered Ev) (Pub R PS) β where
  init := initAt rp sa ck
  oracle := oracle rp sa
  finish := win

/-- The sender-binding `OracleGame`, sampling `ck ← rp.commit.keyGen` and running `initAt`. -/
def game {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) :
    OracleGame (Spec R J E Ev) (GameState R J E SK Covered Ev) (Pub R PS) β where
  init := rp.commit.keyGen >>= initAt rp sa
  oracle := oracle rp sa
  finish := win

/-- Run adversary `A` in the sender-binding game and decide the outcome with `win`. -/
def exp {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    Experiment :=
  (game rp sa win).run A

/-- The joint distribution of the adversary's output and the final `GameState` (independent of
`win`). -/
noncomputable def law {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : PMF (β × GameState R J E SK Covered Ev) :=
  (game rp sa fun _ _ => false).law A

/-- The success probability of `exp` is the probability of `win` under `law`. -/
theorem pr_exp {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa win A] = Pr[law rp sa A, {z | win z.1 z.2 = true}] := by
  unfold exp
  rw [OracleGame.eval_run_true]
  rfl

/-- Monotonicity of `exp` on reachable final states. -/
theorem pr_exp_mono {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win win' : β → GameState R J E SK Covered Ev → Bool} {A : Adversary R J E PS Ev β}
    (h : ∀ z ∈ (law rp sa A).support, win z.1 z.2 = true → win' z.1 z.2 = true) :
    Pr[exp rp sa win A] ≤ Pr[exp rp sa win' A] := by
  rw [pr_exp, pr_exp]
  exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun z hz => h z hz.2 hz.1)

/-- Two-way union bound for `exp` on reachable final states. -/
theorem pr_exp_le_add {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win win₁ win₂ : β → GameState R J E SK Covered Ev → Bool} {A : Adversary R J E PS Ev β}
    (h : ∀ z ∈ (law rp sa A).support, win z.1 z.2 = true →
      win₁ z.1 z.2 = true ∨ win₂ z.1 z.2 = true) :
    Pr[exp rp sa win A] ≤ Pr[exp rp sa win₁ A] + Pr[exp rp sa win₂ A] := by
  rw [pr_exp, pr_exp, pr_exp,
    ← ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨Probability.PMF.toOuterMeasure_ne_top _ _, Probability.PMF.toOuterMeasure_ne_top _ _⟩) ?_
  refine le_trans (PMF.toOuterMeasure_mono _
    (t := {z : β × GameState R J E SK Covered Ev | win₁ z.1 z.2 = true} ∪
      {z | win₂ z.1 z.2 = true}) fun z hz => h z hz.2 hz.1) ?_
  exact MeasureTheory.measure_union_le _ _

/-- An outcome that is `false` on every reachable final state has probability `0`. -/
theorem pr_exp_eq_zero {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win : β → GameState R J E SK Covered Ev → Bool} {A : Adversary R J E PS Ev β}
    (h : ∀ z ∈ (law rp sa A).support, win z.1 z.2 = false) :
    Pr[exp rp sa win A] = 0 := by
  rw [pr_exp, (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have hw' : win z.1 z.2 = true := hw
  rw [h z hz] at hw'
  exact Bool.false_ne_true hw'

/-- An outcome that is `true` on every reachable final state has probability `1`. -/
theorem pr_exp_eq_one {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win : β → GameState R J E SK Covered Ev → Bool} {A : Adversary R J E PS Ev β}
    (h : ∀ z ∈ (law rp sa A).support, win z.1 z.2 = true) :
    Pr[exp rp sa win A] = 1 := by
  rw [pr_exp, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun z hz => h z hz,
    ENNReal.toReal_one]

/-- In `Mode.commit`, both the RP's acceptance verdict and every non-ghost field of the output
`GameState` (`ck`, `saltSt`, `rp.next`, `rp.used`, `rp.log`, `rp.sent`, `rp.moderated`, `auth`,
and `senderAuth`) in `postOracle` are independent of the ghost fields `chal`, `chalSalt`, and
`coll`, so independence composes across multiple steps. -/
theorem postOracle_commit_indep_ghost (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev)
    (st : GameState R J E SK Covered Ev) (chal' : ℕ → Option (Option (Principal J E)))
    (chalSalt' : ℕ → Option R.Salt)
    (coll' : List (Commitment.BindingCollision (Option R.SenderId) R.Com R.Salt)) :
    (fun z => (z.1, z.2.ck, z.2.saltSt, z.2.rp.next, z.2.rp.used, z.2.rp.log, z.2.rp.sent,
        z.2.rp.moderated, z.2.auth, z.2.senderAuth)) <$> postOracle rp sa who req ev
        { st with rp := { st.rp with chal := chal', chalSalt := chalSalt', coll := coll' } } =
      (fun z => (z.1, z.2.ck, z.2.saltSt, z.2.rp.next, z.2.rp.used, z.2.rp.log, z.2.rp.sent,
        z.2.rp.moderated, z.2.auth, z.2.senderAuth)) <$> postOracle rp sa who req ev st := by
  simp only [postOracle, postEarlyReject, hmode, keepGuard_commit, Bool.not_true, Bool.or_false]
  split_ifs
  · rfl
  · simp only [map_bind]
    refine bind_congr fun ⟨ec, r?, ss'⟩ => ?_
    dsimp only
    split_ifs
    · simp only [map_bind]
      refine bind_congr fun ⟨ok1, a₁⟩ => bind_congr fun ⟨ok2, a₂⟩ =>
        bind_congr fun ⟨ok3, sa'⟩ => ?_
      dsimp only; split_ifs <;> rfl
    · rfl

/-- In `Mode.commit`, the RP's acceptance verdict in `postOracle` does not depend on the ghost
fields `chal`, `chalSalt`, or `coll` (see `postOracle_commit_indep_ghost` for the full non-ghost
output state). -/
theorem postOracle_commit_verdict_indep_ghost (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev)
    (st : GameState R J E SK Covered Ev) (chal' : ℕ → Option (Option (Principal J E)))
    (chalSalt' : ℕ → Option R.Salt)
    (coll' : List (Commitment.BindingCollision (Option R.SenderId) R.Com R.Salt)) :
    (fun z => z.1) <$> postOracle rp sa who req ev
        { st with rp := { st.rp with chal := chal', chalSalt := chalSalt', coll := coll' } } =
      (fun z => z.1) <$> postOracle rp sa who req ev st := by
  simp only [postOracle, postEarlyReject, hmode, keepGuard_commit, Bool.not_true, Bool.or_false]
  split_ifs
  · rfl
  · simp only [map_bind]
    refine bind_congr fun ⟨ec, r?, ss'⟩ => ?_
    dsimp only
    split_ifs
    · simp only [map_bind]
      refine bind_congr fun ⟨ok1, a₁⟩ => bind_congr fun ⟨ok2, a₂⟩ =>
        bind_congr fun ⟨ok3, sa'⟩ => ?_
      dsimp only; split_ifs <;> rfl
    · rfl

omit [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev] in
/-- In `Mode.keep`, the spend context emitted by `challengeOracle` (and all state outside the RP's
private `chal` table) is identical for any two senders `who₁` and `who₂`, including `some _`
versus `none`. -/
theorem challengeOracle_keep_indep_sender (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep)
    (who₁ who₂ : Option (Principal J E)) (st : GameState R J E SK Covered Ev) :
    (fun z => (z.1, z.2.saltSt, z.2.rp.next, z.2.rp.used, z.2.auth, z.2.senderAuth)) <$>
        challengeOracle rp sa who₁ st =
      (fun z => (z.1, z.2.saltSt, z.2.rp.next, z.2.rp.used, z.2.auth, z.2.senderAuth)) <$>
        challengeOracle rp sa who₂ st := by
  simp only [challengeOracle, computeCom_keep rp sa.ident hmode, pure_bind, map_bind, map_pure,
    RpState.afterChallenge]

omit [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev] in
/-- In `Mode.commit`, every spend context emitted by `challengeOracle` carries a commitment
(`com.isSome = true`), including for unauthenticated requests (`who = none`). -/
theorem challengeOracle_commit_isSome (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (who : Option (Principal J E)) (st : GameState R J E SK Covered Ev)
    {z : (ℕ × Option R.Com × R.Tag) × GameState R J E SK Covered Ev}
    (hz : z ∈ (ProbComp.eval (challengeOracle rp sa who st)).support) :
    z.1.2.1.isSome = true := by
  simp only [challengeOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨⟨c?, r?, ss'⟩, hc, ⟨_, _⟩, -, rfl⟩ := hz
  exact computeCom_commit_isSome hmode hc

/-- In `Mode.commit`, `postOracle` immediately rejects any receipt whose spend context omits the
commitment (`req.body.com = none`), leaving the entire `GameState` untouched. -/
theorem postOracle_commit_rejects_none_com (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag)
    (hnone : req.body.com = none) (ev : Option Ev) (st : GameState R J E SK Covered Ev) :
    postOracle rp sa who req ev st = pure (false, st) := by
  simp [postOracle, postEarlyReject, hmode, hnone]

/-- When `rp.checkPresBind = true`, `postOracle` immediately rejects any receipt whose
`presentation_binding` differs from `rp.computePresBind req.hdr`, leaving `GameState` untouched. -/
theorem postOracle_rejects_presBind_mismatch (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hchk : rp.checkPresBind = true)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag)
    (hne : req.body.pb ≠ rp.computePresBind req.hdr) (ev : Option Ev)
    (st : GameState R J E SK Covered Ev) :
    postOracle rp sa who req ev st = pure (false, st) := by
  simp [postOracle, postEarlyReject, hchk, hne]

end Oracle

/-! ### Security properties and experiments -/

section Properties

variable {R : RpTypes} {J E : Type}

/-- **Property 1 (sender-level binding).** Every accepted receipt POST was accepted for the exact
sender (or `none`) that received its spend challenge. -/
def Bound (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, s.chal e.req.body.nonce = some e.sender

/-- **Property 1 (identifier-level binding).** Every accepted receipt POST was accepted for a
request with the same optional derived sender identifier as the challenged request. -/
def BoundId (ident : Principal J E → R.SenderId) (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, (s.chal e.req.body.nonce).map (Option.map ident) = some (e.sender.map ident)

/-- **Unauthenticated-request rejection.** No receipt whose spend challenge was issued to an
authenticated sender (`some p`) is ever accepted on an unauthenticated request (`none`). -/
def RejectsUnauth (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, e.sender = none → ∀ p, s.chal e.req.body.nonce ≠ some (some p)

/-- **Authenticated-for-unauthenticated rejection (reverse direction).** No receipt whose spend
challenge was issued to an unauthenticated request (`none`) is ever accepted on an authenticated
request (`some p`). -/
def RejectsAuthForUnauth (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, ∀ p, e.sender = some p → s.chal e.req.body.nonce ≠ some none

/-- **Two-way authentication-status mismatch rejection.** Whenever one of the challenged and
delivering requests was authenticated and the other was not, the receipt is rejected. -/
def RejectsAuthMismatch (s : RpState R J E) : Prop :=
  RejectsUnauth s ∧ RejectsAuthForUnauth s

/-- **Mandatory commitment in `Mode.commit`.** Every accepted receipt POST carries a commitment
(`com.isSome = true`); no spend context without a commitment is accepted. -/
def RejectsMissingCom (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, e.req.body.com.isSome = true

/-- **Bound-context unauthenticated rejection (modes other than `Mode.commit`).** No receipt
carrying a sender commitment (`com = some _`) is ever accepted on an unauthenticated request
(`none`). In `Mode.commit`, unauthenticated requests instead carry a commitment to the reserved
sentinel `none`, so `RejectsMissingCom` applies in place of `RejectsUnauthBoundCtx`. -/
def RejectsUnauthBoundCtx (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, e.sender = none → e.req.body.com = none

/-- **Single use per nonce.** Every spend-challenge nonce is accepted at most once. -/
def OnceEach (s : RpState R J E) : Prop :=
  (s.log.map fun e => e.req.body.nonce).Nodup

/-- **Receipt authenticity.** Every accepted receipt POST carries a spend context and
`presentation_binding` `(nonce, com, sc, pb)` for which the Moderator issued a receipt. -/
def ReceiptBacked (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, (e.req.body.nonce, e.req.body.com, e.req.body.sc, e.req.body.pb) ∈ s.moderated

/-- **Local presentation-binding check.** Every accepted receipt POST carries a `pb` equal to the
Relying Party's own `computePb e.req.hdr`. -/
def PresBindMatches (computePb : R.Hdr → PresentationBinding) (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, e.req.body.pb = computePb e.req.hdr

/-- **Presentation binding (Mode 2).** Every accepted receipt POST matches the Relying Party's
recomputed `computePb e.req.hdr` **and** was moderated for that exact `presentation_binding`. -/
def PresBound (computePb : R.Hdr → PresentationBinding) (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, e.req.body.pb = computePb e.req.hdr ∧
    (e.req.body.nonce, e.req.body.com, e.req.body.sc, computePb e.req.hdr) ∈ s.moderated

/-- **Property 2 (full-request vouching).** Every receipt POST accepted for an honest sender `j`
is a request (headers and body) that `j` authenticated (recorded in the final `s.sent`; this does
not forbid forwarding `j`'s entire already-authenticated POST). -/
def Vouched (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, ∀ j, e.sender = some (.honest j) → (j, e.req) ∈ s.sent

/-- **Property 2 (body/receipt vouching).** Every receipt POST accepted for an honest sender `j`
carries a receipt body that `j` authenticated (possibly with different headers, recorded in the
final `s.sent`; this does not forbid forwarding `j`'s entire already-authenticated POST). -/
def VouchedBody (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log, ∀ j, e.sender = some (.honest j) →
    ∃ req, (j, req) ∈ s.sent ∧ req.body = e.req.body

/-- Full-request vouching implies body vouching. -/
theorem Vouched.vouchedBody {s : RpState R J E} (h : Vouched s) : VouchedBody s :=
  fun e he j hj => ⟨e.req, h e he j hj, rfl⟩

/-- Identifier-level binding implies sender-level binding whenever `ident` is injective. -/
theorem BoundId.bound {ident : Principal J E → R.SenderId} (hinj : Function.Injective ident)
    {s : RpState R J E} (h : BoundId ident s) : Bound s := by
  intro e he
  have hid := h e he
  cases hc : s.chal e.req.body.nonce with
  | none => simp [hc] at hid
  | some orig =>
    simp only [hc, Option.map_some, Option.some.injEq] at hid
    exact congrArg some (Option.map_injective hinj hid)

/-- Identifier-level binding implies `RejectsUnauth` (with no injectivity assumption on `ident`). -/
theorem BoundId.rejectsUnauth {ident : Principal J E → R.SenderId} {s : RpState R J E}
    (h : BoundId ident s) : RejectsUnauth s := by
  intro e he hnone p hc
  have hid := h e he
  simp [hc, hnone] at hid

/-- Identifier-level binding implies `RejectsAuthForUnauth` (with no injectivity assumption on
`ident`). -/
theorem BoundId.rejectsAuthForUnauth {ident : Principal J E → R.SenderId} {s : RpState R J E}
    (h : BoundId ident s) : RejectsAuthForUnauth s := by
  intro e he p hp hc
  have hid := h e he
  simp [hc, hp] at hid

/-- Identifier-level binding implies two-way `RejectsAuthMismatch` (with no injectivity assumption
on `ident`). -/
theorem BoundId.rejectsAuthMismatch {ident : Principal J E → R.SenderId} {s : RpState R J E}
    (h : BoundId ident s) : RejectsAuthMismatch s :=
  ⟨h.rejectsUnauth, h.rejectsAuthForUnauth⟩

/-- Computable decision procedure for `Bound`. -/
instance instDecidableBound [DecidableEq J] [DecidableEq E] (s : RpState R J E) :
    Decidable (Bound s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log, s.chal e.req.body.nonce = some e.sender))

/-- Computable decision procedure for `BoundId`. -/
instance instDecidableBoundId [DecidableEq R.SenderId] (ident : Principal J E → R.SenderId)
    (s : RpState R J E) : Decidable (BoundId ident s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log,
    (s.chal e.req.body.nonce).map (Option.map ident) = some (e.sender.map ident)))

/-- Boolean test for whether `RejectsUnauth` is violated on `s`. -/
def unauthViolated (s : RpState R J E) : Bool :=
  s.log.any fun e => e.sender.isNone && match s.chal e.req.body.nonce with
    | some (some _) => true
    | _ => false

/-- `unauthViolated s = true` iff `¬ RejectsUnauth s`. -/
@[simp] theorem unauthViolated_eq_true_iff (s : RpState R J E) :
    unauthViolated s = true ↔ ¬ RejectsUnauth s := by
  simp only [unauthViolated, RejectsUnauth, List.any_eq_true, Bool.and_eq_true,
    Option.isNone_iff_eq_none, not_forall, not_not]
  constructor
  · rintro ⟨e, he, hnone, hc⟩
    cases hch : s.chal e.req.body.nonce with
    | none => simp [hch] at hc
    | some o =>
      cases o with
      | none => simp [hch] at hc
      | some p => exact ⟨e, he, hnone, p, hch⟩
  · rintro ⟨e, he, hnone, p, hch⟩
    exact ⟨e, he, hnone, by simp [hch]⟩

/-- Computable decision procedure for `RejectsUnauth`. -/
instance instDecidableRejectsUnauth (s : RpState R J E) : Decidable (RejectsUnauth s) :=
  decidable_of_iff (unauthViolated s = false) (by
    rw [← Bool.not_eq_true, unauthViolated_eq_true_iff, not_not])

/-- Computable decision procedure for `RejectsUnauthBoundCtx`. -/
instance instDecidableRejectsUnauthBoundCtx (s : RpState R J E) :
    Decidable (RejectsUnauthBoundCtx s) :=
  decidable_of_iff
    (∀ e ∈ s.log, e.sender.isNone = true → e.req.body.com.isNone = true)
    (by simp [RejectsUnauthBoundCtx, Option.isNone_iff_eq_none])

/-- Computable decision procedure for `OnceEach`. -/
instance instDecidableOnceEach (s : RpState R J E) : Decidable (OnceEach s) :=
  inferInstanceAs (Decidable (s.log.map fun e => e.req.body.nonce).Nodup)

/-- Boolean test for whether `RejectsAuthForUnauth` is violated on `s`. -/
def authForUnauthViolated (s : RpState R J E) : Bool :=
  s.log.any fun e => e.sender.isSome && match s.chal e.req.body.nonce with
    | some none => true
    | _ => false

/-- `authForUnauthViolated s = true` iff `¬ RejectsAuthForUnauth s`. -/
@[simp] theorem authForUnauthViolated_eq_true_iff (s : RpState R J E) :
    authForUnauthViolated s = true ↔ ¬ RejectsAuthForUnauth s := by
  simp only [authForUnauthViolated, RejectsAuthForUnauth, List.any_eq_true, Bool.and_eq_true,
    Option.isSome_iff_exists, not_forall, not_not]
  constructor
  · rintro ⟨e, he, ⟨p, hp⟩, hc⟩
    cases hch : s.chal e.req.body.nonce with
    | none => simp [hch] at hc
    | some o =>
      cases o with
      | none => exact ⟨e, he, p, hp, hch⟩
      | some _ => simp [hch] at hc
  · rintro ⟨e, he, p, hp, hch⟩
    exact ⟨e, he, ⟨p, hp⟩, by simp [hch]⟩

/-- Computable decision procedure for `RejectsAuthForUnauth`. -/
instance instDecidableRejectsAuthForUnauth (s : RpState R J E) :
    Decidable (RejectsAuthForUnauth s) :=
  decidable_of_iff (authForUnauthViolated s = false) (by
    rw [← Bool.not_eq_true, authForUnauthViolated_eq_true_iff, not_not])

/-- Computable decision procedure for `RejectsAuthMismatch`. -/
instance instDecidableRejectsAuthMismatch (s : RpState R J E) :
    Decidable (RejectsAuthMismatch s) :=
  inferInstanceAs (Decidable (RejectsUnauth s ∧ RejectsAuthForUnauth s))

/-- Computable decision procedure for `RejectsMissingCom`. -/
instance instDecidableRejectsMissingCom (s : RpState R J E) : Decidable (RejectsMissingCom s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log, e.req.body.com.isSome = true))

/-- Computable decision procedure for `ReceiptBacked`. -/
instance instDecidableReceiptBacked [DecidableEq R.Com] [DecidableEq R.Tag] (s : RpState R J E) :
    Decidable (ReceiptBacked s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log,
    (e.req.body.nonce, e.req.body.com, e.req.body.sc, e.req.body.pb) ∈ s.moderated))

/-- Computable decision procedure for `PresBindMatches`. -/
instance instDecidablePresBindMatches (computePb : R.Hdr → PresentationBinding)
    (s : RpState R J E) : Decidable (PresBindMatches computePb s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log, e.req.body.pb = computePb e.req.hdr))

/-- Computable decision procedure for `PresBound`. -/
instance instDecidablePresBound [DecidableEq R.Com] [DecidableEq R.Tag]
    (computePb : R.Hdr → PresentationBinding) (s : RpState R J E) :
    Decidable (PresBound computePb s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log, e.req.body.pb = computePb e.req.hdr ∧
    (e.req.body.nonce, e.req.body.com, e.req.body.sc, computePb e.req.hdr) ∈ s.moderated))

/-- Boolean test for `Vouched`. -/
def vouchedBool [DecidableEq J] [DecidableEq R.Hdr] [DecidableEq R.Com] [DecidableEq R.Tag]
    (s : RpState R J E) : Bool :=
  s.log.all fun e => match e.sender with
    | some (.honest j) => decide ((j, e.req) ∈ s.sent)
    | _ => true

/-- `vouchedBool s = true` iff `Vouched s`. -/
@[simp] theorem vouchedBool_eq_true_iff [DecidableEq J] [DecidableEq R.Hdr] [DecidableEq R.Com]
    [DecidableEq R.Tag] (s : RpState R J E) : vouchedBool s = true ↔ Vouched s := by
  simp only [vouchedBool, Vouched, List.all_eq_true]
  constructor
  · intro h e he j hj
    have := h e he
    simpa [hj] using this
  · intro h e he
    cases hs : e.sender with
    | none => rfl
    | some p =>
      cases p with
      | honest j => simpa using h e he j hs
      | corrupt _ => rfl

/-- Computable decision procedure for `Vouched`. -/
instance instDecidableVouched [DecidableEq J] [DecidableEq R.Hdr] [DecidableEq R.Com]
    [DecidableEq R.Tag] (s : RpState R J E) : Decidable (Vouched s) :=
  decidable_of_iff (vouchedBool s = true) (vouchedBool_eq_true_iff s)

/-- Boolean test for `VouchedBody`. -/
def vouchedBodyBool [DecidableEq J] [DecidableEq R.Com] [DecidableEq R.Tag]
    (s : RpState R J E) : Bool :=
  s.log.all fun e => match e.sender with
    | some (.honest j) => s.sent.any fun o => decide (o.1 = j ∧ o.2.body = e.req.body)
    | _ => true

/-- `vouchedBodyBool s = true` iff `VouchedBody s`. -/
@[simp] theorem vouchedBodyBool_eq_true_iff [DecidableEq J] [DecidableEq R.Com]
    [DecidableEq R.Tag] (s : RpState R J E) : vouchedBodyBool s = true ↔ VouchedBody s := by
  simp only [vouchedBodyBool, VouchedBody, List.all_eq_true]
  constructor
  · intro h e he j hj
    have := h e he
    simp only [hj, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨j', req⟩, hmem, rfl, hb⟩ := this
    exact ⟨req, hmem, hb⟩
  · intro h e he
    cases hs : e.sender with
    | none => rfl
    | some p =>
      cases p with
      | honest j =>
        obtain ⟨req, hmem, hb⟩ := h e he j hs
        exact List.any_eq_true.mpr ⟨(j, req), hmem, by simp [hb]⟩
      | corrupt _ => rfl

/-- Computable decision procedure for `VouchedBody`. -/
instance instDecidableVouchedBody [DecidableEq J] [DecidableEq R.Com] [DecidableEq R.Tag]
    (s : RpState R J E) : Decidable (VouchedBody s) :=
  decidable_of_iff (vouchedBodyBool s = true) (vouchedBodyBool_eq_true_iff s)

end Properties

section Experiments

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Experiment measuring violation of sender-level binding (`¬ Bound`). -/
def bindingExp [DecidableEq E] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ Bound st.rp)) A

/-- Experiment measuring violation of identifier-level binding (`¬ BoundId sa.ident`). -/
def bindingIdExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ BoundId sa.ident st.rp)) A

/-- Experiment measuring acceptance of an authenticated challenge's receipt on an unauthenticated
request (`¬ RejectsUnauth`). -/
def unauthExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ RejectsUnauth st.rp)) A

/-- Experiment measuring acceptance of a commitment-carrying receipt on an unauthenticated request
(`¬ RejectsUnauthBoundCtx`). -/
def unauthBoundCtxExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ RejectsUnauthBoundCtx st.rp)) A

/-- Experiment measuring violation of single-use-per-nonce (`¬ OnceEach`). -/
def onceEachExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ OnceEach st.rp)) A

/-- Experiment measuring violation of receipt authenticity (`¬ ReceiptBacked`). -/
def receiptExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ ReceiptBacked st.rp)) A

/-- Experiment measuring violation of full-request vouching (`¬ Vouched`). -/
def vouchedExp [DecidableEq R.Hdr] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ Vouched st.rp)) A

/-- Experiment measuring violation of body-level vouching (`¬ VouchedBody`). -/
def vouchedBodyExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ VouchedBody st.rp)) A

/-- Experiment measuring violation of joint binding and full-request vouching
(`¬ (Bound ∧ Vouched)`). -/
def boundAndVouchedExp [DecidableEq E] [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ (Bound st.rp ∧ Vouched st.rp))) A

/-- Experiment measuring acceptance of an unauthenticated challenge's receipt on an authenticated
request (`¬ RejectsAuthForUnauth`). -/
def authForUnauthExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ RejectsAuthForUnauth st.rp)) A

/-- Experiment measuring either direction of authentication-status mismatch
(`¬ RejectsAuthMismatch`). -/
def authMismatchExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ RejectsAuthMismatch st.rp)) A

/-- Experiment measuring acceptance of a spend context without a commitment
(`¬ RejectsMissingCom`). -/
def missingComExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ RejectsMissingCom st.rp)) A

/-- Experiment measuring violation of the local `presentation_binding` equality check
(`¬ PresBindMatches rp.computePresBind`). -/
def presBindMatchExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ PresBindMatches rp.computePresBind st.rp)) A

/-- Experiment measuring violation of Mode 2 presentation binding
(`¬ PresBound rp.computePresBind`). -/
def presBoundExp (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ PresBound rp.computePresBind st.rp)) A

/-- Experiment measuring violation of joint sender binding and presentation binding
(`¬ (Bound ∧ PresBound rp.computePresBind)`). -/
def boundAndPresBoundExp [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ (Bound st.rp ∧ PresBound rp.computePresBind st.rp))) A

/-- Experiment measuring violation of joint sender binding, presentation binding, and full-request
vouching (`¬ (Bound ∧ PresBound rp.computePresBind ∧ Vouched)`). -/
def boundPresBoundAndVouchedExp [DecidableEq E] [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st =>
    decide (¬ (Bound st.rp ∧ PresBound rp.computePresBind st.rp ∧ Vouched st.rp))) A

end Experiments

/-! ### Shared `runState` and `Credential.Reduction` rewrite helpers -/

/-- Running `ProbOracleComp.sample p >>= f` in `StateT σ ProbComp` binds `p` directly without
modifying the state `s`. -/
theorem runState_sample_bind_eq {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α)
    (f : α → ProbOracleComp spec γ) (s : σ) :
    ((ProbOracleComp.sample p >>= f).runState O).run s =
      p >>= fun a => ((f a).runState O).run s := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind]

/-- Running `ProbOracleComp.query q >>= f` in `StateT σ ProbComp` invokes `O q s` and continues
with the returned answer and updated state. -/
theorem runState_query_bind_eq {Q σ γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec γ) (s : σ) :
    ((ProbOracleComp.query q >>= f).runState O).run s =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

/-- Running `pure a` in `StateT σ ProbComp` returns `(a, s)`. -/
theorem runState_pure_eq {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    ((pure a : ProbOracleComp spec α).runState O).run s = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

/-- Unfold `(red.game P).oracleLaw` as a `ProbComp.eval` of `red.handler` executed with
`P.oracle`. -/
theorem red_oracleLaw_eq {Q Q' ρ σ Pub' Pub'' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (red : Credential.Reduction spec spec' ρ Pub' Pub'' Out Out')
    (P : OracleGame spec' σ Pub'' Out') (q : Q) (rs : ρ × σ) :
    (red.game P).oracleLaw q rs =
      ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
        ((red.handler q rs.1).runState P.oracle).run rs.2) := rfl

end MoleSpec.RequestBinding.Sender
