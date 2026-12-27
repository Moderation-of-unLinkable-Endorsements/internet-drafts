module

public import MoleSpec.RequestBinding.Sender.Defs
public import MoleSpec.RequestBinding.Sender.Encoding
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Primitives.PRF.Lazy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Property 3: the spend context hides the sender from the Moderator

In `Mode.commit`, the Moderator receives every spend context `(nonce, commitment, tag)` and, in a
shared-key MAC deployment, holds the shared RP–Moderator key `k`. Because candidate sender
identifiers are often public (for example, Web Bot Auth keys in a directory), hiding must come
from the per-challenge salt, kept secret from the Moderator (and derived under an independent
RP-only key `k_rp ≠ k` when using a PRF).

This module defines the multi-challenge adaptive Moderator indistinguishability game
`senderHidingGame`:

* At initialization, the malicious Moderator receives `(ck, authPub, k)` — the commitment public
  key, the authenticator's public parameters, and the **full** RP–Moderator key `k` (conservative
  for asymmetric-signature deployments, exact for shared-key HMAC). It does **not** receive the
  salt source's private state (such as `k_rp`).
* On each adaptive query `⟨nonce, left, right⟩`, if `nonce` has not been queried before, the RP
  obtains the salt `r` for `nonce`, computes `c = H.com ck (if b then right else left) r`, issues
  the full spend-context authenticator tag `sc` under `k` for `mkSpend nonce c`, and returns
  `some (c, sc)`. Repeated nonces return `none`, modeling any adaptive sequence of distinct nonces
  (including counter nonces `0, 1, 2, ...` and arbitrary distinct 32-octet nonces; linking two
  spends is the special case of querying `(n₀, id, id)` and `(n₁, id, id')`).

## Main results

* `hiding_keep`, `hiding_keep_computeCom`: in `Mode.keep`, the spend context carries no commitment,
  so the Moderator's distinguishing advantage is `0` unconditionally (even for unbounded
  adversaries, and including authenticated-versus-unauthenticated presence in
  `hiding_keep_computeCom`).
* `hiding_fresh_eq`, `hiding_fresh`: with `SaltSource.fresh H.openGen`, a `q`-query Moderator's
  advantage equals (hence is at most) `q` times the single-commitment hiding advantage of
  `senderHideOneRed` in `cslib-frontier`'s `Commitment.Scheme.hidingExperiment`, via
  `Credential.hideAdv_eq_mul_hidingExperiment` (`Commitment.adaptiveMultiCommit_hiding_eq`).
* `hiding_prf`: with `SaltSource.prf keyGenRp F enc` (for any injective `enc : Nonce → In` and
  `k_rp` sampled independently of `k`, and uniform `H.openGen`), a `q`-query Moderator's advantage
  is bounded by two `q`-query `Cslib.Crypto.PRF.prfAdvantage` terms (worlds `false` and `true`)
  plus `q` times `Commitment.Scheme.hidingExperiment` advantage.
* `prfAdvantage_uniform_eq_advantage`, `hiding_prf_finite`: exact bridge to finite-domain
  `Cslib.Crypto.PRF.advantage` when `K_rp` and `In` are finite and `keyGenRp = ProbComp.uniform`.
* `hiding_prf_draft`, `hiding_prf_draft_fixed`: specializations to the exact proposed encoding
  `senderSaltInput nonce = "MOLE-Sender-Salt-v1" || 0x00 || nonce` (arbitrary-length `OctetString`
  nonces and fixed-length `FixedBytes n` nonces such as `n = 32`).
* **Authenticated-or-not hiding (`Option SenderId` and `Mode.commit`):** `OptHideQuery`,
  `OptHideAdversary`, `comapHideAdv`, `hiding_auth_of_opt`, `hiding_opt_fresh_eq`,
  `hiding_opt_fresh`, `hiding_opt_prf`, `hiding_opt_prf_finite`, `hiding_opt_prf_draft`,
  `hiding_opt_prf_draft_32` instantiate `senderHidingGame` over `Option SenderId` (comparing any
  two of `some id` and `none`, including authenticated versus unauthenticated, with `none` as the
  reserved unauthenticated sender identifier). `computeComToHideAdv`,
  `eval_senderHidingComputeComGame_commit`, `hiding_commit_computeCom_fresh_eq`,
  `hiding_commit_computeCom_fresh`, `hiding_commit_computeCom_prf`, and
  `hiding_commit_computeCom_prf_draft` prove the same directly for `senderHidingComputeComGame` in
  `Mode.commit` (wired through `computeCom` over `Option (Principal J E)`). For the ablated
  `Mode.commitOmitUnauth`, `omission_leaks_computeCom` in `Moderator.lean` shows advantage `1`.
* **Standard-model PRF hiding for HMAC-based commitments:** `hmacCommitPrfDist`,
  `isQueryBounded_hmacCommitPrfDist` (1 query), and `hmacCommitment_hiding_le_prf` reduce
  single-commitment `Commitment.Scheme.hidingExperiment` of any PRF-based commitment
  `com () m r = F r (enc m)` with uniform `r` to two 1-query `PRF.prfAdvantage` terms of `F`, with
  no random-oracle assumption. `hiding_opt_prf_hmac32` (32-octet `SenderNonce` and
  `senderSaltInput32`) and `hiding_commit_computeCom_prf_hmac32` (wired through `computeCom` in
  `Mode.commit`) reduce full multi-challenge adaptive hiding of the HMAC-SHA-256 commitment variant
  (`salt = saltHmac k_rp ...`, `commitment = commitHmac salt (senderHmacCommitInput ...)`) entirely
  to standard-model `PRF.prfAdvantage` for `k_rp` and `salt`.
* `isQueryBounded_hideAdvRed`, `isQueryBounded_prfDist`, `isQueryBounded_comapHideAdv`,
  `isQueryBounded_computeComToHideAdv`, `isQueryBounded_hmacCommitPrfDist`: explicit query bounds on
  all oracle reductions.
* `sharedKeyHidingGame`, `sharedKeyHidingAdv`: the broken variant reusing `k_rp = k`, shown in
  `Necessity.lean` to have advantage `1 - sameSaltBindAdv` for any `id₀ ≠ id₁`
  (`shared_key_breaks_hiding_eq`, `shared_key_breaks_hiding_ge`), and advantage `1` under a
  support-wide non-collision premise `hne` (`shared_key_breaks_hiding`, stronger than computational
  binding and not guaranteed for compressing hashes such as SHA-256).

## Scope boundaries

* **Nonce uniqueness:** `senderHidingGame` enforces distinct nonces by returning `none` on a repeat.
  A stateless RP that samples uniform random nonces from `FixedBytes 32` instead of using a counter
  incurs an additional birthday-collision term of at most `q * (q - 1) / 2 ^ 257` (not mechanized
  here), because a repeated nonce repeats the PRF-derived salt; see `repeated_salt_breaks_hiding`
  and `repeated_salt_breaks_hiding_eq` in `Necessity.lean` for the attack when a salt repeats.
* **Authenticated-versus-unauthenticated presence:** Because `Mode.commit` commits to
  `Option SenderId` on **every** spend context (mapping `none` to the reserved unauthenticated
  identifier such as `"none" || 0x00`), `hiding_opt_*` and `hiding_commit_computeCom_*` hide both
  *which* sender was challenged and *whether* the request was authenticated (provided the
  commitment and tag have sender-independent length and structure, as in `boundSpendContext32`).
  Omitting the commitment on unauthenticated requests (`Mode.commitOmitUnauth`) leaks that bit with
  advantage `1` (`omission_leaks_computeCom` in `Moderator.lean`).
* **Honest Relying Party:** `senderHidingGame` assumes an honest RP that samples `k_rp`
  independently of `k` and commits faithfully. Because the spend context is opaque to the Client, a
  malicious RP can reveal `sender_id` (or authentication status) to the Moderator without the
  Client detecting it.
* **No `post` (redemption) oracle, sender collusion, or side channels:** `senderHidingGame` gives
  the Moderator no `response_url` oracle. *Any* malicious Moderator (whether in a shared-key MAC
  deployment holding `k` or in an asymmetric-signature deployment holding its own receipt-signing
  key) that also controls or colludes with a candidate sender `id₀` can issue a receipt for a seen
  spend context `(n, c, sc)` and POST it as `id₀` to test whether `n` was challenged to `id₀` (in
  both `Mode.commit` and `Mode.keep`). In particular, on a mixed `allowUnauth = true` endpoint,
  anyone can POST as `none`, so any Moderator can actively probe whether a seen spend context was
  for an unauthenticated request by issuing a receipt for it and delivering it unauthenticated (a
  special case of colluding with the candidate sender `none`; if accepted, this consumes the nonce
  so the honest Client's own delivery then fails, whereas an endpoint with `allowUnauth = false`
  leaves nothing to probe as `none`). Ambient credentials or signatures sent to the Moderator
  (sidecar isolation) and network/timing metadata are likewise outside the game.
* **Plain SHA-256 vs. HMAC-SHA-256 commitment hiding:** for the plain-hash `draftHashCommitment`
  instantiated with SHA-256, `hiding_prf*` assumes `Commitment.Scheme.hidingExperiment` directly
  (no random-oracle-model hiding proof is mechanized here; only its binding reduction to
  `hashCollExp` is proved, in `Instances.lean`). For the additive HMAC-SHA-256 commitment variant
  (`HMAC-SHA-256(salt, "MOLE-Sender-Commitment-v1" || 0x00 || sender_id)`),
  `hmacCommitment_hiding_le_prf`, `hiding_opt_prf_hmac32`, and
  `hiding_commit_computeCom_prf_hmac32` discharge `hidingExperiment` directly in the standard model
  to 1-query `PRF.prfAdvantage` under a uniform 32-octet `salt`, with no random-oracle assumption.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### The adaptive Moderator hiding game -/

/-- A single challenge query from the malicious Moderator: a nonce and two candidate sender
identifiers of arbitrary type `SenderId`. Instantiate `SenderId` with `Option X` (see
`OptHideQuery`) to compare authenticated and unauthenticated requests (`some x` vs. `none`) in
`Mode.commit`. -/
structure HideQuery (Nonce SenderId : Type) where
  /-- The spend-challenge nonce (must be fresh; repeated nonces return `none`). -/
  nonce : Nonce
  /-- Candidate sender identifier committed in world `b = false`. -/
  left : SenderId
  /-- Candidate sender identifier committed in world `b = true`. -/
  right : SenderId
  deriving DecidableEq, Repr

/-- Select the candidate sender identifier for challenge bit `b`. -/
def HideQuery.select {Nonce SenderId : Type} (q : HideQuery Nonce SenderId) (b : Bool) :
    SenderId :=
  if b then q.right else q.left

/-- Public input handed to the malicious Moderator: commitment public key, authenticator public
parameters, and the shared RP–Moderator authenticator key `k`. -/
abbrev HidePub (CK PA K : Type) : Type := CK × PA × K

/-- Oracle interface of `senderHidingGame`: each query returns `some (commitment, tag)` for a fresh
nonce, or `none` for a repeated nonce. -/
abbrev HideSpec (Nonce SenderId C T : Type) : HideQuery Nonce SenderId → Type :=
  fun _ => Option (C × T)

/-- A malicious Moderator adversary in `senderHidingGame`. -/
abbrev HideAdversary (CK PA K Nonce SenderId C T : Type) : Type :=
  HidePub CK PA K → ProbOracleComp (HideSpec Nonce SenderId C T) Bool

/-- Challenger state of `senderHidingGame`. -/
structure HideState (CK K Nonce SaltSt V T : Type) where
  /-- The commitment public key. -/
  ck : CK
  /-- The shared RP–Moderator authenticator key `k` (also given to the Moderator). -/
  authKey : K
  /-- The private state of the RP's salt source (not given to the Moderator, except when `k_rp = k`
  in `sharedKeyHidingGame`). -/
  saltSt : SaltSt
  /-- Nonces already answered in this run. -/
  seen : List Nonce := []
  /-- Spend-context issuance log passed to `msch.issue`. -/
  authLog : List (Issued Unit V T) := []

/-- Oracle procedure of `senderHidingGame` (shared verbatim by `sharedKeyHidingGame`). -/
def senderHidingOracle {CK SenderId C Salt SaltSt K PA V T Nonce : Type} [DecidableEq Nonce]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (saltGet : Nonce → StateT SaltSt ProbComp Salt) (b : Bool)
    (q : HideQuery Nonce SenderId) :
    StateT (HideState CK K Nonce SaltSt V T) ProbComp (Option (C × T)) := fun st =>
  if q.nonce ∈ st.seen then
    pure (none, st)
  else do
    let (r, ss') ← saltGet q.nonce st.saltSt
    let c := H.com st.ck (q.select b) r
    let v := mkSpend q.nonce c
    let sc ← msch.issue st.authKey st.authLog () v
    pure (some (c, sc), { st with
      saltSt := ss'
      seen := q.nonce :: st.seen
      authLog := st.authLog ++ [⟨(), v, sc⟩] })

/-- **Multi-challenge adaptive Moderator hiding game.** Samples `ck`, `(authPub, ks)`, and the
salt source's initial state **independently**, gives `(ck, authPub, ks ())` to the Moderator, and
answers fresh-nonce queries with `(commitment, spend_context_tag)` for `q.select b`. Parametric in
`SenderId` (instantiate with `Option X` via `OptHideQuery` / `hiding_opt_*` to include
authenticated-versus-unauthenticated comparisons). Assumes an honest RP and provides no `post`
(redemption) oracle; see the module's `Scope boundaries` section. -/
def senderHidingGame {CK SenderId C Salt SaltSt K PA V T Nonce : Type} [DecidableEq Nonce]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt) (b : Bool) :
    OracleGame (HideSpec Nonce SenderId C T) (HideState CK K Nonce SaltSt V T)
      (HidePub CK PA K) Bool where
  init := do
    let ck ← H.keyGen
    let ak ← msch.keyGen
    let ss ← salts.init
    pure ((ck, ak.1, ak.2 ()), ⟨ck, ak.2 (), ss, [], []⟩)
  oracle := senderHidingOracle H msch mkSpend salts.get b
  finish b' _ := b'

/-- The Moderator's distinguishing advantage in `senderHidingGame`. -/
noncomputable def senderHidingAdv {CK SenderId C Salt SaltSt K PA V T Nonce : Type}
    [DecidableEq Nonce]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt)
    (A : HideAdversary CK PA K Nonce SenderId C T) : ℝ≥0 :=
  Adv[(senderHidingGame H msch mkSpend salts false).run A,
    (senderHidingGame H msch mkSpend salts true).run A]

/-- The broken shared-key variant of `senderHidingGame` where the RP reuses the shared
RP–Moderator key `k` as the PRF key `k_rp` (`salt = F k (enc nonce)`). It uses the exact same
`senderHidingOracle` as `senderHidingGame`, differing only in setting `saltSt := ak.2 ()`. -/
def sharedKeyHidingGame {CK SenderId C Salt K PA V T Nonce In : Type} [DecidableEq Nonce]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (b : Bool) :
    OracleGame (HideSpec Nonce SenderId C T) (HideState CK K Nonce K V T)
      (HidePub CK PA K) Bool where
  init := do
    let ck ← H.keyGen
    let ak ← msch.keyGen
    pure ((ck, ak.1, ak.2 ()), ⟨ck, ak.2 (), ak.2 (), [], []⟩)
  oracle := senderHidingOracle H msch mkSpend (fun n k => pure (F k (enc n), k)) b
  finish b' _ := b'

/-- The Moderator's distinguishing advantage when `k_rp = k`. -/
noncomputable def sharedKeyHidingAdv {CK SenderId C Salt K PA V T Nonce In : Type}
    [DecidableEq Nonce]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In)
    (A : HideAdversary CK PA K Nonce SenderId C T) : ℝ≥0 :=
  Adv[(sharedKeyHidingGame H msch mkSpend F enc false).run A,
    (sharedKeyHidingGame H msch mkSpend F enc true).run A]

/-- Uniform-bit guessing experiment built from a pair of left/right experiments `e : Bool →
Experiment`: draw `b` uniformly from `Bool`, run `e b`, and win when the output equals `b`. -/
def guessingExp (e : Bool → Experiment) : Experiment := do
  let i ← ProbComp.unifFin 1
  let b := decide (i = 1)
  let g ← e b
  pure (g == b)

/-- If a distinguisher always outputs `false` in world `false` and `true` in world `true`, it wins
`guessingExp` with probability `1`. -/
theorem pr_guessingExp_eq_one {e : Bool → Experiment}
    (h0 : ∀ g ∈ (ProbComp.eval (e false)).support, g = false)
    (h1 : ∀ g ∈ (ProbComp.eval (e true)).support, g = true) :
    Pr[guessingExp e] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun res hres => ?_
  simp only [guessingExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨i, -, g, hg, rfl⟩ := hres
  fin_cases i
  · simp [h0 g hg]
  · simp [h1 g hg]

/-! ### Stateful hiding (`Mode.keep`) -/

/-- Standalone arbitrary-`Nonce` Moderator hiding game abstracting `Mode.keep`: the spend context
carries no commitment (only the nonce and the tag on `mkUnbound nonce`), regardless of `b`. For the
variant wired directly through `computeCom` over `Option (Principal J E)`, see
`senderHidingComputeComGame` and `hiding_keep_computeCom` (as well as `computeCom_keep` and
`challengeOracle_keep_indep_sender`). -/
def senderHidingKeepGame {SenderId K PA V T Nonce : Type} [DecidableEq Nonce]
    (msch : AuthScheme Unit K PA V T) (mkUnbound : Nonce → V) (_b : Bool) :
    OracleGame (fun _ : HideQuery Nonce SenderId => Option T)
      (K × List Nonce × List (Issued Unit V T)) (PA × K) Bool where
  init := do
    let ak ← msch.keyGen
    pure ((ak.1, ak.2 ()), (ak.2 (), [], []))
  oracle q := fun ⟨k, seen, log⟩ =>
    if q.nonce ∈ seen then pure (none, (k, seen, log))
    else do
      let v := mkUnbound q.nonce
      let sc ← msch.issue k log () v
      pure (some sc, (k, q.nonce :: seen, log ++ [⟨(), v, sc⟩]))
  finish b' _ := b'

/-- **Perfect hiding in `Mode.keep`.** Because the spend context holds nothing about the sender,
the Moderator's distinguishing advantage is `0` unconditionally (even for unbounded
adversaries). -/
theorem hiding_keep {SenderId K PA V T Nonce : Type} [DecidableEq Nonce]
    (msch : AuthScheme Unit K PA V T) (mkUnbound : Nonce → V)
    (A : PA × K → ProbOracleComp (fun _ : HideQuery Nonce SenderId => Option T) Bool) :
    Adv[(senderHidingKeepGame msch mkUnbound false).run A,
      (senderHidingKeepGame msch mkUnbound true).run A] = 0 :=
  Game.advantage_self _

/-- Moderator hiding game wired directly through `computeCom` over `Option (Principal J E)`
(covering both authenticated and unauthenticated challenges, `some _` versus `none`). On each fresh
nonce it calls `computeCom` for `q.select b` and issues the `Msg.spend` tag under `rp.msch`. -/
def senderHidingComputeComGame {R : RpTypes} {J E : Type}
    (rp : RpConfig R) (ident : Principal J E → R.SenderId) (b : Bool) :
    OracleGame (fun _ : HideQuery ℕ (Option (Principal J E)) => Option (Option R.Com × R.Tag))
      (HideState R.CK R.AuthKey ℕ R.SaltSt (Msg R.Com R.Tag) R.Tag)
      (HidePub R.CK R.AuthPub R.AuthKey) Bool where
  init := do
    let ck ← rp.commit.keyGen
    let ak ← rp.msch.keyGen
    let ss ← rp.salts.init
    pure ((ck, ak.1, ak.2 ()), ⟨ck, ak.2 (), ss, [], []⟩)
  oracle q := fun st =>
    if q.nonce ∈ st.seen then pure (none, st)
    else do
      let (c?, _, ss') ← computeCom rp ident st.ck q.nonce (q.select b) st.saltSt
      let v : Msg R.Com R.Tag := .spend q.nonce c?
      let sc ← rp.msch.issue st.authKey st.authLog () v
      pure (some (c?, sc), { st with
        saltSt := ss'
        seen := q.nonce :: st.seen
        authLog := st.authLog ++ [⟨(), v, sc⟩] })
  finish b' _ := b'

/-- **Perfect hiding in `Mode.keep` (wired through `computeCom`, including authentication
presence).** When `rp.mode = .keep`, `computeCom_keep` guarantees `computeCom` emits `none` for
every `Option (Principal J E)`, so the Moderator's distinguishing advantage is `0` unconditionally
(even for unbounded adversaries, and even between `some _` and `none`). -/
theorem hiding_keep_computeCom {R : RpTypes} {J E : Type}
    (rp : RpConfig R) (ident : Principal J E → R.SenderId) (hmode : rp.mode = .keep)
    (A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool) :
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] = 0 := by
  have heq : senderHidingComputeComGame rp ident false =
      senderHidingComputeComGame rp ident true := by
    simp only [senderHidingComputeComGame, computeCom_keep rp ident hmode]
  rw [heq]
  exact Game.advantage_self _

/-! ### Fresh-salt hiding (`hiding_fresh`) -/

private theorem lookup_eq_none_of_not_mem_fst {α β : Type} [DecidableEq α]
    {l : List (α × β)} {a : α} (h : ∀ p ∈ l, p.1 ≠ a) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    have hne : a ≠ k := (h (k, v) List.mem_cons_self).symm
    simp only [List.lookup, beq_false_of_ne hne]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Local state of `hideRed`: the locally sampled shared key `k`, the seen nonces, and the
authenticator issuance log. -/
structure HideSimState (K Nonce V T : Type) where
  /-- Locally sampled RP–Moderator key `k`. -/
  authKey : K
  /-- Nonces already answered. -/
  seen : List Nonce := []
  /-- Spend-context issuance log. -/
  authLog : List (Issued Unit V T) := []

section FreshHiding

variable {CK SenderId C Salt K PA V T Nonce : Type} [DecidableEq Nonce]

/-- Explicit stateful reduction from `senderHidingGame` (with `SaltSource.fresh H.openGen`) to
`Credential.hideGame H`. Given `ck`, it samples `msch.keyGen` locally, hands `(ck, authPub, k)` to
the Moderator, and forwards each fresh-nonce pair `(q.left, q.right)` to the commitment-hiding
oracle. -/
def hideRed (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) :
    Credential.Reduction (HideSpec Nonce SenderId C T) (fun _ : SenderId × SenderId => C)
      (HideSimState K Nonce V T) (HidePub CK PA K) CK Bool Bool where
  init ck := do
    let ak ← msch.keyGen
    pure ((ck, ak.1, ak.2 ()), ⟨ak.2 (), [], []⟩)
  handler q := fun ρ =>
    if q.nonce ∈ ρ.seen then
      pure (none, ρ)
    else do
      let c ← ProbOracleComp.query (spec := fun _ : SenderId × SenderId => C) (q.left, q.right)
      let v := mkSpend q.nonce c
      let sc ← ProbOracleComp.sample (msch.issue ρ.authKey ρ.authLog () v)
      pure (some (c, sc), { ρ with
        seen := q.nonce :: ρ.seen
        authLog := ρ.authLog ++ [⟨(), v, sc⟩] })
  out b' _ := b'

/-- The multi-commitment hiding adversary produced by `hideRed`. -/
def hideAdvRed (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    CK → ProbOracleComp (fun _ : SenderId × SenderId => C) Bool :=
  (hideRed msch mkSpend).adv A

/-- `hideAdvRed` makes at most `q` commitment-hiding queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_hideAdvRed (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    {A : HideAdversary CK PA K Nonce SenderId C T} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (ck : CK) :
    (hideAdvRed msch mkSpend A ck).IsQueryBounded q := by
  unfold hideAdvRed
  simpa only [Nat.one_mul] using
    (hideRed msch mkSpend).isQueryBounded_adv (k := 1) (fun qr ρ => by
      dsimp only [hideRed]
      split_ifs
      · exact .pure _ 1
      · refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => ?_
        exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0) hA ck

/-- Single-commitment `TwoStage` hiding reduction wrapping `Credential.hideOneReduction`
(`Commitment.slotHidingReduction`) around `hideAdvRed`. -/
def senderHideOneRed [DecidableEq C] (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) (q : ℕ)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    TwoStage CK (MessagePair SenderId) C Bool (Commitment.MultiCommitCont C) :=
  Credential.hideOneReduction H hId defaultId q (hideAdvRed msch mkSpend A)

/-- `senderHidingGame` with `SaltSource.fresh H.openGen` has the exact same outcome distribution as
`Credential.hideGame H` against `hideAdvRed` (because repeated nonces are refused, every `memoize`
lookup misses and draws a fresh opening from `H.openGen`). -/
theorem eval_senderHidingGame_fresh (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) (b : Bool)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    ProbComp.eval ((senderHidingGame H msch mkSpend (SaltSource.fresh H.openGen) b).run A) =
      ProbComp.eval ((Credential.hideGame H b).run (hideAdvRed msch mkSpend A)) := by
  rw [hideAdvRed, ← Credential.Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
  let rep : HideState CK K Nonce (List (Nonce × Salt)) V T → HideSimState K Nonce V T × CK :=
    fun st => (⟨st.authKey, st.seen, st.authLog⟩, st.ck)
  let I : HideState CK K Nonce (List (Nonce × Salt)) V T → Prop :=
    fun st => ∀ p ∈ st.saltSt, p.1 ∈ st.seen
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (senderHidingGame H msch mkSpend (SaltSource.fresh H.openGen) b)
    ((hideRed msch mkSpend).game (Credential.hideGame H b)) rep I
    (by
      simp only [senderHidingGame, SaltSource.fresh, Credential.Reduction.game, hideRed,
        Credential.hideGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, rep])
    (by
      intro ps hps
      simp only [senderHidingGame, SaltSource.fresh, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, _, rfl, rfl⟩ := hps
      simp [I])
    (fun q st hI => by
      by_cases hseen : q.nonce ∈ st.seen
      · refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq]
          simp [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, hideRed, hseen, rep,
            PMF.pure_map]
        · intro z hz
          simp only [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, hseen, ↓reduceIte,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz; exact hI
      · have hmiss : st.saltSt.lookup q.nonce = none :=
          lookup_eq_none_of_not_mem_fst fun p hp heq => hseen (heq ▸ hI p hp)
        refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq]
          simp only [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, SaltSource.fresh,
            memoize, hseen, ↓reduceIte, hmiss, hideRed, Credential.hideGame, rep,
            runState_query_bind_eq, runState_sample_bind_eq, runState_pure_eq, bind_assoc,
            pure_bind, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, Prod.map_apply, id_eq, HideQuery.select]
        · intro z hz
          simp only [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, SaltSource.fresh,
            memoize, hseen, ↓reduceIte, hmiss, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨⟨r, ss'⟩, ⟨r', -, hr, rfl⟩, sc, -, rfl⟩ := hz
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hI p hp)) A
  rw [← hlaw, PMF.map_comp]
  rfl

/-- **Hiding with fresh salts (exact hybrid identity).** For any `q`-query Moderator `A` (holding
the shared RP–Moderator key `k`), `senderHidingAdv` with `SaltSource.fresh H.openGen` equals `q`
times the single-commitment hiding advantage of `senderHideOneRed` in `cslib-frontier`'s
`Commitment.Scheme.hidingExperiment`. -/
theorem hiding_fresh_eq [DecidableEq C] (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) {q : ℕ}
    (A : HideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.fresh H.openGen) A =
      (q : ℝ≥0) * Adv[
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) false,
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) true] := by
  unfold senderHidingAdv
  rw [eval_senderHidingGame_fresh H msch mkSpend false A,
    eval_senderHidingGame_fresh H msch mkSpend true A]
  exact Credential.hideAdv_eq_mul_hidingExperiment H hId defaultId
    (hideAdvRed msch mkSpend A) fun ck _ => isQueryBounded_hideAdvRed msch mkSpend hA ck

/-- **Hiding with fresh salts.** Inequality form of `hiding_fresh_eq`: the Moderator's advantage is
at most `q` times the single-commitment hiding advantage in `Commitment.Scheme.hidingExperiment`. -/
theorem hiding_fresh [DecidableEq C] (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) {q : ℕ}
    (A : HideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.fresh H.openGen) A ≤
      (q : ℝ≥0) * Adv[
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) false,
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) true] :=
  (hiding_fresh_eq H hId defaultId msch mkSpend A hA).le

end FreshHiding

/-! ### PRF-derived salt hiding (`hiding_prf`) -/

/-- Local state of `prfRed`: commitment key, shared RP–Moderator key, seen nonces, and issuance
log. -/
structure PrfSimState (CK K Nonce V T : Type) where
  /-- Locally sampled commitment key. -/
  ck : CK
  /-- Locally sampled shared RP–Moderator key `k` (independent of `k_rp`). -/
  authKey : K
  /-- Nonces already answered. -/
  seen : List Nonce := []
  /-- Spend-context issuance log. -/
  authLog : List (Issued Unit V T) := []

section PrfHiding

variable {CK SenderId C Salt K Krp PA V T Nonce In : Type} [DecidableEq Nonce]

/-- Explicit stateful reduction from `senderHidingGame` (in world `b`) to the single-key PRF oracle
`In → Salt`. It samples `ck` and the shared RP–Moderator key `k` locally (independent of `k_rp`),
gives `(ck, authPub, k)` to `A`, and queries the PRF oracle at `enc q.nonce` once per fresh
nonce. -/
def prfRed (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (enc : Nonce → In) (b : Bool) :
    Credential.Reduction (HideSpec Nonce SenderId C T) (fun _ : In => Salt)
      (PrfSimState CK K Nonce V T) (HidePub CK PA K) Unit Bool Bool where
  init _ := do
    let ck ← H.keyGen
    let ak ← msch.keyGen
    pure ((ck, ak.1, ak.2 ()), ⟨ck, ak.2 (), [], []⟩)
  handler q := fun ρ =>
    if q.nonce ∈ ρ.seen then
      pure (none, ρ)
    else do
      let r ← ProbOracleComp.query (spec := fun _ : In => Salt) (enc q.nonce)
      let c := H.com ρ.ck (q.select b) r
      let v := mkSpend q.nonce c
      let sc ← ProbOracleComp.sample (msch.issue ρ.authKey ρ.authLog () v)
      pure (some (c, sc), { ρ with
        seen := q.nonce :: ρ.seen
        authLog := ρ.authLog ++ [⟨(), v, sc⟩] })
  out b' _ := b'

/-- The PRF distinguisher `ProbOracleComp (fun _ : In => Salt) Bool` produced by `prfRed` in world
`b`. -/
def prfDist (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (enc : Nonce → In) (b : Bool) (A : HideAdversary CK PA K Nonce SenderId C T) :
    PRF.Adversary In Salt :=
  (prfRed H msch mkSpend enc b).adv A ()

/-- `prfDist` makes at most `q` PRF queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_prfDist (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (enc : Nonce → In) (b : Bool) {A : HideAdversary CK PA K Nonce SenderId C T} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    (prfDist H msch mkSpend enc b A).IsQueryBounded q := by
  unfold prfDist
  simpa only [Nat.one_mul] using
    (prfRed H msch mkSpend enc b).isQueryBounded_adv (k := 1) (fun qr ρ => by
      dsimp only [prfRed]
      split_ifs
      · exact .pure _ 1
      · refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => ?_
        exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0) hA ()

private def prfRealGame (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) :
    OracleGame (fun _ : In => Salt) Krp Unit Bool where
  init := keyGenRp >>= fun k => pure ((), k)
  oracle x := fun k => pure (F k x, k)
  finish b' _ := b'

private noncomputable def prfIdealGame [DecidableEq In] [Fintype Salt] [Nonempty Salt] :
    OracleGame (fun _ : In => Salt) (List (In × Salt)) Unit Bool where
  init := pure ((), [])
  oracle := memoize fun _ => ProbComp.uniform Salt
  finish b' _ := b'

/-- In the real PRF world, `prfDist` matches `senderHidingGame` with `SaltSource.prf`. -/
theorem eval_senderHidingGame_prf_eq_real [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) (enc : Nonce → In) (b : Bool)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    ProbComp.eval ((senderHidingGame H msch mkSpend (SaltSource.prf keyGenRp F enc) b).run A) =
      ProbComp.eval (PRF.prfExperiment keyGenRp F (prfDist H msch mkSpend enc b A) false) := by
  have hreal : (prfRealGame keyGenRp F).run ((prfRed H msch mkSpend enc b).adv A) =
      PRF.prfExperiment keyGenRp F (prfDist H msch mkSpend enc b A) false := by
    rw [OracleGame.run_of_readOnly (prfRealGame keyGenRp F) (fun k x => pure (F k x))
      (fun _ _ => by simp [prfRealGame, StateT.run])]
    simp only [prfRealGame, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, prfDist,
      bind_assoc, pure_bind, bind_pure]
  rw [← hreal, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _
    (fun st => (⟨st.ck, st.authKey, st.seen, st.authLog⟩, st.saltSt)) ?_ ?_ (fun _ _ => rfl) A
  · simp only [senderHidingGame, SaltSource.prf, Credential.Reduction.game, prfRed, prfRealGame,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, Prod.map_apply, id_eq]
    calc _ = (ProbComp.eval H.keyGen).bind fun ck =>
            (ProbComp.eval keyGenRp).bind fun krp =>
            (ProbComp.eval msch.keyGen).bind fun ak => _ :=
          congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
      _ = _ := PMF.bind_comm _ _ _
  · intro q st
    rw [red_oracleLaw_eq]
    by_cases hseen : q.nonce ∈ st.seen
    · simp [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, prfRed, hseen,
        PMF.pure_map]
    · simp only [OracleGame.oracleLaw, senderHidingGame, senderHidingOracle, SaltSource.prf,
        prfRed, prfRealGame, hseen, ↓reduceIte, runState_query_bind_eq, runState_sample_bind_eq,
        runState_pure_eq, pure_bind, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]

/-- In the lazy-ideal PRF world, when `enc` is injective and `H.openGen` is uniform on `Salt`,
`prfDist` matches `Credential.hideGame H` against `hideAdvRed` (every fresh nonce produces a fresh
PRF input `enc q.nonce`, so `memoize` always draws an independent uniform salt). -/
theorem eval_prfExperiment_ideal_eq_hideGame [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) {enc : Nonce → In}
    (henc : Function.Injective enc) (b : Bool)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    ProbComp.eval (PRF.prfExperiment keyGenRp F (prfDist H msch mkSpend enc b A) true) =
      ProbComp.eval ((Credential.hideGame H b).run (hideAdvRed msch mkSpend A)) := by
  have hideal : PRF.prfExperiment keyGenRp F (prfDist H msch mkSpend enc b A) true =
      (prfIdealGame (In := In) (Salt := Salt)).run ((prfRed H msch mkSpend enc b).adv A) := by
    simp only [PRF.prfExperiment, ↓reduceIte, OracleGame.run, prfIdealGame, prfDist, pure_bind,
      ← bind_pure_comp]
  rw [hideal, ← Credential.Reduction.run_game, hideAdvRed, ← Credential.Reduction.run_game,
    OracleGame.eval_run, OracleGame.eval_run]
  let rep : PrfSimState CK K Nonce V T × List (In × Salt) → HideSimState K Nonce V T × CK :=
    fun st => (⟨st.1.authKey, st.1.seen, st.1.authLog⟩, st.1.ck)
  let I : PrfSimState CK K Nonce V T × List (In × Salt) → Prop :=
    fun st => ∀ p ∈ st.2, ∃ n ∈ st.1.seen, p.1 = enc n
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    ((prfRed H msch mkSpend enc b).game prfIdealGame)
    ((hideRed msch mkSpend).game (Credential.hideGame H b)) rep I
    (by
      simp only [Credential.Reduction.game, prfRed, prfIdealGame, hideRed, Credential.hideGame,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, Prod.map_apply, id_eq, rep])
    (by
      intro ps hps
      simp only [Credential.Reduction.game, prfRed, prfIdealGame, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, rfl, _, -, rfl⟩ := hps
      simp [I])
    (fun q st hI => by
      by_cases hseen : q.nonce ∈ st.1.seen
      · refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq, red_oracleLaw_eq]
          simp [prfRed, hideRed, hseen, rep, PMF.pure_map]
        · intro z hz
          rw [red_oracleLaw_eq] at hz
          simp only [prfRed, hseen, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact hI
      · have hmiss : st.2.lookup (enc q.nonce) = none :=
          lookup_eq_none_of_not_mem_fst fun p hp heq => by
            obtain ⟨n, hn, hpn⟩ := hI p hp
            exact hseen (henc (hpn.symm.trans heq) ▸ hn)
        refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq, red_oracleLaw_eq]
          simp only [prfRed, prfIdealGame, hideRed, Credential.hideGame, memoize, hseen,
            ↓reduceIte, hmiss, rep, runState_query_bind_eq, runState_sample_bind_eq,
            runState_pure_eq, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, ProbComp.eval_uniform, hunif, PMF.map_bind, PMF.pure_map,
            Prod.map_apply, id_eq, HideQuery.select]
        · intro z hz
          rw [red_oracleLaw_eq] at hz
          simp only [prfRed, prfIdealGame, memoize, hseen, ↓reduceIte, hmiss,
            runState_query_bind_eq, runState_sample_bind_eq, runState_pure_eq, bind_assoc,
            pure_bind, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨r, -, sc, -, rfl⟩ := hz
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨q.nonce, List.mem_cons_self, rfl⟩
          · obtain ⟨n, hn, hpn⟩ := hI p hp
            exact ⟨n, List.mem_cons_of_mem _ hn, hpn⟩) A
  rw [← hlaw, PMF.map_comp]
  rfl

/-- **Hiding with PRF-derived salts (arbitrary input domain).** When `k_rp` is sampled from
`keyGenRp` independently of the shared RP–Moderator key `k`, `enc : Nonce → In` is injective, and
`H.openGen` is uniform on `Salt`, any `q`-query Moderator's advantage is at most the sum of two
`q`-query `PRF.prfAdvantage` terms (worlds `false` and `true`) plus `q` times the
single-commitment hiding advantage in `Commitment.Scheme.hidingExperiment`. -/
theorem hiding_prf [DecidableEq C] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) {enc : Nonce → In}
    (henc : Function.Injective enc) {q : ℕ}
    (A : HideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp F enc) A ≤
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) false,
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) true] +
        PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc true A) := by
  let gP (b : Bool) := (senderHidingGame H msch mkSpend (SaltSource.prf keyGenRp F enc) b).run A
  let gH (b : Bool) := (Credential.hideGame H b).run (hideAdvRed msch mkSpend A)
  have h0 : Adv[gP false, gH false] =
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc false A) := by
    rw [eval_senderHidingGame_prf_eq_real,
      ← eval_prfExperiment_ideal_eq_hideGame H hunif msch mkSpend keyGenRp F henc false A]
  have h1 : Adv[gH true, gP true] =
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc true A) := by
    rw [Game.advantage_comm, eval_senderHidingGame_prf_eq_real,
      ← eval_prfExperiment_ideal_eq_hideGame H hunif msch mkSpend keyGenRp F henc true A]
  have hmid : Adv[gH false, gH true] =
      (q : ℝ≥0) * Adv[
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) false,
        (H.toScheme hId).hidingExperiment
          (senderHideOneRed H hId defaultId msch mkSpend q A) true] :=
    Credential.hideAdv_eq_mul_hidingExperiment H hId defaultId
      (hideAdvRed msch mkSpend A) fun ck _ => isQueryBounded_hideAdvRed msch mkSpend hA ck
  calc senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp F enc) A
      = Adv[gP false, gP true] := rfl
    _ ≤ Adv[gP false, gH true] + Adv[gH true, gP true] := advantage_triangle _ _ _
    _ ≤ (Adv[gP false, gH false] + Adv[gH false, gH true]) + Adv[gH true, gP true] :=
        add_le_add (advantage_triangle _ _ _) le_rfl
    _ = _ := by rw [h0, hmid, h1]

/-- Over a finite key space and finite input domain with uniform key generation, lazy-cache
`PRF.prfAdvantage` equals `cslib-frontier`'s finite-domain `PRF.advantage`. -/
theorem prfAdvantage_uniform_eq_advantage [Fintype Krp] [Nonempty Krp]
    [Fintype In] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (F : Krp → In → Salt) (D : PRF.Adversary In Salt) :
    PRF.prfAdvantage (ProbComp.uniform Krp) F D = PRF.advantage F D := by
  have hideal : ProbComp.eval (PRF.prfExperiment (ProbComp.uniform Krp) F D true) =
      ProbComp.eval (PRF.idealExperiment D) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    simp only [PRF.prfExperiment, ↓reduceIte, ProbComp.eval_map, ProbOracleComp.eval_runState]
    congr 2
    funext x cache
    simp only [memoize]
    cases cache.lookup x with
    | some v => simp [ProbComp.eval_pure]
    | none => simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]; rfl
  simp only [PRF.prfAdvantage, PRF.advantage, Experiment.advantage, hideal]
  rfl

/-- **Hiding with PRF-derived salts (finite-domain `PRF.advantage`).** Specialization of
`hiding_prf` to a uniform `k_rp : Krp` and finite PRF domain `In`, stated directly with
`Cslib.Crypto.PRF.advantage` and `Commitment.Scheme.hidingExperiment`. -/
theorem hiding_prf_finite [DecidableEq C] [Fintype Krp] [Nonempty Krp]
    [Fintype In] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : Krp → In → Salt) {enc : Nonce → In} (henc : Function.Injective enc) {q : ℕ}
    (A : HideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf (ProbComp.uniform Krp) F enc) A ≤
      PRF.advantage F (prfDist H msch mkSpend enc false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) false,
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) true] +
        PRF.advantage F (prfDist H msch mkSpend enc true A) := by
  simpa only [prfAdvantage_uniform_eq_advantage] using
    hiding_prf H hId defaultId hunif msch mkSpend (ProbComp.uniform Krp) F henc A hA

end PrfHiding

/-! ### Specializations to `senderSaltInput` -/

section DraftEncoding

variable {CK SenderId C Salt K Krp PA V T : Type} [DecidableEq C] [Fintype Salt] [Nonempty Salt]

/-- **Hiding with the proposed `senderSaltInput` encoding (arbitrary-length nonces).** With
`salt = F k_rp ("MOLE-Sender-Salt-v1" || 0x00 || nonce)`, `k_rp` sampled independently of `k`, and
`H.openGen` uniform on `Salt`, a `q`-query Moderator's advantage is bounded by the sum of **two**
`q`-query `PRF.prfAdvantage` terms (worlds `false` and `true`) plus `q` times the single-commitment
hiding advantage in `Commitment.Scheme.hidingExperiment`. -/
theorem hiding_prf_draft (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : OctetString → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → OctetString → Salt) {q : ℕ}
    (A : HideAdversary CK PA K OctetString SenderId C T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp F senderSaltInput) A ≤
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend senderSaltInput false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) false,
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) true] +
        PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend senderSaltInput true A) :=
  hiding_prf H hId defaultId hunif msch mkSpend keyGenRp F senderSaltInput_injective A hA

/-- **Hiding with the proposed `senderSaltInput` encoding (fixed-length `n`-octet nonces, e.g.
`n = 32`).** With `k_rp` uniform on `Krp` (independent of `k`) and `H.openGen` uniform on `Salt`, a
`q`-query Moderator's advantage is bounded by the sum of **two** `q`-query
`Cslib.Crypto.PRF.advantage` terms over `FixedBytes (20 + n)` (worlds `false` and `true`) plus `q`
times the single-commitment hiding advantage in `Commitment.Scheme.hidingExperiment`. -/
theorem hiding_prf_draft_fixed [Fintype Krp] [Nonempty Krp] (n : ℕ)
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁) (defaultId : SenderId)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : FixedBytes n → C → V)
    (F : Krp → FixedBytes (20 + n) → Salt) {q : ℕ}
    (A : HideAdversary CK PA K (FixedBytes n) SenderId C T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend
        (SaltSource.prf (ProbComp.uniform Krp) F (senderSaltInputFixed n)) A ≤
      PRF.advantage F (prfDist H msch mkSpend (senderSaltInputFixed n) false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) false,
          (H.toScheme hId).hidingExperiment
            (senderHideOneRed H hId defaultId msch mkSpend q A) true] +
        PRF.advantage F (prfDist H msch mkSpend (senderSaltInputFixed n) true A) :=
  hiding_prf_finite H hId defaultId hunif msch mkSpend F (senderSaltInputFixed_injective n) A hA

end DraftEncoding

/-! ### Authenticated-or-not hiding (`Option SenderId` and `Mode.commit`) -/

/-- A Moderator hiding query comparing any two optional sender identifiers, including `some id`
versus `none` (authenticated versus unauthenticated). -/
abbrev OptHideQuery (Nonce SenderId : Type) : Type := HideQuery Nonce (Option SenderId)

/-- A malicious Moderator adversary comparing arbitrary `Option SenderId` pairs (authenticated vs.
authenticated, authenticated vs. unauthenticated, or unauthenticated vs. unauthenticated). -/
abbrev OptHideAdversary (CK PA K Nonce SenderId C T : Type) : Type :=
  HideAdversary CK PA K Nonce (Option SenderId) C T

/-- Map a `HideAdversary` over `M` into one over `M'` by applying `f : M → M'` to both candidates of
every query (for example, `f = some` to embed authenticated-only queries into `OptHideAdversary`,
or `f = encodeOptSenderId` to reduce to `Deploy.Field`). -/
def comapHideAdv {CK PA K Nonce M M' C T : Type} (f : M → M')
    (A : HideAdversary CK PA K Nonce M C T) : HideAdversary CK PA K Nonce M' C T :=
  fun pub => ProbOracleComp.simulate
    (fun q : HideQuery Nonce M =>
      ProbOracleComp.query (spec := HideSpec Nonce M' C T) ⟨q.nonce, f q.left, f q.right⟩)
    (A pub)

/-- `comapHideAdv` preserves any query bound `q`. -/
theorem isQueryBounded_comapHideAdv {CK PA K Nonce M M' C T : Type} (f : M → M')
    {A : HideAdversary CK PA K Nonce M C T} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pub : HidePub CK PA K) :
    (comapHideAdv f A pub).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun _ => ProbOracleComp.IsQueryBounded.query _) (hA pub)

private theorem runState_comapHide {Nonce M M' C T σ α : Type} (f : M → M')
    (O : (q : HideQuery Nonce M') → StateT σ ProbComp (Option (C × T)))
    (p : ProbOracleComp (HideSpec Nonce M C T) α) (s : σ) :
    ((ProbOracleComp.simulate
      (fun q : HideQuery Nonce M =>
        ProbOracleComp.query (spec := HideSpec Nonce M' C T) ⟨q.nonce, f q.left, f q.right⟩)
      p).runState O).run s =
      (p.runState (fun q => O ⟨q.nonce, f q.left, f q.right⟩)).run s := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      runState_sample_bind_eq, ih]
  | query_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      runState_query_bind_eq, ih]

/-- Pulling a commitment back along `f : M → M'` preserves `senderHidingAdv` via `comapHideAdv`. -/
theorem senderHidingAdv_comap {CK M M' C Salt SaltSt K PA V T Nonce : Type} [DecidableEq Nonce]
    (H : Credential.HashCommitment CK M' C Salt) (f : M → M')
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt)
    (A : HideAdversary CK PA K Nonce M C T) :
    senderHidingAdv (commitComap H f) msch mkSpend salts A =
      senderHidingAdv H msch mkSpend salts (comapHideAdv f A) := by
  have hrun : ∀ b : Bool,
      (senderHidingGame (commitComap H f) msch mkSpend salts b).run A =
        (senderHidingGame H msch mkSpend salts b).run (comapHideAdv f A) := by
    intro b
    simp only [OracleGame.run, senderHidingGame, commitComap, comapHideAdv, runState_comapHide]
    refine bind_congr fun ps => ?_
    have ho : senderHidingOracle (commitComap H f) msch mkSpend salts.get b =
        fun q => senderHidingOracle H msch mkSpend salts.get b ⟨q.nonce, f q.left, f q.right⟩ := by
      funext q st
      simp only [senderHidingOracle, commitComap, HideQuery.select]
      cases b <;> rfl
    dsimp only [commitComap] at ho
    rw [ho]
  simp only [senderHidingAdv, hrun]

/-- Backwards-compatible corollary: authenticated-only hiding (`commitComap H some`) is immediately
a special case of `Option SenderId` hiding via `comapHideAdv some`. -/
theorem hiding_auth_of_opt {CK SenderId C Salt SaltSt K PA V T Nonce : Type} [DecidableEq Nonce]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt)
    (A : HideAdversary CK PA K Nonce SenderId C T) :
    senderHidingAdv (commitComap H some) msch mkSpend salts A =
      senderHidingAdv H msch mkSpend salts (comapHideAdv some A) :=
  senderHidingAdv_comap H some msch mkSpend salts A

section OptHiding

variable {CK SenderId C Salt K Krp PA V T Nonce In : Type} [DecidableEq C] [Nonempty SenderId]

/-- **Authenticated-or-not hiding with fresh salts (exact hybrid identity).** Over
`Option SenderId` (covering `some id` vs. `none` as well as `some id₀` vs. `some id₁`), a `q`-query
Moderator's advantage with `SaltSource.fresh H.openGen` equals `q` times the single-commitment
hiding advantage of `H.toScheme option_nontrivial` (using `none` as the fallback message). -/
theorem hiding_opt_fresh_eq [DecidableEq Nonce]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) {q : ℕ}
    (A : OptHideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.fresh H.openGen) A =
      (q : ℝ≥0) * Adv[
        (H.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
        (H.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] :=
  hiding_fresh_eq H option_nontrivial none msch mkSpend A hA

/-- **Authenticated-or-not hiding with fresh salts.** Inequality form of `hiding_opt_fresh_eq`. -/
theorem hiding_opt_fresh [DecidableEq Nonce]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V) {q : ℕ}
    (A : OptHideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.fresh H.openGen) A ≤
      (q : ℝ≥0) * Adv[
        (H.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
        (H.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] :=
  (hiding_opt_fresh_eq H msch mkSpend A hA).le

/-- **Authenticated-or-not hiding with PRF-derived salts (arbitrary input domain).** Covers any
pair in `Option SenderId`, including `some id` versus `none`. -/
theorem hiding_opt_prf [DecidableEq Nonce] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) {enc : Nonce → In}
    (henc : Function.Injective enc) {q : ℕ}
    (A : OptHideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp F enc) A ≤
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] +
        PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend enc true A) :=
  hiding_prf H option_nontrivial none hunif msch mkSpend keyGenRp F henc A hA

/-- **Authenticated-or-not hiding with PRF-derived salts (finite-domain `PRF.advantage`).** -/
theorem hiding_opt_prf_finite [DecidableEq Nonce] [Fintype Krp] [Nonempty Krp]
    [Fintype In] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : Krp → In → Salt) {enc : Nonce → In} (henc : Function.Injective enc) {q : ℕ}
    (A : OptHideAdversary CK PA K Nonce SenderId C T) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf (ProbComp.uniform Krp) F enc) A ≤
      PRF.advantage F (prfDist H msch mkSpend enc false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] +
        PRF.advantage F (prfDist H msch mkSpend enc true A) :=
  hiding_prf_finite H option_nontrivial none hunif msch mkSpend F henc A hA

/-- **Authenticated-or-not hiding with `senderSaltInput` (arbitrary-length nonces).** -/
theorem hiding_opt_prf_draft [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : OctetString → C → V)
    (keyGenRp : ProbComp Krp) (F : Krp → OctetString → Salt) {q : ℕ}
    (A : OptHideAdversary CK PA K OctetString SenderId C T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp F senderSaltInput) A ≤
      PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend senderSaltInput false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] +
        PRF.prfAdvantage keyGenRp F (prfDist H msch mkSpend senderSaltInput true A) :=
  hiding_prf_draft H option_nontrivial none hunif msch mkSpend keyGenRp F A hA

/-- **Authenticated-or-not hiding with canonical 32-octet `SenderNonce` and `senderSaltInput32`.**
Uses finite-domain `PRF.advantage` over the 52-octet input `"MOLE-Sender-Salt-v1" || 0x00 || nonce`
(e.g. `Krp = Octets 32`, `Salt = SenderSalt`, `C = SenderCommitment`, `F = HMAC-SHA-256`). -/
theorem hiding_opt_prf_draft_32 [Fintype Krp] [Nonempty Krp] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment CK (Option SenderId) C Salt)
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : SenderNonce → C → V)
    (F : Krp → Octets 52 → Salt) {q : ℕ}
    (A : OptHideAdversary CK PA K SenderNonce SenderId C T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv H msch mkSpend
        (SaltSource.prf (ProbComp.uniform Krp) F senderSaltInput32) A ≤
      PRF.advantage F (prfDist H msch mkSpend senderSaltInput32 false A) +
        (q : ℝ≥0) * Adv[
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) false,
          (H.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed H option_nontrivial none msch mkSpend q A) true] +
        PRF.advantage F (prfDist H msch mkSpend senderSaltInput32 true A) :=
  hiding_opt_prf_finite H hunif msch mkSpend F senderSaltInput32_injective A hA

end OptHiding

/-! ### `Mode.commit` hiding wired directly through `computeCom` -/

section ComputeComHiding

variable {R : RpTypes} {J E : Type}

/-- Translate a `senderHidingComputeComGame` adversary (querying `Option (Principal J E)` and
receiving `Option (Option R.Com × R.Tag)`) into an `OptHideAdversary` over `Option R.SenderId` by
mapping each candidate with `Option.map ident` and wrapping returned commitments in `some`. -/
def computeComToHideAdv (ident : Principal J E → R.SenderId)
    (A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool) :
    OptHideAdversary R.CK R.AuthPub R.AuthKey ℕ R.SenderId R.Com R.Tag :=
  fun pub => ProbOracleComp.simulate
    (fun q => do
      let resp ← ProbOracleComp.query
        (spec := HideSpec ℕ (Option R.SenderId) R.Com R.Tag)
        ⟨q.nonce, q.left.map ident, q.right.map ident⟩
      pure (resp.map fun p => (some p.1, p.2)))
    (A pub)

/-- `computeComToHideAdv` preserves any query bound `q`. -/
theorem isQueryBounded_computeComToHideAdv (ident : Principal J E → R.SenderId)
    {A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pub : HidePub R.CK R.AuthPub R.AuthKey) :
    (computeComToHideAdv ident A pub).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure) (hA pub)

private theorem runState_computeComToHide {σ α : Type} (ident : Principal J E → R.SenderId)
    (O : (q : OptHideQuery ℕ R.SenderId) → StateT σ ProbComp (Option (R.Com × R.Tag)))
    (p : ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
      Option (Option R.Com × R.Tag)) α) (s : σ) :
    ((ProbOracleComp.simulate
      (fun q : HideQuery ℕ (Option (Principal J E)) => do
        let resp ← ProbOracleComp.query
          (spec := HideSpec ℕ (Option R.SenderId) R.Com R.Tag)
          ⟨q.nonce, q.left.map ident, q.right.map ident⟩
        pure (resp.map fun x => (some x.1, x.2))) p).runState O).run s =
      (p.runState (fun q st => do
        let (resp, st') ← O ⟨q.nonce, q.left.map ident, q.right.map ident⟩ st
        pure (resp.map fun x => (some x.1, x.2), st'))).run s := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      runState_sample_bind_eq, ih]
  | query_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc, pure_bind,
      runState_query_bind_eq, ih]

/-- In `Mode.commit`, `senderHidingComputeComGame` has the exact same outcome distribution as
`senderHidingGame` over `Option R.SenderId` against `computeComToHideAdv ident A` (because every
challenge, including `none`, emits `some (rp.commit.com ck (who.map ident) r)`). -/
theorem eval_senderHidingComputeComGame_commit (rp : RpConfig R)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit) (b : Bool)
    (A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool) :
    ProbComp.eval ((senderHidingComputeComGame rp ident b).run A) =
      ProbComp.eval ((senderHidingGame rp.commit rp.msch (fun n c => Msg.spend n (some c))
        rp.salts b).run (computeComToHideAdv ident A)) := by
  congr 1
  simp only [OracleGame.run, senderHidingComputeComGame, senderHidingGame, computeComToHideAdv,
    runState_computeComToHide]
  refine bind_congr fun ps => ?_
  have ho : (fun (q : HideQuery ℕ (Option (Principal J E)))
      (st : HideState R.CK R.AuthKey ℕ R.SaltSt (Msg R.Com R.Tag) R.Tag) =>
        if q.nonce ∈ st.seen then pure (none, st)
        else do
          let (c?, _, ss') ← computeCom rp ident st.ck q.nonce (q.select b) st.saltSt
          let v : Msg R.Com R.Tag := .spend q.nonce c?
          let sc ← rp.msch.issue st.authKey st.authLog () v
          pure (some (c?, sc), { st with
            saltSt := ss'
            seen := q.nonce :: st.seen
            authLog := st.authLog ++ [Issued.mk () v sc] })) =
      (fun q st => do
        let (resp, st') ← senderHidingOracle rp.commit rp.msch (fun n c => Msg.spend n (some c))
          rp.salts.get b ⟨q.nonce, q.left.map ident, q.right.map ident⟩ st
        pure (resp.map fun x : R.Com × R.Tag => (some x.1, x.2), st')) := by
    funext q st
    simp only [senderHidingOracle, computeCom, hmode, HideQuery.select]
    by_cases hs : q.nonce ∈ st.seen
    · simp [hs]
    · cases b <;> simp [hs]
  rw [ho]

/-- **Authenticated-or-not hiding in `Mode.commit` via `computeCom` (fresh salts, exact).** -/
theorem hiding_commit_computeCom_fresh_eq
    {R₀ : RpTypes} [DecidableEq R₀.Com] [Nonempty R₀.SenderId]
    (rp : RpConfig { R₀ with SaltSt := List (ℕ × R₀.Salt) })
    (ident : Principal J E → R₀.SenderId) (hmode : rp.mode = .commit)
    (hsalts : rp.salts = SaltSource.fresh rp.commit.openGen) {q : ℕ}
    (A : HidePub R₀.CK R₀.AuthPub R₀.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R₀.Com × R₀.Tag)) Bool)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] =
      (q : ℝ≥0) * Adv[
        (rp.commit.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed rp.commit option_nontrivial none rp.msch
            (fun n c => Msg.spend n (some c)) q (computeComToHideAdv ident A)) false,
        (rp.commit.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed rp.commit option_nontrivial none rp.msch
            (fun n c => Msg.spend n (some c)) q (computeComToHideAdv ident A)) true] := by
  rw [eval_senderHidingComputeComGame_commit rp ident hmode false A,
    eval_senderHidingComputeComGame_commit rp ident hmode true A, hsalts]
  exact hiding_opt_fresh_eq rp.commit rp.msch (fun n c => Msg.spend n (some c))
    (computeComToHideAdv ident A) (isQueryBounded_computeComToHideAdv ident hA)

/-- **Authenticated-or-not hiding in `Mode.commit` via `computeCom` (fresh salts).** -/
theorem hiding_commit_computeCom_fresh
    {R₀ : RpTypes} [DecidableEq R₀.Com] [Nonempty R₀.SenderId]
    (rp : RpConfig { R₀ with SaltSt := List (ℕ × R₀.Salt) })
    (ident : Principal J E → R₀.SenderId) (hmode : rp.mode = .commit)
    (hsalts : rp.salts = SaltSource.fresh rp.commit.openGen) {q : ℕ}
    (A : HidePub R₀.CK R₀.AuthPub R₀.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R₀.Com × R₀.Tag)) Bool)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] ≤
      (q : ℝ≥0) * Adv[
        (rp.commit.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed rp.commit option_nontrivial none rp.msch
            (fun n c => Msg.spend n (some c)) q (computeComToHideAdv ident A)) false,
        (rp.commit.toScheme option_nontrivial).hidingExperiment
          (senderHideOneRed rp.commit option_nontrivial none rp.msch
            (fun n c => Msg.spend n (some c)) q (computeComToHideAdv ident A)) true] :=
  (hiding_commit_computeCom_fresh_eq rp ident hmode hsalts A hA).le

/-- **Authenticated-or-not hiding in `Mode.commit` via `computeCom` (PRF-derived salts).** -/
theorem hiding_commit_computeCom_prf {In : Type} [DecidableEq R.Com] [Nonempty R.SenderId]
    [DecidableEq In] [Fintype R.Salt] [Nonempty R.Salt]
    (rp : RpConfig R) (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hunif : ProbComp.eval rp.commit.openGen = PMF.uniformOfFintype R.Salt)
    (keyGenRp : ProbComp R.SaltSt) (F : R.SaltSt → In → R.Salt) {enc : ℕ → In}
    (henc : Function.Injective enc) (hsalts : rp.salts = SaltSource.prf keyGenRp F enc) {q : ℕ}
    (A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let mkS : ℕ → R.Com → Msg R.Com R.Tag := fun n c => Msg.spend n (some c)
    let A' := computeComToHideAdv ident A
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] ≤
      PRF.prfAdvantage keyGenRp F (prfDist rp.commit rp.msch mkS enc false A') +
        (q : ℝ≥0) * Adv[
          (rp.commit.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed rp.commit option_nontrivial none rp.msch mkS q A') false,
          (rp.commit.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed rp.commit option_nontrivial none rp.msch mkS q A') true] +
        PRF.prfAdvantage keyGenRp F (prfDist rp.commit rp.msch mkS enc true A') := by
  dsimp only
  rw [eval_senderHidingComputeComGame_commit rp ident hmode false A,
    eval_senderHidingComputeComGame_commit rp ident hmode true A, hsalts]
  exact hiding_opt_prf rp.commit hunif rp.msch (fun n c => Msg.spend n (some c))
    keyGenRp F henc (computeComToHideAdv ident A) (isQueryBounded_computeComToHideAdv ident hA)

/-- **Authenticated-or-not hiding in `Mode.commit` via `computeCom` (`senderSaltInput` PRF).**
Specializes `hiding_commit_computeCom_prf` to `In = OctetString` with `senderSaltInput ∘ encNonce`
(because `ℕ` is infinite, `enc : ℕ → In` cannot be injective for a finite `In`; use
`hiding_opt_prf_draft_32` for 32-octet `SenderNonce` and `senderSaltInput32`). -/
theorem hiding_commit_computeCom_prf_draft [DecidableEq R.Com] [Nonempty R.SenderId]
    [Fintype R.Salt] [Nonempty R.Salt]
    (rp : RpConfig R) (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hunif : ProbComp.eval rp.commit.openGen = PMF.uniformOfFintype R.Salt)
    (keyGenRp : ProbComp R.SaltSt) (F : R.SaltSt → OctetString → R.Salt)
    {encNonce : ℕ → OctetString} (henc : Function.Injective encNonce)
    (hsalts : rp.salts = SaltSource.prf keyGenRp F (senderSaltInput ∘ encNonce)) {q : ℕ}
    (A : HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let mkS : ℕ → R.Com → Msg R.Com R.Tag := fun n c => Msg.spend n (some c)
    let enc := senderSaltInput ∘ encNonce
    let A' := computeComToHideAdv ident A
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] ≤
      PRF.prfAdvantage keyGenRp F (prfDist rp.commit rp.msch mkS enc false A') +
        (q : ℝ≥0) * Adv[
          (rp.commit.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed rp.commit option_nontrivial none rp.msch mkS q A') false,
          (rp.commit.toScheme option_nontrivial).hidingExperiment
            (senderHideOneRed rp.commit option_nontrivial none rp.msch mkS q A') true] +
        PRF.prfAdvantage keyGenRp F (prfDist rp.commit rp.msch mkS enc true A') :=
  hiding_commit_computeCom_prf rp ident hmode hunif keyGenRp F
    (senderSaltInput_injective.comp henc) hsalts A hA

end ComputeComHiding

/-! ### Standard-model PRF hiding for HMAC-based commitments -/

section HmacHiding

/-- One-query PRF distinguisher reducing single-commitment `Commitment.Scheme.hidingExperiment` (in
world `b`) of a PRF-based commitment `com () m r = F r (enc m)` to `PRF.prfAdvantage` of `F` keyed
by the uniform opening `r`. -/
def hmacCommitPrfDist {M In C σ : Type} (enc : M → In)
    (A : TwoStage Unit (MessagePair M) C Bool σ) (b : Bool) : PRF.Adversary In C :=
  show ProbOracleComp (fun _ : In => C) Bool from do
    let p ← ProbOracleComp.sample (A.choose ())
    let c ← ProbOracleComp.query (spec := fun _ : In => C) (enc (p.1.select b))
    ProbOracleComp.sample (A.guess p.2 c)

/-- `hmacCommitPrfDist` makes at most `1` PRF oracle query. -/
theorem isQueryBounded_hmacCommitPrfDist {M In C σ : Type} (enc : M → In)
    (A : TwoStage Unit (MessagePair M) C Bool σ) (b : Bool) :
    (hmacCommitPrfDist enc A b).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_sample_bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
      ProbOracleComp.IsQueryBounded.sample _

/-- **Standard-model hiding of a PRF-based commitment (no random oracle).** For any unkeyed
(`CK = Unit`) commitment `H` with `H.com () m r = F r (enc m)` and uniform opening `H.openGen`,
single-commitment `Commitment.Scheme.hidingExperiment` advantage is at most the sum of two 1-query
`PRF.prfAdvantage` terms of `F` (worlds `false` and `true`) under a uniform key `r : Salt`. -/
theorem hmacCommitment_hiding_le_prf {M In C Salt σ : Type}
    [DecidableEq In] [DecidableEq C] [Fintype C] [Nonempty C] [Fintype Salt] [Nonempty Salt]
    (H : Credential.HashCommitment Unit M C Salt) (hM : ∃ x₀ x₁ : M, x₀ ≠ x₁)
    (F : Salt → In → C) (enc : M → In)
    (hcom : ∀ m r, H.com () m r = F r (enc m))
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype Salt)
    (A : TwoStage Unit (MessagePair M) C Bool σ) :
    Adv[(H.toScheme hM).hidingExperiment A false,
        (H.toScheme hM).hidingExperiment A true] ≤
      PRF.prfAdvantage (ProbComp.uniform Salt) F (hmacCommitPrfDist enc A false) +
        PRF.prfAdvantage (ProbComp.uniform Salt) F (hmacCommitPrfDist enc A true) := by
  let gMid : Experiment := do
    let p ← A.choose ()
    let c ← ProbComp.uniform C
    A.guess p.2 c
  have hreal : ∀ b : Bool,
      ProbComp.eval ((H.toScheme hM).hidingExperiment A b) =
        ProbComp.eval (PRF.prfExperiment (ProbComp.uniform Salt) F
          (hmacCommitPrfDist enc A b) false) := by
    intro b
    have hunit : ∀ (p : PMF Unit) (f : Unit → PMF Bool), p.bind f = f () := fun p f => by
      rw [show f = fun _ => f () from funext fun ⟨⟩ => rfl, PMF.bind_const]
    simp only [Commitment.Scheme.hidingExperiment, Credential.HashCommitment.toScheme,
      Commitment.Scheme.commitment, eval_lrExperiment, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, hunif, hcom, PRF.prfExperiment, Bool.false_eq_true, hmacCommitPrfDist,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_uniform]
    rw [hunit]
    exact PMF.bind_comm _ _ _
  have hideal : ∀ b : Bool,
      ProbComp.eval (PRF.prfExperiment (ProbComp.uniform Salt) F
        (hmacCommitPrfDist enc A b) true) = ProbComp.eval gMid := by
    intro b
    simp only [PRF.prfExperiment, ↓reduceIte, hmacCommitPrfDist, gMid,
      runState_sample_bind_eq, runState_query_bind_eq, ProbOracleComp.runState_sample,
      StateT.run_lift, memoize, List.lookup_nil, bind_assoc, pure_bind, map_bind, map_pure,
      bind_pure]
  have h0 : Adv[(H.toScheme hM).hidingExperiment A false, gMid] =
      PRF.prfAdvantage (ProbComp.uniform Salt) F (hmacCommitPrfDist enc A false) := by
    rw [hreal false, ← hideal false]
  have h1 : Adv[gMid, (H.toScheme hM).hidingExperiment A true] =
      PRF.prfAdvantage (ProbComp.uniform Salt) F (hmacCommitPrfDist enc A true) := by
    rw [Game.advantage_comm, hreal true, ← hideal true]
  calc Adv[(H.toScheme hM).hidingExperiment A false, (H.toScheme hM).hidingExperiment A true]
      ≤ Adv[(H.toScheme hM).hidingExperiment A false, gMid] +
          Adv[gMid, (H.toScheme hM).hidingExperiment A true] := advantage_triangle _ _ _
    _ = _ := by rw [h0, h1]

/-- **Full standard-model multi-challenge hiding for the 32-octet HMAC-SHA-256 sender commitment.**
With `salt = saltHmac k_rp (senderSaltInput32 nonce).toList` (`k_rp` sampled independently of `k`)
and `H.com () w r = commitHmac r (senderHmacCommitInput (encId w))` (for example
`draftOptHmacCommitment32` with `encId := fun w => (encodeOptSenderId w).val`, or unbounded
`draftOptMethodHmacCommitment32` with `encId := encodeOptMethodId`), a `q`-query Moderator's
advantage over `Option SenderId` (including `some id` vs. `none`) reduces entirely to two
`q`-query `PRF.prfAdvantage` terms for `saltHmac` (under `k_rp`) plus `q` times two 1-query
`PRF.prfAdvantage` terms for `commitHmac` (under a uniform 32-octet `SenderSalt`), with no
random-oracle assumption. When `Krp = Octets 32`, both `saltHmac` and `commitHmac` may be the same
`HMAC-SHA-256` function (such as `rfc2104Hmac32 sha256`). -/
theorem hiding_opt_prf_hmac32 {SenderId K Krp PA V T : Type} [Nonempty SenderId]
    (H : Credential.HashCommitment Unit (Option SenderId) SenderCommitment SenderSalt)
    (encId : Option SenderId → OctetString)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    (hcom : ∀ w r, H.com () w r = commitHmac r (senderHmacCommitInput (encId w)))
    (hunif : ProbComp.eval H.openGen = PMF.uniformOfFintype SenderSalt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : SenderNonce → SenderCommitment → V)
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt) {q : ℕ}
    (A : OptHideAdversary Unit PA K SenderNonce SenderId SenderCommitment T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let encSalt : SenderNonce → OctetString := fun n => (senderSaltInput32 n).toList
    let encCom : Option SenderId → OctetString := fun w => senderHmacCommitInput (encId w)
    let R := senderHideOneRed H option_nontrivial none msch mkSpend q A
    senderHidingAdv H msch mkSpend (SaltSource.prf keyGenRp saltHmac encSalt) A ≤
      PRF.prfAdvantage keyGenRp saltHmac (prfDist H msch mkSpend encSalt false A) +
        (q : ℝ≥0) *
          (PRF.prfAdvantage (ProbComp.uniform SenderSalt) commitHmac
              (hmacCommitPrfDist encCom R false) +
            PRF.prfAdvantage (ProbComp.uniform SenderSalt) commitHmac
              (hmacCommitPrfDist encCom R true)) +
        PRF.prfAdvantage keyGenRp saltHmac (prfDist H msch mkSpend encSalt true A) := by
  intro encSalt encCom R
  have hencSalt : Function.Injective encSalt := fun _ _ h =>
    senderSaltInput32_injective (List.ofFn_injective h)
  have hbase := hiding_opt_prf H hunif msch mkSpend keyGenRp saltHmac hencSalt A hA
  have hhide := hmacCommitment_hiding_le_prf H option_nontrivial commitHmac encCom hcom hunif R
  exact hbase.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhide zero_le))
    le_rfl)

/-- **Full standard-model hiding in `Mode.commit` wired directly through `computeCom` for the
HMAC-SHA-256 sender commitment.** Specializes `hiding_commit_computeCom_prf_draft` with
`hmacCommitment_hiding_le_prf` (using `senderSaltInput ∘ encNonce` for `ℕ` counter nonces). -/
theorem hiding_commit_computeCom_prf_hmac32
    {SenderId Hdr Krp AuthKey AuthPub Tag J E : Type} [Nonempty SenderId]
    (rp : RpConfig ⟨SenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment, AuthKey, AuthPub, Tag⟩)
    (ident : Principal J E → SenderId) (encId : Option SenderId → OctetString)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    (hmode : rp.mode = .commit)
    (hcom : ∀ w r, rp.commit.com () w r = commitHmac r (senderHmacCommitInput (encId w)))
    (hunif : ProbComp.eval rp.commit.openGen = PMF.uniformOfFintype SenderSalt)
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt)
    {encNonce : ℕ → OctetString} (henc : Function.Injective encNonce)
    (hsalts : rp.salts = SaltSource.prf keyGenRp saltHmac (senderSaltInput ∘ encNonce)) {q : ℕ}
    (A : HidePub Unit AuthPub AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option SenderCommitment × Tag)) Bool)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let mkS : ℕ → SenderCommitment → Msg SenderCommitment Tag := fun n c => Msg.spend n (some c)
    let encSalt := senderSaltInput ∘ encNonce
    let encCom : Option SenderId → OctetString := fun w => senderHmacCommitInput (encId w)
    let A' := computeComToHideAdv ident A
    let R := senderHideOneRed rp.commit option_nontrivial none rp.msch mkS q A'
    Adv[(senderHidingComputeComGame rp ident false).run A,
      (senderHidingComputeComGame rp ident true).run A] ≤
      PRF.prfAdvantage keyGenRp saltHmac (prfDist rp.commit rp.msch mkS encSalt false A') +
        (q : ℝ≥0) *
          (PRF.prfAdvantage (ProbComp.uniform SenderSalt) commitHmac
              (hmacCommitPrfDist encCom R false) +
            PRF.prfAdvantage (ProbComp.uniform SenderSalt) commitHmac
              (hmacCommitPrfDist encCom R true)) +
        PRF.prfAdvantage keyGenRp saltHmac (prfDist rp.commit rp.msch mkS encSalt true A') := by
  intro mkS encSalt encCom A' R
  have hbase := hiding_commit_computeCom_prf_draft rp ident hmode hunif keyGenRp saltHmac henc
    hsalts A hA
  have hhide := hmacCommitment_hiding_le_prf rp.commit option_nontrivial commitHmac encCom hcom
    hunif R
  exact hbase.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhide zero_le))
    le_rfl)

end HmacHiding

end MoleSpec.RequestBinding.Sender
