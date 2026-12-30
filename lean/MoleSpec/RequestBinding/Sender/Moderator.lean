module

public import MoleSpec.RequestBinding.Sender.Instances
public import MoleSpec.RequestBinding.Sender.Hiding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map

/-!
# Malicious-Moderator sender binding (`Mode.commit` and `Mode.keep`)

In `Binding.lean`, the RP–Moderator authenticator `rp.msch` is never corrupted, modeling an honest
Moderator. In a shared-key MAC deployment, however, the Moderator holds the same key `k` as the
Relying Party and can forge arbitrary `Msg.spend` and `Msg.receipt` tags.

This module formalizes `malModGame`, which runs the **exact** `challengeOracle`, `moderateOracle`,
`authnOracle`, and `postOracle` of `Sender.Defs`, hands the full RP–Moderator key `k` to the
adversary in `MalModPub`, and adds a `MalModQuery.forge` oracle calling `Auth.issueOracle rp.msch`
on any `Msg` (so the model also covers stateful/lookup authenticators and randomized signatures,
while for `Deploy.Mac.ofDet` the adversary can forge locally from `k` without calling `forge`).
The Relying Party's salt source `rp.salts` (e.g. `k_rp`) remains secret and independent of `k`.

## Main results

* **Unconditional bounds:** `malMod_binding_keep_id`, `malMod_binding_keep`,
  `malMod_auth_mismatch_keep`, and `malMod_commit_rejects_missing_com` (all `Pr = 0`).
* **Salt-keyed MAC reduction (`Mode.commit`):**
  * `SaltMacQuery`, `saltMacGame`, `malModMacRed`, `malModMacAdv`, `isQueryBounded_malModMacAdv`
    (`≤ q`), `malModMacAdv_one_issue_per_nonce` (at most **one** `issue` query per nonce/salt), and
    `malMod_bindingId_le_saltMac` (for *any* `SaltSource`, covering both issued and unissued nonces
    without a pending-nonce table, because unissued nonces have zero `issue` queries).
  * `commitMac`, `commitMacAt`, `malModCommitAdv`, `isQueryBounded_malModCommitAdv`,
    `malMod_binding_commit_id`, `malMod_binding_commit`, `malMod_binding_commit_uf`,
    `malMod_auth_mismatch_commit`: for `SaltSource.ofFn saltGen`, reduces directly to
    `(commitMac rp.commit saltGen).eufAdv` (and `ufAdv`), treating the commitment as a salt-keyed
    MAC (with zero `corrupt` queries and at most one `issue` per nonce).
  * `saltMacPrfDist`, `isQueryBounded_saltMacPrfDist`, `malMod_binding_commit_prf`: hops from
    `SaltSource.prf keyGenRp F enc` (with injective `enc` and `k_rp` independent of `k`) to
    `SaltSource.fresh (ProbComp.uniform R.Salt)` at the cost of one `q`-query `PRF.prfAdvantage`.
  * `slotMacAdv`, `isQueryBounded_slotMacAdv`, `malModVqForger`, `isQueryBounded_malModVqForger`,
    `malMod_binding_commit_fresh_vqForge`, `malMod_binding_commit_prf_vqForge`,
    `malMod_binding_commit_draft32`, `malMod_binding_commit_hmac32`: for `q`-query adversaries (at
    a fixed `ck`, or `R.CK = Unit` such as SHA-256 or HMAC-SHA-256), allocates at most `q` i.i.d.
    salt slots in `Fin q` and discharges via `Deploy.Mac.sufAdv_le_vqForge` to
    `q * Pr[vqForgeExperiment ...]` (plus one `PRF.prfAdvantage` term for PRF-derived salts).
    `malMod_binding_commit_hmac32` specializes to `draftOptHmacCommitment32` (and
    `malMod_binding_commit_hmac32_raw` pushes the encoded message through
    `senderHmacCommitInput_opt_injective` via `vqForgerComap` directly to raw
    `Deploy.Mac.ofDet commitHmac` over `OctetString`).
* **Necessity and scope-boundary attacks (all with `IsQueryBounded`):**
  * `malMod_strip_omitUnauth` (and `_binding`, 4 queries via `forge`) and
    `malMod_strip_omitUnauth_mac` (2 queries, computing MAC tags directly from leaked `k`): in the
    ablated `Mode.commitOmitUnauth` with `allowUnauth = true`, the Moderator strips an
    authenticated challenge's commitment and redeems it unauthenticated with probability `1`.
  * `omission_leaks_computeCom` (`Adv = 1`, 1 query) and `omission_leaks_computeCom_guess`
    (`Pr = 1`): in `Mode.commitOmitUnauth`, omitting the commitment on `none` reveals whether a
    request was authenticated.
  * `malMod_shared_key_breaks_binding` (4 queries, `Pr = 1`): reusing `k_rp = k` breaks
    `Mode.commit` binding even when every spend context carries a commitment.
  * `malMod_malleable_commit_breaks_binding` (4 queries, `Pr = 1`): hiding plus same-salt binding
    does **not** suffice against a malicious Moderator; a malleable commitment (such as the
    additive one-time pad `Witness.optAddCommit`) is broken even with `SaltSource.fresh`.
  * `malMod_forges_presBind` (3 queries, `Pr = 1`): a malicious Moderator holding `k` can mint a
    receipt for an arbitrary `presentation_binding` without running `moderate`, even while sender
    binding still holds.

## Assumptions and scope boundaries

* **Secret-salt MAC assumption (not merely hiding + binding):** `Mode.commit` security against a
  malicious Moderator treats `r ↦ (id ↦ H.com ck id r)` as a MAC keyed by the secret salt `r`
  (with at most one tag query per salt, plus verification queries from `post`). For the plain-hash
  construction `SHA-256("MOLE-Sender-Commitment-v1" || 0x00 || salt || I2OSP(len(sender_id), 2) ||
  sender_id)`, `senderCommitInput32_not_prefix` rules out naive Merkle-Damgard suffix extension for
  `len(sender_id) < 65536`, but full secret-prefix MAC unforgeability of SHA-256 is an **explicit
  assumption** (`vqForgeExperiment` / `commitMac.eufAdv`), not discharged in the random-oracle
  model or from collision resistance here. For the additive HMAC-SHA-256 variant
  `HMAC-SHA-256(salt, "MOLE-Sender-Commitment-v1" || 0x00 || sender_id)`
  (`draftOptHmacCommitment32`), `malMod_binding_commit_hmac32` and
  `malMod_binding_commit_hmac32_raw` replace that secret-prefix hash assumption with standard
  HMAC-SHA-256 unforgeability with verification queries (`vqForgeExperiment`) under a uniform
  32-octet `salt`.
* **Independent `k_rp` and distinct nonces:** `k_rp` must be sampled independently of `k` (see
  `malMod_shared_key_breaks_binding`). Because `malModGame` inherits unbounded counter nonces `ℕ`
  from `Sender.Defs`, `malMod_binding_commit_prf`, `malMod_binding_commit_draft32`, and
  `malMod_binding_commit_hmac32` take an
  injective `enc : ℕ → In` (e.g. `senderSaltInput ∘ encNonce`); a stateless RP drawing random
  32-octet nonces incurs an additional unmechanized birthday-collision term `≤ q (q - 1) / 2 ^ 257`.
* **Receipt-level `presentation_binding` and active hiding probes:** A malicious Moderator holding
  `k` (or, in an asymmetric-signature deployment, its own receipt-signing key) can still forge `pb`
  in receipts (`malMod_forges_presBind`). Likewise, on a mixed `allowUnauth = true` endpoint, *any*
  Moderator (whether shared-key MAC or asymmetric-signature, not only one holding `k`) can actively
  probe whether a seen spend context was unauthenticated by issuing a receipt for it and delivering
  it unauthenticated as `none`, consuming the nonce if accepted so the honest Client's delivery
  fails (in both `Mode.commit` and `Mode.keep`; see `Hiding.lean`).
* **Static `sa.ident` and single RP:** Inherited from `Sender.Defs`.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### The malicious-Moderator sender-binding game -/

/-- Replace the salt-source state type of an `RpTypes` record. -/
abbrev RpTypes.withSaltSt (R : RpTypes) (SaltSt' : Type) : RpTypes :=
  { R with SaltSt := SaltSt' }

/-- Replace the salt source of an `RpConfig` (leaving all other fields unchanged). -/
def RpConfig.withSalts {R : RpTypes} {SaltSt' : Type} (rp : RpConfig R)
    (salts : SaltSource ℕ SaltSt' R.Salt) : RpConfig (R.withSaltSt SaltSt') where
  msch := rp.msch
  commit := rp.commit
  salts := salts
  mode := rp.mode
  allowUnauth := rp.allowUnauth
  computePresBind := rp.computePresBind
  checkPresBind := rp.checkPresBind

/-- Public input handed to a malicious Moderator: commitment key, RP–Moderator public parameters,
the **full** RP–Moderator key `k`, and sender-authenticator public parameters. -/
abbrev MalModPub (R : RpTypes) (PS : Type) : Type := R.CK × R.AuthPub × R.AuthKey × PS

/-- Queries of `malModGame`: the four `Sender.Query` oracles plus `forge`, which issues an
arbitrary `rp.msch` tag without updating `rp.chal` or `rp.moderated`. -/
inductive MalModQuery (R : RpTypes) (J E Ev : Type) where
  /-- Trigger a spend challenge from the RP for `who` (`none` if unauthenticated). -/
  | challenge (who : Option (Principal J E))
  /-- Run the honest Moderator's `moderateOracle`. -/
  | moderate (nonce : ℕ) (com : Option R.Com) (sc : R.Tag) (pb : PresentationBinding)
  /-- Directly issue a tag on any `Msg` under the RP–Moderator key (without logging in `chal` or
  `moderated`). -/
  | forge (m : Msg R.Com R.Tag)
  /-- Ask honest sender `j` to authenticate `req`. -/
  | authn (j : J) (req : Request R.Hdr R.Com R.Tag)
  /-- Deliver a receipt POST `req` to `response_url` as `who` with optional evidence `ev`. -/
  | post (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev)

/-- Response type of each `MalModQuery`. -/
@[reducible] def MalModQuery.Resp (R : RpTypes) (Ev : Type) {J E : Type} :
    MalModQuery R J E Ev → Type
  | .challenge _ => ℕ × Option R.Com × R.Tag
  | .moderate _ _ _ _ => Option R.Tag
  | .forge _ => R.Tag
  | .authn _ _ => Ev
  | .post _ _ _ => Bool

/-- Oracle interface of `malModGame`. -/
abbrev MalModSpec (R : RpTypes) (J E Ev : Type) : MalModQuery R J E Ev → Type :=
  MalModQuery.Resp R Ev

/-- A malicious-Moderator adversary returning `β`. -/
abbrev MalModAdversary (R : RpTypes) (J E PS Ev β : Type) : Type :=
  MalModPub R PS → ProbOracleComp (MalModSpec R J E Ev) β

section MalModGame

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Handle `MalModQuery.forge`: issue a tag on `m` via `rp.msch` without touching `st.rp`. -/
def forgeOracle (rp : RpConfig R) (m : Msg R.Com R.Tag) :
    StateT (GameState R J E SK Covered Ev) ProbComp R.Tag := fun st => do
  let (t, auth') ← Auth.issueOracle rp.msch () m st.auth
  pure (t, { st with auth := auth' })

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Oracle procedure of `malModGame`, reusing `Sender.Defs`'s four oracles verbatim. -/
def malModOracle (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) :
    (q : MalModQuery R J E Ev) → StateT (GameState R J E SK Covered Ev) ProbComp (q.Resp R Ev)
  | .challenge who => challengeOracle rp sa who
  | .moderate n c sc pb => moderateOracle rp n c sc pb
  | .forge m => forgeOracle rp m
  | .authn j req => authnOracle sa j req
  | .post who req ev => postOracle rp sa who req ev

/-- Sample initial public input (including `ak.2 ()`) and `GameState` for a fixed `ck`. -/
def malModInitAt (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK) :
    ProbComp (MalModPub R PS × GameState R J E SK Covered Ev) := do
  let ak ← rp.msch.keyGen
  let sk ← sa.scheme.keyGen
  let saltSt ← rp.salts.init
  pure ((ck, ak.1, ak.2 (), sk.1), ⟨ck, saltSt, RpState.init R J E, Auth.State.init ak.2,
    Auth.State.init sk.2⟩)

/-- The malicious-Moderator `OracleGame` at a fixed commitment key `ck`. -/
def malModGameAt {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (ck : R.CK) (win : β → GameState R J E SK Covered Ev → Bool) :
    OracleGame (MalModSpec R J E Ev) (GameState R J E SK Covered Ev) (MalModPub R PS) β where
  init := malModInitAt rp sa ck
  oracle := malModOracle rp sa
  finish := win

/-- The malicious-Moderator `OracleGame`, sampling `ck ← rp.commit.keyGen`. -/
def malModGame {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) :
    OracleGame (MalModSpec R J E Ev) (GameState R J E SK Covered Ev) (MalModPub R PS) β where
  init := rp.commit.keyGen >>= malModInitAt rp sa
  oracle := malModOracle rp sa
  finish := win

/-- Run `A` in `malModGame` and decide with `win`. -/
def malModExp {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : MalModAdversary R J E PS Ev β) :
    Experiment :=
  (malModGame rp sa win).run A

/-- Run `A` in `malModGameAt` at fixed `ck` and decide with `win`. -/
def malModExpAt {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : MalModAdversary R J E PS Ev β) :
    Experiment :=
  (malModGameAt rp sa ck win).run A

/-- Final `(output, state)` distribution of `malModGame`. -/
noncomputable def malModLaw {β : Type} (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : MalModAdversary R J E PS Ev β) : PMF (β × GameState R J E SK Covered Ev) :=
  (malModGame rp sa fun _ _ => false).law A

/-- Monotonicity of `malModExp` on reachable final states. -/
theorem pr_malModExp_mono {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win win' : β → GameState R J E SK Covered Ev → Bool} {A : MalModAdversary R J E PS Ev β}
    (h : ∀ z ∈ (malModLaw rp sa A).support, win z.1 z.2 = true → win' z.1 z.2 = true) :
    Pr[malModExp rp sa win A] ≤ Pr[malModExp rp sa win' A] := by
  refine pr_le_of_eval_le ?_
  rw [malModExp, malModExp, OracleGame.eval_run, OracleGame.eval_run]
  exact PMF.map_true_mono _ h

/-- Zero-probability helper for `malModExp`. -/
theorem pr_malModExp_eq_zero {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win : β → GameState R J E SK Covered Ev → Bool} {A : MalModAdversary R J E PS Ev β}
    (h : ∀ z ∈ (malModLaw rp sa A).support, win z.1 z.2 = false) :
    Pr[malModExp rp sa win A] = 0 := by
  rw [malModExp, OracleGame.eval_run_true, (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr,
    ENNReal.toReal_zero]
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have hw' : win z.1 z.2 = true := hw
  rw [h z hz] at hw'
  exact Bool.false_ne_true hw'

/-- Unit-probability helper for `malModExp`. -/
theorem pr_malModExp_eq_one {β : Type} {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {win : β → GameState R J E SK Covered Ev → Bool} {A : MalModAdversary R J E PS Ev β}
    (h : ∀ z ∈ (malModLaw rp sa A).support, win z.1 z.2 = true) :
    Pr[malModExp rp sa win A] = 1 := by
  rw [malModExp, OracleGame.eval_run_true]
  have h1 : ((malModGame rp sa win).law A).toOuterMeasure
      {z | (malModGame rp sa win).finish z.1 z.2 = true} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr h
  rw [h1, ENNReal.toReal_one]

/-- Malicious-Moderator sender-level binding violation experiment (`¬ Bound`). -/
def malModBindingExp {β : Type} [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ Bound st.rp)) A

/-- Malicious-Moderator identifier-level binding violation experiment (`¬ BoundId sa.ident`). -/
def malModBindingIdExp {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ BoundId sa.ident st.rp)) A

/-- Malicious-Moderator identifier-level binding violation at a fixed `ck`. -/
def malModBindingIdExpAt {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK)
    (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExpAt rp sa ck (fun _ st => decide (¬ BoundId sa.ident st.rp)) A

/-- Malicious-Moderator `¬ RejectsUnauth` experiment. -/
def malModUnauthExp {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ RejectsUnauth st.rp)) A

/-- Malicious-Moderator `¬ RejectsAuthMismatch` experiment (both directions). -/
def malModAuthMismatchExp {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ RejectsAuthMismatch st.rp)) A

/-- Malicious-Moderator `¬ RejectsMissingCom` experiment. -/
def malModMissingComExp {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ RejectsMissingCom st.rp)) A

/-- Malicious-Moderator `¬ PresBound` experiment. -/
def malModPresBoundExp {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) : Experiment :=
  malModExp rp sa (fun _ st => decide (¬ PresBound rp.computePresBind st.rp)) A

/-! ### Unconditional bounds against a malicious Moderator -/

private structure MalModBaseInv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (st : GameState R J E SK Covered Ev) : Prop where
  fresh : ∀ n, st.rp.next ≤ n → st.rp.chal n = none
  kept : rp.mode = .keep → BoundId sa.ident st.rp
  missingCom : rp.mode = .commit → RejectsMissingCom st.rp

private theorem malModBaseInv_of_mem {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : MalModAdversary R J E PS Ev β) :
    ∀ z ∈ (malModLaw rp sa A).support, MalModBaseInv rp sa z.2 := by
  refine OracleGame.forall_mem_support_law (malModGame rp sa fun _ _ => false)
    (MalModBaseInv rp sa) ?_ ?_ A
  · intro ps hps
    simp only [malModGame, malModInitAt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hps
    exact ⟨fun _ _ => rfl, fun _ _ h => by simp [RpState.init] at h,
      fun _ _ h => by simp [RpState.init] at h⟩
  · intro q st h z hz
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, malModGame, malModOracle, challengeOracle,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _, _⟩, -, ⟨_, _⟩, -, rfl⟩ := hz
      have hfr := h.fresh st.rp.next le_rfl
      refine ⟨fun n hn => ?_, fun hk e he => ?_, h.missingCom⟩
      · dsimp only [RpState.afterChallenge] at hn ⊢
        rw [Function.update_of_ne (by omega : n ≠ st.rp.next)]
        exact h.fresh n (by omega)
      · have hb := h.kept hk e he
        have hne : e.req.body.nonce ≠ st.rp.next := fun heq => by rw [heq, hfr] at hb; simp at hb
        dsimp only [RpState.afterChallenge]
        rwa [Function.update_of_ne hne]
    | moderate n c sc pb =>
      simp only [OracleGame.oracleLaw, malModGame, malModOracle, moderateOracle,
        ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz
        subst hz; exact ⟨h.fresh, h.kept, h.missingCom⟩
      | true =>
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
        exact ⟨h.fresh, h.kept, h.missingCom⟩
    | forge m =>
      simp only [OracleGame.oracleLaw, malModGame, malModOracle, forgeOracle,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
      exact ⟨h.fresh, h.kept, h.missingCom⟩
    | authn j req =>
      simp only [OracleGame.oracleLaw, malModGame, malModOracle, authnOracle,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
      exact ⟨h.fresh, h.kept, h.missingCom⟩
    | post who req ev =>
      simp only [OracleGame.oracleLaw, malModGame, malModOracle, postOracle] at hz
      split_ifs at hz with hguard
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
      · obtain ⟨-, -, hkeep, hcomSome, -⟩ :=
          (postEarlyReject_eq_false_iff rp sa.ident st.rp who req).mp
            (Bool.eq_false_iff.mpr hguard)
        simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨⟨_, _, _⟩, -, hz⟩ := hz
        dsimp only at hz
        split_ifs at hz
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨⟨_, _⟩, -, ⟨_, _⟩, -, ⟨_, _⟩, -, hz⟩ := hz
          dsimp only at hz
          split_ifs at hz
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
            refine ⟨h.fresh, fun hk e he => ?_, fun hm e he => ?_⟩
            · rcases List.mem_cons.mp he with rfl | he
              · simp only [keepGuard, hk] at hkeep
                cases hch : st.rp.chal req.body.nonce with
                | none => simp [hch] at hkeep
                | some orig =>
                  simp only [hch, decide_eq_true_eq] at hkeep
                  simp [RpState.afterAccept, hch, hkeep]
              · exact h.kept hk e he
            · rcases List.mem_cons.mp he with rfl | he
              · exact hcomSome hm
              · exact h.missingCom hm e he
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
            exact ⟨h.fresh, h.kept, h.missingCom⟩
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
          exact ⟨h.fresh, h.kept, h.missingCom⟩

/-- **Stateful binding against a malicious Moderator (identifier level).** In `Mode.keep`, even
when the Moderator holds `k` and calls `forge`, `BoundId` holds with violation probability `0`. -/
theorem malMod_binding_keep_id {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep)
    (A : MalModAdversary R J E PS Ev β) : Pr[malModBindingIdExp rp sa A] = 0 :=
  pr_malModExp_eq_zero fun z hz => by simp [(malModBaseInv_of_mem rp sa A z hz).kept hmode]

/-- **Stateful binding against a malicious Moderator.** In `Mode.keep` with `sa.DistinctIds`,
`Bound` holds with violation probability `0` against any malicious Moderator. -/
theorem malMod_binding_keep {β : Type} [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep) (hid : sa.DistinctIds)
    (A : MalModAdversary R J E PS Ev β) : Pr[malModBindingExp rp sa A] = 0 :=
  pr_malModExp_eq_zero fun z hz => by
    simp [((malModBaseInv_of_mem rp sa A z hz).kept hmode).bound hid]

/-- **Two-way auth-mismatch rejection in `Mode.keep` against a malicious Moderator.** -/
theorem malMod_auth_mismatch_keep {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep)
    (A : MalModAdversary R J E PS Ev β) : Pr[malModAuthMismatchExp rp sa A] = 0 :=
  pr_malModExp_eq_zero fun z hz => by
    simp [((malModBaseInv_of_mem rp sa A z hz).kept hmode).rejectsAuthMismatch]

/-- **Mandatory commitment in `Mode.commit` against a malicious Moderator.** No receipt with
`com = none` is ever accepted, even when the Moderator holds `k` and calls `forge`. -/
theorem malMod_commit_rejects_missing_com {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (A : MalModAdversary R J E PS Ev β) : Pr[malModMissingComExp rp sa A] = 0 :=
  pr_malModExp_eq_zero fun z hz => by simp [(malModBaseInv_of_mem rp sa A z hz).missingCom hmode]

end MalModGame

/-! ### Salt-keyed MAC interface and `commitMac` -/

/-- Minimal two-operation (no-corruption) multi-nonce MAC oracle interface for a commitment keyed by
its per-nonce secret salt. -/
inductive SaltMacQuery (M C : Type) where
  /-- Compute the commitment to `m` under nonce `n`'s salt. -/
  | issue (n : ℕ) (m : M)
  /-- Check whether `c` equals the commitment to `m` under nonce `n`'s salt. -/
  | verify (n : ℕ) (m : M) (c : C)

/-- Reply type of `SaltMacQuery`. -/
@[reducible] def SaltMacSpec (M C : Type) : SaltMacQuery M C → Type
  | .issue _ _ => C
  | .verify _ _ _ => Bool

/-- Challenger state of `saltMacGame`. -/
structure SaltMacState (CK SaltSt M : Type) where
  /-- Commitment public key. -/
  ck : CK
  /-- Private state of the `SaltSource`. -/
  saltSt : SaltSt
  /-- Issued `(nonce, message)` pairs, newest first. -/
  log : List (ℕ × M) := []
  /-- Whether a `verify` query succeeded on an unissued `(nonce, message)` pair. -/
  forged : Bool := false

/-- Multi-nonce salt-keyed MAC game for any `SaltSource ℕ SaltSt Salt` and commitment function
`com : CK → M → Salt → C`. -/
def saltMacGame {CK M C Salt SaltSt : Type} [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (salts : SaltSource ℕ SaltSt Salt) :
    OracleGame (SaltMacSpec M C) (SaltMacState CK SaltSt M) CK Unit where
  init := do
    let ck ← ckGen
    let ss ← salts.init
    pure (ck, ⟨ck, ss, [], false⟩)
  oracle
    | .issue n m => fun st => do
      let (r, ss') ← salts.get n st.saltSt
      pure (com st.ck m r, { st with saltSt := ss', log := (n, m) :: st.log })
    | .verify n m c => fun st => do
      let (r, ss') ← salts.get n st.saltSt
      let ok := decide (com st.ck m r = c)
      pure (ok, { st with
        saltSt := ss'
        forged := st.forged || (ok && !decide ((n, m) ∈ st.log)) })
  finish _ st := st.forged

/-- At a fixed commitment key `ck`, view `H` as a deterministic `Deploy.Mac` keyed by the salt. -/
def commitMacAt {CK M C Salt : Type} [DecidableEq C]
    (H : Credential.HashCommitment CK M C Salt) (ck : CK) : Deploy.Mac Salt M C :=
  Deploy.Mac.ofDet fun r m => H.com ck m r

/-- View `H` as a `ℕ`-indexed `AuthScheme` whose public parameter is `ck` and whose per-nonce key
is `(ck, f n)` for `f ← saltGen` (supporting keyed `HashCommitment`s as well as unkeyed
`CK = Unit`). -/
def commitMac {CK M C Salt : Type} [DecidableEq C]
    (H : Credential.HashCommitment CK M C Salt) (saltGen : ProbComp (ℕ → Salt)) :
    AuthScheme ℕ (CK × Salt) CK M C where
  keyGen := do
    let ck ← H.keyGen
    let f ← saltGen
    pure (ck, fun n => (ck, f n))
  issue ks _ _ m := pure (H.com ks.1 m ks.2)
  verify ks _ _ m c := pure (decide (H.com ks.1 m ks.2 = c))

/-! ### Reduction from `malModGame` (`Mode.commit`) to `saltMacGame` -/

/-- Local simulation state of `malModMacRed` (everything in `GameState` except `ck`, `saltSt`, and
the unused ghost fields `chalSalt`/`coll`). -/
structure MalModSimState (R : RpTypes) (J E SK Covered Ev : Type) where
  /-- RP bookkeeping (`chalSalt` and `coll` remain empty). -/
  rp : RpState R J E
  /-- Locally simulated RP–Moderator authenticator state (whose key `k` is given to `A`). -/
  auth : Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag
  /-- Locally simulated honest-sender authenticator state. -/
  senderAuth : Auth.State J SK Covered Ev

section MalModToSaltMac

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Explicit stateful reduction from `malModGame` (in `Mode.commit`) to `saltMacGame`. It samples
`rp.msch` and `sa.scheme` keys locally, hands `k` to `A`, forwards `challenge` to `.issue` (once
per fresh counter nonce) and `post` commitment checks to `.verify`, and simulates `moderate`,
`forge`, and `authn` locally with zero `SaltMacQuery` calls. -/
def malModMacRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) :
    Credential.Reduction (MalModSpec R J E Ev) (SaltMacSpec (Option R.SenderId) R.Com)
      (MalModSimState R J E SK Covered Ev) (MalModPub R PS) R.CK β Unit where
  init ck := do
    let ak ← rp.msch.keyGen
    let sk ← sa.scheme.keyGen
    pure ((ck, ak.1, ak.2 (), sk.1),
      ⟨RpState.init R J E, Auth.State.init ak.2, Auth.State.init sk.2⟩)
  handler
    | .challenge who => fun ρ => do
      let n := ρ.rp.next
      let c ← ProbOracleComp.query
        (spec := SaltMacSpec (Option R.SenderId) R.Com) (.issue n (who.map sa.ident))
      let (sc, auth') ← ProbOracleComp.sample
        (Auth.issueOracle rp.msch () (.spend n (some c)) ρ.auth)
      pure ((n, some c, sc), { ρ with rp := ρ.rp.afterChallenge who none, auth := auth' })
    | .moderate n c? sc pb => fun ρ => do
      let (ok, auth₁) ← ProbOracleComp.sample
        (Auth.verifyOracle rp.msch () (.spend n c?) sc ρ.auth)
      if ok then do
        let (rc, auth₂) ← ProbOracleComp.sample
          (Auth.issueOracle rp.msch () (.receipt n c? sc pb) auth₁)
        pure (some rc,
          { ρ with
            rp := { ρ.rp with moderated := (n, c?, sc, pb) :: ρ.rp.moderated }
            auth := auth₂ })
      else
        pure (none, { ρ with auth := auth₁ })
    | .forge m => fun ρ => do
      let (t, auth') ← ProbOracleComp.sample (Auth.issueOracle rp.msch () m ρ.auth)
      pure (t, { ρ with auth := auth' })
    | .authn j req => fun ρ => do
      let (σ, sAuth') ← ProbOracleComp.sample
        (Auth.issueOracle sa.scheme j (sa.covers req) ρ.senderAuth)
      pure (σ, { ρ with rp := { ρ.rp with sent := (j, req) :: ρ.rp.sent }, senderAuth := sAuth' })
    | .post who req ev => fun ρ =>
      let b := req.body
      if postEarlyReject rp sa.ident ρ.rp who req then
        pure (false, ρ)
      else
        match b.com with
        | none => pure (false, ρ)
        | some c => do
          let okC ← ProbOracleComp.query
            (spec := SaltMacSpec (Option R.SenderId) R.Com) (.verify b.nonce (who.map sa.ident) c)
          if okC then do
            let (ok1, auth₁) ← ProbOracleComp.sample
              (Auth.verifyOracle rp.msch () (.spend b.nonce b.com) b.sc ρ.auth)
            let (ok2, auth₂) ← ProbOracleComp.sample
              (Auth.verifyOracle rp.msch () (.receipt b.nonce b.com b.sc b.pb) b.rc auth₁)
            let (ok3, sAuth') ← ProbOracleComp.sample
              (verifySender sa.scheme who (sa.covers req) ev ρ.senderAuth)
            if ok1 && ok2 && ok3 then
              pure (true, { ρ with
                rp := { ρ.rp with used := b.nonce :: ρ.rp.used, log := ⟨who, req⟩ :: ρ.rp.log }
                auth := auth₂
                senderAuth := sAuth' })
            else
              pure (false, { ρ with auth := auth₂, senderAuth := sAuth' })
          else
            pure (false, ρ)
  out _ _ := ()

/-- The `saltMacGame` adversary produced by `malModMacRed`. -/
def malModMacAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : MalModAdversary R J E PS Ev β) :
    R.CK → ProbOracleComp (SaltMacSpec (Option R.SenderId) R.Com) Unit :=
  (malModMacRed rp sa).adv A

/-- `malModMacAdv` makes at most `q` queries to `SaltMacSpec` when `A` makes at most `q` queries
(`challenge` makes `1` `issue`, `post` makes at most `1` `verify`, all other queries make `0`). -/
theorem isQueryBounded_malModMacAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : MalModAdversary R J E PS Ev β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (ck : R.CK) :
    (malModMacAdv rp sa A ck).IsQueryBounded q := by
  unfold malModMacAdv
  simpa only [Nat.one_mul] using
    (malModMacRed rp sa).isQueryBounded_adv (k := 1) (fun qr ρ => by
      cases qr with
      | challenge _ =>
        refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => ?_
        exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 0
      | moderate _ _ _ _ =>
        refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => exact .pure _ 1
        | true => exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | forge _ =>
        exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | authn _ _ =>
        exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | post who req ev =>
        dsimp only [malModMacRed]
        split_ifs
        · exact .pure _ 1
        · cases req.body.com with
          | none => exact .pure _ 1
          | some _ =>
            refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun okC => ?_
            cases okC with
            | false => exact .pure _ 0
            | true =>
              refine ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ =>
                ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ =>
                  ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => ?_
              dsimp only; split_ifs <;> exact .pure _ 0) hA ck

private def stripGhost (s : RpState R J E) : RpState R J E :=
  { s with chalSalt := fun _ => none, coll := [] }

private def stripGame (st : GameState R J E SK Covered Ev) : GameState R J E SK Covered Ev :=
  { st with rp := stripGhost st.rp }

private def malModSlimGame (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (ckGen : ProbComp R.CK) :
    OracleGame (MalModSpec R J E Ev) (GameState R J E SK Covered Ev) (MalModPub R PS) β where
  init := ckGen >>= malModInitAt rp sa
  oracle q := fun st => (fun z => (z.1, stripGame z.2)) <$> malModOracle rp sa q st
  finish _ st := decide (¬ BoundId sa.ident st.rp)

omit [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq J] in
private theorem postEarlyReject_stripGhost (rp : RpConfig R)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) :
    postEarlyReject rp ident (stripGhost s) who req = postEarlyReject rp ident s who req := rfl

private theorem law_malMod_to_slim (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (ckGen : ProbComp R.CK) (A : MalModAdversary R J E PS Ev β) :
    let G : OracleGame (MalModSpec R J E Ev) (GameState R J E SK Covered Ev)
        (MalModPub R PS) β :=
      ⟨ckGen >>= malModInitAt rp sa, malModOracle rp sa,
        fun _ st => decide (¬ BoundId sa.ident st.rp)⟩
    ProbComp.eval (G.run A) = ProbComp.eval ((malModSlimGame rp sa ckGen).run A) := by
  intro G
  refine OracleGame.eval_run_eq_of_represent G (malModSlimGame rp sa ckGen) stripGame ?_ ?_
    (fun _ _ => rfl) A
  · simp only [G, malModSlimGame, malModInitAt, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, stripGame, stripGhost, RpState.init]
  · intro q st
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, G, malModSlimGame, malModOracle, challengeOracle,
        stripGame, stripGhost, RpState.afterChallenge, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | moderate n c? sc pb =>
      simp only [OracleGame.oracleLaw, G, malModSlimGame, malModOracle, moderateOracle,
        stripGame, stripGhost, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ok, _⟩ => ?_)
      cases ok with
      | false => simp [PMF.pure_map, stripGame, stripGhost]
      | true =>
        simp only [↓reduceIte, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, stripGame, stripGhost]
    | forge m =>
      simp only [OracleGame.oracleLaw, G, malModSlimGame, malModOracle, forgeOracle,
        stripGame, stripGhost, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | authn j req =>
      simp only [OracleGame.oracleLaw, G, malModSlimGame, malModOracle, authnOracle,
        stripGame, stripGhost, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | post who req ev =>
      simp only [OracleGame.oracleLaw, G, malModSlimGame, malModOracle, postOracle,
        stripGame, postEarlyReject_stripGhost]
      split_ifs
      · simp [PMF.pure_map, stripGame, stripGhost]
      · simp only [map_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ec, r?, ss'⟩ => ?_)
        dsimp only
        split_ifs
        · simp only [map_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun ⟨ok1, _⟩ => congrArg _ (funext fun ⟨ok2, _⟩ =>
            congrArg _ (funext fun ⟨ok3, _⟩ => ?_)))
          dsimp only; split_ifs <;> simp [PMF.pure_map, stripGame, stripGhost, RpState.afterAccept]
        · simp [PMF.pure_map, stripGame, stripGhost]

private theorem law_red_to_slim (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (ckGen : ProbComp R.CK) (A : MalModAdversary R J E PS Ev β) :
    let P := saltMacGame rp.commit.com ckGen rp.salts
    let rep : MalModSimState R J E SK Covered Ev ×
        SaltMacState R.CK R.SaltSt (Option R.SenderId) → GameState R J E SK Covered Ev :=
      fun ⟨ρ, sm⟩ => ⟨sm.ck, sm.saltSt, stripGhost ρ.rp, ρ.auth, ρ.senderAuth⟩
    (((malModMacRed rp sa).game P).law A).map (Prod.map id rep) =
      (malModSlimGame rp sa ckGen).law A := by
  intro P rep
  refine OracleGame.law_map_of_represent _ _ rep ?_ ?_ A
  · simp only [Credential.Reduction.game, malModMacRed, P, saltMacGame, malModSlimGame,
      malModInitAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep, stripGhost, RpState.init]
    refine congrArg _ (funext fun ck => ?_)
    calc _ = (ProbComp.eval rp.msch.keyGen).bind fun ak =>
            (ProbComp.eval rp.salts.init).bind fun ss =>
            (ProbComp.eval sa.scheme.keyGen).bind fun sk => _ := PMF.bind_comm _ _ _
      _ = _ := congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  · intro q ⟨ρ, sm⟩
    rw [red_oracleLaw_eq]
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, malModMacRed, P, saltMacGame, malModSlimGame, malModOracle,
        challengeOracle, computeCom, hmode, runState_query_bind_eq, runState_sample_bind_eq,
        runState_pure_eq, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep, stripGame,
        stripGhost, RpState.afterChallenge]
    | moderate n c? sc pb =>
      simp only [OracleGame.oracleLaw, malModMacRed, malModSlimGame, malModOracle, moderateOracle,
        runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind, rep]
      refine congrArg _ (funext fun ⟨ok, _⟩ => ?_)
      cases ok with
      | false => simp [PMF.pure_map, stripGame, stripGhost]
      | true =>
        simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
          id_eq, stripGame, stripGhost]
    | forge m =>
      simp only [OracleGame.oracleLaw, malModMacRed, malModSlimGame, malModOracle, forgeOracle,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep, stripGame,
        stripGhost]
    | authn j req =>
      simp only [OracleGame.oracleLaw, malModMacRed, malModSlimGame, malModOracle, authnOracle,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep, stripGame,
        stripGhost]
    | post who req ev =>
      simp only [OracleGame.oracleLaw, malModMacRed, P, saltMacGame, malModSlimGame, malModOracle,
        postOracle, rep, postEarlyReject_stripGhost]
      by_cases hg : postEarlyReject rp sa.ident ρ.rp who req = true
      · simp [hg, PMF.pure_map, stripGame, stripGhost]
      · have hgf : postEarlyReject rp sa.ident ρ.rp who req = false := Bool.eq_false_iff.mpr hg
        have hsome : req.body.com.isSome = true :=
          ((postEarlyReject_eq_false_iff rp sa.ident ρ.rp who req).mp hgf).2.2.2.1 hmode
        cases hbc : req.body.com with
        | none => simp [hbc] at hsome
        | some c =>
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, computeCom, hmode,
            runState_query_bind_eq, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨r, ss'⟩ => ?_)
          dsimp only
          by_cases hceq : c = rp.commit.com sm.ck (who.map sa.ident) r
          · have hceq' : rp.commit.com sm.ck (who.map sa.ident) r = c := hceq.symm
            simp only [hceq', decide_true, ↓reduceIte, runState_sample_bind_eq, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok1, _⟩ => congrArg _ (funext fun ⟨ok2, _⟩ =>
              congrArg _ (funext fun ⟨ok3, _⟩ => ?_)))
            dsimp only
            split_ifs <;> simp [PMF.pure_map, stripGame, stripGhost, RpState.afterAccept]
          · have hceq' : rp.commit.com sm.ck (who.map sa.ident) r ≠ c := Ne.symm hceq
            simp [hceq, hceq', PMF.pure_map, stripGame, stripGhost]

private structure MalModCommitInv (ident : Principal J E → R.SenderId)
    (rs : MalModSimState R J E SK Covered Ev ×
      SaltMacState R.CK R.SaltSt (Option R.SenderId)) : Prop where
  fresh : ∀ n, rs.1.rp.next ≤ n → rs.1.rp.chal n = none
  tagged : ∀ p ∈ rs.2.log, (rs.1.rp.chal p.1).map (Option.map ident) = some p.2
  nodup : (rs.2.log.map Prod.fst).Nodup
  bound : rs.2.forged = true ∨ BoundId ident rs.1.rp

private theorem malModCommitInv_of_mem (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (ckGen : ProbComp R.CK)
    (A : MalModAdversary R J E PS Ev β) :
    ∀ z ∈ (((malModMacRed rp sa).game (saltMacGame rp.commit.com ckGen rp.salts)).law A).support,
      MalModCommitInv sa.ident z.2 := by
  refine OracleGame.forall_mem_support_law _ (MalModCommitInv sa.ident) ?_ ?_ A
  · intro ps hps
    simp only [Credential.Reduction.game, malModMacRed, saltMacGame, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
    obtain ⟨_, ⟨_, -, _, -, rfl⟩, _, ⟨_, -, _, -, rfl⟩, rfl⟩ := hps
    exact ⟨fun _ _ => rfl, by simp, by simp, Or.inr fun _ h => by simp [RpState.init] at h⟩
  · intro q ⟨ρ, sm⟩ h z hz
    rw [red_oracleLaw_eq] at hz
    cases q with
    | challenge who =>
      simp only [malModMacRed, saltMacGame, runState_query_bind_eq, runState_sample_bind_eq,
        runState_pure_eq, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, ⟨_, _⟩, -, rfl⟩ := hz
      have hfr := h.fresh ρ.rp.next le_rfl
      refine ⟨fun n hn => ?_, fun p hp => ?_, ?_, h.bound.imp_right fun hb e he => ?_⟩
      · dsimp only [RpState.afterChallenge] at hn ⊢
        rw [Function.update_of_ne (by omega : n ≠ ρ.rp.next)]
        exact h.fresh n (by dsimp only; omega)
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp [RpState.afterChallenge]
        · have ht := h.tagged p hp
          have hne : p.1 ≠ ρ.rp.next := fun heq => by rw [heq, hfr] at ht; simp at ht
          dsimp only [RpState.afterChallenge]
          rwa [Function.update_of_ne hne]
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨p, hp, hpe⟩ => ?_, h.nodup⟩
        have ht := h.tagged p hp
        rw [hpe, hfr] at ht; simp at ht
      · have he' := hb e he
        have hne : e.req.body.nonce ≠ ρ.rp.next := fun heq => by rw [heq, hfr] at he'; simp at he'
        dsimp only [RpState.afterChallenge]
        rwa [Function.update_of_ne hne]
    | moderate n c? sc pb =>
      simp only [malModMacRed, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz
        subst hz; exact ⟨h.fresh, h.tagged, h.nodup, h.bound⟩
      | true =>
        simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
        exact ⟨h.fresh, h.tagged, h.nodup, h.bound⟩
    | forge m =>
      simp only [malModMacRed, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
      exact ⟨h.fresh, h.tagged, h.nodup, h.bound⟩
    | authn j req =>
      simp only [malModMacRed, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
      exact ⟨h.fresh, h.tagged, h.nodup, h.bound⟩
    | post who req ev =>
      dsimp only [malModMacRed] at hz
      split_ifs at hz
      · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz
        subst hz; exact h
      · cases hbc : req.body.com with
        | none =>
          simp only [hbc, runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact h
        | some c =>
          simp only [hbc, saltMacGame, runState_query_bind_eq, bind_assoc, pure_bind, map_bind,
            ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨⟨r, ss'⟩, -, hz⟩ := hz
          dsimp only at hz
          by_cases hceq : rp.commit.com sm.ck (who.map sa.ident) r = c
          · simp only [hceq, decide_true, ↓reduceIte, Bool.true_and, runState_sample_bind_eq,
              map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
            obtain ⟨⟨ok1, _⟩, -, ⟨ok2, _⟩, -, ⟨ok3, _⟩, -, hz⟩ := hz
            dsimp only at hz
            split_ifs at hz
            · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hz
              subst hz
              refine ⟨h.fresh, h.tagged, h.nodup, ?_⟩
              dsimp only
              by_cases hmem : (req.body.nonce, who.map sa.ident) ∈ sm.log
              · rcases h.bound with hf | hb
                · exact Or.inl (by dsimp only at hf; simp [hf])
                · right
                  intro e he
                  rcases List.mem_cons.mp he with rfl | he
                  · exact h.tagged _ hmem
                  · exact hb e he
              · exact Or.inl (by simp [hmem])
            · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hz
              subst hz
              exact ⟨h.fresh, h.tagged, h.nodup,
                h.bound.imp_left fun hf => by dsimp only at hf; simp [hf]⟩
          · simp only [hceq, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
              Bool.or_false, runState_pure_eq, map_pure, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            subst hz
            exact ⟨h.fresh, h.tagged, h.nodup, h.bound⟩

private theorem reduction_law_game {Q Q' : Type} {sp : Q → Type} {sp' : Q' → Type}
    {ρ σ P P' O O' : Type} (red : Credential.Reduction sp sp' ρ P P' O O')
    (G : OracleGame sp' σ P' O') (A : P → ProbOracleComp sp O) :
    G.law (red.adv A) = ((red.game G).law A).map fun w => (red.out w.1 w.2.1, w.2.2) := by
  rw [← OracleGame.eval_exec, ← OracleGame.eval_exec, ← ProbComp.eval_map]
  congr 1
  simp only [OracleGame.exec, Credential.Reduction.game, Credential.Reduction.adv,
    bind_assoc, pure_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    ProbOracleComp.runState_simulateState, bind_map_left, map_bind]
  exact bind_congr fun _ => bind_congr fun _ => bind_pure_comp _ _

private theorem eufForged_verified_eq {I K V T : Type}
    [DecidableEq I] [DecidableEq V] [DecidableEq T]
    (a : Auth.State I K V T) (hcor : a.corrupted = []) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).eufForged =
      (a.eufForged || (ok && !decide (∃ y ∈ a.log, y.key = x.key ∧ y.value = x.value))) := by
  cases ok with
  | false => simp
  | true =>
    simp only [Bool.true_and, Auth.State.verified, Auth.State.Fresh, hcor, List.not_mem_nil,
      not_false_eq_true, true_and]
    by_cases hx : x ∈ a.log
    · have hm : ∃ y ∈ a.log, y.key = x.key ∧ y.value = x.value := ⟨x, hx, rfl, rfl⟩
      simp [hx, hm]
    · simp only [hx, not_false_eq_true, ↓reduceIte, Auth.State.eufForged, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, Auth.Forgery.newValue]
      congr 1
      by_cases hm : ∃ y ∈ a.log, y.key = x.key ∧ y.value = x.value
      · simp [hm]
      · simp only [hm, decide_false, Bool.not_false]
        simpa using fun y hy hk hv => hm ⟨y, hy, hk, hv⟩

/-- **`malModMacAdv` issues at most one commitment per nonce (salt).** In every reachable final
state of `saltMacGame` driven by `malModMacAdv`, the list of queried `issue` nonces has no
duplicates (because `challengeOracle` uses fresh counter nonces `0, 1, 2, ...`). -/
theorem malModMacAdv_one_issue_per_nonce (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (ckGen : ProbComp R.CK)
    (A : MalModAdversary R J E PS Ev β) :
    ∀ z ∈ ((saltMacGame rp.commit.com ckGen rp.salts).law (malModMacAdv rp sa A)).support,
      (z.2.log.map Prod.fst).Nodup := by
  intro z hz
  have hlaw := reduction_law_game (malModMacRed rp sa) (saltMacGame rp.commit.com ckGen rp.salts) A
  rw [malModMacAdv, hlaw, PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact (malModCommitInv_of_mem rp sa ckGen A w hw).nodup

private theorem pr_malModBindingId_le_saltMac_aux (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (ckGen : ProbComp R.CK) (A : MalModAdversary R J E PS Ev β) :
    let G : OracleGame (MalModSpec R J E Ev) (GameState R J E SK Covered Ev)
        (MalModPub R PS) β :=
      ⟨ckGen >>= malModInitAt rp sa, malModOracle rp sa,
        fun _ st => decide (¬ BoundId sa.ident st.rp)⟩
    Pr[G.run A] ≤
      Pr[(saltMacGame rp.commit.com ckGen rp.salts).run (malModMacAdv rp sa A)] := by
  intro G
  refine pr_le_of_eval_le ?_
  rw [law_malMod_to_slim rp sa ckGen A, malModMacAdv, ← Credential.Reduction.run_game,
    OracleGame.eval_run, OracleGame.eval_run, ← law_red_to_slim rp sa hmode ckGen A, PMF.map_comp]
  refine PMF.map_true_mono _ fun z hz hw => ?_
  have hnot : ¬ BoundId sa.ident z.2.1.rp := of_decide_eq_true hw
  exact (malModCommitInv_of_mem rp sa ckGen A z hz).bound.resolve_right hnot

/-- **Core malicious-Moderator reduction (`Mode.commit`, any `SaltSource`).** Even when the
Moderator holds `k` and calls `forge`, and even without a pending-nonce table (covering both issued
and unissued nonces), `Pr[malModBindingIdExp]` is bounded by the `saltMacGame` forgery probability
of `malModMacAdv` (which makes at most `q` queries and at most one `issue` per nonce). -/
theorem malMod_bindingId_le_saltMac (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (A : MalModAdversary R J E PS Ev β) :
    Pr[malModBindingIdExp rp sa A] ≤
      Pr[(saltMacGame rp.commit.com rp.commit.keyGen rp.salts).run (malModMacAdv rp sa A)] :=
  pr_malModBindingId_le_saltMac_aux rp sa hmode rp.commit.keyGen A

/-- Fixed-`ck` counterpart of `malMod_bindingId_le_saltMac`. -/
theorem malMod_bindingIdAt_le_saltMac (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit) (ck : R.CK)
    (A : MalModAdversary R J E PS Ev β) :
    Pr[malModBindingIdExpAt rp sa ck A] ≤
      Pr[(saltMacGame rp.commit.com (pure ck) rp.salts).run (malModMacAdv rp sa A)] := by
  have h := pr_malModBindingId_le_saltMac_aux rp sa hmode (pure ck) A
  simpa only [malModBindingIdExpAt, malModExpAt, malModGameAt, pure_bind] using h

end MalModToSaltMac

/-! ### Step A: `SaltSource.ofFn` to `commitMac` (`AuthScheme.eufAdv` / `ufAdv`) -/

/-- Embed a `SaltMacSpec` adversary into an `Auth.Adversary` against `commitMac` (never calling
`corrupt`). -/
def saltMacToAuthRed (CK K M C : Type) :
    Credential.Reduction (SaltMacSpec M C) (Auth.Spec ℕ K M C) Unit CK CK Unit Unit where
  init ck := pure (ck, ())
  handler
    | .issue n m => fun _ => do
      let c ← ProbOracleComp.query (spec := Auth.Spec ℕ K M C) (.issue n m)
      pure (c, ())
    | .verify n m c => fun _ => do
      let ok ← ProbOracleComp.query (spec := Auth.Spec ℕ K M C) (.verify n m c)
      pure (ok, ())
  out _ _ := ()

/-- `saltMacToAuthRed` preserves any query bound `q`. -/
theorem isQueryBounded_saltMacToAuth {CK K M C : Type}
    {B : CK → ProbOracleComp (SaltMacSpec M C) Unit} {q : ℕ}
    (hB : ∀ ck, (B ck).IsQueryBounded q) (ck : CK) :
    ((saltMacToAuthRed CK K M C).adv B ck).IsQueryBounded q := by
  simpa only [Nat.one_mul] using
    (saltMacToAuthRed CK K M C).isQueryBounded_adv (k := 1) (fun qr _ => by
      cases qr <;> exact (ProbOracleComp.IsQueryBounded.query _).bind_pure) hB ck

/-- For `SaltSource.ofFn saltGen`, `saltMacGame` matches `(commitMac H saltGen).eufAdv` (upper
bound via `eufForged`). -/
theorem pr_saltMac_ofFn_le_commitMac {CK M C Salt : Type} [DecidableEq M] [DecidableEq C]
    (H : Credential.HashCommitment CK M C Salt) (saltGen : ProbComp (ℕ → Salt))
    (B : CK → ProbOracleComp (SaltMacSpec M C) Unit) :
    Pr[(saltMacGame H.com H.keyGen (SaltSource.ofFn saltGen)).run B] ≤
      (commitMac H saltGen).eufAdv ((saltMacToAuthRed CK (CK × Salt) M C).adv B) := by
  let S := commitMac H saltGen
  let R' := saltMacToAuthRed CK (CK × Salt) M C
  let rep : Unit × Auth.State ℕ (CK × Salt) M C → SaltMacState CK (ℕ → Salt) M :=
    fun ⟨_, a⟩ => ⟨(a.keys 0).1, fun n => (a.keys n).2,
      (a.log.map fun x => (x.key, x.value)).reverse, a.eufForged⟩
  let I : Unit × Auth.State ℕ (CK × Salt) M C → Prop :=
    fun ⟨_, a⟩ => (∀ n, (a.keys n).1 = (a.keys 0).1) ∧ a.corrupted = []
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (R'.game (Auth.game S fun _ a => a.eufForged))
    (saltMacGame H.com H.keyGen (SaltSource.ofFn saltGen)) rep I
    (by
      simp only [Credential.Reduction.game, R', saltMacToAuthRed, Auth.game, S, commitMac,
        saltMacGame, SaltSource.ofFn, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
        Prod.map_apply, id_eq, rep, Auth.State.keys_init, Auth.State.log_init,
        Auth.State.eufForged_init, List.map_nil, List.reverse_nil])
    (fun ps hps => by
      simp only [Credential.Reduction.game, R', saltMacToAuthRed, Auth.game, S, commitMac,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, ⟨_, ⟨ck, -, f, -, rfl⟩, rfl⟩, _, rfl, rfl⟩ := hps
      exact ⟨fun _ => rfl, rfl⟩)
    (fun q ⟨⟨⟩, a⟩ ⟨hck, hcor⟩ => by
      cases q with
      | issue n m =>
        refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq]
          simp only [OracleGame.oracleLaw, R', saltMacToAuthRed, Auth.game, Auth.oracle,
            Auth.issueOracle, S, commitMac, saltMacGame, SaltSource.ofFn, runState_query_bind_eq,
            runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq, rep, Auth.State.keys_issued, Auth.State.log_issued,
            Auth.State.eufForged_issued, List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, hck n]
        · intro z hz
          rw [red_oracleLaw_eq] at hz
          simp only [R', saltMacToAuthRed, Auth.game, Auth.oracle, Auth.issueOracle, S, commitMac,
            runState_query_bind_eq, runState_pure_eq, pure_bind, map_pure,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact ⟨by simpa using hck, by simpa using hcor⟩
      | verify n m c =>
        refine ⟨?_, ?_⟩
        · rw [red_oracleLaw_eq]
          simp only [OracleGame.oracleLaw, R', saltMacToAuthRed, Auth.game, Auth.oracle,
            Auth.verifyOracle, S, commitMac, saltMacGame, SaltSource.ofFn, runState_query_bind_eq,
            runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq, rep, Auth.State.keys_verified, Auth.State.log_verified,
            List.mem_reverse, List.mem_map, hck n]
          congr 2
          have hef := eufForged_verified_eq a hcor ⟨n, m, c⟩
            (decide (H.com (a.keys 0).1 m (a.keys n).2 = c))
          simp only [hef, Prod.mk.injEq]
        · intro z hz
          rw [red_oracleLaw_eq] at hz
          simp only [R', saltMacToAuthRed, Auth.game, Auth.oracle, Auth.verifyOracle, S, commitMac,
            runState_query_bind_eq, runState_pure_eq, pure_bind, map_pure,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact ⟨by simpa using hck, by simpa using hcor⟩) B
  refine le_of_eq ?_
  rw [AuthScheme.eufAdv, AuthScheme.eufExp, Auth.exp, ← Credential.Reduction.run_game,
    OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  rfl

section CommitMacBounds

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- The `Auth.Adversary` against `commitMac` produced from a malicious-Moderator adversary `A`. -/
def malModCommitAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : MalModAdversary R J E PS Ev β) :
    Auth.Adversary ℕ (R.CK × R.Salt) R.CK (Option R.SenderId) R.Com Unit :=
  (saltMacToAuthRed R.CK (R.CK × R.Salt) (Option R.SenderId) R.Com).adv (malModMacAdv rp sa A)

/-- `malModCommitAdv` makes at most `q` queries to `commitMac` (and zero `corrupt` queries). -/
theorem isQueryBounded_malModCommitAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : MalModAdversary R J E PS Ev β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (ck : R.CK) :
    (malModCommitAdv rp sa A ck).IsQueryBounded q :=
  isQueryBounded_saltMacToAuth (isQueryBounded_malModMacAdv rp sa hA) ck

/-- **Malicious-Moderator binding in `Mode.commit` (identifier level, `SaltSource.ofFn`).** Even
when the Moderator holds the shared key `k` and calls `forge`, `Pr[malModBindingIdExp]` is bounded
by `(commitMac rp.commit saltGen).eufAdv (malModCommitAdv rp sa A)`. -/
theorem malMod_binding_commit_id
    (rp : RpConfig (R.withSaltSt (ℕ → R.Salt)))
    (sa : (R.withSaltSt (ℕ → R.Salt)).SenderAuth J E SK PS Covered Ev)
    (saltGen : ProbComp (ℕ → R.Salt))
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.ofFn saltGen)
    (A : MalModAdversary (R.withSaltSt (ℕ → R.Salt)) J E PS Ev β) :
    Pr[malModBindingIdExp rp sa A] ≤
      (commitMac rp.commit saltGen).eufAdv (malModCommitAdv rp sa A) := by
  refine (malMod_bindingId_le_saltMac rp sa hmode A).trans ?_
  rw [hsalts]
  exact pr_saltMac_ofFn_le_commitMac rp.commit saltGen (malModMacAdv rp sa A)

/-- **Malicious-Moderator binding in `Mode.commit` (sender level, `eufAdv`).** Under
`sa.DistinctIds`, a receipt stays bound to its challenged sender (authenticated or unauthenticated)
even against a malicious Moderator holding `k`, up to `commitMac.eufAdv`. -/
theorem malMod_binding_commit [DecidableEq E]
    (rp : RpConfig (R.withSaltSt (ℕ → R.Salt)))
    (sa : (R.withSaltSt (ℕ → R.Salt)).SenderAuth J E SK PS Covered Ev)
    (saltGen : ProbComp (ℕ → R.Salt))
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.ofFn saltGen)
    (hid : sa.DistinctIds)
    (A : MalModAdversary (R.withSaltSt (ℕ → R.Salt)) J E PS Ev β) :
    Pr[malModBindingExp rp sa A] ≤
      (commitMac rp.commit saltGen).eufAdv (malModCommitAdv rp sa A) := by
  have hle : Pr[malModBindingExp rp sa A] ≤ Pr[malModBindingIdExp rp sa A] :=
    pr_malModExp_mono fun _ _ hw => decide_eq_true fun hb =>
      of_decide_eq_true hw (hb.bound hid)
  exact hle.trans (malMod_binding_commit_id rp sa saltGen hmode hsalts A)

/-- `malMod_binding_commit` stated with `AuthScheme.ufAdv`. -/
theorem malMod_binding_commit_uf [DecidableEq E]
    (rp : RpConfig (R.withSaltSt (ℕ → R.Salt)))
    (sa : (R.withSaltSt (ℕ → R.Salt)).SenderAuth J E SK PS Covered Ev)
    (saltGen : ProbComp (ℕ → R.Salt))
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.ofFn saltGen)
    (hid : sa.DistinctIds)
    (A : MalModAdversary (R.withSaltSt (ℕ → R.Salt)) J E PS Ev β) :
    Pr[malModBindingExp rp sa A] ≤
      (commitMac rp.commit saltGen).ufAdv (malModCommitAdv rp sa A) :=
  (malMod_binding_commit rp sa saltGen hmode hsalts hid A).trans (AuthScheme.eufAdv_le_ufAdv _ _)

/-- **Two-way auth-mismatch rejection in `Mode.commit` against a malicious Moderator** (no
`sa.DistinctIds` needed). -/
theorem malMod_auth_mismatch_commit
    (rp : RpConfig (R.withSaltSt (ℕ → R.Salt)))
    (sa : (R.withSaltSt (ℕ → R.Salt)).SenderAuth J E SK PS Covered Ev)
    (saltGen : ProbComp (ℕ → R.Salt))
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.ofFn saltGen)
    (A : MalModAdversary (R.withSaltSt (ℕ → R.Salt)) J E PS Ev β) :
    Pr[malModAuthMismatchExp rp sa A] ≤
      (commitMac rp.commit saltGen).eufAdv (malModCommitAdv rp sa A) := by
  have hle : Pr[malModAuthMismatchExp rp sa A] ≤ Pr[malModBindingIdExp rp sa A] :=
    pr_malModExp_mono fun _ _ hw => decide_eq_true fun hb =>
      of_decide_eq_true hw hb.rejectsAuthMismatch
  exact hle.trans (malMod_binding_commit_id rp sa saltGen hmode hsalts A)

end CommitMacBounds

/-! ### Step B: PRF hop on `saltMacGame` (`SaltSource.prf` → `SaltSource.fresh`) -/

/-- Reduction from `saltMacGame` to the single-key PRF oracle `In → Salt`. -/
def saltMacPrfRed {CK M C Salt In : Type} [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : ℕ → In) :
    Credential.Reduction (SaltMacSpec M C) (fun _ : In => Salt)
      (CK × List (ℕ × M) × Bool) CK Unit Unit Bool where
  init _ := ckGen >>= fun ck => pure (ck, (ck, [], false))
  handler
    | .issue n m => fun ⟨ck, log, fg⟩ => do
      let r ← ProbOracleComp.query (spec := fun _ : In => Salt) (enc n)
      pure (com ck m r, (ck, (n, m) :: log, fg))
    | .verify n m c => fun ⟨ck, log, fg⟩ => do
      let r ← ProbOracleComp.query (spec := fun _ : In => Salt) (enc n)
      let ok := decide (com ck m r = c)
      pure (ok, (ck, log, fg || (ok && !decide ((n, m) ∈ log))))
  out _ ρ := ρ.2.2

/-- PRF distinguisher produced by `saltMacPrfRed`. -/
def saltMacPrfDist {CK M C Salt In : Type} [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : ℕ → In)
    (B : CK → ProbOracleComp (SaltMacSpec M C) Unit) : PRF.Adversary In Salt :=
  (saltMacPrfRed com ckGen enc).adv B ()

/-- `saltMacPrfDist` makes at most `q` PRF queries when `B` makes at most `q` queries. -/
theorem isQueryBounded_saltMacPrfDist {CK M C Salt In : Type} [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : ℕ → In)
    {B : CK → ProbOracleComp (SaltMacSpec M C) Unit} {q : ℕ}
    (hB : ∀ ck, (B ck).IsQueryBounded q) :
    (saltMacPrfDist com ckGen enc B).IsQueryBounded q := by
  unfold saltMacPrfDist
  simpa only [Nat.one_mul] using
    (saltMacPrfRed com ckGen enc).isQueryBounded_adv (k := 1) (fun qr _ => by
      cases qr <;> exact (ProbOracleComp.IsQueryBounded.query _).bind_pure) hB ()

private theorem lookup_map_fst_inj {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List (α × γ)) (a : α) :
    (l.map fun p => (f p.1, p.2)).lookup (f a) = l.lookup a := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    by_cases hak : a = k
    · subst hak; simp [List.lookup]
    · have hfk : f a ≠ f k := fun h => hak (hf h)
      simp [List.lookup, beq_false_of_ne hak, beq_false_of_ne hfk, ih]

/-- **PRF hop for `saltMacGame`.** Replacing `SaltSource.prf keyGenRp F enc` (for injective `enc`)
with `SaltSource.fresh (ProbComp.uniform Salt)` changes the forgery probability by at most one
`PRF.prfAdvantage` term. -/
theorem pr_saltMac_prf_le_fresh {CK M C Salt Krp In : Type}
    [DecidableEq M] [DecidableEq C] [DecidableEq In] [Fintype Salt] [Nonempty Salt]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) {enc : ℕ → In} (henc : Function.Injective enc)
    (B : CK → ProbOracleComp (SaltMacSpec M C) Unit) :
    Pr[(saltMacGame com ckGen (SaltSource.prf keyGenRp F enc)).run B] ≤
      (PRF.prfAdvantage keyGenRp F (saltMacPrfDist com ckGen enc B) : ℝ) +
        Pr[(saltMacGame com ckGen (SaltSource.fresh (ProbComp.uniform Salt))).run B] := by
  let red := saltMacPrfRed com ckGen enc
  let gReal : OracleGame (fun _ : In => Salt) Krp Unit Bool :=
    ⟨keyGenRp >>= fun k => pure ((), k), fun x k => pure (F k x, k), fun b _ => b⟩
  let gIdeal : OracleGame (fun _ : In => Salt) (List (In × Salt)) Unit Bool :=
    ⟨pure ((), []), memoize fun _ => ProbComp.uniform Salt, fun b _ => b⟩
  have hreal : ProbComp.eval ((saltMacGame com ckGen (SaltSource.prf keyGenRp F enc)).run B) =
      ProbComp.eval (PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) false) := by
    have hr : gReal.run (red.adv B) =
        PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) false := by
      rw [OracleGame.run_of_readOnly gReal (fun k x => pure (F k x))
        (fun _ _ => by simp [gReal, StateT.run])]
      simp only [gReal, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, saltMacPrfDist, red,
        bind_assoc, pure_bind, bind_pure]
    rw [← hr, ← Credential.Reduction.run_game]
    refine OracleGame.eval_run_eq_of_represent _ _
      (fun st => ((st.ck, st.log, st.forged), st.saltSt)) ?_ ?_ (fun _ _ => rfl) B
    · simp only [saltMacGame, SaltSource.prf, Credential.Reduction.game, red, saltMacPrfRed, gReal,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, Prod.map_apply, id_eq]
      exact PMF.bind_comm _ _ _
    · intro q st
      rw [red_oracleLaw_eq]
      cases q <;>
        simp only [OracleGame.oracleLaw, saltMacGame, SaltSource.prf, red, saltMacPrfRed, gReal,
          runState_query_bind_eq, runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure,
          PMF.pure_map, Prod.map_apply, id_eq]
  have hideal :
      ProbComp.eval ((saltMacGame com ckGen (SaltSource.fresh (ProbComp.uniform Salt))).run B) =
        ProbComp.eval (PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) true) := by
    have hi : PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) true =
        gIdeal.run (red.adv B) := by
      simp only [PRF.prfExperiment, ↓reduceIte, OracleGame.run, gIdeal, saltMacPrfDist, red,
        pure_bind, ← bind_pure_comp]
    rw [hi, ← Credential.Reduction.run_game]
    refine OracleGame.eval_run_eq_of_represent _ _
      (fun st => ((st.ck, st.log, st.forged), st.saltSt.map fun p => (enc p.1, p.2))) ?_ ?_
      (fun _ _ => rfl) B
    · simp only [saltMacGame, SaltSource.fresh, Credential.Reduction.game, red, saltMacPrfRed,
        gIdeal, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind, Prod.map_apply, id_eq, List.map_nil]
    · intro q st
      rw [red_oracleLaw_eq]
      cases q with
      | issue n m =>
        simp only [OracleGame.oracleLaw, saltMacGame, SaltSource.fresh, red, saltMacPrfRed, gIdeal,
          memoize, lookup_map_fst_inj henc, runState_query_bind_eq, runState_pure_eq]
        cases st.saltSt.lookup n <;>
          simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
      | verify n m c =>
        simp only [OracleGame.oracleLaw, saltMacGame, SaltSource.fresh, red, saltMacPrfRed, gIdeal,
          memoize, lookup_map_fst_inj henc, runState_query_bind_eq, runState_pure_eq]
        cases st.saltSt.lookup n <;>
          simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
  have hadv : (PRF.prfAdvantage keyGenRp F (saltMacPrfDist com ckGen enc B) : ℝ) =
      |Pr[PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) false] -
        Pr[PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) true]| :=
    coe_advantage _ _
  have hle := le_abs_self
    (Pr[PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) false] -
      Pr[PRF.prfExperiment keyGenRp F (saltMacPrfDist com ckGen enc B) true])
  rw [hreal, hideal, hadv]
  linarith

/-- **Malicious-Moderator binding in `Mode.commit` with PRF-derived salts (to fresh-salt
`saltMacGame`).** -/
theorem malMod_binding_commit_prf {R : RpTypes} {J E SK PS Covered Ev In β : Type}
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    [DecidableEq In] [Fintype R.Salt] [Nonempty R.Salt]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (keyGenRp : ProbComp R.SaltSt) (F : R.SaltSt → In → R.Salt)
    {enc : ℕ → In} (henc : Function.Injective enc)
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.prf keyGenRp F enc)
    (hid : sa.DistinctIds) (A : MalModAdversary R J E PS Ev β) :
    Pr[malModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp F
        (saltMacPrfDist rp.commit.com rp.commit.keyGen enc (malModMacAdv rp sa A)) : ℝ) +
      Pr[(saltMacGame rp.commit.com rp.commit.keyGen
        (SaltSource.fresh (ProbComp.uniform R.Salt))).run (malModMacAdv rp sa A)] := by
  have hle : Pr[malModBindingExp rp sa A] ≤ Pr[malModBindingIdExp rp sa A] :=
    pr_malModExp_mono fun _ _ hw => decide_eq_true fun hb =>
      of_decide_eq_true hw (hb.bound hid)
  refine hle.trans ((malMod_bindingId_le_saltMac rp sa hmode A).trans ?_)
  rw [hsalts]
  exact pr_saltMac_prf_le_fresh rp.commit.com rp.commit.keyGen keyGenRp F henc _

/-! ### Step C: `SaltSource.fresh` to `Fin q` i.i.d. `Deploy.Mac` and `vqForgeExperiment` -/

/-- Allocate each distinct nonce encountered by a `q`-query `SaltMacSpec` adversary to a fresh slot
in `Fin q` (returning `default` / `false` only if more than `q` distinct nonces are ever queried,
which never happens for a `q`-query adversary). -/
def slotMacRed (Salt M C : Type) [Inhabited C] (q : ℕ) :
    Credential.Reduction (SaltMacSpec M C) (Auth.Spec (Fin q) Salt M C)
      (List ℕ) Unit Unit Unit Unit where
  init _ := pure ((), [])
  handler
    | .issue n m => fun slots =>
      if h : slots.idxOf n < q then do
        let slots' := if n ∈ slots then slots else slots ++ [n]
        let c ← ProbOracleComp.query (spec := Auth.Spec (Fin q) Salt M C)
          (.issue ⟨slots.idxOf n, h⟩ m)
        pure (c, slots')
      else
        pure (default, slots)
    | .verify n m c => fun slots =>
      if h : slots.idxOf n < q then do
        let slots' := if n ∈ slots then slots else slots ++ [n]
        let ok ← ProbOracleComp.query
          (spec := Auth.Spec (Fin q) Salt M C) (.verify ⟨slots.idxOf n, h⟩ m c)
        pure (ok, slots')
      else
        pure (false, slots)
  out _ _ := ()

/-- `Fin q`-key `Auth.Adversary` produced by `slotMacRed`. -/
def slotMacAdv (Salt : Type) {M C : Type} [Inhabited C] (q : ℕ)
    (B : ProbOracleComp (SaltMacSpec M C) Unit) :
    Auth.Adversary (Fin q) Salt Unit M C Unit :=
  (slotMacRed Salt M C q).adv (fun _ => B)

/-- `slotMacAdv` makes at most `q` queries when `B` makes at most `q` queries. -/
theorem isQueryBounded_slotMacAdv (Salt : Type) {M C : Type} [Inhabited C] (q : ℕ)
    {B : ProbOracleComp (SaltMacSpec M C) Unit} (hB : B.IsQueryBounded q) (u : Unit) :
    (slotMacAdv Salt q B u).IsQueryBounded q := by
  unfold slotMacAdv
  simpa only [Nat.one_mul] using
    (slotMacRed Salt M C q).isQueryBounded_adv (k := 1) (fun qr slots => by
      cases qr <;> dsimp only [slotMacRed] <;> split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact .pure _ 1
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact .pure _ 1) (fun _ => hB) u

section SlotProof

private theorem lookup_append_of_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : l.lookup k = none) (l' : List (α × β)) :
    (l ++ l').lookup k = l'.lookup k := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · simp [List.lookup, hka] at h
    · simp only [List.lookup, beq_false_of_ne hka] at h
      simp [List.lookup, beq_false_of_ne hka, ih h]

private theorem lookup_append_of_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) (l' : List (α × β)) :
    (l ++ l').lookup k = some v := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · subst hka
      simp only [List.cons_append, List.lookup, beq_self_eq_true] at h ⊢
      exact h
    · simp only [List.lookup, beq_false_of_ne hka] at h
      simp [List.lookup, beq_false_of_ne hka, ih h]

private theorem lookup_reverse_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) (k : α) :
    l.reverse.lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    rw [List.reverse_cons]
    by_cases hka : k = a
    · subst hka
      have hnone : ps.lookup k = none := by
        cases hl : ps.lookup k with
        | none => rfl
        | some v =>
          exfalso; apply hnot
          have hm : ∀ (l : List (α × β)), l.lookup k = some v → (k, v) ∈ l := by
            intro l hl'
            induction l with
            | nil => cases hl'
            | cons q qs ihq =>
              rcases q with ⟨c, d⟩
              by_cases hkc : k = c
              · subst hkc
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl'
                subst hl'; exact List.mem_cons_self
              · simp only [List.lookup, beq_false_of_ne hkc] at hl'
                exact List.mem_cons_of_mem _ (ihq hl')
          exact ⟨(k, v), hm ps hl, rfl⟩
      rw [lookup_append_of_none ((ih hnd').trans hnone)]
      simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne hka]
      cases hl : ps.lookup k with
      | none =>
        rw [lookup_append_of_none ((ih hnd').trans hl)]
        simp [List.lookup, beq_false_of_ne hka]
      | some v =>
        exact lookup_append_of_some ((ih hnd').trans hl) _

private theorem getElem?_idxOf_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) :
    l[(l.map Prod.fst).idxOf k]? = some (k, v) ∧ k ∈ l.map Prod.fst := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · subst hka
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [List.idxOf_cons_self]
    · simp only [List.lookup, beq_false_of_ne hka] at h
      obtain ⟨hg, hm⟩ := ih h
      refine ⟨?_, List.mem_cons_of_mem _ hm⟩
      simp [List.idxOf_cons_ne _ (Ne.symm hka), hg]

private theorem not_mem_fst_of_lookup_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : l.lookup k = none) : k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · simp [List.lookup, hka] at h
    · simp only [List.lookup, beq_false_of_ne hka] at h
      simp [hka, ih h]

private structure AppState (Salt M : Type) where
  cache : List (ℕ × Salt)
  log : List (ℕ × M)
  forged : Bool
  steps : ℕ
  overflow : Bool

private def appStep {Salt M C : Type} [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ) (capped : Bool) :
    (qr : SaltMacQuery M C) → StateT (AppState Salt M) ProbComp (SaltMacSpec M C qr)
  | .issue n m => fun st =>
    let ov := st.overflow || !decide ((st.cache.map Prod.fst).idxOf n < q)
    if capped && !decide ((st.cache.map Prod.fst).idxOf n < q) then
      pure (default, { st with steps := st.steps + 1, overflow := ov })
    else
      match st.cache.lookup n with
      | some r => pure (tag r m, { st with
          log := (n, m) :: st.log, steps := st.steps + 1, overflow := ov })
      | none => do
        let r ← saltGen
        pure (tag r m, { st with
          cache := st.cache ++ [(n, r)], log := (n, m) :: st.log,
          steps := st.steps + 1, overflow := ov })
  | .verify n m c => fun st =>
    let ov := st.overflow || !decide ((st.cache.map Prod.fst).idxOf n < q)
    if capped && !decide ((st.cache.map Prod.fst).idxOf n < q) then
      pure (false, { st with steps := st.steps + 1, overflow := ov })
    else
      match st.cache.lookup n with
      | some r =>
        let ok := decide (tag r m = c)
        pure (ok, { st with
          forged := st.forged || (ok && !decide ((n, m) ∈ st.log)),
          steps := st.steps + 1, overflow := ov })
      | none => do
        let r ← saltGen
        let ok := decide (tag r m = c)
        pure (ok, { st with
          cache := st.cache ++ [(n, r)],
          forged := st.forged || (ok && !decide ((n, m) ∈ st.log)),
          steps := st.steps + 1, overflow := ov })

private def appGame {Salt M C : Type} [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ) (capped : Bool) :
    OracleGame (SaltMacSpec M C) (AppState Salt M) Unit Unit where
  init := pure ((), ⟨[], [], false, 0, false⟩)
  oracle := appStep tag saltGen q capped
  finish _ st := st.forged

private structure SlotEagerState (Salt M : Type) (q : ℕ) where
  slots : List ℕ
  keys : Fin q → Salt
  log : List (ℕ × M)
  forged : Bool

private def slotEagerGame {Salt M C : Type} [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ) :
    OracleGame (SaltMacSpec M C) (SlotEagerState Salt M q) Unit Unit where
  init := do
    let keys ← OracleComp.replicateFin q saltGen
    pure ((), ⟨[], keys, [], false⟩)
  oracle
    | .issue n m => fun st =>
      if h : st.slots.idxOf n < q then
        let slots' := if n ∈ st.slots then st.slots else st.slots ++ [n]
        pure (tag (st.keys ⟨st.slots.idxOf n, h⟩) m,
          { st with slots := slots', log := (n, m) :: st.log })
      else
        pure (default, st)
    | .verify n m c => fun st =>
      if h : st.slots.idxOf n < q then
        let slots' := if n ∈ st.slots then st.slots else st.slots ++ [n]
        let ok := decide (tag (st.keys ⟨st.slots.idxOf n, h⟩) m = c)
        pure (ok, { st with
          slots := slots', forged := st.forged || (ok && !decide ((n, m) ∈ st.log)) })
      else
        pure (false, st)
  finish _ st := st.forged

private def fillKeys {Salt : Type} {q : ℕ} (cache : List (ℕ × Salt)) (rest : Fin q → Salt)
    (i : Fin q) : Salt :=
  match cache[i.val]? with
  | some p => p.2
  | none => rest i

private theorem fillKeys_append_eq_update {Salt : Type} {q : ℕ} (cache : List (ℕ × Salt))
    (h : cache.length < q) (n : ℕ) (r : Salt) (rest : Fin q → Salt) :
    fillKeys cache (Function.update rest ⟨cache.length, h⟩ r) =
      fillKeys (cache ++ [(n, r)]) rest := by
  funext i
  unfold fillKeys
  rcases lt_trichotomy i.val cache.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  · have hi : i = ⟨cache.length, h⟩ := Fin.ext heq
    subst hi
    simp
  · have hne : i ≠ ⟨cache.length, h⟩ := fun he => by
      have := congrArg Fin.val he; dsimp only at this; omega
    have h1 : cache[i.val]? = none := List.getElem?_eq_none (by omega)
    have h2 : (cache ++ [(n, r)])[i.val]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [h1, h2, Function.update_of_ne hne]

private theorem eval_saltMac_fresh_eq_appUncapped {Salt M C : Type}
    [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ)
    (B : ProbOracleComp (SaltMacSpec M C) Unit) :
    ProbComp.eval ((saltMacGame (fun (_ : Unit) m r => tag r m) (pure ())
      (SaltSource.fresh saltGen)).run (fun _ => B)) =
      ProbComp.eval ((appGame tag saltGen q false).run (fun _ => B)) := by
  let rep : AppState Salt M → SaltMacState Unit (List (ℕ × Salt)) M :=
    fun st => ⟨(), st.cache.reverse, st.log, st.forged⟩
  let I : AppState Salt M → Prop := fun st => (st.cache.map Prod.fst).Nodup
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (appGame tag saltGen q false)
    (saltMacGame (fun (_ : Unit) m r => tag r m) (pure ()) (SaltSource.fresh saltGen))
    rep I
    (by simp [appGame, saltMacGame, SaltSource.fresh, rep, PMF.pure_map])
    (fun ps hps => by
      simp only [appGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; simp [I])
    (fun qr st hI => by
      have hlk : ∀ n, st.cache.reverse.lookup n = st.cache.lookup n :=
        lookup_reverse_of_nodup hI
      cases qr with
      | issue n m =>
        cases hc : st.cache.lookup n with
        | some r =>
          refine ⟨?_, ?_⟩
          · simp [OracleGame.oracleLaw, appGame, appStep, saltMacGame, SaltSource.fresh, memoize,
              rep, hlk, hc, PMF.pure_map]
          · intro z hz
            simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hI
        | none =>
          refine ⟨?_, ?_⟩
          · simp [OracleGame.oracleLaw, appGame, appStep, saltMacGame, SaltSource.fresh, memoize,
              rep, hlk, hc, PMF.map_comp, Function.comp_def]
          · intro z hz
            simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hz
            obtain ⟨r, -, rfl⟩ := hz
            simp only [I, List.map_append, List.map_singleton, List.nodup_append, hI,
              List.nodup_singleton, true_and, List.mem_singleton]
            rintro a ha _ rfl
            exact fun heq => not_mem_fst_of_lookup_none hc (heq ▸ ha)
      | verify n m c =>
        cases hc : st.cache.lookup n with
        | some r =>
          refine ⟨?_, ?_⟩
          · simp [OracleGame.oracleLaw, appGame, appStep, saltMacGame, SaltSource.fresh, memoize,
              rep, hlk, hc, PMF.pure_map]
          · intro z hz
            simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hI
        | none =>
          refine ⟨?_, ?_⟩
          · simp [OracleGame.oracleLaw, appGame, appStep, saltMacGame, SaltSource.fresh, memoize,
              rep, hlk, hc, PMF.map_comp, Function.comp_def]
          · intro z hz
            simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hz
            obtain ⟨r, -, rfl⟩ := hz
            simp only [I, List.map_append, List.map_singleton, List.nodup_append, hI,
              List.nodup_singleton, true_and, List.mem_singleton]
            rintro a ha _ rfl
            exact fun heq => not_mem_fst_of_lookup_none hc (heq ▸ ha)) (fun _ => B)
  rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  rfl

private theorem pr_appUncapped_eq_appCapped {Salt M C : Type}
    [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) {q : ℕ}
    {B : ProbOracleComp (SaltMacSpec M C) Unit} (hB : B.IsQueryBounded q) :
    Pr[(appGame tag saltGen q false).run (fun _ => B)] =
      Pr[(appGame tag saltGen q true).run (fun _ => B)] := by
  have hiub : ProbOracleComp.IdenticalUntilBad
      (appGame tag saltGen q false).oracleLaw (appGame tag saltGen q true).oracleLaw
      (fun st => st.overflow = true) := by
    refine ⟨fun qr st _ a st' hg' => ?_, fun qr st hb z hz => ?_, fun qr st hb z hz => ?_⟩
    · cases qr with
      | inl _ => rfl
      | inr qr =>
        dsimp only [OracleComp.sumHandler]
        cases qr with
        | issue n m =>
          by_cases hlt : (st.cache.map Prod.fst).idxOf n < q
          · simp [OracleGame.oracleLaw, appGame, appStep, hlt]
          · have hl : (appGame tag saltGen q false).oracleLaw (.issue n m) st (a, st') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [OracleGame.oracleLaw, appGame, appStep, hlt, decide_false, Bool.not_false,
                Bool.or_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
              cases hc : st.cache.lookup n with
              | some _ =>
                simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                exact hg' (by rw [hm.2])
              | none =>
                simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                obtain ⟨_, -, _, hs⟩ := hm; exact hg' (by rw [hs])
            have hr : (appGame tag saltGen q true).oracleLaw (.issue n m) st (a, st') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [OracleGame.oracleLaw, appGame, appStep, hlt, decide_false, Bool.not_false,
                Bool.or_true, Bool.true_and, ↓reduceIte, ProbComp.eval_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              exact hg' (by rw [hm.2])
            exact hl.trans hr.symm
        | verify n m c =>
          by_cases hlt : (st.cache.map Prod.fst).idxOf n < q
          · simp [OracleGame.oracleLaw, appGame, appStep, hlt]
          · have hl : (appGame tag saltGen q false).oracleLaw (.verify n m c) st (a, st') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [OracleGame.oracleLaw, appGame, appStep, hlt, decide_false, Bool.not_false,
                Bool.or_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
              cases hc : st.cache.lookup n with
              | some _ =>
                simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                exact hg' (by rw [hm.2])
              | none =>
                simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                obtain ⟨_, -, _, hs⟩ := hm; exact hg' (by rw [hs])
            have hr : (appGame tag saltGen q true).oracleLaw (.verify n m c) st (a, st') = 0 := by
              rw [PMF.apply_eq_zero_iff]; intro hm
              simp only [OracleGame.oracleLaw, appGame, appStep, hlt, decide_false, Bool.not_false,
                Bool.or_true, Bool.true_and, ↓reduceIte, ProbComp.eval_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              exact hg' (by rw [hm.2])
            exact hl.trans hr.symm
    · cases qr with
      | inl _ =>
        simp only [OracleComp.sumHandler, StateT.lift, bind, pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; exact hb
      | inr qr =>
        dsimp only [OracleComp.sumHandler] at hz
        cases qr with
        | issue n m | verify n m _ =>
          simp only [OracleGame.oracleLaw, appGame, appStep, hb, Bool.true_or, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at hz
          cases hc : st.cache.lookup n with
          | some _ =>
            simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
          | none =>
            simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hz
            obtain ⟨_, -, rfl⟩ := hz; rfl
    · cases qr with
      | inl _ =>
        simp only [OracleComp.sumHandler, StateT.lift, bind, pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; exact hb
      | inr qr =>
        dsimp only [OracleComp.sumHandler] at hz
        cases qr with
        | issue n m | verify n m _ =>
          simp only [OracleGame.oracleLaw, appGame, appStep, hb, Bool.true_or, Bool.true_and] at hz
          split_ifs at hz
          · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
          · cases hc : st.cache.lookup n with
            | some _ =>
              simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
            | none =>
              simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hz
              obtain ⟨_, -, rfl⟩ := hz; rfl
  have hinv := OracleGame.forall_mem_support_law (appGame tag saltGen q false)
    (fun st => st.cache.length ≤ st.steps ∧ (st.overflow = true → q < st.steps))
    (fun ps hps => by
      simp only [appGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; simp)
    (fun qr st ⟨hlen, hov⟩ z hz => by
      have hidx : ∀ n, (st.cache.map Prod.fst).idxOf n ≤ st.cache.length := fun n => by
        simpa using List.idxOf_le_length (l := st.cache.map Prod.fst) (a := n)
      cases qr with
      | issue n m | verify n m _ =>
        simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] at hz
        cases hc : st.cache.lookup n with
        | some _ =>
          simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
          refine ⟨by dsimp; omega, fun ho => ?_⟩
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ho
          rcases ho with ho | hge
          · have := hov ho; dsimp; omega
          · have := hidx n; dsimp; omega
        | none =>
          simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz
          refine ⟨by simp; omega, fun ho => ?_⟩
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ho
          rcases ho with ho | hge
          · have := hov ho; dsimp; omega
          · have := hidx n; dsimp; omega) (fun _ => B)
  have hsteps := OracleGame.measure_le_of_queryBounded (appGame tag saltGen q false)
    (fun st => st.steps) 0
    (fun ps hps => by
      simp only [appGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; simp)
    (fun qr st z hz => by
      cases qr with
      | issue n m | verify n m _ =>
        simp only [OracleGame.oracleLaw, appGame, appStep, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] at hz
        cases hc : st.cache.lookup n with
        | some _ =>
          simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact le_rfl
        | none =>
          simp only [hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz; exact le_rfl) (fun _ => hB)
  have hbad0 : ((appGame tag saltGen q false).law (fun _ => B)).toOuterMeasure
      {z | z.2.overflow = true} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun z hz ho => ?_
    have h1 := (hinv z hz).2 ho
    have h2 := hsteps z hz
    omega
  have hadv := OracleGame.advantage_le_of_identicalUntilBad
    (appGame tag saltGen q false) (appGame tag saltGen q true)
    (fun st => st.overflow = true) rfl rfl hiub (fun _ => B)
  rw [hbad0, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at hadv
  have hreal : |Pr[(appGame tag saltGen q false).run (fun _ => B)] -
      Pr[(appGame tag saltGen q true).run (fun _ => B)]| = 0 := by
    rw [← coe_advantage, hadv, NNReal.coe_zero]
  exact sub_eq_zero.mp (abs_eq_zero.mp hreal)

private theorem eval_slotEager_eq_appCapped {Salt M C : Type}
    [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ)
    (B : ProbOracleComp (SaltMacSpec M C) Unit) :
    ProbComp.eval ((slotEagerGame tag saltGen q).run (fun _ => B)) =
      ProbComp.eval ((appGame tag saltGen q true).run (fun _ => B)) := by
  let fill : AppState Salt M → PMF (SlotEagerState Salt M q) := fun t =>
    (ProbComp.eval (OracleComp.replicateFin q saltGen)).map fun rest =>
      ⟨t.cache.map Prod.fst, fillKeys t.cache rest, t.log, t.forged⟩
  refine OracleGame.eval_run_eq_of_kernel (slotEagerGame tag saltGen q)
    (appGame tag saltGen q true) fill ?_ ?_ ?_ (fun _ => B)
  · simp only [slotEagerGame, appGame, fill, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map_comp, Function.comp_def, List.map_nil]
    change (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _ =
      (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _
    refine congrArg _ (funext fun rest => congrArg PMF.pure ?_)
    have hf : fillKeys ([] : List (ℕ × Salt)) rest = rest := by funext i; rfl
    simp [hf]
  · intro qr t
    cases qr with
    | issue n m =>
      simp only [OracleGame.oracleLaw, slotEagerGame, appGame, appStep, fill, Bool.true_and,
        PMF.bind_map, Function.comp_def]
      by_cases hlt : (t.cache.map Prod.fst).idxOf n < q
      · simp only [hlt, ↓reduceDIte, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hc : t.cache.lookup n with
        | some r =>
          obtain ⟨hg, hmem⟩ := getElem?_idxOf_of_lookup_some hc
          have hfk : ∀ rest, fillKeys t.cache rest ⟨(t.cache.map Prod.fst).idxOf n, hlt⟩ = r :=
            fun rest => by simp [fillKeys, hg]
          simp only [hmem, ↓reduceIte, hfk, ProbComp.eval_pure, PMF.pure_bind, PMF.map_comp,
            Function.comp_def]
          rfl
        | none =>
          have hnm := not_mem_fst_of_lookup_none hc
          have hidx : (t.cache.map Prod.fst).idxOf n = t.cache.length := by
            simpa using List.idxOf_eq_length_iff.mpr hnm
          have hlen : t.cache.length < q := hidx ▸ hlt
          have hupd : ProbComp.eval (OracleComp.replicateFin q saltGen) =
              (ProbComp.eval saltGen).bind fun r =>
                (ProbComp.eval (OracleComp.replicateFin q saltGen)).map fun rest =>
                  Function.update rest ⟨t.cache.length, hlen⟩ r :=
            (ProbComp.eval_bind_pi_update (fun _ : Fin q => saltGen) ⟨t.cache.length, hlen⟩).symm
          simp only [hnm, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.map_comp, Function.comp_def, List.map_append, List.map_singleton]
          conv_lhs => rw [hupd]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine congrArg _ (funext fun r => ?_)
          change (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _ =
            (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _
          refine congrArg _ (funext fun rest => congrArg PMF.pure ?_)
          have hfi : (⟨(t.cache.map Prod.fst).idxOf n, hlt⟩ : Fin q) = ⟨t.cache.length, hlen⟩ :=
            Fin.ext hidx
          have hval : fillKeys t.cache (Function.update rest ⟨t.cache.length, hlen⟩ r)
              ⟨t.cache.length, hlen⟩ = r := by
            simp [fillKeys]
          simp only [hfi, hval]
          simp only [fillKeys_append_eq_update t.cache hlen n r rest]
      · simp only [hlt, ↓reduceDIte, decide_false, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, PMF.map_comp, Function.comp_def]
        rfl
    | verify n m c =>
      simp only [OracleGame.oracleLaw, slotEagerGame, appGame, appStep, fill, Bool.true_and,
        PMF.bind_map, Function.comp_def]
      by_cases hlt : (t.cache.map Prod.fst).idxOf n < q
      · simp only [hlt, ↓reduceDIte, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hc : t.cache.lookup n with
        | some r =>
          obtain ⟨hg, hmem⟩ := getElem?_idxOf_of_lookup_some hc
          have hfk : ∀ rest, fillKeys t.cache rest ⟨(t.cache.map Prod.fst).idxOf n, hlt⟩ = r :=
            fun rest => by simp [fillKeys, hg]
          simp only [hmem, ↓reduceIte, hfk, ProbComp.eval_pure, PMF.pure_bind, PMF.map_comp,
            Function.comp_def]
          rfl
        | none =>
          have hnm := not_mem_fst_of_lookup_none hc
          have hidx : (t.cache.map Prod.fst).idxOf n = t.cache.length := by
            simpa using List.idxOf_eq_length_iff.mpr hnm
          have hlen : t.cache.length < q := hidx ▸ hlt
          have hupd : ProbComp.eval (OracleComp.replicateFin q saltGen) =
              (ProbComp.eval saltGen).bind fun r =>
                (ProbComp.eval (OracleComp.replicateFin q saltGen)).map fun rest =>
                  Function.update rest ⟨t.cache.length, hlen⟩ r :=
            (ProbComp.eval_bind_pi_update (fun _ : Fin q => saltGen) ⟨t.cache.length, hlen⟩).symm
          simp only [hnm, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.map_comp, Function.comp_def, List.map_append, List.map_singleton]
          conv_lhs => rw [hupd]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine congrArg _ (funext fun r => ?_)
          change (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _ =
            (ProbComp.eval (OracleComp.replicateFin q saltGen)).bind _
          refine congrArg _ (funext fun rest => congrArg PMF.pure ?_)
          have hfi : (⟨(t.cache.map Prod.fst).idxOf n, hlt⟩ : Fin q) = ⟨t.cache.length, hlen⟩ :=
            Fin.ext hidx
          have hval : fillKeys t.cache (Function.update rest ⟨t.cache.length, hlen⟩ r)
              ⟨t.cache.length, hlen⟩ = r := by
            simp [fillKeys]
          simp only [hfi, hval]
          simp only [fillKeys_append_eq_update t.cache hlen n r rest]
      · simp only [hlt, ↓reduceDIte, decide_false, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_bind, PMF.map_comp, Function.comp_def]
        rfl
  · intro _ t s hs
    simp only [fill, PMF.mem_support_map_iff] at hs
    obtain ⟨_, -, rfl⟩ := hs
    rfl

private theorem pr_slotEager_le_mac_sufAdv {Salt M C : Type}
    [DecidableEq M] [DecidableEq C] [Inhabited C]
    (tag : Salt → M → C) (saltGen : ProbComp Salt) (q : ℕ)
    (B : ProbOracleComp (SaltMacSpec M C) Unit) :
    Pr[(slotEagerGame tag saltGen q).run (fun _ => B)] ≤
      (Deploy.Mac.ofDet tag).sufAdv (OracleComp.replicateFin q saltGen) (slotMacAdv Salt q B) := by
  let S := (Deploy.Mac.ofDet tag).auth (OracleComp.replicateFin q saltGen)
  let red := slotMacRed Salt M C q
  let rep : List ℕ × Auth.State (Fin q) Salt M C → SlotEagerState Salt M q :=
    fun ⟨slots, a⟩ =>
      ⟨slots, a.keys,
        (a.log.filterMap fun x => (slots[x.key.val]?).map fun n => (n, x.value)).reverse,
        a.eufForged⟩
  let I : List ℕ × Auth.State (Fin q) Salt M C → Prop :=
    fun ⟨slots, a⟩ => slots.Nodup ∧ a.corrupted = [] ∧ ∀ x ∈ a.log, x.key.val < slots.length
  have hfilter_append : ∀ (slots : List ℕ) (n : ℕ) (log : List (Issued (Fin q) M C)),
      (∀ x ∈ log, x.key.val < slots.length) →
      log.filterMap (fun x => ((slots ++ [n])[x.key.val]?).map fun k => (k, x.value)) =
        log.filterMap (fun x => (slots[x.key.val]?).map fun k => (k, x.value)) := by
    intro slots n log hlt
    induction log with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.getElem?_append_left (hlt x List.mem_cons_self),
        ih fun y hy => hlt y (List.mem_cons_of_mem _ hy)]
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (red.game (Auth.game S fun _ a => a.eufForged)) (slotEagerGame tag saltGen q) rep I
    (by
      simp only [Credential.Reduction.game, red, slotMacRed, Auth.game, S, Deploy.Mac.auth,
        slotEagerGame, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
        PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def,
        Prod.map_apply, id_eq, rep, Auth.State.keys_init, Auth.State.log_init,
        Auth.State.eufForged_init, List.filterMap_nil, List.reverse_nil])
    (fun ps hps => by
      simp only [Credential.Reduction.game, red, slotMacRed, Auth.game, S, Deploy.Mac.auth,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, _, rfl, rfl⟩ := hps
      exact ⟨List.nodup_nil, rfl, by simp⟩)
    (fun qr ⟨slots, a⟩ ⟨hnd, hcor, hbd⟩ => by
      have hslot_get : ∀ n,
          let slots' := if n ∈ slots then slots else slots ++ [n]
          slots'[slots.idxOf n]? = some n ∧ slots'.Nodup ∧ slots.idxOf n < slots'.length ∧
            (∀ x ∈ a.log, x.key.val < slots'.length) ∧
            a.log.filterMap (fun x => (slots'[x.key.val]?).map fun k => (k, x.value)) =
              a.log.filterMap (fun x => (slots[x.key.val]?).map fun k => (k, x.value)) := by
        intro n
        by_cases hmem : n ∈ slots
        · have hi : slots.idxOf n < slots.length := List.idxOf_lt_length_iff.mpr hmem
          refine ⟨by simp [hmem, List.getElem?_eq_getElem hi, List.getElem_idxOf hi],
            by simp [hmem, hnd], by simp [hmem, hi], by simpa [hmem] using hbd, by simp [hmem]⟩
        · refine ⟨by simp [hmem], ?_, by simp [hmem], fun x hx => by
              simp only [hmem, ↓reduceIte, List.length_append, List.length_singleton]
              exact Nat.lt_succ_of_lt (hbd x hx),
            by simpa [hmem] using hfilter_append slots n a.log hbd⟩
          simp only [hmem, ↓reduceIte, List.nodup_append, hnd, List.nodup_singleton, true_and,
            List.mem_singleton]
          rintro y hy _ rfl heq; exact hmem (heq ▸ hy)
      cases qr with
      | issue n m =>
        by_cases hlt : slots.idxOf n < q
        · obtain ⟨hget, hnd', hilt, hbd', hfm⟩ := hslot_get n
          refine ⟨?_, ?_⟩
          · rw [red_oracleLaw_eq]
            simp only [OracleGame.oracleLaw, red, slotMacRed, Auth.game, Auth.oracle,
              Auth.issueOracle, S, Deploy.Mac.auth, Deploy.Mac.ofDet, slotEagerGame, hlt,
              ↓reduceDIte, runState_query_bind_eq, runState_pure_eq, pure_bind,
              map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, rep,
              Auth.State.keys_issued, Auth.State.log_issued, Auth.State.eufForged_issued,
              List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hfm, hget,
              Option.map_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
          · intro z hz
            rw [red_oracleLaw_eq] at hz
            simp only [red, slotMacRed, Auth.game, Auth.oracle, Auth.issueOracle, S,
              Deploy.Mac.auth, Deploy.Mac.ofDet, hlt, ↓reduceDIte, runState_query_bind_eq,
              runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            subst hz
            refine ⟨hnd', by simpa using hcor, fun x hx => ?_⟩
            simp only [Auth.State.log_issued, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hbd' x hx
            · exact hilt
        · refine ⟨?_, ?_⟩
          · rw [red_oracleLaw_eq]
            simp [OracleGame.oracleLaw, red, slotMacRed, slotEagerGame, hlt, rep, PMF.pure_map]
          · intro z hz
            rw [red_oracleLaw_eq] at hz
            simp only [red, slotMacRed, hlt, ↓reduceDIte, runState_pure_eq, map_pure,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact ⟨hnd, hcor, hbd⟩
      | verify n m c =>
        by_cases hlt : slots.idxOf n < q
        · obtain ⟨hget, hnd', hilt, hbd', hfm⟩ := hslot_get n
          refine ⟨?_, ?_⟩
          · rw [red_oracleLaw_eq]
            simp only [OracleGame.oracleLaw, red, slotMacRed, Auth.game, Auth.oracle,
              Auth.verifyOracle, S, Deploy.Mac.auth, Deploy.Mac.ofDet, slotEagerGame, hlt,
              ↓reduceDIte, runState_query_bind_eq, runState_pure_eq, pure_bind,
              map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, rep,
              Auth.State.keys_verified, Auth.State.log_verified, hfm, List.mem_reverse]
            congr 2
            have hiff : (∃ x ∈ a.log, x.key = ⟨slots.idxOf n, hlt⟩ ∧ x.value = m) ↔
                (n, m) ∈ a.log.filterMap
                  (fun x => (slots[x.key.val]?).map fun k => (k, x.value)) := by
              rw [List.mem_filterMap]
              constructor
              · rintro ⟨x, hx, hxk, rfl⟩
                have hxlt : slots.idxOf n < slots.length := by
                  have := hbd x hx; rwa [hxk] at this
                exact ⟨x, hx, by
                  simp [hxk, List.getElem?_eq_getElem hxlt, List.getElem_idxOf hxlt]⟩
              · rintro ⟨x, hx, hxm⟩
                have hxlt := hbd x hx
                simp only [List.getElem?_eq_getElem hxlt, Option.map_some, Option.some.injEq,
                  Prod.mk.injEq] at hxm
                refine ⟨x, hx, Fin.ext ?_, hxm.2⟩
                dsimp only
                rw [← hxm.1, List.Nodup.idxOf_getElem hnd x.key.val hxlt]
            have hef := eufForged_verified_eq a hcor ⟨⟨slots.idxOf n, hlt⟩, m, c⟩
              (decide (tag (a.keys ⟨slots.idxOf n, hlt⟩) m = c))
            simp only [hef, decide_eq_decide.mpr hiff]
          · intro z hz
            rw [red_oracleLaw_eq] at hz
            simp only [red, slotMacRed, Auth.game, Auth.oracle, Auth.verifyOracle, S,
              Deploy.Mac.auth, Deploy.Mac.ofDet, hlt, ↓reduceDIte, runState_query_bind_eq,
              runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            subst hz
            exact ⟨hnd', by simpa using hcor, fun x hx => hbd' x (by simpa using hx)⟩
        · refine ⟨?_, ?_⟩
          · rw [red_oracleLaw_eq]
            simp [OracleGame.oracleLaw, red, slotMacRed, slotEagerGame, hlt, rep, PMF.pure_map]
          · intro z hz
            rw [red_oracleLaw_eq] at hz
            simp only [red, slotMacRed, hlt, ↓reduceDIte, runState_pure_eq, map_pure,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact ⟨hnd, hcor, hbd⟩) (fun _ => B)
  have heq : Pr[(slotEagerGame tag saltGen q).run (fun _ => B)] =
      S.eufAdv (slotMacAdv Salt q B) := by
    rw [AuthScheme.eufAdv, AuthScheme.eufExp, Auth.exp, slotMacAdv,
      ← Credential.Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run, ← hlaw,
      PMF.map_comp]
    rfl
  exact heq.le.trans (AuthScheme.eufAdv_le_ufAdv S _)

end SlotProof

/-- **Lazy fresh-salt `saltMacGame` to single-key `vqForgeExperiment` (loss `q`).** For any
`q`-query adversary `B` against `saltMacGame` with `SaltSource.fresh saltGen` at a fixed `ck`, the
forgery probability is at most `q` times the single-key `Cslib.Crypto.vqForgeExperiment` success
probability of `(commitMacAt H ck).toVqForger`. -/
theorem pr_saltMac_fresh_le_vqForge {CK M C Salt : Type}
    [DecidableEq M] [DecidableEq C] [Inhabited C]
    (H : Credential.HashCommitment CK M C Salt) (ck : CK) (saltGen : ProbComp Salt) {q : ℕ}
    (B : CK → ProbOracleComp (SaltMacSpec M C) Unit) (hB : (B ck).IsQueryBounded q) :
    Pr[(saltMacGame H.com (pure ck) (SaltSource.fresh saltGen)).run B] ≤
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> saltGen)
        (Signer.ofSign (commitMacAt H ck).tag) (fun () => (commitMacAt H ck).verify)
        ((commitMacAt H ck).toVqForger saltGen q (slotMacAdv Salt q (B ck)))] := by
  have hunit : ProbComp.eval ((saltMacGame H.com (pure ck) (SaltSource.fresh saltGen)).run B) =
      ProbComp.eval ((saltMacGame (fun (_ : Unit) m r => H.com ck m r) (pure ())
        (SaltSource.fresh saltGen)).run (fun _ => B ck)) := by
    let G₀ : OracleGame (SaltMacSpec M C) (SaltMacState CK (List (ℕ × Salt)) M) Unit Unit :=
      ⟨do let ss ← (SaltSource.fresh saltGen).init; pure ((), ⟨ck, ss, [], false⟩),
        (saltMacGame H.com (pure ck) (SaltSource.fresh saltGen)).oracle,
        fun _ st => st.forged⟩
    have h0 : (saltMacGame H.com (pure ck) (SaltSource.fresh saltGen)).run B =
        G₀.run (fun _ => B ck) := by
      simp [OracleGame.run, saltMacGame, G₀, pure_bind]
    rw [h0]
    have hlaw := OracleGame.law_map_of_represent_of_invariant G₀
      (saltMacGame (fun (_ : Unit) m r => H.com ck m r) (pure ()) (SaltSource.fresh saltGen))
      (fun st => ⟨(), st.saltSt, st.log, st.forged⟩) (fun st => st.ck = ck)
      (by simp [G₀, saltMacGame, SaltSource.fresh, PMF.pure_map])
      (fun ps hps => by
        simp only [G₀, SaltSource.fresh, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
        obtain ⟨_, rfl, rfl⟩ := hps; rfl)
      (fun qr st hck => by
        cases qr <;> refine ⟨?_, ?_⟩
        · simp [OracleGame.oracleLaw, G₀, saltMacGame, hck, PMF.map_comp, Function.comp_def]
        · intro z hz
          simp only [OracleGame.oracleLaw, G₀, saltMacGame, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; exact hck
        · simp [OracleGame.oracleLaw, G₀, saltMacGame, hck, PMF.map_comp, Function.comp_def]
        · intro z hz
          simp only [OracleGame.oracleLaw, G₀, saltMacGame, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; exact hck) (fun _ => B ck)
    rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
    rfl
  rw [hunit, eval_saltMac_fresh_eq_appUncapped (fun r m => H.com ck m r) saltGen q (B ck),
    pr_appUncapped_eq_appCapped (fun r m => H.com ck m r) saltGen hB,
    ← eval_slotEager_eq_appCapped (fun r m => H.com ck m r) saltGen q (B ck)]
  exact (pr_slotEager_le_mac_sufAdv (fun r m => H.com ck m r) saltGen q (B ck)).trans
    ((commitMacAt H ck).sufAdv_le_vqForge saltGen q (slotMacAdv Salt q (B ck)))

section VqForgeBounds

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [Inhabited R.Com]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Single-key `vqForgeExperiment` adversary produced from a `q`-query malicious Moderator `A` at
fixed commitment key `ck`. -/
def malModVqForger (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (ck : R.CK) (saltGen : ProbComp R.Salt) (q : ℕ)
    (A : MalModAdversary R J E PS Ev β) :
    Unit → ProbOracleComp (forgeVqSpec (Option R.SenderId) R.Com) Unit :=
  (commitMacAt rp.commit ck).toVqForger saltGen q
    (slotMacAdv R.Salt q (malModMacAdv rp sa A ck))

/-- `malModVqForger` makes at most `q` queries to `forgeVqSpec` when `A` makes at most `q`
queries. -/
theorem isQueryBounded_malModVqForger (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev)
    (ck : R.CK) (saltGen : ProbComp R.Salt) {q : ℕ}
    {A : MalModAdversary R J E PS Ev β} (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : Unit) :
    (malModVqForger rp sa ck saltGen q A pk).IsQueryBounded q :=
  (commitMacAt rp.commit ck).isQueryBounded_toVqForger saltGen q
    (isQueryBounded_slotMacAdv R.Salt q (isQueryBounded_malModMacAdv rp sa hA ck)) pk

/-- **Malicious-Moderator binding in `Mode.commit` (fresh salts, single-key `vqForgeExperiment`,
fixed `ck`).** For any `q`-query malicious Moderator `A`, `Pr[malModBindingIdExpAt]` is at most
`q` times the single-key `vqForgeExperiment` advantage of `commitMacAt rp.commit ck`. -/
theorem malMod_binding_commit_fresh_vqForge
    (rp : RpConfig (R.withSaltSt (List (ℕ × R.Salt))))
    (sa : (R.withSaltSt (List (ℕ × R.Salt))).SenderAuth J E SK PS Covered Ev)
    (ck : R.CK) (saltGen : ProbComp R.Salt)
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.fresh saltGen) {q : ℕ}
    (A : MalModAdversary (R.withSaltSt (List (ℕ × R.Salt))) J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Pr[malModBindingIdExpAt rp sa ck A] ≤
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> saltGen)
        (Signer.ofSign (commitMacAt rp.commit ck).tag)
        (fun () => (commitMacAt rp.commit ck).verify)
        (malModVqForger rp sa ck saltGen q A)] := by
  refine (malMod_bindingIdAt_le_saltMac rp sa hmode ck A).trans ?_
  rw [hsalts]
  exact pr_saltMac_fresh_le_vqForge rp.commit ck saltGen (malModMacAdv rp sa A)
    (isQueryBounded_malModMacAdv rp sa hA ck)

/-- **Malicious-Moderator binding in `Mode.commit` (PRF-derived salts, unkeyed `CK = Unit`,
discharged to `PRF.prfAdvantage` + `q * vqForgeExperiment`).** Under `sa.DistinctIds`, a `q`-query
malicious Moderator holding the shared key `k` breaks `Bound` with probability at most one
`q`-query `PRF.prfAdvantage` (for `k_rp` independent of `k`) plus `q` times the single-key
`vqForgeExperiment` probability of `commitMacAt rp.commit ()` under a uniform secret salt. -/
theorem malMod_binding_commit_prf_vqForge {In : Type} [DecidableEq E] [DecidableEq In]
    [Fintype R.Salt] [Nonempty R.Salt]
    (rp : RpConfig { R with CK := Unit })
    (sa : ({ R with CK := Unit } : RpTypes).SenderAuth J E SK PS Covered Ev)
    (keyGenRp : ProbComp R.SaltSt) (F : R.SaltSt → In → R.Salt)
    {enc : ℕ → In} (henc : Function.Injective enc)
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.prf keyGenRp F enc)
    (hid : sa.DistinctIds) {q : ℕ}
    (A : MalModAdversary { R with CK := Unit } J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Pr[malModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp F
        (saltMacPrfDist rp.commit.com rp.commit.keyGen enc (malModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform R.Salt)
        (Signer.ofSign (commitMacAt rp.commit ()).tag)
        (fun () => (commitMacAt rp.commit ()).verify)
        (malModVqForger rp sa () (ProbComp.uniform R.Salt) q A)] := by
  refine (malMod_binding_commit_prf rp sa keyGenRp F henc hmode hsalts hid A).trans
    (add_le_add le_rfl ?_)
  have hkg : ProbComp.eval ((saltMacGame rp.commit.com rp.commit.keyGen
      (SaltSource.fresh (ProbComp.uniform R.Salt))).run (malModMacAdv rp sa A)) =
      ProbComp.eval ((saltMacGame rp.commit.com (pure ())
        (SaltSource.fresh (ProbComp.uniform R.Salt))).run (malModMacAdv rp sa A)) := by
    simp only [OracleGame.run, saltMacGame, bind_assoc, pure_bind, ProbComp.eval_bind]
    have hunit : ∀ (p : PMF Unit) (f : Unit → PMF Bool), p.bind f = f () := fun p f => by
      rw [show f = fun _ => f () from funext fun ⟨⟩ => rfl, PMF.bind_const]
    exact hunit _ _
  rw [hkg]
  exact pr_saltMac_fresh_le_vqForge rp.commit () (ProbComp.uniform R.Salt)
    (malModMacAdv rp sa A) (isQueryBounded_malModMacAdv rp sa hA ())

end VqForgeBounds

/-- **Malicious-Moderator binding for the canonical 32-octet `draftOptHashCommitment32` and
`senderSaltInput`.** Specializes `malMod_binding_commit_prf_vqForge` to
`SenderId = AuthSenderId` (with `none` encoded as `"none" || 0x00`), 32-octet `SenderSalt`,
32-octet `SenderCommitment`, and `salt = F k_rp ("MOLE-Sender-Salt-v1" || 0x00 || encNonce n)`.
Note: `vqForgeExperiment` of `commitMacAt` is an explicit secret-prefix MAC assumption on `sha256`
(see module docstring and `senderCommitInput32_not_prefix`). -/
theorem malMod_binding_commit_draft32 {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (sha256 : OctetString → SenderCommitment)
    (keyGenRp : ProbComp Krp) (hmacSha256 : Krp → OctetString → SenderSalt)
    {encNonce : ℕ → OctetString} (henc : Function.Injective encNonce)
    (rp : RpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩)
    (sa : (⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ : RpTypes).SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHashCommitment32 (pure ()) (fun _ => sha256)
      (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp hmacSha256 (senderSaltInput ∘ encNonce))
    (hid : sa.DistinctIds) {q : ℕ}
    (A : MalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHashCommitment32 (pure ()) (fun _ => sha256) (ProbComp.uniform SenderSalt)
    Pr[malModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp hmacSha256
        (saltMacPrfDist H.com H.keyGen (senderSaltInput ∘ encNonce)
          (malModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (commitMacAt H ()).tag)
        (fun () => (commitMacAt H ()).verify)
        (malModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)] := by
  dsimp only
  have h := malMod_binding_commit_prf_vqForge
    (R := ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment, AuthKey, AuthPub, Tag⟩)
    rp sa keyGenRp hmacSha256 (senderSaltInput_injective.comp henc) hmode hsalts hid A hA
  simpa only [hcom] using h

/-- **Malicious-Moderator binding for the additive 32-octet HMAC-SHA-256 commitment
`draftOptHmacCommitment32` and `senderSaltInput`.** Specializes `malMod_binding_commit_prf_vqForge`
to `SenderId = AuthSenderId` (with `none` encoded as `"none" || 0x00`), 32-octet `SenderSalt`,
32-octet `SenderCommitment`, `salt = saltHmac k_rp ("MOLE-Sender-Salt-v1" || 0x00 || encNonce n)`,
and `commitment = commitHmac salt ("MOLE-Sender-Commitment-v1" || 0x00 || sender_id)`. Replaces the
secret-prefix SHA-256 MAC assumption of `malMod_binding_commit_draft32` with `vqForgeExperiment` of
`commitMacAt H ()` (HMAC-SHA-256 under a uniform 32-octet `salt`, at most `q` total `forgeVqSpec`
queries via `isQueryBounded_malModVqForger`, and at most one `issue` query per nonce in
`malModMacAdv` via `malModMacAdv_one_issue_per_nonce`). When `Krp = Octets 32`, `saltHmac` and
`commitHmac` may be the same `HMAC-SHA-256` function. -/
theorem malMod_binding_commit_hmac32 {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    {encNonce : ℕ → OctetString} (henc : Function.Injective encNonce)
    (rp : RpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩)
    (sa : (⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ : RpTypes).SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp saltHmac (senderSaltInput ∘ encNonce))
    (hid : sa.DistinctIds) {q : ℕ}
    (A : MalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt)
    Pr[malModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp saltHmac
        (saltMacPrfDist H.com H.keyGen (senderSaltInput ∘ encNonce)
          (malModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (commitMacAt H ()).tag)
        (fun () => (commitMacAt H ()).verify)
        (malModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)] := by
  dsimp only
  have h := malMod_binding_commit_prf_vqForge
    (R := ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment, AuthKey, AuthPub, Tag⟩)
    rp sa keyGenRp saltHmac (senderSaltInput_injective.comp henc) hmode hsalts hid A hA
  simpa only [hcom] using h

/-- Push a `forgeVqSpec M Sig` adversary forward along a message encoding `enc : M → W`. -/
def vqForgerComap {PK M W Sig : Type} (enc : M → W)
    (B : PK → ProbOracleComp (forgeVqSpec M Sig) Unit) :
    PK → ProbOracleComp (forgeVqSpec W Sig) Unit := fun pk =>
  ProbOracleComp.simulate
    (fun q => match q with
      | .inl m => ProbOracleComp.query (spec := forgeVqSpec W Sig) (.inl (enc m))
      | .inr (m, σ) => ProbOracleComp.query (spec := forgeVqSpec W Sig) (.inr (enc m, σ)))
    (B pk)

/-- `vqForgerComap` preserves any query bound `q`. -/
theorem isQueryBounded_vqForgerComap {PK M W Sig : Type} (enc : M → W)
    {B : PK → ProbOracleComp (forgeVqSpec M Sig) Unit} {q : ℕ}
    (hB : ∀ pk, (B pk).IsQueryBounded q) (pk : PK) :
    (vqForgerComap enc B pk).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun q => by
      cases q with
      | inl _ => exact ProbOracleComp.IsQueryBounded.query _
      | inr p => cases p; exact ProbOracleComp.IsQueryBounded.query _)
    (hB pk)

private theorem runState_vqForgerComap {M W Sig σ α : Type} (enc : M → W)
    (O : (q : W ⊕ (W × Sig)) → StateT σ ProbComp (forgeVqSpec W Sig q))
    (p : ProbOracleComp (forgeVqSpec M Sig) α) (s : σ) :
    ((ProbOracleComp.simulate
      (fun q => match q with
        | .inl m => ProbOracleComp.query (spec := forgeVqSpec W Sig) (.inl (enc m))
        | .inr (m, t) => ProbOracleComp.query (spec := forgeVqSpec W Sig) (.inr (enc m, t)))
      p).runState O).run s =
      (p.runState (fun q => match q with
        | .inl m => O (.inl (enc m))
        | .inr (m, t) => O (.inr (enc m, t)))).run s := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      runState_sample_bind_eq, ih]
  | query_bind q _ ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        runState_query_bind_eq, ih]
    | inr mt =>
      rcases mt with ⟨m, t⟩
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        runState_query_bind_eq, ih]

/-- For a deterministic MAC `Deploy.Mac.ofDet f` and an injective encoding `enc : M → W`,
`vqForgeExperiment` on `fun k m => f k (enc m)` has the exact same success probability as
`vqForgeExperiment` on the raw `Deploy.Mac.ofDet f` against `vqForgerComap enc B`. -/
theorem pr_vqForge_ofDet_comap_eq {K M W T : Type}
    [DecidableEq M] [DecidableEq W] [DecidableEq T] [Inhabited T]
    (keyGen : ProbComp K) (f : K → W → T) {enc : M → W} (henc : Function.Injective enc)
    (B : Unit → ProbOracleComp (forgeVqSpec M T) Unit) :
    Pr[vqForgeExperiment (((), ·) <$> keyGen)
        (Signer.ofSign (Deploy.Mac.ofDet fun k m => f k (enc m)).tag)
        (fun () => (Deploy.Mac.ofDet fun k m => f k (enc m)).verify) B] =
      Pr[vqForgeExperiment (((), ·) <$> keyGen)
        (Signer.ofSign (Deploy.Mac.ofDet f).tag)
        (fun () => (Deploy.Mac.ofDet f).verify) (vqForgerComap enc B)] := by
  suffices hev :
      ProbComp.eval (vqForgeExperiment (((), ·) <$> keyGen)
        (Signer.ofSign (Deploy.Mac.ofDet fun k m => f k (enc m)).tag)
        (fun () => (Deploy.Mac.ofDet fun k m => f k (enc m)).verify) B) =
      ProbComp.eval (vqForgeExperiment (((), ·) <$> keyGen)
        (Signer.ofSign (Deploy.Mac.ofDet f).tag)
        (fun () => (Deploy.Mac.ofDet f).verify) (vqForgerComap enc B)) by
    rw [hev]
  simp only [vqForgeExperiment, vqForgeExperimentWithFreshness, vqForgerComap,
    runState_vqForgerComap, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun k => ?_)
  let m₀ := Deploy.Mac.ofDet fun k m => f k (enc m)
  let m₁ := Deploy.Mac.ofDet f
  let G₀ : OracleGame (forgeVqSpec M T) (VqOracleState M T) Unit Unit :=
    { init := pure ((), ⟨[], false⟩)
      oracle := vqOracleWithFreshness (Signer.ofSign m₀.tag) (fun () => m₀.verify) freshPair () k
      finish := fun _ st => st.won }
  let G₁ : OracleGame (forgeVqSpec M T) (VqOracleState W T) Unit Unit :=
    { init := pure ((), ⟨[], false⟩)
      oracle := fun q => match q with
        | .inl m => vqOracleWithFreshness (Signer.ofSign m₁.tag) (fun () => m₁.verify)
            freshPair () k (.inl (enc m))
        | .inr (m, t) => vqOracleWithFreshness (Signer.ofSign m₁.tag) (fun () => m₁.verify)
            freshPair () k (.inr (enc m, t))
      finish := fun _ st => st.won }
  let rep : VqOracleState M T → VqOracleState W T :=
    fun st => ⟨st.log.map fun p => (enc p.1, p.2), st.won⟩
  have hrep := OracleGame.eval_run_eq_of_represent G₀ G₁ rep
    (by simp [G₀, G₁, rep, PMF.pure_map])
    (fun q st => by
      cases q with
      | inl m =>
        simp only [OracleGame.oracleLaw, G₀, G₁, vqOracleWithFreshness, ProbOracleComp.logOracle,
          Signer.ofSign_apply, m₀, m₁, Deploy.Mac.ofDet, StateT.run, map_pure, ProbComp.eval_pure,
          PMF.pure_map, Prod.map_apply, id_eq, rep, List.map_append, List.map_singleton]
      | inr mt =>
        rcases mt with ⟨m, t⟩
        have hfr : freshPair m t st.log =
            freshPair (enc m) t (st.log.map fun p => (enc p.1, p.2)) := by
            simp only [freshPair, decide_eq_decide, not_iff_not, List.mem_map, Prod.exists,
              Prod.mk.injEq]
            constructor
            · intro hm
              exact ⟨m, t, hm, rfl, rfl⟩
            · rintro ⟨m', t', hm, hme, rfl⟩
              exact henc hme ▸ hm
        simp only [OracleGame.oracleLaw, G₀, G₁, vqOracleWithFreshness, m₀, m₁, Deploy.Mac.ofDet,
          ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, rep, hfr])
    (fun _ _ => rfl) B
  simpa only [OracleGame.run, G₀, G₁, pure_bind, ProbComp.eval_bind] using hrep

/-- **Malicious-Moderator binding for `draftOptHmacCommitment32`, reduced directly to raw
`OctetString` HMAC-SHA-256 `vqForgeExperiment`.** Combines `malMod_binding_commit_hmac32` with
`pr_vqForge_ofDet_comap_eq` and `senderHmacCommitInput_opt_injective`. -/
theorem malMod_binding_commit_hmac32_raw
    {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    {encNonce : ℕ → OctetString} (henc : Function.Injective encNonce)
    (rp : RpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩)
    (sa : (⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ : RpTypes).SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp saltHmac (senderSaltInput ∘ encNonce))
    (hid : sa.DistinctIds) {q : ℕ}
    (A : MalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt)
    let encCom : Option AuthSenderId → OctetString :=
      fun w => senderHmacCommitInput (encodeOptSenderId w).val
    Pr[malModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp saltHmac
        (saltMacPrfDist H.com H.keyGen (senderSaltInput ∘ encNonce)
          (malModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (Deploy.Mac.ofDet commitHmac).tag)
        (fun () => (Deploy.Mac.ofDet commitHmac).verify)
        (vqForgerComap encCom (malModVqForger rp sa () (ProbComp.uniform SenderSalt) q A))] := by
  dsimp only
  have h := malMod_binding_commit_hmac32 keyGenRp saltHmac commitHmac henc rp sa hmode hcom
    hsalts hid A hA
  dsimp only at h
  have hraw := pr_vqForge_ofDet_comap_eq (ProbComp.uniform SenderSalt) commitHmac
    senderHmacCommitInput_opt_injective
    (malModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)
  exact h.trans_eq (by rw [← hraw]; rfl)

/-- Sanity check: `hiding_opt_prf_hmac32` instantiates directly on `draftOptHmacCommitment32` with
a single `rfc2104Hmac32 sha256` serving as both `saltHmac` and `commitHmac`. -/
private example {K PA V T : Type} (sha256 : OctetString → Octets 32)
    (msch : AuthScheme Unit K PA V T) (mkSpend : SenderNonce → SenderCommitment → V) {q : ℕ}
    (A : OptHideAdversary Unit PA K SenderNonce AuthSenderId SenderCommitment T)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let hmac := rfc2104Hmac32 sha256
    let H := draftOptHmacCommitment32 hmac (ProbComp.uniform SenderSalt)
    let encSalt : SenderNonce → OctetString := fun n => (senderSaltInput32 n).toList
    let encCom : Option AuthSenderId → OctetString :=
      fun w => senderHmacCommitInput (encodeOptSenderId w).val
    let R := senderHideOneRed H option_nontrivial none msch mkSpend q A
    senderHidingAdv H msch mkSpend
        (SaltSource.prf (ProbComp.uniform (Octets 32)) hmac encSalt) A ≤
      PRF.prfAdvantage (ProbComp.uniform (Octets 32)) hmac
          (prfDist H msch mkSpend encSalt false A) +
        (q : ℝ≥0) *
          (PRF.prfAdvantage (ProbComp.uniform SenderSalt) hmac (hmacCommitPrfDist encCom R false) +
            PRF.prfAdvantage (ProbComp.uniform SenderSalt) hmac (hmacCommitPrfDist encCom R true)) +
        PRF.prfAdvantage (ProbComp.uniform (Octets 32)) hmac
          (prfDist H msch mkSpend encSalt true A) :=
  hiding_opt_prf_hmac32 _ (fun w => (encodeOptSenderId w).val) (rfc2104Hmac32 sha256)
    (fun _ _ => rfl) (ProbComp.eval_uniform _) msch mkSpend
    (ProbComp.uniform (Octets 32)) (rfc2104Hmac32 sha256) A hA

/-! ### Necessity and scope-boundary attacks -/

section Attacks

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Four-query malicious-Moderator commitment-stripping attacker against the ablated
`Mode.commitOmitUnauth`: triggers a challenge for honest sender `j`, uses `forge` to mint
`Msg.spend n none` and `Msg.receipt n none sc' pb`, and POSTs it unauthenticated (`none`). -/
def malModStripAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding) :
    MalModAdversary R J E PS Ev Unit := fun _ => do
  let (n, _, _) ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.challenge (some (.honest j)))
  let sc' ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.forge (.spend n none))
  let rc' ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.forge (.receipt n none sc' pb))
  let _ ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.post none ⟨h, ⟨n, none, sc', pb, rc'⟩⟩ none)
  pure ()

/-- `malModStripAttacker` makes at most `4` queries. -/
theorem isQueryBounded_malModStripAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding)
    (pub : MalModPub R PS) :
    (malModStripAttacker (E := E) (Ev := Ev) j h pb pub).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun ⟨_, _, _⟩ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Two-query malicious-Moderator commitment-stripping attacker for a deterministic MAC
`Deploy.Mac.ofDet tag`: computes `sc'` and `rc'` locally from the leaked shared key `k` with
**zero** `forge` queries. -/
def malModStripMacAttacker (tag : R.AuthKey → Msg R.Com R.Tag → R.Tag)
    (j : J) (h : R.Hdr) (pb : PresentationBinding) :
    MalModAdversary R J E PS Ev Unit := fun (_, _, k, _) => do
  let (n, _, _) ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.challenge (some (.honest j)))
  let sc' := tag k (.spend n none)
  let rc' := tag k (.receipt n none sc' pb)
  let _ ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.post none ⟨h, ⟨n, none, sc', pb, rc'⟩⟩ none)
  pure ()

/-- `malModStripMacAttacker` makes at most `2` queries. -/
theorem isQueryBounded_malModStripMacAttacker (tag : R.AuthKey → Msg R.Com R.Tag → R.Tag)
    (j : J) (h : R.Hdr) (pb : PresentationBinding) (pub : MalModPub R PS) :
    (malModStripMacAttacker (E := E) (Ev := Ev) tag j h pb pub).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun ⟨_, _, _⟩ =>
    (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- One-query distinguisher showing `Mode.commitOmitUnauth` leaks whether a request was
authenticated: queries `⟨0, none, some p⟩` and returns `c?.isSome`. -/
def omissionAttacker (p : Principal J E) :
    HidePub R.CK R.AuthPub R.AuthKey →
      ProbOracleComp (fun _ : HideQuery ℕ (Option (Principal J E)) =>
        Option (Option R.Com × R.Tag)) Bool := fun _ => do
  let resp ← ProbOracleComp.query
    (spec := fun _ : HideQuery ℕ (Option (Principal J E)) => Option (Option R.Com × R.Tag))
    ⟨0, none, some p⟩
  match resp with
  | none => pure false
  | some (c?, _) => pure c?.isSome

/-- `omissionAttacker` makes at most `1` query. -/
theorem isQueryBounded_omissionAttacker (p : Principal J E)
    (pub : HidePub R.CK R.AuthPub R.AuthKey) :
    (omissionAttacker (R := R) p pub).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun resp => by
    cases resp <;> exact .pure _ 0

private theorem omission_support (rp : RpConfig R) (ident : Principal J E → R.SenderId)
    (hmode : rp.mode = .commitOmitUnauth) (p : Principal J E) (b : Bool) :
    ∀ g ∈ (ProbComp.eval ((senderHidingComputeComGame rp ident b).run
      (omissionAttacker p))).support, g = b := by
  intro g hg
  simp only [OracleGame.run, senderHidingComputeComGame, omissionAttacker,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hg
  obtain ⟨_, ⟨_, -, _, -, _, -, rfl⟩, ⟨g', _⟩, ⟨⟨resp, _⟩, hq, hcont⟩, rfl⟩ := hg
  cases b with
  | false =>
    simp only [StateT.run, List.not_mem_nil, ↓reduceIte, HideQuery.select, Bool.false_eq_true,
      computeCom, hmode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hq
    obtain ⟨⟨_, _, _⟩, h1, _, -, h2⟩ := hq
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, -, -⟩ := h1
    obtain ⟨rfl, -⟩ := h2
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
    exact hcont.1
  | true =>
    simp only [StateT.run, List.not_mem_nil, ↓reduceIte, HideQuery.select, computeCom, hmode,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hq
    obtain ⟨⟨_, _, _⟩, ⟨⟨_, _⟩, -, h1⟩, _, -, h2⟩ := hq
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, -, -⟩ := h1
    obtain ⟨rfl, -⟩ := h2
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
    exact hcont.1

/-- **Necessity of committing on unauthenticated requests (hiding, `Adv = 1`).** In the ablated
`Mode.commitOmitUnauth`, a single spend context tells the Moderator whether the request was
authenticated (`none` vs. `some p`) with advantage `1`, regardless of `rp.salts` or `rp.commit`. -/
theorem omission_leaks_computeCom (rp : RpConfig R) (ident : Principal J E → R.SenderId)
    (hmode : rp.mode = .commitOmitUnauth) (p : Principal J E) :
    Adv[(senderHidingComputeComGame rp ident false).run (omissionAttacker p),
      (senderHidingComputeComGame rp ident true).run (omissionAttacker p)] = 1 := by
  apply NNReal.eq
  rw [coe_advantage,
    pr_eq_zero_of_forall_mem_support (omission_support rp ident hmode p false),
    pr_eq_one_of_forall_mem_support (omission_support rp ident hmode p true)]
  norm_num

/-- Guessing-game form of `omission_leaks_computeCom` (`Pr = 1`). -/
theorem omission_leaks_computeCom_guess (rp : RpConfig R) (ident : Principal J E → R.SenderId)
    (hmode : rp.mode = .commitOmitUnauth) (p : Principal J E) :
    Pr[guessingExp fun b =>
      (senderHidingComputeComGame rp ident b).run (omissionAttacker p)] = 1 :=
  pr_guessingExp_eq_one (omission_support rp ident hmode p false)
    (omission_support rp ident hmode p true)

/-- Four-query malicious-Moderator attacker forging a receipt for a chosen commitment `c'` (used
for both `malMod_shared_key_breaks_binding` and `malMod_malleable_commit_breaks_binding`). -/
def malModMaulAttacker (maul : R.CK → R.AuthKey → ℕ → Option R.Com → R.Com)
    (j : J) (e : E) (h : R.Hdr) (pb : PresentationBinding) :
    MalModAdversary R J E PS Ev Unit := fun (ck, _, k, _) => do
  let (n, c?, _) ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.challenge (some (.honest j)))
  let c' := maul ck k n c?
  let sc' ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.forge (.spend n (some c')))
  let rc' ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.forge (.receipt n (some c') sc' pb))
  let _ ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.post (some (.corrupt e)) ⟨h, ⟨n, some c', sc', pb, rc'⟩⟩ none)
  pure ()

/-- `malModMaulAttacker` makes at most `4` queries. -/
theorem isQueryBounded_malModMaulAttacker (maul : R.CK → R.AuthKey → ℕ → Option R.Com → R.Com)
    (j : J) (e : E) (h : R.Hdr) (pb : PresentationBinding) (pub : MalModPub R PS) :
    (malModMaulAttacker (Ev := Ev) maul j e h pb pub).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun ⟨_, _, _⟩ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Three-query malicious-Moderator attacker forging a receipt for an unmoderated
`presentation_binding` `pb` on a challenge issued to corrupt sender `e`. -/
def malModForgePbAttacker (e : E) (h : R.Hdr) (pb : PresentationBinding) :
    MalModAdversary R J E PS Ev Unit := fun _ => do
  let (n, c?, sc) ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.challenge (some (.corrupt e)))
  let rc ← ProbOracleComp.query (spec := MalModSpec R J E Ev) (.forge (.receipt n c? sc pb))
  let _ ← ProbOracleComp.query (spec := MalModSpec R J E Ev)
    (.post (some (.corrupt e)) ⟨h, ⟨n, c?, sc, pb, rc⟩⟩ none)
  pure ()

/-- `malModForgePbAttacker` makes at most `3` queries. -/
theorem isQueryBounded_malModForgePbAttacker (e : E) (h : R.Hdr) (pb : PresentationBinding)
    (pub : MalModPub R PS) :
    (malModForgePbAttacker (J := J) (Ev := Ev) e h pb pub).IsQueryBounded 3 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _, _⟩ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

private theorem malModStrip_accepts (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commitOmitUnauth) (hallow : rp.allowUnauth = true)
    (hmsch : rp.msch.Complete) (j : J) (h : R.Hdr) :
    ∀ z ∈ (malModLaw rp sa (malModStripAttacker j h (rp.computePresBind h))).support,
      ∃ acc ∈ z.2.rp.log, acc.sender = none ∧
        z.2.rp.chal acc.req.body.nonce = some (some (.honest j)) := by
  intro z hz
  simp only [malModLaw, OracleGame.law, malModGame, malModInitAt, malModStripAttacker,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨ck, -, ak, hak, sk, -, ss₀, -, rfl⟩,
    ⟨⟨n, c₁, sc₁⟩, st₁⟩, hq₁, ⟨sc', st₂⟩, hq₂, ⟨rc', st₃⟩, hq₃, ⟨okP, st₄⟩, hq₄, rfl⟩ := hz
  simp only [OracleGame.oracleLaw, malModOracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, _, ss₁⟩, -, ⟨_, a₁⟩, hsc₁, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨-, ha₁⟩ := Auth.mem_support_step_issue.mp hsc₁; dsimp only at ha₁; subst ha₁
  simp only [OracleGame.oracleLaw, malModOracle, forgeOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨_, a₂⟩, hsc', h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssSc, ha₂⟩ := Auth.mem_support_step_issue.mp hsc'
  dsimp only [Auth.Issues] at hIssSc ha₂
  subst ha₂
  simp only [OracleGame.oracleLaw, malModOracle, forgeOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨_, a₃⟩, hrc', h3⟩ := hq₃
  simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc'
  dsimp only [Auth.Issues] at hIssRc ha₃
  subst ha₃
  simp only [OracleGame.oracleLaw, malModOracle, postOracle, postEarlyReject,
    RpState.afterChallenge, hmode, hallow, keepGuard_commitOmitUnauth, List.not_mem_nil,
    decide_false, Bool.true_or, Bool.not_true, Bool.or_false,
    ne_eq, not_true_eq_false, Bool.and_false, computeCom,
    show (Mode.commitOmitUnauth == Mode.commit) = false by decide, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₄
  obtain ⟨⟨_, _, _⟩, hc, hq₄⟩ := hq₄
  simp only [Prod.mk.injEq] at hc; obtain ⟨rfl, rfl, rfl⟩ := hc
  simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hq₄
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, _⟩, hok3, hq₄⟩ := hq₄
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.State.keys_issued, Auth.State.keys_init] at hIssSc hIssRc
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  have hok1T := hmsch.verify_of_issue ak hak _ () (.spend 0 none) sc' hIssSc _ (by simp) ok1 hVer1
  have hok2T := hmsch.verify_of_issue ak hak _ ()
    (.receipt 0 none sc' (rp.computePresBind h)) rc' hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hq₄
  obtain ⟨-, rfl⟩ := hq₄
  exact ⟨⟨none, ⟨h, ⟨0, none, sc', rp.computePresBind h, rc'⟩⟩⟩, List.mem_cons_self, rfl,
    by simp [RpState.afterAccept]⟩

/-- **Necessity of mandatory commitment (stripping attack, `RejectsUnauth`, `Pr = 1`).** In the
ablated `Mode.commitOmitUnauth` with `allowUnauth = true`, a malicious Moderator strips honest
sender `j`'s commitment and gets the receipt accepted unauthenticated with probability `1`
(without knowing `k_rp` or any salt). -/
theorem malMod_strip_omitUnauth (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commitOmitUnauth) (hallow : rp.allowUnauth = true)
    (hmsch : rp.msch.Complete) (j : J) (h : R.Hdr) :
    Pr[malModUnauthExp rp sa (malModStripAttacker j h (rp.computePresBind h))] = 1 :=
  pr_malModExp_eq_one fun z hz => decide_eq_true fun hr => by
    obtain ⟨acc, hm, hs, hc⟩ := malModStrip_accepts rp sa hmode hallow hmsch j h z hz
    exact hr acc hm hs (.honest j) hc

/-- `Bound`-violation form of `malMod_strip_omitUnauth` (`Pr = 1`). -/
theorem malMod_strip_omitUnauth_binding [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commitOmitUnauth) (hallow : rp.allowUnauth = true)
    (hmsch : rp.msch.Complete) (j : J) (h : R.Hdr) :
    Pr[malModBindingExp rp sa (malModStripAttacker j h (rp.computePresBind h))] = 1 :=
  pr_malModExp_eq_one fun z hz => decide_eq_true fun hb => by
    obtain ⟨acc, hm, hs, hc⟩ := malModStrip_accepts rp sa hmode hallow hmsch j h z hz
    have := hb acc hm; rw [hc, hs] at this; cases this

/-- **Direct shared-key MAC stripping attack (2 queries, zero `forge` calls, `Pr = 1`).** When
`rp.msch = (Deploy.Mac.ofDet tag).auth keyGen` in `Mode.commitOmitUnauth` with
`allowUnauth = true`, the Moderator strips `j`'s commitment using only the leaked key `k`. -/
theorem malMod_strip_omitUnauth_mac
    (rp : RpConfig { R with AuthPub := Unit })
    (sa : ({ R with AuthPub := Unit } : RpTypes).SenderAuth J E SK PS Covered Ev)
    (tag : R.AuthKey → Msg R.Com R.Tag → R.Tag) (keyGen : ProbComp (Unit → R.AuthKey))
    (hmsch : rp.msch = (Deploy.Mac.ofDet tag).auth keyGen)
    (hmode : rp.mode = .commitOmitUnauth) (hallow : rp.allowUnauth = true)
    (j : J) (h : R.Hdr) :
    Pr[malModUnauthExp rp sa (malModStripMacAttacker tag j h (rp.computePresBind h))] = 1 := by
  refine pr_malModExp_eq_one fun z hz => decide_eq_true fun hr => ?_
  simp only [malModLaw, OracleGame.law, malModGame, malModInitAt, malModStripMacAttacker,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨ck, -, ak, -, sk, -, ss₀, -, rfl⟩,
    ⟨⟨n, c₁, sc₁⟩, st₁⟩, hq₁, ⟨okP, st₂⟩, hq₂, rfl⟩ := hz
  simp only [OracleGame.oracleLaw, malModOracle, challengeOracle, RpState.init, hmsch,
    Auth.issueOracle, Deploy.Mac.auth, Deploy.Mac.ofDet, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, _, ss₁⟩, -, ⟨_, _⟩, ⟨_, rfl, h1a⟩, h1b⟩ := hq₁
  simp only [Prod.mk.injEq] at h1a h1b
  obtain ⟨rfl, rfl⟩ := h1a; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1b
  simp only [OracleGame.oracleLaw, malModOracle, postOracle, postEarlyReject,
    RpState.afterChallenge, hmode, hallow, keepGuard_commitOmitUnauth, List.not_mem_nil,
    decide_false, Bool.true_or, Bool.not_true, Bool.or_false,
    ne_eq, not_true_eq_false, Bool.and_false, computeCom, hmsch,
    show (Mode.commitOmitUnauth == Mode.commit) = false by decide, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Auth.verifyOracle, Deploy.Mac.auth, Deploy.Mac.ofDet,
    verifySender, Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init,
    decide_true, Bool.and_self, pure_bind, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hq₂
  obtain ⟨-, rfl⟩ := hq₂
  exact hr _ List.mem_cons_self rfl (.honest j) (by simp [RpState.afterAccept])

/-- Broken shared-key variant of `malModGame` where the RP reuses the shared RP–Moderator key `k`
as the PRF salt key `k_rp` (`saltSt := ak.2 ()`). -/
def malModSharedKeyGame {β : Type}
    (rp : RpConfig (R.withSaltSt R.AuthKey))
    (sa : (R.withSaltSt R.AuthKey).SenderAuth J E SK PS Covered Ev)
    (win : β → GameState (R.withSaltSt R.AuthKey) J E SK Covered Ev → Bool) :
    OracleGame (MalModSpec (R.withSaltSt R.AuthKey) J E Ev)
      (GameState (R.withSaltSt R.AuthKey) J E SK Covered Ev)
      (MalModPub (R.withSaltSt R.AuthKey) PS) β where
  init := do
    let ck ← rp.commit.keyGen
    let ak ← rp.msch.keyGen
    let sk ← sa.scheme.keyGen
    pure ((ck, ak.1, ak.2 (), sk.1), ⟨ck, ak.2 (), RpState.init _ J E, Auth.State.init ak.2,
      Auth.State.init sk.2⟩)
  oracle := malModOracle rp sa
  finish := win

/-- **Necessity of `k_rp ≠ k` for malicious-Moderator binding (`Pr = 1`).** Even in `Mode.commit`
with mandatory commitments, if `k_rp = k`, the Moderator recomputes `salt = F k (enc 0)` and
switches honest sender `j`'s challenge to corrupt sender `e` with probability `1`. -/
theorem malMod_shared_key_breaks_binding {In : Type} [DecidableEq E]
    (rp : RpConfig (R.withSaltSt R.AuthKey))
    (sa : (R.withSaltSt R.AuthKey).SenderAuth J E SK PS Covered Ev)
    (keyGenRp : ProbComp R.AuthKey) (F : R.AuthKey → In → R.Salt) (enc : ℕ → In)
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.prf keyGenRp F enc)
    (hmsch : rp.msch.Complete) (j : J) (e : E) (h : R.Hdr) :
    Pr[(malModSharedKeyGame rp sa (fun _ st => decide (¬ Bound st.rp))).run
      (malModMaulAttacker
        (fun ck k n _ => rp.commit.com ck (some (sa.ident (.corrupt e))) (F k (enc n)))
        j e h (rp.computePresBind h))] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun res hres => ?_
  simp only [OracleGame.run, malModSharedKeyGame, malModMaulAttacker,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨_, ⟨ck, -, ak, hak, sk, -, rfl⟩, ⟨_, stF⟩,
    ⟨⟨⟨n, c₁, sc₁⟩, st₁⟩, hq₁, ⟨sc', st₂⟩, hq₂, ⟨rc', st₃⟩, hq₃, ⟨okP, st₄⟩, hq₄, hfin⟩,
    rfl⟩ := hres
  simp only [Prod.mk.injEq] at hfin; obtain ⟨-, rfl⟩ := hfin
  simp only [StateT.run, malModOracle, challengeOracle, RpState.init, computeCom, hmode, hsalts,
    SaltSource.prf, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, a₁⟩, hsc₁, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨-, ha₁⟩ := Auth.mem_support_step_issue.mp hsc₁; dsimp only at ha₁; subst ha₁
  simp only [StateT.run, malModOracle, forgeOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨_, a₂⟩, hsc', h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssSc, ha₂⟩ := Auth.mem_support_step_issue.mp hsc'
  dsimp only [Auth.Issues] at hIssSc ha₂
  subst ha₂
  simp only [StateT.run, malModOracle, forgeOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨_, a₃⟩, hrc', h3⟩ := hq₃
  simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc'
  dsimp only [Auth.Issues] at hIssRc ha₃
  subst ha₃
  simp only [StateT.run, malModOracle, postOracle, postEarlyReject, RpState.afterChallenge, hmode,
    keepGuard_commit, List.not_mem_nil, decide_false, Option.isSome_some, Option.isNone_some,
    Bool.or_true, Bool.not_true, Bool.or_false, Bool.and_false, ne_eq,
    not_true_eq_false, Bool.false_eq_true, ↓reduceIte, computeCom, hsalts, SaltSource.prf,
    Option.map_some, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hq₄
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, _⟩, hok3, hq₄⟩ := hq₄
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.State.keys_issued, Auth.State.keys_init] at hIssSc hIssRc
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  have hok1T := hmsch.verify_of_issue ak hak _ () _ sc' hIssSc _ (by simp) ok1 hVer1
  have hok2T := hmsch.verify_of_issue ak hak _ () _ rc' hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hq₄
  obtain ⟨-, rfl⟩ := hq₄
  refine decide_eq_true fun hb => ?_
  have := hb _ List.mem_cons_self
  simp [RpState.afterAccept] at this

/-- **Necessity of non-malleable / MAC-like commitment (`Pr = 1`).** Even in `Mode.commit` with
any consistent independent secret salt source (including `SaltSource.fresh`), if `maul` shifts a
commitment to `some (ident (.honest j))` into a commitment to `some (ident (.corrupt e))` under the
same unknown salt, a malicious Moderator breaks `Bound` with probability `1`. (Instantiated on a
perfectly hiding, perfectly same-salt-binding additive OTP in `Witness.lean`.) -/
theorem malMod_malleable_commit_breaks_binding [DecidableEq E]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent)
    (maul : R.CK → R.Com → R.Com) (fallback : R.Com) (j : J) (e : E) (h : R.Hdr)
    (hmaul : ∀ ck r, maul ck (rp.commit.com ck (some (sa.ident (.honest j))) r) =
      rp.commit.com ck (some (sa.ident (.corrupt e))) r) :
    Pr[malModBindingExp rp sa (malModMaulAttacker
      (fun ck _ _ c? => match c? with | some c => maul ck c | none => fallback)
      j e h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_malModExp_eq_one fun z hz => decide_eq_true fun hb => ?_
  simp only [malModLaw, OracleGame.law, malModGame, malModInitAt, malModMaulAttacker,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨ck, -, ak, hak, sk, -, ss₀, hss₀, rfl⟩,
    ⟨⟨n, c₁, sc₁⟩, st₁⟩, hq₁, ⟨sc', st₂⟩, hq₂, ⟨rc', st₃⟩, hq₃, ⟨okP, st₄⟩, hq₄, rfl⟩ := hz
  simp only [OracleGame.oracleLaw, malModOracle, challengeOracle, RpState.init, computeCom, hmode,
    Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, _, ss₁⟩, ⟨⟨r₁, _⟩, hr₁, hc₁⟩, ⟨_, a₁⟩, hsc₁, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at hc₁ h1
  obtain ⟨rfl, rfl, rfl⟩ := hc₁; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨-, ha₁⟩ := Auth.mem_support_step_issue.mp hsc₁; dsimp only at ha₁; subst ha₁
  simp only [OracleGame.oracleLaw, malModOracle, forgeOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨_, a₂⟩, hsc', h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssSc, ha₂⟩ := Auth.mem_support_step_issue.mp hsc'
  dsimp only [Auth.Issues] at hIssSc ha₂
  subst ha₂
  simp only [OracleGame.oracleLaw, malModOracle, forgeOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨_, a₃⟩, hrc', h3⟩ := hq₃
  simp only [Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc'
  dsimp only [Auth.Issues] at hIssRc ha₃
  subst ha₃
  simp only [OracleGame.oracleLaw, malModOracle, postOracle, postEarlyReject,
    RpState.afterChallenge, hmode, keepGuard_commit, List.not_mem_nil, decide_false,
    Option.isSome_some, Option.isNone_some, Bool.or_true, Bool.not_true, Bool.or_false,
    Bool.and_false, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte,
    computeCom, Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₄
  obtain ⟨⟨_, _, ss₂⟩, ⟨⟨r₂, _⟩, hr₂, hc₂⟩, hq₄⟩ := hq₄
  simp only [Prod.mk.injEq] at hc₂; obtain ⟨rfl, rfl, rfl⟩ := hc₂
  have hS₁ := (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (r₁, ss₁) hr₁).2
  have hreq : r₂ = r₁ := (hSstep ss₁ _ 0 hS₁ (r₂, ss₂) hr₂).1 r₁ (by simp)
  simp only [hreq, hmaul ck r₁, ↓reduceIte, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₄
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, _⟩, hok3, hq₄⟩ := hq₄
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.State.keys_issued, Auth.State.keys_init, hmaul ck r₁] at hIssSc hIssRc
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  have hok1T := hmsch.verify_of_issue ak hak _ () _ sc' hIssSc _ (by simp) ok1 hVer1
  have hok2T := hmsch.verify_of_issue ak hak _ () _ rc' hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hq₄
  obtain ⟨-, rfl⟩ := hq₄
  have := hb _ List.mem_cons_self
  simp [RpState.afterAccept] at this

/-- **Scope boundary: a malicious Moderator can forge `presentation_binding` in receipts
(`Pr = 1`).** In every mode (even `Mode.keep` and `Mode.commit` with `checkPresBind = true`), a
Moderator able to forge receipts can mint a receipt for `rp.computePresBind h` without running
`moderate`, breaking `PresBound` with probability `1` (even though sender binding still holds). -/
theorem malMod_forges_presBind (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (e : E) (h : R.Hdr) :
    Pr[malModPresBoundExp rp sa (malModForgePbAttacker e h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_malModExp_eq_one fun z hz => decide_eq_true fun hpb => ?_
  simp only [malModLaw, OracleGame.law, malModGame, malModInitAt, malModForgePbAttacker,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨ck, -, ak, hak, sk, -, ss₀, hss₀, rfl⟩,
    ⟨⟨n, c₁, sc⟩, st₁⟩, hq₁, ⟨rc, st₂⟩, hq₂, ⟨okP, st₃⟩, hq₃, rfl⟩ := hz
  simp only [OracleGame.oracleLaw, malModOracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, r₁, ss₁⟩, hc₁, ⟨_, a₁⟩, hsc, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIssSc, ha₁⟩ := Auth.mem_support_step_issue.mp hsc
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc ha₁; subst ha₁
  simp only [OracleGame.oracleLaw, malModOracle, forgeOracle, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨_, a₂⟩, hrc, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssRc, ha₂⟩ := Auth.mem_support_step_issue.mp hrc; dsimp only [Auth.Issues] at hIssRc ha₂
  subst ha₂
  simp only [OracleGame.oracleLaw, malModOracle, postOracle] at hq₃
  have hguard : ∀ s : RpState R J E, s.used = [] → s.chal 0 = some (some (.corrupt e)) →
      postEarlyReject rp sa.ident s
        (some (.corrupt e)) ⟨h, ⟨0, c₁, sc, rp.computePresBind h, rc⟩⟩ = false := by
    intro s hu hc
    rw [postEarlyReject_eq_false_iff]
    refine ⟨by simp [hu], by simp, ?_,
      fun hm => computeCom_commit_isSome hm hc₁, fun _ => rfl⟩
    unfold keepGuard; cases rp.mode <;> simp [hc]
  rw [hguard _ rfl (by simp [RpState.afterChallenge]),
    ite_eq_right (by simp)] at hq₃
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hq₃
  obtain ⟨⟨c₂, r₂, ss₂⟩, hc₂, hq₃⟩ := hq₃
  have hce : c₁ = c₂ := by
    unfold computeCom at hc₁ hc₂
    cases hm : rp.mode with
    | keep | unbound =>
      simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₁ hc₂
      exact hc₁.1.trans hc₂.1.symm
    | commit | commitOmitUnauth =>
      simp only [hm, Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₁ hc₂
      obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := hc₁
      obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := hc₂
      have hS₁ := (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (s₁, ss₁) hs₁).2
      rw [(hSstep ss₁ _ 0 hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)]
  simp only [hce, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hq₃
  obtain ⟨⟨ok1, a₃⟩, hok1, ⟨ok2, a₄⟩, hok2, ⟨ok3, _⟩, hok3, hq₃⟩ := hq₃
  obtain ⟨hVer1, ha₃⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₃; subst ha₃
  simp only [Auth.State.keys_issued, Auth.State.keys_init, hce] at hIssRc
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  have hok1T := hmsch.verify_of_issue ak hak [] () (.spend 0 c₂) sc (hce ▸ hIssSc) _
    (by simp) ok1 hVer1
  have hok2T := hmsch.verify_of_issue ak hak _ ()
    (.receipt 0 c₂ sc (rp.computePresBind h)) rc hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hq₃
  obtain ⟨-, rfl⟩ := hq₃
  have hmem := (hpb _ List.mem_cons_self).2
  simp [RpState.afterChallenge, RpState.afterAccept] at hmem

end Attacks

/-! ### Random 32-octet nonce malicious-Moderator binding (`+ q * (q - 1) / 2 ^ 257`) -/

section RandNonceMalMod

/-- Authenticated RP-Moderator message for an arbitrary nonce type `Nonce`. -/
inductive RandMsg (Nonce C Tag : Type) where
  /-- Spend context carrying `(nonce, com?)`. -/
  | spend (nonce : Nonce) (com : Option C)
  /-- Receipt carrying `(nonce, com?, sc, pb)`. -/
  | receipt (nonce : Nonce) (com : Option C) (sc : Tag) (pb : PresentationBinding)
  deriving DecidableEq

/-- Receipt body for an arbitrary nonce type `Nonce`. -/
structure RandBody (Nonce C Tag : Type) where
  /-- Random challenge nonce. -/
  nonce : Nonce
  /-- Optional sender commitment. -/
  com : Option C
  /-- Spend-context authenticator tag. -/
  sc : Tag
  /-- Presentation binding hash. -/
  pb : PresentationBinding
  /-- Receipt authenticator tag. -/
  rc : Tag
  deriving DecidableEq

/-- Request carrying a header and receipt body for nonce type `Nonce`. -/
structure RandReq (Hdr Nonce C Tag : Type) where
  /-- Request header. -/
  hdr : Hdr
  /-- Receipt body. -/
  body : RandBody Nonce C Tag
  deriving DecidableEq

/-- Accepted request record in `RandRpState`. -/
structure RandAccepted (Hdr Nonce C Tag J E : Type) where
  /-- Sender principal on the accepted POST (`none` for unauthenticated). -/
  sender : Option (Principal J E)
  /-- Accepted request. -/
  req : RandReq Hdr Nonce C Tag

/-- Relying Party bookkeeping in the random-nonce malicious-Moderator game. -/
structure RandRpState (R : RpTypes) (Nonce J E : Type) where
  /-- Most recent challenged sender per nonce (`none` if unissued). -/
  chal : Nonce → Option (Option (Principal J E))
  /-- All nonces sampled by `challenge` so far. -/
  issuedNonces : List Nonce := []
  /-- Whether `challenge` ever sampled a repeated nonce. -/
  coll : Bool := false
  /-- Nonces already accepted by `post`. -/
  used : List Nonce := []
  /-- Accepted POST requests. -/
  log : List (RandAccepted R.Hdr Nonce R.Com R.Tag J E) := []
  /-- Moderated tuples. -/
  moderated : List (Nonce × Option R.Com × R.Tag × PresentationBinding) := []
  /-- Honest sender-authenticated requests. -/
  sent : List (J × RandReq R.Hdr Nonce R.Com R.Tag) := []

/-- Initial `RandRpState`. -/
def RandRpState.init (R : RpTypes) (Nonce J E : Type) : RandRpState R Nonce J E :=
  ⟨fun _ => none, [], false, [], [], [], []⟩

/-- Identifier-level sender binding in `RandRpState`. -/
def RandBoundId {R : RpTypes} {Nonce J E : Type} (ident : Principal J E → R.SenderId)
    (st : RandRpState R Nonce J E) : Prop :=
  ∀ e ∈ st.log, (st.chal e.req.body.nonce).map (Option.map ident) = some (e.sender.map ident)

/-- Principal-level sender binding in `RandRpState`. -/
def RandBound {R : RpTypes} {Nonce J E : Type} (st : RandRpState R Nonce J E) : Prop :=
  ∀ e ∈ st.log, st.chal e.req.body.nonce = some e.sender

instance {R : RpTypes} {Nonce J E : Type} [DecidableEq J] [DecidableEq E]
    (st : RandRpState R Nonce J E) : Decidable (RandBound st) :=
  inferInstanceAs (Decidable (∀ e ∈ st.log, _))

/-- Lift identifier-level binding to principal-level binding when `ident` is injective. -/
theorem RandBoundId.bound {R : RpTypes} {Nonce J E : Type} {ident : Principal J E → R.SenderId}
    {st : RandRpState R Nonce J E} (h : RandBoundId ident st)
    (hid : Function.Injective ident) : RandBound st := by
  intro e he
  have hi := h e he
  cases hc : st.chal e.req.body.nonce with
  | none => simp [hc] at hi
  | some orig =>
    simp only [hc, Option.map_some, Option.some.injEq] at hi
    exact congrArg some (Option.map_injective hid hi)

/-- Relying Party configuration parameterized by an arbitrary nonce type `Nonce`. -/
structure RandRpConfig (R : RpTypes) (Nonce : Type) where
  /-- Operational mode (`Mode.commit`, etc.). -/
  mode : Mode
  /-- Whether unauthenticated POST requests are permitted. -/
  allowUnauth : Bool := true
  /-- Whether `post` checks `presentation_binding`. -/
  checkPresBind : Bool := false
  /-- Deterministic `presentation_binding` function on headers. -/
  computePresBind : R.Hdr → PresentationBinding
  /-- Sender commitment scheme over `Option R.SenderId`. -/
  commit : Credential.HashCommitment R.CK (Option R.SenderId) R.Com R.Salt
  /-- Salt source indexed by `Nonce`. -/
  salts : SaltSource Nonce R.SaltSt R.Salt
  /-- RP-Moderator authenticator over `RandMsg Nonce R.Com R.Tag`. -/
  msch : AuthScheme Unit R.AuthKey R.AuthPub (RandMsg Nonce R.Com R.Tag) R.Tag

/-- Sender authentication parameters for `RandReq`. -/
structure RandSenderAuth (R : RpTypes) (Nonce J E SK PS Covered Ev : Type) where
  /-- Sender identifier extracted from a principal. -/
  ident : Principal J E → R.SenderId
  /-- Request coverage function for sender authentication. -/
  covers : RandReq R.Hdr Nonce R.Com R.Tag → Covered
  /-- Sender authentication scheme. -/
  scheme : AuthScheme J SK PS Covered Ev

/-- Queries of the random-nonce malicious-Moderator game. -/
inductive RandMalModQuery (R : RpTypes) (Nonce J E Ev : Type) where
  /-- Have the RP sample a fresh random `nonce ← ProbComp.uniform Nonce` for sender `who`. -/
  | challenge (who : Option (Principal J E))
  /-- Honest Moderator step. -/
  | moderate (nonce : Nonce) (com : Option R.Com) (sc : R.Tag) (pb : PresentationBinding)
  /-- Malicious Moderator forgery using the shared key `k`. -/
  | forge (m : RandMsg Nonce R.Com R.Tag)
  /-- Have honest sender `j` authenticate request `req`. -/
  | authn (j : J) (req : RandReq R.Hdr Nonce R.Com R.Tag)
  /-- Submit a request to the RP's POST endpoint. -/
  | post (who : Option (Principal J E)) (req : RandReq R.Hdr Nonce R.Com R.Tag) (ev : Option Ev)

/-- Reply specification of `RandMalModQuery`. -/
@[reducible] def RandMalModSpec (R : RpTypes) (Nonce J E Ev : Type) :
    RandMalModQuery R Nonce J E Ev → Type
  | .challenge _ => Nonce × Option R.Com × R.Tag
  | .moderate _ _ _ _ => Option R.Tag
  | .forge _ => R.Tag
  | .authn _ _ => Ev
  | .post _ _ _ => Bool

/-- Challenger state of `randMalModGame`. -/
structure RandMalModState (R : RpTypes) (Nonce J E SK Covered Ev : Type) where
  /-- Commitment public key. -/
  ck : R.CK
  /-- Secret salt-source state. -/
  saltSt : R.SaltSt
  /-- RP bookkeeping. -/
  rp : RandRpState R Nonce J E
  /-- RP-Moderator authenticator state. -/
  auth : Auth.State Unit R.AuthKey (RandMsg Nonce R.Com R.Tag) R.Tag
  /-- Sender authenticator state. -/
  senderAuth : Auth.State J SK Covered Ev

/-- Adversary type for `randMalModGame`. -/
abbrev RandMalModAdversary (R : RpTypes) (Nonce J E PS Ev β : Type) : Type :=
  MalModPub R PS → ProbOracleComp (RandMalModSpec R Nonce J E Ev) β

/-- Compute the commitment under `RandRpConfig` for a given `nonce` and sender `who`. -/
def randComputeCom {R : RpTypes} {Nonce J E : Type} (rp : RandRpConfig R Nonce)
    (ident : Principal J E → R.SenderId) (ck : R.CK) (nonce : Nonce)
    (who : Option (Principal J E)) (ss : R.SaltSt) : ProbComp (Option R.Com × R.SaltSt) :=
  match rp.mode with
  | .commit => do
    let (r, ss') ← rp.salts.get nonce ss
    pure (some (rp.commit.com ck (who.map ident) r), ss')
  | .commitOmitUnauth =>
    match who with
    | none => pure (none, ss)
    | some p => do
      let (r, ss') ← rp.salts.get nonce ss
      pure (some (rp.commit.com ck (some (ident p)) r), ss')
  | .keep | .unbound => pure (none, ss)

/-- Early deterministic rejection checks for `post` in `randMalModGame`. -/
def randPostEarlyReject {R : RpTypes} {Nonce J E : Type}
    [DecidableEq Nonce] [DecidableEq R.SenderId]
    (rp : RandRpConfig R Nonce) (ident : Principal J E → R.SenderId)
    (st : RandRpState R Nonce J E) (who : Option (Principal J E))
    (req : RandReq R.Hdr Nonce R.Com R.Tag) : Bool :=
  let b := req.body
  decide (b.nonce ∈ st.used) ||
  (who.isNone && !rp.allowUnauth) ||
  (match rp.mode with
    | .keep =>
      match st.chal b.nonce with
      | none => true
      | some orig => !decide (orig.map ident = who.map ident)
    | _ => false) ||
  (decide (rp.mode = .commit) && b.com.isNone) ||
  (rp.checkPresBind && !decide (b.pb = rp.computePresBind req.hdr))

/-- Oracle of `randMalModGame`: samples `nonce ← ProbComp.uniform Nonce` on `.challenge`. -/
noncomputable def randMalModOracle {R : RpTypes} {Nonce J E SK PS Covered Ev : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev) :
    (q : RandMalModQuery R Nonce J E Ev) →
      StateT (RandMalModState R Nonce J E SK Covered Ev) ProbComp
        (RandMalModSpec R Nonce J E Ev q)
  | .challenge who => fun st => do
    let nonce ← ProbComp.uniform Nonce
    let (c?, ss') ← randComputeCom rp sa.ident st.ck nonce who st.saltSt
    let (sc, auth') ← Auth.issueOracle rp.msch () (.spend nonce c?) st.auth
    pure ((nonce, c?, sc), { st with
      saltSt := ss'
      rp := { st.rp with
        chal := Function.update st.rp.chal nonce (some who)
        issuedNonces := nonce :: st.rp.issuedNonces
        coll := st.rp.coll || decide (nonce ∈ st.rp.issuedNonces) }
      auth := auth' })
  | .moderate n c? sc pb => fun st => do
    let (ok, auth₁) ← Auth.verifyOracle rp.msch () (.spend n c?) sc st.auth
    if ok then do
      let (rc, auth₂) ← Auth.issueOracle rp.msch () (.receipt n c? sc pb) auth₁
      pure (some rc, { st with
        rp := { st.rp with moderated := (n, c?, sc, pb) :: st.rp.moderated }
        auth := auth₂ })
    else pure (none, { st with auth := auth₁ })
  | .forge m => fun st => do
    let (t, auth') ← Auth.issueOracle rp.msch () m st.auth
    pure (t, { st with auth := auth' })
  | .authn j req => fun st => do
    let (σ, sAuth') ← Auth.issueOracle sa.scheme j (sa.covers req) st.senderAuth
    pure (σ, { st with rp := { st.rp with sent := (j, req) :: st.rp.sent }, senderAuth := sAuth' })
  | .post who req ev => fun st =>
    let b := req.body
    if randPostEarlyReject rp sa.ident st.rp who req then pure (false, st)
    else do
      let (c?, ss') ← randComputeCom rp sa.ident st.ck b.nonce who st.saltSt
      if b.com = c? then do
        let (ok1, auth₁) ← Auth.verifyOracle rp.msch () (.spend b.nonce b.com) b.sc st.auth
        let (ok2, auth₂) ← Auth.verifyOracle rp.msch ()
          (.receipt b.nonce b.com b.sc b.pb) b.rc auth₁
        let (ok3, sAuth') ← verifySender sa.scheme who (sa.covers req) ev st.senderAuth
        if ok1 && ok2 && ok3 then
          pure (true, { st with
            saltSt := ss'
            rp := { st.rp with used := b.nonce :: st.rp.used, log := ⟨who, req⟩ :: st.rp.log }
            auth := auth₂
            senderAuth := sAuth' })
        else pure (false, { st with saltSt := ss', auth := auth₂, senderAuth := sAuth' })
      else pure (false, { st with saltSt := ss' })

/-- Random-nonce malicious-Moderator game with configurable winning predicate `win`. -/
noncomputable def randMalModGame {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (win : β → RandMalModState R Nonce J E SK Covered Ev → Bool) :
    OracleGame (RandMalModSpec R Nonce J E Ev) (RandMalModState R Nonce J E SK Covered Ev)
      (MalModPub R PS) β where
  init := do
    let ck ← rp.commit.keyGen
    let ak ← rp.msch.keyGen
    let sk ← sa.scheme.keyGen
    let ss ← rp.salts.init
    pure ((ck, ak.1, ak.2 (), sk.1),
      ⟨ck, ss, RandRpState.init R Nonce J E, Auth.State.init ak.2, Auth.State.init sk.2⟩)
  oracle := randMalModOracle rp sa
  finish := win

/-- Sender-binding violation experiment in `randMalModGame`. -/
noncomputable def randMalModBindingExp {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (A : RandMalModAdversary R Nonce J E PS Ev β) : Experiment :=
  (randMalModGame rp sa fun _ st => decide (¬ RandBound st.rp)).run A

/-- Nonce-indexed salt-keyed MAC oracle interface for an arbitrary `Nonce` type. -/
inductive NonceSaltMacQuery (Nonce M C : Type) where
  /-- Issue commitment to `m` under `nonce`'s salt. -/
  | issue (nonce : Nonce) (m : M)
  /-- Verify commitment `c` to `m` under `nonce`'s salt. -/
  | verify (nonce : Nonce) (m : M) (c : C)

/-- Reply specification of `NonceSaltMacQuery`. -/
@[reducible] def NonceSaltMacSpec (Nonce M C : Type) : NonceSaltMacQuery Nonce M C → Type
  | .issue _ _ => C
  | .verify _ _ _ => Bool

/-- Challenger state of `nonceSaltMacGame`. -/
structure NonceSaltMacState (CK SaltSt Nonce M : Type) where
  /-- Commitment key. -/
  ck : CK
  /-- Salt source state. -/
  saltSt : SaltSt
  /-- Issued `(nonce, m)` log. -/
  log : List (Nonce × M) := []
  /-- Whether a fresh forgery verified. -/
  forged : Bool := false

/-- Nonce-indexed salt-keyed MAC game. -/
def nonceSaltMacGame {CK Nonce M C Salt SaltSt : Type}
    [DecidableEq Nonce] [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (salts : SaltSource Nonce SaltSt Salt) :
    OracleGame (NonceSaltMacSpec Nonce M C) (NonceSaltMacState CK SaltSt Nonce M) CK Unit where
  init := do
    let ck ← ckGen
    let ss ← salts.init
    pure (ck, ⟨ck, ss, [], false⟩)
  oracle
    | .issue n m => fun st => do
      let (r, ss') ← salts.get n st.saltSt
      pure (com st.ck m r, { st with saltSt := ss', log := (n, m) :: st.log })
    | .verify n m c => fun st => do
      let (r, ss') ← salts.get n st.saltSt
      let ok := decide (com st.ck m r = c)
      pure (ok, { st with
        saltSt := ss'
        forged := st.forged || (ok && !decide ((n, m) ∈ st.log)) })
  finish _ st := st.forged

/-- Local simulation state of `randMalModMacRed`. -/
structure RandMalModSimState (R : RpTypes) (Nonce J E SK Covered Ev : Type) where
  /-- RP bookkeeping. -/
  rp : RandRpState R Nonce J E
  /-- RP-Moderator authenticator state. -/
  auth : Auth.State Unit R.AuthKey (RandMsg Nonce R.Com R.Tag) R.Tag
  /-- Sender authenticator state. -/
  senderAuth : Auth.State J SK Covered Ev

/-- Reduction from `randMalModGame` (`Mode.commit`) to `nonceSaltMacGame`. -/
noncomputable def randMalModMacRed {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev) :
    Credential.Reduction (RandMalModSpec R Nonce J E Ev)
      (NonceSaltMacSpec Nonce (Option R.SenderId) R.Com)
      (RandMalModSimState R Nonce J E SK Covered Ev) (MalModPub R PS) R.CK β Unit where
  init ck := do
    let ak ← rp.msch.keyGen
    let sk ← sa.scheme.keyGen
    pure ((ck, ak.1, ak.2 (), sk.1),
      ⟨RandRpState.init R Nonce J E, Auth.State.init ak.2, Auth.State.init sk.2⟩)
  handler
    | .challenge who => fun ρ => do
      let n ← ProbOracleComp.sample (ProbComp.uniform Nonce)
      let c ← ProbOracleComp.query
        (spec := NonceSaltMacSpec Nonce (Option R.SenderId) R.Com) (.issue n (who.map sa.ident))
      let (sc, auth') ← ProbOracleComp.sample
        (Auth.issueOracle rp.msch () (.spend n (some c)) ρ.auth)
      pure ((n, some c, sc), { ρ with
        rp := { ρ.rp with
          chal := Function.update ρ.rp.chal n (some who)
          issuedNonces := n :: ρ.rp.issuedNonces
          coll := ρ.rp.coll || decide (n ∈ ρ.rp.issuedNonces) }
        auth := auth' })
    | .moderate n c? sc pb => fun ρ => do
      let (ok, auth₁) ← ProbOracleComp.sample
        (Auth.verifyOracle rp.msch () (.spend n c?) sc ρ.auth)
      if ok then do
        let (rc, auth₂) ← ProbOracleComp.sample
          (Auth.issueOracle rp.msch () (.receipt n c? sc pb) auth₁)
        pure (some rc, { ρ with
          rp := { ρ.rp with moderated := (n, c?, sc, pb) :: ρ.rp.moderated }
          auth := auth₂ })
      else pure (none, { ρ with auth := auth₁ })
    | .forge m => fun ρ => do
      let (t, auth') ← ProbOracleComp.sample (Auth.issueOracle rp.msch () m ρ.auth)
      pure (t, { ρ with auth := auth' })
    | .authn j req => fun ρ => do
      let (σ, sAuth') ← ProbOracleComp.sample
        (Auth.issueOracle sa.scheme j (sa.covers req) ρ.senderAuth)
      pure (σ, { ρ with rp := { ρ.rp with sent := (j, req) :: ρ.rp.sent }, senderAuth := sAuth' })
    | .post who req ev => fun ρ =>
      let b := req.body
      if randPostEarlyReject rp sa.ident ρ.rp who req then pure (false, ρ)
      else
        match b.com with
        | none => pure (false, ρ)
        | some c => do
          let okC ← ProbOracleComp.query
            (spec := NonceSaltMacSpec Nonce (Option R.SenderId) R.Com)
            (.verify b.nonce (who.map sa.ident) c)
          if okC then do
            let (ok1, auth₁) ← ProbOracleComp.sample
              (Auth.verifyOracle rp.msch () (.spend b.nonce b.com) b.sc ρ.auth)
            let (ok2, auth₂) ← ProbOracleComp.sample
              (Auth.verifyOracle rp.msch () (.receipt b.nonce b.com b.sc b.pb) b.rc auth₁)
            let (ok3, sAuth') ← ProbOracleComp.sample
              (verifySender sa.scheme who (sa.covers req) ev ρ.senderAuth)
            if ok1 && ok2 && ok3 then
              pure (true, { ρ with
                rp := { ρ.rp with used := b.nonce :: ρ.rp.used, log := ⟨who, req⟩ :: ρ.rp.log }
                auth := auth₂
                senderAuth := sAuth' })
            else pure (false, { ρ with auth := auth₂, senderAuth := sAuth' })
          else pure (false, ρ)
  out _ _ := ()

/-- `nonceSaltMacGame` adversary produced by `randMalModMacRed`. -/
noncomputable def randMalModMacAdv {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (A : RandMalModAdversary R Nonce J E PS Ev β) :
    R.CK → ProbOracleComp (NonceSaltMacSpec Nonce (Option R.SenderId) R.Com) Unit :=
  (randMalModMacRed rp sa).adv A

/-- `randMalModMacAdv` makes at most `q` queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_randMalModMacAdv {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    {A : RandMalModAdversary R Nonce J E PS Ev β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (ck : R.CK) :
    (randMalModMacAdv rp sa A ck).IsQueryBounded q := by
  unfold randMalModMacAdv
  simpa only [Nat.one_mul] using
    (randMalModMacRed rp sa).isQueryBounded_adv (k := 1) (fun qr ρ => by
      cases qr with
      | challenge _ =>
        exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 0
      | moderate _ _ _ _ =>
        refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => exact .pure _ 1
        | true => exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | forge _ => exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | authn _ _ => exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | post who req ev =>
        dsimp only [randMalModMacRed]
        split_ifs
        · exact .pure _ 1
        · cases req.body.com with
          | none => exact .pure _ 1
          | some _ =>
            refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun okC => ?_
            cases okC with
            | false => exact .pure _ 0
            | true =>
              refine ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ =>
                ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ =>
                  ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => ?_
              split_ifs <;> exact .pure _ 0) hA ck

/-- Reduction from `nonceSaltMacGame` to the PRF oracle `In → Salt`. -/
def nonceSaltMacPrfRed {CK Nonce M C Salt In : Type}
    [DecidableEq Nonce] [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : Nonce → In) :
    Credential.Reduction (NonceSaltMacSpec Nonce M C) (fun _ : In => Salt)
      (CK × List (Nonce × M) × Bool) CK Unit Unit Bool where
  init _ := ckGen >>= fun ck => pure (ck, (ck, [], false))
  handler
    | .issue n m => fun ⟨ck, log, fg⟩ => do
      let r ← ProbOracleComp.query (spec := fun _ : In => Salt) (enc n)
      pure (com ck m r, (ck, (n, m) :: log, fg))
    | .verify n m c => fun ⟨ck, log, fg⟩ => do
      let r ← ProbOracleComp.query (spec := fun _ : In => Salt) (enc n)
      let ok := decide (com ck m r = c)
      pure (ok, (ck, log, fg || (ok && !decide ((n, m) ∈ log))))
  out _ ρ := ρ.2.2

/-- PRF distinguisher produced by `nonceSaltMacPrfRed`. -/
def nonceSaltMacPrfDist {CK Nonce M C Salt In : Type}
    [DecidableEq Nonce] [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : Nonce → In)
    (B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit) : PRF.Adversary In Salt :=
  (nonceSaltMacPrfRed com ckGen enc).adv B ()

/-- `nonceSaltMacPrfDist` makes at most `q` PRF queries when `B` makes at most `q` queries. -/
theorem isQueryBounded_nonceSaltMacPrfDist {CK Nonce M C Salt In : Type}
    [DecidableEq Nonce] [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (enc : Nonce → In)
    {B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit} {q : ℕ}
    (hB : ∀ ck, (B ck).IsQueryBounded q) :
    (nonceSaltMacPrfDist com ckGen enc B).IsQueryBounded q := by
  unfold nonceSaltMacPrfDist
  simpa only [Nat.one_mul] using
    (nonceSaltMacPrfRed com ckGen enc).isQueryBounded_adv (k := 1) (fun qr _ => by
      cases qr <;> exact (ProbOracleComp.IsQueryBounded.query _).bind_pure) hB ()

/-- Translate a `NonceSaltMacSpec` adversary into a `ℕ`-indexed `SaltMacSpec` adversary via the
canonical injective map `n ↦ (Fintype.equivFin Nonce n).val`. -/
noncomputable def nonceSaltMacToNatAdv {CK Nonce M C : Type} [Fintype Nonce]
    (B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit) :
    CK → ProbOracleComp (SaltMacSpec M C) Unit :=
  fun ck => ProbOracleComp.simulate
    (fun q => match q with
      | .issue n m =>
        ProbOracleComp.query (spec := SaltMacSpec M C) (.issue (Fintype.equivFin Nonce n).val m)
      | .verify n m c =>
        ProbOracleComp.query (spec := SaltMacSpec M C)
          (.verify (Fintype.equivFin Nonce n).val m c))
    (B ck)

/-- `nonceSaltMacToNatAdv` preserves any query bound `q`. -/
theorem isQueryBounded_nonceSaltMacToNatAdv {CK Nonce M C : Type} [Fintype Nonce]
    {B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit} {q : ℕ}
    (hB : ∀ ck, (B ck).IsQueryBounded q) (ck : CK) :
    (nonceSaltMacToNatAdv B ck).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun qr => by cases qr <;> exact ProbOracleComp.IsQueryBounded.query _) (hB ck)

/-- Single-key `vqForgeExperiment` adversary for the random-nonce malicious-Moderator game. -/
noncomputable def randMalModVqForger {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [Inhabited R.Com]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (ck : R.CK) (saltGen : ProbComp R.Salt) (q : ℕ)
    (A : RandMalModAdversary R Nonce J E PS Ev β) :
    Unit → ProbOracleComp (forgeVqSpec (Option R.SenderId) R.Com) Unit :=
  (commitMacAt rp.commit ck).toVqForger saltGen q
    (slotMacAdv R.Salt q (nonceSaltMacToNatAdv (randMalModMacAdv rp sa A) ck))

/-- `randMalModVqForger` makes at most `q` queries to `forgeVqSpec` when `A` makes at most `q`
queries. -/
theorem isQueryBounded_randMalModVqForger {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [Inhabited R.Com]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (ck : R.CK) (saltGen : ProbComp R.Salt) {q : ℕ}
    {A : RandMalModAdversary R Nonce J E PS Ev β} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pk : Unit) :
    (randMalModVqForger rp sa ck saltGen q A pk).IsQueryBounded q :=
  (commitMacAt rp.commit ck).isQueryBounded_toVqForger saltGen q
    (isQueryBounded_slotMacAdv R.Salt q
      (isQueryBounded_nonceSaltMacToNatAdv (isQueryBounded_randMalModMacAdv rp sa hA) ck)) pk

private theorem pr_nonceSaltMac_prf_le_fresh {CK Nonce M C Salt Krp In : Type}
    [DecidableEq Nonce] [DecidableEq M] [DecidableEq C] [DecidableEq In]
    [Fintype Salt] [Nonempty Salt]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK)
    (keyGenRp : ProbComp Krp) (F : Krp → In → Salt) {enc : Nonce → In}
    (henc : Function.Injective enc)
    (B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit) :
    Pr[(nonceSaltMacGame com ckGen (SaltSource.prf keyGenRp F enc)).run B] ≤
      (PRF.prfAdvantage keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) : ℝ) +
        Pr[(nonceSaltMacGame com ckGen (SaltSource.fresh (ProbComp.uniform Salt))).run B] := by
  let red := nonceSaltMacPrfRed com ckGen enc
  let gReal : OracleGame (fun _ : In => Salt) Krp Unit Bool :=
    ⟨keyGenRp >>= fun k => pure ((), k), fun x k => pure (F k x, k), fun b _ => b⟩
  let gIdeal : OracleGame (fun _ : In => Salt) (List (In × Salt)) Unit Bool :=
    ⟨pure ((), []), memoize fun _ => ProbComp.uniform Salt, fun b _ => b⟩
  have hreal : ProbComp.eval ((nonceSaltMacGame com ckGen (SaltSource.prf keyGenRp F enc)).run B) =
      ProbComp.eval (PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) false) := by
    have hr : gReal.run (red.adv B) =
        PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) false := by
      rw [OracleGame.run_of_readOnly gReal (fun k x => pure (F k x))
        (fun _ _ => by simp [gReal, StateT.run])]
      simp only [gReal, PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, nonceSaltMacPrfDist, red,
        bind_assoc, pure_bind, bind_pure]
    rw [← hr, ← Credential.Reduction.run_game]
    refine OracleGame.eval_run_eq_of_represent _ _
      (fun st => ((st.ck, st.log, st.forged), st.saltSt)) ?_ ?_ (fun _ _ => rfl) B
    · simp only [nonceSaltMacGame, SaltSource.prf, Credential.Reduction.game, red,
        nonceSaltMacPrfRed, gReal, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
      exact PMF.bind_comm _ _ _
    · intro q st
      rw [red_oracleLaw_eq]
      cases q <;>
        simp only [OracleGame.oracleLaw, nonceSaltMacGame, SaltSource.prf, red, nonceSaltMacPrfRed,
          gReal, runState_query_bind_eq, runState_pure_eq, pure_bind, map_pure, ProbComp.eval_pure,
          PMF.pure_map, Prod.map_apply, id_eq]
  have hideal :
      ProbComp.eval ((nonceSaltMacGame com ckGen
          (SaltSource.fresh (ProbComp.uniform Salt))).run B) =
        ProbComp.eval
          (PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) true) := by
    have hi : PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) true =
        gIdeal.run (red.adv B) := by
      simp only [PRF.prfExperiment, ↓reduceIte, OracleGame.run, gIdeal, nonceSaltMacPrfDist, red,
        pure_bind, ← bind_pure_comp]
    rw [hi, ← Credential.Reduction.run_game]
    refine OracleGame.eval_run_eq_of_represent _ _
      (fun st => ((st.ck, st.log, st.forged), st.saltSt.map fun p => (enc p.1, p.2))) ?_ ?_
      (fun _ _ => rfl) B
    · simp only [nonceSaltMacGame, SaltSource.fresh, Credential.Reduction.game, red,
        nonceSaltMacPrfRed, gIdeal, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, List.map_nil]
    · intro q st
      rw [red_oracleLaw_eq]
      cases q with
      | issue n m =>
        simp only [OracleGame.oracleLaw, nonceSaltMacGame, SaltSource.fresh, red,
          nonceSaltMacPrfRed, gIdeal, memoize, lookup_map_fst_inj henc, runState_query_bind_eq,
          runState_pure_eq]
        cases st.saltSt.lookup n <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
      | verify n m c =>
        simp only [OracleGame.oracleLaw, nonceSaltMacGame, SaltSource.fresh, red,
          nonceSaltMacPrfRed, gIdeal, memoize, lookup_map_fst_inj henc, runState_query_bind_eq,
          runState_pure_eq]
        cases st.saltSt.lookup n <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
  have hadv : (PRF.prfAdvantage keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) : ℝ) =
      |Pr[PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) false] -
        Pr[PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) true]| :=
    coe_advantage _ _
  have hle := le_abs_self
    (Pr[PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) false] -
      Pr[PRF.prfExperiment keyGenRp F (nonceSaltMacPrfDist com ckGen enc B) true])
  rw [hreal, hideal, hadv]
  linarith

private theorem eval_nonceSaltMac_fresh_eq_nat {CK Nonce M C Salt : Type}
    [Fintype Nonce] [DecidableEq Nonce] [DecidableEq M] [DecidableEq C]
    (com : CK → M → Salt → C) (ckGen : ProbComp CK) (saltGen : ProbComp Salt)
    (B : CK → ProbOracleComp (NonceSaltMacSpec Nonce M C) Unit) :
    ProbComp.eval ((nonceSaltMacGame com ckGen (SaltSource.fresh saltGen)).run B) =
      ProbComp.eval ((saltMacGame com ckGen (SaltSource.fresh saltGen)).run
        (nonceSaltMacToNatAdv B)) := by
  let toNat : Nonce → ℕ := fun n => (Fintype.equivFin Nonce n).val
  have hinj : Function.Injective toNat := fun a b h =>
    (Fintype.equivFin Nonce).injective (Fin.ext h)
  let hsim : (q : NonceSaltMacQuery Nonce M C) →
      ProbOracleComp (SaltMacSpec M C) (NonceSaltMacSpec Nonce M C q) := fun q => match q with
    | .issue n m => ProbOracleComp.query (spec := SaltMacSpec M C) (.issue (toNat n) m)
    | .verify n m c => ProbOracleComp.query (spec := SaltMacSpec M C) (.verify (toNat n) m c)
  have hcomap : ProbComp.eval ((saltMacGame com ckGen (SaltSource.fresh saltGen)).run
        (nonceSaltMacToNatAdv B)) =
      ProbComp.eval (((saltMacGame com ckGen (SaltSource.fresh saltGen)).comap hsim).run B) :=
    (OracleGame.eval_run_comap _ hsim B).symm
  rw [hcomap]
  refine OracleGame.eval_run_eq_of_represent _ _
    (fun st => ⟨st.ck, st.saltSt.map fun p => (toNat p.1, p.2),
      st.log.map fun p => (toNat p.1, p.2), st.forged⟩) ?_ ?_ (fun _ _ => rfl) B
  · simp only [nonceSaltMacGame, saltMacGame, SaltSource.fresh, OracleGame.comap,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
      Prod.map_apply, id_eq, List.map_nil]
  · intro q st
    cases q with
    | issue n m =>
      simp only [OracleGame.oracleLaw, nonceSaltMacGame, saltMacGame, OracleGame.comap, hsim,
        SaltSource.fresh, memoize, ProbOracleComp.runState_query, lookup_map_fst_inj hinj]
      cases st.saltSt.lookup n <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    | verify n m c =>
      have hmem : ((toNat n, m) ∈ st.log.map fun p => (toNat p.1, p.2)) ↔ (n, m) ∈ st.log := by
        simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
        exact ⟨fun ⟨n', m', h, hn, hm⟩ => hinj hn ▸ hm ▸ h, fun h => ⟨n, m, h, rfl, rfl⟩⟩
      simp only [OracleGame.oracleLaw, nonceSaltMacGame, saltMacGame, OracleGame.comap, hsim,
        SaltSource.fresh, memoize, ProbOracleComp.runState_query, lookup_map_fst_inj hinj,
        decide_eq_decide.mpr hmem]
      cases st.saltSt.lookup n <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]

private structure RandMalModCommitInv {R : RpTypes} {Nonce J E SK Covered Ev : Type}
    (ident : Principal J E → R.SenderId)
    (rs : RandMalModSimState R Nonce J E SK Covered Ev ×
      NonceSaltMacState R.CK R.SaltSt Nonce (Option R.SenderId)) : Prop where
  issued : ∀ n, rs.1.rp.chal n ≠ none → n ∈ rs.1.rp.issuedNonces
  tagged : rs.1.rp.coll = false → ∀ p ∈ rs.2.log,
    (rs.1.rp.chal p.1).map (Option.map ident) = some p.2
  bound : rs.1.rp.coll = true ∨ rs.2.forged = true ∨ RandBoundId ident rs.1.rp

private theorem randMalModCommitInv_of_mem {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (A : RandMalModAdversary R Nonce J E PS Ev β) :
    ∀ z ∈ (((randMalModMacRed rp sa).game
      (nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts)).law A).support,
      RandMalModCommitInv sa.ident z.2 := by
  refine OracleGame.forall_mem_support_law _ (RandMalModCommitInv sa.ident) ?_ ?_ A
  · intro ps hps
    simp only [Credential.Reduction.game, randMalModMacRed, nonceSaltMacGame, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
    obtain ⟨_, ⟨_, -, _, -, rfl⟩, _, ⟨_, -, _, -, rfl⟩, rfl⟩ := hps
    exact ⟨fun _ h => absurd rfl h, (fun _ _ h => by cases h),
      Or.inr (Or.inr fun _ h => by simp [RandRpState.init] at h)⟩
  · intro q ⟨ρ, sm⟩ h z hz
    rw [red_oracleLaw_eq] at hz
    cases q with
    | challenge who =>
      simp only [randMalModMacRed, nonceSaltMacGame, runState_sample_bind_eq,
        runState_query_bind_eq, runState_pure_eq, bind_assoc, pure_bind, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨n, -, ⟨_, _⟩, -, ⟨_, _⟩, -, rfl⟩ := hz
      refine ⟨fun m hm => ?_, fun hcf p hp => ?_, ?_⟩
      · dsimp only at hm
        by_cases hmn : m = n
        · exact hmn ▸ List.mem_cons_self
        · rw [Function.update_of_ne hmn] at hm
          exact List.mem_cons_of_mem _ (h.issued m hm)
      · dsimp only at hcf ⊢
        have hcf' : ρ.rp.coll = false ∧ n ∉ ρ.rp.issuedNonces := by
          simpa [Bool.or_eq_false_iff] using hcf
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · have ht := h.tagged hcf'.1 p hp
          have hne : p.1 ≠ n := fun heq => hcf'.2 (heq ▸ h.issued p.1 (by
            intro hc; rw [hc] at ht; simp at ht))
          rwa [Function.update_of_ne hne]
      · dsimp only
        by_cases hcoll : (ρ.rp.coll || decide (n ∈ ρ.rp.issuedNonces)) = true
        · exact Or.inl hcoll
        · have hcf' : ρ.rp.coll = false ∧ n ∉ ρ.rp.issuedNonces := by
            simpa [Bool.or_eq_false_iff] using Bool.eq_false_iff.mpr hcoll
          rcases h.bound with hc | hf | hb
          · exact absurd hc (by simp [hcf'.1])
          · exact Or.inr (Or.inl hf)
          · refine Or.inr (Or.inr fun e he => ?_)
            dsimp only
            have he' := hb e he
            have hne : e.req.body.nonce ≠ n := fun heq => hcf'.2 (heq ▸ h.issued _ (by
              intro hc; rw [hc] at he'; simp at he'))
            rwa [Function.update_of_ne hne]
    | moderate _ _ _ _ =>
      simp only [randMalModMacRed, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz
        subst hz; exact ⟨h.issued, h.tagged, h.bound⟩
      | true =>
        simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
        exact ⟨h.issued, h.tagged, h.bound⟩
    | forge _ =>
      simp only [randMalModMacRed, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; exact ⟨h.issued, h.tagged, h.bound⟩
    | authn _ _ =>
      simp only [randMalModMacRed, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; exact ⟨h.issued, h.tagged, h.bound⟩
    | post who req ev =>
      dsimp only [randMalModMacRed] at hz
      split_ifs at hz
      · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz
        subst hz; exact h
      · cases hbc : req.body.com with
        | none =>
          simp only [hbc, runState_pure_eq, map_pure, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact h
        | some c =>
          simp only [hbc, nonceSaltMacGame, runState_query_bind_eq, bind_assoc, pure_bind,
            map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨⟨r, ss'⟩, -, hz⟩ := hz
          dsimp only at hz
          by_cases hceq : rp.commit.com sm.ck (who.map sa.ident) r = c
          · simp only [hceq, decide_true, ↓reduceIte, Bool.true_and, runState_sample_bind_eq,
              map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
            obtain ⟨⟨ok1, _⟩, -, ⟨ok2, _⟩, -, ⟨ok3, _⟩, -, hz⟩ := hz
            dsimp only at hz
            split_ifs at hz
            · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hz
              subst hz
              refine ⟨h.issued, h.tagged, ?_⟩
              dsimp only
              by_cases hc : ρ.rp.coll = true
              · exact Or.inl hc
              · have hcf : ρ.rp.coll = false := Bool.eq_false_iff.mpr hc
                by_cases hmem : (req.body.nonce, who.map sa.ident) ∈ sm.log
                · rcases h.bound with hct | hf | hb
                  · exact Or.inl hct
                  · exact Or.inr (Or.inl (by dsimp only at hf; simp [hf]))
                  · refine Or.inr (Or.inr fun e he => ?_)
                    rcases List.mem_cons.mp he with rfl | he
                    · exact h.tagged hcf _ hmem
                    · exact hb e he
                · exact Or.inr (Or.inl (by simp [hmem]))
            · simp only [runState_pure_eq, map_pure, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hz
              subst hz
              exact ⟨h.issued, h.tagged, h.bound.imp_right fun h' =>
                h'.imp_left fun hf => by dsimp only at hf; simp [hf]⟩
          · simp only [hceq, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
              Bool.or_false, runState_pure_eq, map_pure, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            subst hz; exact ⟨h.issued, h.tagged, h.bound⟩

private theorem randMalMod_law_eq_mac {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (A : RandMalModAdversary R Nonce J E PS Ev β) :
    ((((randMalModMacRed rp sa).game
      (nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts)).law A).map
      fun z => (z.1, (⟨z.2.2.ck, z.2.2.saltSt, z.2.1.rp, z.2.1.auth, z.2.1.senderAuth⟩ :
        RandMalModState R Nonce J E SK Covered Ev))) =
      (randMalModGame rp sa fun _ _ => false).law A := by
  let rep : RandMalModSimState R Nonce J E SK Covered Ev ×
      NonceSaltMacState R.CK R.SaltSt Nonce (Option R.SenderId) →
      RandMalModState R Nonce J E SK Covered Ev :=
    fun ⟨ρ, sm⟩ => ⟨sm.ck, sm.saltSt, ρ.rp, ρ.auth, ρ.senderAuth⟩
  refine OracleGame.law_map_of_represent _ _ rep ?_ ?_ A
  · simp only [Credential.Reduction.game, randMalModMacRed, nonceSaltMacGame, randMalModGame,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, Prod.map_apply, id_eq, rep]
    refine congrArg _ (funext fun ck => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ak => ?_)
    exact PMF.bind_comm _ _ _
  · intro q ⟨ρ, sm⟩
    rw [red_oracleLaw_eq]
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, randMalModMacRed, nonceSaltMacGame, randMalModGame,
        randMalModOracle, randComputeCom, hmode, runState_sample_bind_eq, runState_query_bind_eq,
        runState_pure_eq, bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep]
    | moderate _ _ _ _ =>
      simp only [OracleGame.oracleLaw, randMalModMacRed, randMalModGame, randMalModOracle,
        runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind, rep]
      refine congrArg _ (funext fun ⟨ok, _⟩ => ?_)
      cases ok <;>
        simp only [Bool.false_eq_true, ↓reduceIte, runState_sample_bind_eq, runState_pure_eq,
          map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          Prod.map_apply, id_eq]
    | forge _ =>
      simp only [OracleGame.oracleLaw, randMalModMacRed, randMalModGame, randMalModOracle,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep]
    | authn _ _ =>
      simp only [OracleGame.oracleLaw, randMalModMacRed, randMalModGame, randMalModOracle,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep]
    | post who req ev =>
      simp only [OracleGame.oracleLaw, randMalModMacRed, randMalModGame, randMalModOracle]
      by_cases hguard : randPostEarlyReject rp sa.ident ρ.rp who req = true
      · simp only [hguard, ↓reduceIte, runState_pure_eq, map_pure, ProbComp.eval_pure,
          PMF.pure_map, Prod.map_apply, id_eq, rep]
      · simp only [rep, hguard, Bool.false_eq_true, ↓reduceIte]
        have hcomSome : req.body.com.isSome = true := by
          by_contra hnone
          have hn : req.body.com.isNone = true := by
            cases hbc : req.body.com with
            | none => rfl
            | some _ => simp [hbc] at hnone
          exact hguard (by simp [randPostEarlyReject, hmode, hn])
        cases hbc : req.body.com with
        | none => simp [hbc] at hcomSome
        | some c =>
          simp only [nonceSaltMacGame, randComputeCom, hmode, runState_query_bind_eq,
            bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind, Option.some.injEq]
          refine congrArg _ (funext fun ⟨r, ss'⟩ => ?_)
          dsimp only
          by_cases hceq : c = rp.commit.com sm.ck (who.map sa.ident) r
          · have hceq' : rp.commit.com sm.ck (who.map sa.ident) r = c := hceq.symm
            simp only [hceq', decide_true, ↓reduceIte, runState_sample_bind_eq, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok1, _⟩ => congrArg _ (funext fun ⟨ok2, _⟩ =>
              congrArg _ (funext fun ⟨ok3, _⟩ => ?_)))
            dsimp only
            split_ifs <;>
              simp only [runState_pure_eq, map_pure, ProbComp.eval_pure, PMF.pure_map,
                Prod.map_apply, id_eq]
          · have hceq' : rp.commit.com sm.ck (who.map sa.ident) r ≠ c := Ne.symm hceq
            simp only [hceq, hceq', decide_false, Bool.false_eq_true, ↓reduceIte, runState_pure_eq,
              map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]

private theorem pr_randMalMod_coll_le {R : RpTypes} {Nonce J E SK PS Covered Ev β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]
    (rp : RandRpConfig R Nonce) (sa : RandSenderAuth R Nonce J E SK PS Covered Ev) {q : ℕ}
    (A : RandMalModAdversary R Nonce J E PS Ev β) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Pr[(randMalModGame rp sa fun _ st => st.rp.coll).run A] ≤
      ((q * (q - 1) : ℕ) : ℝ) / ((2 * Fintype.card Nonce : ℕ) : ℝ) := by
  have hstep : ∀ (qry : RandMalModQuery R Nonce J E Ev)
      (st : RandMalModState R Nonce J E SK Covered Ev),
      (∀ z ∈ (ProbComp.eval ((randMalModOracle rp sa qry).run st)).support,
        z.2.rp.issuedNonces.length ≤ st.rp.issuedNonces.length + 1) ∧
      (st.rp.coll = false →
        ((ProbComp.eval ((randMalModOracle rp sa qry).run st)).map fun z => z.2.rp.coll) true ≤
          (st.rp.issuedNonces.length : ENNReal) / (Fintype.card Nonce : ENNReal)) := by
    intro qry st
    have hzero_of_false : ∀ {α : Type}
        (p : PMF (α × RandMalModState R Nonce J E SK Covered Ev)),
        (∀ z ∈ p.support, z.2.rp.coll = false) →
        (p.map fun z => z.2.rp.coll) true ≤
          (st.rp.issuedNonces.length : ENNReal) / (Fintype.card Nonce : ENNReal) := by
      intro α p hfalse
      have h0 : (p.map fun z => z.2.rp.coll) true = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro z
        by_cases hz : z ∈ p.support
        · simp [hfalse z hz]
        · simp [(PMF.apply_eq_zero_iff _ z).mpr hz]
      rw [h0]; exact zero_le
    cases qry with
    | challenge who =>
      refine ⟨fun z hz => ?_, fun hcf => ?_⟩
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, _, -, _, -, rfl⟩ := hz; simp
      · simp only [StateT.run, randMalModOracle, hcf, Bool.false_or, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
        exact eval_uniform_mem_le st.rp.issuedNonces
    | moderate n c? sc pb =>
      refine ⟨fun z hz => ?_, fun hcf => hzero_of_false _ fun z hz => ?_⟩
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hz
        obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; dsimp only; omega
        | true =>
          simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz; dsimp only; omega
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hz
        obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact hcf
        | true =>
          simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz; exact hcf
    | forge _ =>
      refine ⟨fun z hz => ?_, fun hcf => hzero_of_false _ fun z hz => ?_⟩
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; dsimp only; omega
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; exact hcf
    | authn _ _ =>
      refine ⟨fun z hz => ?_, fun hcf => hzero_of_false _ fun z hz => ?_⟩
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; dsimp only; omega
      · simp only [StateT.run, randMalModOracle, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz; exact hcf
    | post who req ev =>
      refine ⟨fun z hz => ?_, fun hcf => hzero_of_false _ fun z hz => ?_⟩
      · simp only [StateT.run, randMalModOracle] at hz
        split_ifs at hz
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only; omega
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨_, -, hz⟩ := hz
          split_ifs at hz
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
            obtain ⟨_, -, _, -, _, -, hz⟩ := hz
            split_ifs at hz <;>
            · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only; omega
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only; omega
      · simp only [StateT.run, randMalModOracle] at hz
        split_ifs at hz
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hcf
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨_, -, hz⟩ := hz
          split_ifs at hz
          · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
            obtain ⟨_, -, _, -, _, -, hz⟩ := hz
            split_ifs at hz <;>
            · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hcf
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact hcf
  have hmass : ProbComp.eval ((randMalModGame rp sa fun _ st => st.rp.coll).run A) true ≤
      ((q * (q - 1) : ℕ) : ENNReal) / ((2 * Fintype.card Nonce : ℕ) : ENNReal) := by
    simp only [OracleGame.run, randMalModGame, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_apply]
    calc _ ≤ ∑' ck, (ProbComp.eval rp.commit.keyGen) ck *
            (∑' ak, (ProbComp.eval rp.msch.keyGen) ak *
              (∑' sk, (ProbComp.eval sa.scheme.keyGen) sk *
                (∑' ss, (ProbComp.eval rp.salts.init) ss *
                  (((q * (q - 1) : ℕ) : ENNReal) / ((2 * Fintype.card Nonce : ℕ) : ENNReal))))) :=
          tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun ak => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left
                (tsum_le_tsum fun ss => mul_le_mul_of_nonneg_left
                  (by
                    simpa only [PMF.map, Function.comp_def, PMF.bind_apply] using
                      eval_bad_le_birthday (Fintype.card Nonce) (randMalModOracle rp sa)
                        (fun st => st.rp.coll) (fun st => st.rp.issuedNonces.length) hstep
                        (hA (ck, ak.1, ak.2 (), sk.1)) rfl rfl) zero_le) zero_le) zero_le) zero_le
      _ = ((q * (q - 1) : ℕ) : ENNReal) / ((2 * Fintype.card Nonce : ℕ) : ENNReal) := by
          simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hpos : (2 * Fintype.card Nonce : ℕ) ≠ 0 := by
    have := Fintype.card_pos (α := Nonce); omega
  have hne : (((q * (q - 1) : ℕ) : ENNReal) / ((2 * Fintype.card Nonce : ℕ) : ENNReal)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hpos)
  have hto := ENNReal.toReal_mono hne hmass
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hto
  exact hto

/-- **Random-nonce malicious-Moderator binding in `Mode.commit` (PRF-derived salts + birthday
term).** For any `q`-query malicious Moderator `A` holding the shared key `k`, breaks `RandBound`
with probability at most `PRF.prfAdvantage + q * vqForgeExperiment + q * (q - 1) / (2 * |Nonce|)`.
-/
theorem malMod_binding_commit_randNonce_le {R : RpTypes} {Nonce J E SK PS Covered Ev In β : Type}
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]
    [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [Inhabited R.Com]
    [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    [DecidableEq In] [Fintype R.Salt] [Nonempty R.Salt]
    (rp : RandRpConfig { R with CK := Unit } Nonce)
    (sa : RandSenderAuth { R with CK := Unit } Nonce J E SK PS Covered Ev)
    (keyGenRp : ProbComp R.SaltSt) (F : R.SaltSt → In → R.Salt)
    {enc : Nonce → In} (henc : Function.Injective enc)
    (hmode : rp.mode = .commit) (hsalts : rp.salts = SaltSource.prf keyGenRp F enc)
    (hid : Function.Injective sa.ident) {q : ℕ}
    (A : RandMalModAdversary { R with CK := Unit } Nonce J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    Pr[randMalModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp F
        (nonceSaltMacPrfDist rp.commit.com rp.commit.keyGen enc
          (randMalModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform R.Salt)
        (Signer.ofSign (commitMacAt rp.commit ()).tag)
        (fun () => (commitMacAt rp.commit ()).verify)
        (randMalModVqForger rp sa () (ProbComp.uniform R.Salt) q A)] +
      ((q * (q - 1) : ℕ) : ℝ) / ((2 * Fintype.card Nonce : ℕ) : ℝ) := by
  let G := (randMalModMacRed (β := β) rp sa).game
    (nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts)
  have hlaw := randMalMod_law_eq_mac rp sa hmode A
  have hsplit : Pr[randMalModBindingExp rp sa A] ≤
      Pr[(nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts).run
        (randMalModMacAdv rp sa A)] +
      Pr[(randMalModGame rp sa fun _ st => st.rp.coll).run A] := by
    have hlaw_f (f : β → RandMalModState { R with CK := Unit } Nonce J E SK Covered Ev → Bool) :
        (randMalModGame rp sa f).law A = (randMalModGame rp sa fun _ _ => false).law A := rfl
    have h1 : ProbComp.eval (randMalModBindingExp rp sa A) true =
        ((G.law A).map fun z => decide (¬ RandBound z.2.1.rp)) true := by
      rw [randMalModBindingExp, OracleGame.eval_run, hlaw_f, ← hlaw, PMF.map_comp]
      rfl
    have h2 : ProbComp.eval ((nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts).run
          (randMalModMacAdv rp sa A)) true =
        ((G.law A).map fun z => z.2.2.forged) true := by
      rw [randMalModMacAdv, ← Credential.Reduction.run_game, OracleGame.eval_run]
      rfl
    have h3 : ProbComp.eval ((randMalModGame rp sa fun _ st => st.rp.coll).run A) true =
        ((G.law A).map fun z => z.2.1.rp.coll) true := by
      rw [OracleGame.eval_run, hlaw_f, ← hlaw, PMF.map_comp]
      rfl
    have hmass : ProbComp.eval (randMalModBindingExp rp sa A) true ≤
        ProbComp.eval ((nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts).run
          (randMalModMacAdv rp sa A)) true +
        ProbComp.eval ((randMalModGame rp sa fun _ st => st.rp.coll).run A) true := by
      rw [h1, h2, h3]
      simp only [PMF.map_apply,
        ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine tsum_le_tsum fun z => ?_
      by_cases hz : z ∈ (G.law A).support
      · have hinv := randMalModCommitInv_of_mem rp sa A z hz
        by_cases hw : ¬ RandBound z.2.1.rp
        · rcases hinv.bound with hc | hf | hb
          · simp [hw, hc]
          · simp [hw, hf]
          · exact absurd (hb.bound hid) hw
        · simp [hw]
      · rw [(PMF.apply_eq_zero_iff _ z).mpr hz]; simp
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top),
        ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top)⟩) hmass
    simpa [ENNReal.toReal_add (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top))
      (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top))] using hto
  have hcoll := pr_randMalMod_coll_le rp sa A hA
  have hmac : Pr[(nonceSaltMacGame rp.commit.com rp.commit.keyGen rp.salts).run
        (randMalModMacAdv rp sa A)] ≤
      (PRF.prfAdvantage keyGenRp F
        (nonceSaltMacPrfDist rp.commit.com rp.commit.keyGen enc
          (randMalModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform R.Salt)
        (Signer.ofSign (commitMacAt rp.commit ()).tag)
        (fun () => (commitMacAt rp.commit ()).verify)
        (randMalModVqForger rp sa () (ProbComp.uniform R.Salt) q A)] := by
    rw [hsalts]
    refine (pr_nonceSaltMac_prf_le_fresh rp.commit.com rp.commit.keyGen keyGenRp F henc _).trans
      (add_le_add le_rfl ?_)
    have hkg : ProbComp.eval ((nonceSaltMacGame rp.commit.com rp.commit.keyGen
        (SaltSource.fresh (ProbComp.uniform R.Salt))).run (randMalModMacAdv rp sa A)) =
        ProbComp.eval ((nonceSaltMacGame rp.commit.com (pure ())
          (SaltSource.fresh (ProbComp.uniform R.Salt))).run (randMalModMacAdv rp sa A)) := by
      simp only [OracleGame.run, nonceSaltMacGame, bind_assoc, pure_bind, ProbComp.eval_bind]
      have hunit : ∀ (p : PMF Unit) (f : Unit → PMF Bool), p.bind f = f () := fun p f => by
        rw [show f = fun _ => f () from funext fun ⟨⟩ => rfl, PMF.bind_const]
      exact hunit _ _
    rw [hkg, eval_nonceSaltMac_fresh_eq_nat]
    exact pr_saltMac_fresh_le_vqForge rp.commit () (ProbComp.uniform R.Salt)
      (nonceSaltMacToNatAdv (randMalModMacAdv rp sa A))
      (isQueryBounded_nonceSaltMacToNatAdv (isQueryBounded_randMalModMacAdv rp sa hA) ())
  linarith

/-- **Malicious-Moderator binding for the 32-octet SHA-256 `draftOptHashCommitment32` with random
32-octet nonces (`+ q * (q - 1) / 2 ^ 257`).** -/
theorem malMod_binding_commit_draft32_randNonce
    {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (sha256 : OctetString → SenderCommitment)
    (keyGenRp : ProbComp Krp) (hmacSha256 : Krp → OctetString → SenderSalt)
    (rp : RandRpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce)
    (sa : RandSenderAuth ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHashCommitment32 (pure ()) (fun _ => sha256)
      (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp hmacSha256 fun n => (senderSaltInput32 n).toList)
    (hid : Function.Injective sa.ident) {q : ℕ}
    (A : RandMalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHashCommitment32 (pure ()) (fun _ => sha256) (ProbComp.uniform SenderSalt)
    let encSalt : SenderNonce → OctetString := fun n => (senderSaltInput32 n).toList
    Pr[randMalModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp hmacSha256
        (nonceSaltMacPrfDist H.com H.keyGen encSalt (randMalModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (commitMacAt H ()).tag)
        (fun () => (commitMacAt H ()).verify)
        (randMalModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)] +
      ((q * (q - 1) : ℕ) : ℝ) / (2 ^ 257 : ℝ) := by
  dsimp only
  have henc : Function.Injective fun n : SenderNonce => (senderSaltInput32 n).toList :=
    fun _ _ h => senderSaltInput32_injective (List.ofFn_injective h)
  have h := malMod_binding_commit_randNonce_le
    (R := ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment, AuthKey, AuthPub, Tag⟩)
    rp sa keyGenRp hmacSha256 henc hmode hsalts hid A hA
  rw [two_mul_card_senderNonce, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [hcom] using h

/-- **Malicious-Moderator binding for the 32-octet HMAC-SHA-256 `draftOptHmacCommitment32` with
random 32-octet nonces (`+ q * (q - 1) / 2 ^ 257`).** -/
theorem malMod_binding_commit_hmac32_randNonce
    {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    (rp : RandRpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce)
    (sa : RandSenderAuth ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp saltHmac fun n => (senderSaltInput32 n).toList)
    (hid : Function.Injective sa.ident) {q : ℕ}
    (A : RandMalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt)
    let encSalt : SenderNonce → OctetString := fun n => (senderSaltInput32 n).toList
    Pr[randMalModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp saltHmac
        (nonceSaltMacPrfDist H.com H.keyGen encSalt (randMalModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (commitMacAt H ()).tag)
        (fun () => (commitMacAt H ()).verify)
        (randMalModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)] +
      ((q * (q - 1) : ℕ) : ℝ) / (2 ^ 257 : ℝ) := by
  dsimp only
  have henc : Function.Injective fun n : SenderNonce => (senderSaltInput32 n).toList :=
    fun _ _ h => senderSaltInput32_injective (List.ofFn_injective h)
  have h := malMod_binding_commit_randNonce_le
    (R := ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment, AuthKey, AuthPub, Tag⟩)
    rp sa keyGenRp saltHmac henc hmode hsalts hid A hA
  rw [two_mul_card_senderNonce, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [hcom] using h

/-- **Malicious-Moderator binding for `draftOptHmacCommitment32` with random 32-octet nonces,
reduced directly to raw `OctetString` HMAC-SHA-256 `vqForgeExperiment`
(`+ q * (q - 1) / 2 ^ 257`).** -/
theorem malMod_binding_commit_hmac32_raw_randNonce
    {Hdr Krp AuthKey AuthPub Tag J E SK PS Covered Ev β : Type}
    [DecidableEq Tag] [DecidableEq J] [DecidableEq E] [DecidableEq Covered] [DecidableEq Ev]
    (keyGenRp : ProbComp Krp) (saltHmac : Krp → OctetString → SenderSalt)
    (commitHmac : SenderSalt → OctetString → SenderCommitment)
    (rp : RandRpConfig ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce)
    (sa : RandSenderAuth ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E SK PS Covered Ev)
    (hmode : rp.mode = .commit)
    (hcom : rp.commit = draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt))
    (hsalts : rp.salts = SaltSource.prf keyGenRp saltHmac fun n => (senderSaltInput32 n).toList)
    (hid : Function.Injective sa.ident) {q : ℕ}
    (A : RandMalModAdversary ⟨AuthSenderId, Hdr, Unit, SenderSalt, Krp, SenderCommitment,
      AuthKey, AuthPub, Tag⟩ SenderNonce J E PS Ev β)
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let H := draftOptHmacCommitment32 commitHmac (ProbComp.uniform SenderSalt)
    let encSalt : SenderNonce → OctetString := fun n => (senderSaltInput32 n).toList
    let encCom : Option AuthSenderId → OctetString :=
      fun w => senderHmacCommitInput (encodeOptSenderId w).val
    Pr[randMalModBindingExp rp sa A] ≤
      (PRF.prfAdvantage keyGenRp saltHmac
        (nonceSaltMacPrfDist H.com H.keyGen encSalt (randMalModMacAdv rp sa A)) : ℝ) +
      (q : ℝ) * Pr[vqForgeExperiment (((), ·) <$> ProbComp.uniform SenderSalt)
        (Signer.ofSign (Deploy.Mac.ofDet commitHmac).tag)
        (fun () => (Deploy.Mac.ofDet commitHmac).verify)
        (vqForgerComap encCom (randMalModVqForger rp sa () (ProbComp.uniform SenderSalt) q A))] +
      ((q * (q - 1) : ℕ) : ℝ) / (2 ^ 257 : ℝ) := by
  dsimp only
  have h := malMod_binding_commit_hmac32_randNonce keyGenRp saltHmac commitHmac rp sa hmode hcom
    hsalts hid A hA
  dsimp only at h
  have hraw := pr_vqForge_ofDet_comap_eq (ProbComp.uniform SenderSalt) commitHmac
    senderHmacCommitInput_opt_injective
    (randMalModVqForger rp sa () (ProbComp.uniform SenderSalt) q A)
  exact h.trans_eq (by rw [← hraw]; rfl)

end RandNonceMalMod

end MoleSpec.RequestBinding.Sender
