module

public import MoleSpec.Composed.Privacy
public import MoleSpec.Credential.Attacks

/-!
# The composed protocol: toy Endorsement scheme and privacy witnesses

This module defines the salted, proof-free `toyIhat` / `toyIhatPriv` Endorsement witness (drawing
each token's `NfKey` uniformly from `(Bool × Fin 65536) → Bool`, giving `ihatSimAdv = 0` for every
`Endorsement.Schedule`) and the two 16-bit end-to-end privacy witnesses:

* `privIhat` / `privAct` (`Credential.Witness.privPrims 16`, `IssueReq = Unit`): `e2ePrivAdv = 0`
  under `rule ≠ .individual` (including concrete `P_GRANT`, `P_CROSS`, and `P_MULTI` challenges),
  while under `PairRule.individual`, `e2ePrivAdv = 1` (for `s = 0` and any `s ≤ c.val`). Because
  `privBind` has `IssueReq = Unit`, `withReqs` is a no-op on this witness.
* `dynPrivIhat` / `dynPrivAct` (`Com = Opn = Bool`, `com _ _ o = o`, `openGen =
  ProbComp.uniform Bool`, injective `dynPrivBind`): keeps `actSimAdv = 0` and `ihatSimAdv = 0`
  while making `withReqs` genuinely nontrivial (`dynPriv_withReqs_nontrivial`), and exercises
  `e2e_P_CROSS_dynamic` on `dynIssueBatchAdv` calling `issueBatch` on two honest Clients.

Note that `toyIhat` uses a trivial always-accepting signature and redemption verifier; it is a
correctness, inhabitation, and privacy witness only, not an unforgeable or non-malleable scheme.
-/

@[expose] public section

namespace MoleSpec.Composed.Witness

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### Toy salted, proof-free `IhatPrivScheme` with a true random-function nullifier table -/

/-- Carrier types for the toy Endorsement scheme, parameterized by the challenge type `Chal`.
Each token's nullifier key is a full function table `Bool × Fin 65536 → Bool`, so nullifier
derivation is an exact random function on `Endorsement.Domain`. -/
abbrev toyIhatCarriers (Chal : Type) : IhatCarriers where
  PK := Bool
  SK := Unit
  Context := Bool
  Challenge := Chal
  NfKey := Bool × Fin 65536 → Bool
  Nullifier := Bool
  Com := Unit
  Opening := Unit
  Target := Unit
  Sig := Bool × Unit
  IssueProof := Unit
  RedeemProof := Unit

/-- Constant (perfectly hiding) commitment for `toyIhatCarriers`. -/
def toyCom (Chal : Type) :
    BlindCom (IhatComMsg (toyIhatCarriers Chal).NfKey Bool) Unit Unit :=
  ⟨pure (), fun _ _ => ()⟩

/-- Trivial salted signature (uniform `Bool` public key, uniform `Bool` salt, always-accepting
verifier). Correctness/inhabitation witness only; not EUF-CMA-secure. -/
noncomputable def toySig : Signature.Scheme Bool Unit Unit (Bool × Unit) :=
  ⟨(fun b => (b, ())) <$> ProbComp.uniform Bool,
   fun _ _ => do
     let salt ← ProbComp.uniform Bool
     return (salt, ()),
   fun _ _ _ => true⟩

/-- Key-dependent nullifier derivation reading the function table on valid 16-bit show indices. -/
def toyDeriveNf (k : Bool × Fin 65536 → Bool) (c : Bool) (i : ℕ) : Bool :=
  if h : i < 65536 then k (c, ⟨i, h⟩) else false

/-- `IhatConfig` for the toy Endorsement scheme. -/
noncomputable def toyIhatConfig (Chal : Type) : IhatConfig (toyIhatCarriers Chal) where
  nfKeyGen := ProbComp.uniform (Bool × Fin 65536 → Bool)
  deriveNf := toyDeriveNf
  proofFreeIssue := true
  mint := ⟨toyCom Chal, fun _ _ => (), toySig,
    ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩⟩
  redeemSys := ⟨IhatRedeemRel (C := toyIhatCarriers Chal) none none toyDeriveNf (toyCom Chal)
    (fun _ _ => ()) toySig, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩
  issueRel_iff _ _ := by simp [IhatIssueRel]
  redeemRel_iff _ _ := Iff.rfl

/-- The toy salted, proof-free `IhatScheme`. -/
noncomputable def toyIhat (Chal : Type) : Endorsement.IhatScheme (toyIhatCarriers Chal) where
  cfg := toyIhatConfig Chal
  proofFree := rfl
  emptyProof := inferInstanceAs (Subsingleton Unit)
  acceptIssue _ _ := rfl
  Salt := Bool
  Body := Unit
  pack := Equiv.refl _
  saltGen := ProbComp.uniform Bool
  saltUniform := ⟨inferInstance, inferInstance, by simp, rfl⟩
  signBody _ _ _ := pure ()
  verifyBody _ _ _ _ := true
  sign_eq _ _ := by simp [toyIhatConfig, toySig]
  verify_eq _ _ _ _ := rfl

/-- The toy `IhatPrivScheme` with uniform random-function-table keys. -/
noncomputable def toyIhatPriv (Chal : Type) :
    Endorsement.IhatPrivScheme (toyIhatCarriers Chal) where
  toIhatScheme := toyIhat Chal
  uniformKeys := rfl
  dummy := ⟨fun _ => false, false⟩

/-- On `toyIhatPriv`, `deriveAt` is direct function-table evaluation. -/
theorem deriveAt_toyIhat (Chal : Type) (k : Bool × Fin 65536 → Bool)
    (x : Endorsement.Domain (toyIhatCarriers Chal)) :
    Endorsement.deriveAt (toyIhat Chal) k x = k x := by
  simp [Endorsement.deriveAt, toyIhat, toyIhatConfig, toyDeriveNf, x.2.isLt]

/-- **Perfect Endorsement simulation on `toyIhatPriv`.** For every schedule, malicious Anchor
algorithm, side `b`, and observer `D`, `game0` and `game3` have identical outcome distributions,
so `simGap = 0`. -/
theorem toyIhatPriv_simGap_eq_zero {Chal M Req σ : Type} {u v : ℕ}
    {H : Endorsement.Binding (toyIhatCarriers Chal) M Req}
    (P : Endorsement.Schedule (toyIhatPriv Chal).toIhatScheme H u v) (A : Endorsement.Issuers P σ)
    (b : Bool) (D : Endorsement.View (toyIhatCarriers Chal) v σ → Experiment) :
    Endorsement.simGap (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D) = 0 := by
  have h02 : ProbComp.eval (Endorsement.game0 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D)) =
      ProbComp.eval (Endorsement.game2 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D)) := by
    simp only [Endorsement.game0, Endorsement.realView, Endorsement.viewProgram,
      Endorsement.Plan.viewProgram, Endorsement.game2, Endorsement.afterHiding,
      Endorsement.afterProofs, Endorsement.simView, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, bind_assoc, ProbComp.eval_bind,
      (toyIhatPriv Chal).eval_replicateFin_nfKeyGen]
    refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
    have hblind : P.toPlan.blind k r = fun _ => () := rfl
    have hdummy : (fun i => (toyIhatPriv Chal).cfg.mint.com.eval (toyIhatPriv Chal).dummy (r i)) =
        fun _ => () := rfl
    rw [hblind, hdummy]
    refine congrArg _ (funext fun z => ?_)
    cases z.2 with
    | none => simp [ProbOracleComp.run_pure]
    | some s =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def, Endorsement.Schedule.direct, id_eq]
      rfl
  have h23 : ProbComp.eval (Endorsement.game2 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D)) =
      ProbComp.eval (Endorsement.game3 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D)) := by
    simp only [Endorsement.game2, Endorsement.game3, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin u) (Bool × Fin 65536) Bool),
      ← PMF.uniformOfFintype_pi_map_comp_embedding (P.direct b).query,
      PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun f => ?_)
    have hout : Endorsement.outputs (Endorsement.deriveAt (toyIhatPriv Chal).toIhatScheme)
        (P.direct b).query (Equiv.curry (Fin u) (Bool × Fin 65536) Bool f) =
        fun i => f ((P.direct b).query i) := by
      funext i
      simp [Endorsement.outputs, toyIhatPriv, deriveAt_toyIhat]
    simp only [Function.comp_apply, hout]
  simp only [Endorsement.simGap, Experiment.advantage, h02, h23, Game.advantage_self]

/-- `toyIhatPriv` has `ihatSimAdv = 0` for every schedule and every observer. -/
theorem toyIhatPriv_simAdv_eq_zero {Chal M Req σ : Type} {u v : ℕ}
    {H : Endorsement.Binding (toyIhatCarriers Chal) M Req}
    (P : Endorsement.Schedule (toyIhatPriv Chal).toIhatScheme H u v) (A : Endorsement.Issuers P σ)
    (D : Endorsement.View (toyIhatCarriers Chal) v σ → Experiment) :
    Endorsement.ihatSimAdv (toyIhatPriv Chal) P A D = 0 := by
  change max _ _ = 0
  rw [toyIhatPriv_simGap_eq_zero, toyIhatPriv_simGap_eq_zero, max_self]

/-- Two-Anchor policy with distinct keys `false` and `true` and `presentationLimit = 2`. -/
def distinctAnchorPolicy : EndorsementPolicy Bool Bool :=
  ⟨TokenType.voleIhat, false, 2, [⟨false, ""⟩, ⟨true, ""⟩]⟩

/-- `distinctAnchorPolicy` is well formed. -/
theorem distinctAnchorPolicy_wf : distinctAnchorPolicy.WellFormed :=
  ⟨by decide, by decide, by simp [distinctAnchorPolicy],
   by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩

/-! ### Perfect-privacy 16-bit witness and `PairRule` sharpness -/

/-- The perfectly simulatable Endorsement witness (`ihatSimAdv = 0`). -/
noncomputable abbrev privIhat : Endorsement.IhatPrivScheme (toyIhatCarriers Unit) :=
  toyIhatPriv Unit

/-- Carrier types of the 16-bit privacy-witness Credential scheme. -/
abbrev privActTypes : Credential.ActTypes :=
  Credential.voleActTypes Credential.Witness.privTypes

/-- The perfectly simulatable 16-bit `voleAct` witness (`actSimAdv = 0`, `IssueReq = Unit`). -/
noncomputable abbrev privAct : Credential.ActPrivScheme 16 privActTypes :=
  Credential.voleAct 16 .full (Credential.Witness.privPrims 16)

/-- Origin-separating binding for `privIhat`/`privAct` (`Fin 2` Moderators, `Unit` request, so
`withReqs` is a no-op here; see `dynPrivBind` below for a nontrivial `IssueReq = Bool` witness). -/
def privBind : Endorsement.Binding (toyIhatCarriers Unit) (Fin 2) Unit where
  red m := decide (m = 1)
  digest _ _ := ()

/-- Concrete Anchor-hiding `P_GRANT` schedule: two grants from distinct Anchors (`false` and
`true`), one redemption at Moderator `0` under `distinctAnchorPolicy`. -/
def grantSchedule : Endorsement.Schedule privIhat.toIhatScheme privBind 2 1 where
  pk j := decide (j = 1)
  epoch _ := false
  policy _ := distinctAnchorPolicy
  intent _ := (0, ())
  slot b _ := if b then 1 else 0
  issuer b _ := ⟨if b then 1 else 0, by
    cases b <;> simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩
  index _ _ := 0
  valid _ := distinctAnchorPolicy_wf
  showCap _ := rfl
  anchorCap _ := rfl
  member b _ := by cases b <;> rfl
  sameEpoch _ _ := rfl
  inRange _ _ := Nat.zero_lt_two
  fresh _ i j _ := Subsingleton.elim i j

/-- Concrete cross-Moderator `P_CROSS` challenge: two distinct Moderators `0` and `1`, reusing
grant `0` on side `false` versus distinct grants `0, 1` on side `true`, with equal show index `0`
on both sides. -/
def crossChallenge : Endorsement.CrossChallenge privIhat privBind 2 where
  plan :=
    { pk := fun _ => false
      epoch := fun _ => false
      policy := fun _ => distinctAnchorPolicy
      intent := fun i => (i, ())
      slot := fun b i => if b then i else 0
      issuer := fun _ _ => ⟨0, by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩
      index := fun _ _ => 0
      valid := fun _ => distinctAnchorPolicy_wf
      showCap := fun _ => rfl
      anchorCap := fun _ => rfl
      member := fun _ _ => rfl
      sameEpoch := fun _ _ => rfl
      inRange := fun _ _ => Nat.zero_lt_two
      fresh := fun b i j h => by
        fin_cases i <;> fin_cases j <;> simp [privBind] at h ⊢ }
  distinct := by decide
  same := rfl
  different := by decide

/-- Concrete multishow `P_MULTI` challenge: two redemptions at the same Moderator `0`, showing
grant `0` at indices `0, 1` on side `false` versus distinct grants `0, 1` at index `0` on side
`true`. -/
def multiChallenge : Endorsement.MultiChallenge privIhat privBind 2 2 where
  plan :=
    { pk := fun _ => false
      epoch := fun _ => false
      policy := fun _ => distinctAnchorPolicy
      intent := fun _ => (0, ())
      slot := fun b i => if b then i else 0
      issuer := fun _ _ => ⟨0, by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩
      index := fun b i => if b then 0 else Fin.castLE (by decide) i
      valid := fun _ => distinctAnchorPolicy_wf
      showCap := fun _ => rfl
      anchorCap := fun _ => rfl
      member := fun _ _ => rfl
      sameEpoch := fun _ _ => rfl
      inRange := fun b i => by cases b <;> [exact i.isLt; exact Nat.zero_lt_two]
      fresh := fun b i j h => by
        cases b <;> fin_cases i <;> fin_cases j <;> simp at h ⊢ }
  multiple := le_rfl
  sameModerator _ _ := rfl
  sameGrant _ _ := rfl
  different _ _ h := h

/-- On `(privIhat, privAct)`, end-to-end unlinkability holds with advantage **zero** for every
schedule, every `rule ≠ .individual`, and every dynamic `E2EPrivAdversary` (note `privBind` has
`IssueReq = Unit`, so `withReqs` is trivial here; see `dynPriv_e2e_unlinkability_eq_zero` for a
nontrivial `IssueReq = Bool` witness). -/
theorem priv_e2e_unlinkability_eq_zero {u v k : ℕ} {σ₁ σ₂ : Type}
    (P : Endorsement.Schedule privIhat.toIhatScheme privBind u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual)
    (A : E2EPrivAdversary (CT := privActTypes) privIhat P 16 k σ₁ σ₂) :
    e2ePrivAdv privIhat privAct P rule A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := e2e_unlinkability_dynamic_of_forall privIhat privAct P rule hrule A 0
    fun _ _ _ _ => (toyIhatPriv_simAdv_eq_zero _ _ _).le
  simpa [actSimAdvMax, Credential.Witness.priv_actSimAdv_eq_zero] using h

/-- Concrete zero-advantage instantiation of `e2e_P_GRANT` (Anchor-hiding + `P_CRED`). -/
theorem priv_P_GRANT_eq_zero {k : ℕ} {σ : Type} (rule : Credential.PairRule)
    (hrule : rule ≠ .individual)
    (A : SeqPrivAdversary (CT := privActTypes) privIhat grantSchedule 16 k σ) :
    e2ePrivAdv privIhat privAct grantSchedule rule A.toE2E = 0 := by
  refine le_antisymm ?_ zero_le
  have h := e2e_P_GRANT privIhat privAct grantSchedule rule hrule A
  simpa [toyIhatPriv_simAdv_eq_zero, actSimAdvMax,
    Credential.Witness.priv_actSimAdv_eq_zero] using h

/-- Concrete zero-advantage instantiation of `e2e_P_CROSS` (cross-Moderator + `P_CRED`). -/
theorem priv_P_CROSS_eq_zero {k : ℕ} {σ : Type} (rule : Credential.PairRule)
    (hrule : rule ≠ .individual)
    (A : SeqPrivAdversary (CT := privActTypes) privIhat crossChallenge.plan 16 k σ) :
    e2ePrivAdv privIhat privAct crossChallenge.plan rule A.toE2E = 0 := by
  refine le_antisymm ?_ zero_le
  have h := e2e_P_CROSS privIhat privAct crossChallenge rule hrule A
  simpa [toyIhatPriv_simAdv_eq_zero, actSimAdvMax,
    Credential.Witness.priv_actSimAdv_eq_zero] using h

/-- Concrete zero-advantage instantiation of `e2e_P_MULTI` (multishow + `P_CRED`). -/
theorem priv_P_MULTI_eq_zero {k : ℕ} {σ : Type} (rule : Credential.PairRule)
    (hrule : rule ≠ .individual)
    (A : SeqPrivAdversary (CT := privActTypes) privIhat multiChallenge.plan 16 k σ) :
    e2ePrivAdv privIhat privAct multiChallenge.plan rule A.toE2E = 0 := by
  refine le_antisymm ?_ zero_le
  have h := e2e_P_MULTI privIhat privAct multiChallenge rule hrule A
  simpa [toyIhatPriv_simAdv_eq_zero, actSimAdvMax,
    Credential.Witness.priv_actSimAdv_eq_zero] using h

private theorem privAct_correct :
    privAct.toActScheme.Correct
      (Credential.VoleActValid 16 .full (Credential.Witness.privPrims 16)) :=
  Credential.voleAct_correct 16 .full
    (fun _ _ _ _ hσ => by simpa [Credential.Witness.privPrims] using hσ)
    (fun _ _ _ _ _ _ _ => rfl)

/-- Sharpness of `rule ≠ .individual` on `(privIhat, privAct)` for any spend `s ≤ c.val` and any
pair of Endorsement challenge bits `(bEnd₀, bEnd₁)`: `e2eSelectiveFailureSpendAdv` (which aborts
the Endorsement stage and distinguishes `bCred` in stage 3 using at most `7` queries) achieves
advantage `1`. -/
theorem priv_e2e_selective_failure_spend_eq_one (c : U16) (s : ℕ) (hs : s ≤ c.val) (k : ℕ)
    (bEnd₀ bEnd₁ : Bool) :
    let A := e2eSelectiveFailureSpendAdv privIhat privAct.toActScheme crossChallenge.plan
      false () c s k
    Adv[e2ePrivGame privIhat privAct crossChallenge.plan .individual A.toE2E bEnd₀ false,
      e2ePrivGame privIhat privAct crossChallenge.plan .individual A.toE2E bEnd₁ true] = 1 :=
  e2e_selective_failure_links_spend privIhat privAct privAct_correct
    crossChallenge.plan false () c s hs k bEnd₀ bEnd₁

/-- Sharpness of `rule ≠ .individual` on the very same `(privIhat, privAct)` pair: switching to
`PairRule.individual` yields end-to-end distinguishing advantage `1` (at `s = 0`, aborting the
Endorsement stage and distinguishing `bCred`). -/
theorem priv_e2e_selective_failure_eq_one (c : U16) (k : ℕ) :
    let A : SeqPrivAdversary privIhat crossChallenge.plan 16 (k + 2) Unit :=
      ⟨fun _ => pure ((), none),
       fun _ => Credential.selectiveFailureAdv privAct.toActScheme false () c k⟩
    e2ePrivAdv privIhat privAct crossChallenge.plan .individual A.toE2E = 1 :=
  e2e_selective_failure_links privIhat privAct privAct_correct crossChallenge.plan false () c k

/-! ### Nontrivial dynamic-`IssueReq` privacy witness (`Com = Opn = Bool`) -/

/-- Carrier types for a perfectly hiding, perfectly zero-knowledge `VOLE-ACT` witness with a
nontrivial 1-bit `IssueReq` (`Com := Bool`, `Opn := Bool`), so `withReqs` genuinely varies the
bound Endorsement challenge. -/
abbrev dynPrivTypes : Credential.VoleActTypes where
  CK := Unit
  Com := Bool
  Opn := Bool
  SPK := Unit
  SSK := Unit
  Sg := Bool
  CRS := Unit
  Trap := Unit
  Pi := Unit
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Perfectly hiding, perfectly zero-knowledge primitives over `dynPrivTypes` at width `w`:
`com _ _ o := o` with uniform `Bool` opening `o` (independent of the committed message, yet
producing non-constant `Bool` issuance requests). -/
noncomputable def dynPrivPrims (w : ℕ) : Credential.VoleActPrims w dynPrivTypes where
  com := { keyGen := pure (), com := fun _ _ o => o, openGen := ProbComp.uniform Bool }
  sig := { keyGen := pure ((), ()), sign := fun _ _ => pure true, verify := fun _ _ σ => σ }
  nizk :=
    { setup := pure ()
      prove := fun _ _ _ => pure ()
      verify := fun _ _ _ => true
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure () }

/-- Carrier types of the 16-bit dynamic-binding privacy-witness Credential scheme. -/
abbrev dynPrivActTypes : Credential.ActTypes :=
  Credential.voleActTypes dynPrivTypes

/-- The 16-bit `voleAct` scheme over `dynPrivPrims 16` (`IssueReq = Bool`, `actSimAdv = 0`). -/
noncomputable abbrev dynPrivAct : Credential.ActPrivScheme 16 dynPrivActTypes :=
  Credential.voleAct 16 .full (dynPrivPrims 16)

private theorem dynPriv_zkAdv_eq_zero (w : ℕ)
    (Rel : Credential.SpendWit dynPrivTypes → Credential.SpendStmt dynPrivTypes → Prop)
    (B : Unit → ProbOracleComp (fun _ : Credential.TrueStatement Rel => Unit) Bool) :
    Credential.zkAdv (dynPrivPrims w).nizk Rel B = 0 := by
  unfold Credential.zkAdv
  refine OracleGame.advantage_eq_zero_of_represent (Credential.zkRealGame (dynPrivPrims w).nizk Rel)
    (Credential.zkSimGame (dynPrivPrims w).nizk Rel) (fun _ => ((), ())) ?_ ?_ (fun _ _ => rfl) B
  · simp [Credential.zkRealGame, Credential.zkSimGame, dynPrivPrims, PMF.pure_map]
  · intro _ _
    simp [OracleGame.oracleLaw, Credential.zkRealGame, Credential.zkSimGame, dynPrivPrims,
      PMF.pure_map]

private theorem dynPriv_hideAdv_eq_zero (w : ℕ)
    (B : Unit → ProbOracleComp
      (fun _ : Credential.ComMsg w dynPrivTypes × Credential.ComMsg w dynPrivTypes => Bool) Bool) :
    Credential.hideAdv (dynPrivPrims w).com B = 0 := by
  unfold Credential.hideAdv
  refine OracleGame.advantage_eq_zero_of_represent (Credential.hideGame (dynPrivPrims w).com false)
    (Credential.hideGame (dynPrivPrims w).com true) id ?_ ?_ (fun _ _ => rfl) B
  · simp [Credential.hideGame, dynPrivPrims, PMF.pure_map]
  · intro _ _
    simp [OracleGame.oracleLaw, Credential.hideGame, dynPrivPrims, PMF.map_id]

/-- `dynPrivAct` has Credential simulation advantage `0` against every adversary. -/
theorem dynPriv_actSimAdv_eq_zero (rule : Credential.PairRule) (k : ℕ)
    (A : Credential.PrivAdversary 16 dynPrivActTypes k) :
    Credential.actSimAdv dynPrivAct rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := Credential.actSimAdv_voleAct_le 16 .full (dynPrivPrims 16) rule k A
  rwa [dynPriv_zkAdv_eq_zero, dynPriv_hideAdv_eq_zero, add_zero] at h

/-- Perfectly simulatable Endorsement witness with `Challenge = Bool` (`ihatSimAdv = 0`). -/
noncomputable abbrev dynPrivIhat : Endorsement.IhatPrivScheme (toyIhatCarriers Bool) :=
  toyIhatPriv Bool

/-- Injective two-stage binding for `Fin 2` Moderators and `Bool` issuance requests. -/
def dynPrivBind : Endorsement.Binding (toyIhatCarriers Bool) (Fin 2) Bool where
  red m := decide (m = 1)
  digest _ req := req

/-- `dynPrivBind.bind` is strictly injective. -/
theorem dynPrivBind_injective : Function.Injective dynPrivBind.bind := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  simp only [Endorsement.Binding.bind, dynPrivBind, Prod.mk.injEq] at h
  obtain ⟨hm, rfl⟩ := h
  fin_cases m₁ <;> fin_cases m₂ <;> simp at hm ⊢

/-- Concrete cross-Moderator `P_CROSS` challenge over `(dynPrivIhat, dynPrivBind)`. -/
def dynCrossChallenge : Endorsement.CrossChallenge dynPrivIhat dynPrivBind 2 where
  plan :=
    { pk := fun _ => false
      epoch := fun _ => false
      policy := fun _ => distinctAnchorPolicy
      intent := fun i => (i, false)
      slot := fun b i => if b then i else 0
      issuer := fun _ _ => ⟨0, by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩
      index := fun _ _ => 0
      valid := fun _ => distinctAnchorPolicy_wf
      showCap := fun _ => rfl
      anchorCap := fun _ => rfl
      member := fun _ _ => rfl
      sameEpoch := fun _ _ => rfl
      inRange := fun _ _ => Nat.zero_lt_two
      fresh := fun b i j h => by
        fin_cases i <;> fin_cases j <;> simp [dynPrivBind] at h ⊢ }
  distinct := by decide
  same := rfl
  different := by decide

/-- On `dynCrossChallenge.plan`, `withReqs` is genuinely nontrivial (unlike `privBind` where
`IssueReq = Unit`). -/
theorem dynPriv_withReqs_nontrivial :
    withReqs dynCrossChallenge.plan (fun _ => false) ≠
      withReqs dynCrossChallenge.plan (fun _ => true) := by
  intro h
  have h0 := congrArg (fun P => (P.intent 0).2) h
  simp [withReqs] at h0

/-- On `(dynPrivIhat, dynPrivAct)`, the expectation-form `e2e_unlinkability_dynamic` yields
end-to-end unlinkability advantage **zero** for every schedule, every `rule ≠ .individual`, and
every dynamic `E2EPrivAdversary`. -/
theorem dynPriv_e2e_unlinkability_eq_zero {u v k : ℕ} {σ₁ σ₂ : Type}
    (P : Endorsement.Schedule dynPrivIhat.toIhatScheme dynPrivBind u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual)
    (A : E2EPrivAdversary (CT := dynPrivActTypes) dynPrivIhat P 16 k σ₁ σ₂) :
    e2ePrivAdv dynPrivIhat dynPrivAct P rule A = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← NNReal.coe_le_coe, NNReal.coe_zero]
  have h := e2e_unlinkability_dynamic dynPrivIhat dynPrivAct P rule hrule A
  have hsnap : ∀ snap, e2eSnapIhatSimAdv dynPrivIhat dynPrivAct P rule false A snap = 0 := by
    intro snap
    unfold e2eSnapIhatSimAdv
    cases snap.reqs with
    | none => rfl
    | some _ => exact toyIhatPriv_simAdv_eq_zero _ _ _
  simpa [hsnap, actSimAdvMax, dynPriv_actSimAdv_eq_zero] using h

/-- Concrete dynamic `E2EPrivAdversary` calling `issueBatch` on `2` honest Clients in stage 1 to
obtain fresh `Bool` `IssueReq`s bound into `dynCrossChallenge`, signing both Endorsement slots in
stage 2, and finalizing both Clients while inspecting the bound request and redemption nullifier in
stage 3. -/
def dynIssueBatchAdv :
    E2EPrivAdversary (CT := dynPrivActTypes) dynPrivIhat dynCrossChallenge.plan 16 2 Unit Unit where
  prepare _ := do
    let oreqs ← issueBatch (w := 16) (k := 2) (CT := dynPrivActTypes)
      id (fun _ => ()) (fun i => decide (i = 1)) (fun _ => 1)
    pure ((), oreqs)
  issuers _ _ _ _ := pure ((), some ⟨fun _ => (false, ()), fun _ => rfl⟩)
  spend _ _ mid :=
    match mid with
    | none => pure false
    | some (reqs, (_, none)) => pure (reqs 0)
    | some (reqs, (_, some rreqs)) => do
      let ok0 ← ProbOracleComp.query
        (spec := Credential.PrivQuery.Reply (w := 16) (T := dynPrivActTypes) (k := 2))
        (.issueDone 0 ((), true))
      let ok1 ← ProbOracleComp.query
        (spec := Credential.PrivQuery.Reply (w := 16) (T := dynPrivActTypes) (k := 2))
        (.issueDone 1 ((), true))
      pure (ok0 && ok1 && xor (reqs 0) (rreqs 0).nf)

/-- Stage 1 of `dynIssueBatchAdv` makes at most `2` Credential privacy queries. -/
theorem isQueryBounded_dynIssueBatchAdv_prepare (pp : dynPrivActTypes.PP) :
    (dynIssueBatchAdv.prepare pp).IsQueryBounded 2 := by
  dsimp only [dynIssueBatchAdv]
  exact (isQueryBounded_issueBatch (w := 16) (k := 2) (CT := dynPrivActTypes)
    id (fun _ => ()) (fun i => decide (i = 1)) (fun _ => 1)).bind_zero_right fun _ => .pure _ 0

/-- Stage 3 of `dynIssueBatchAdv` makes at most `2` Credential privacy queries. -/
theorem isQueryBounded_dynIssueBatchAdv_spend (pp : dynPrivActTypes.PP)
    (mid : Option ((Fin 2 → Bool) × Endorsement.View (toyIhatCarriers Bool) 2 Unit)) :
    (dynIssueBatchAdv.spend pp () mid).IsQueryBounded 2 := by
  rcases mid with _ | ⟨_, _, _ | _⟩
  · exact .pure _ 2
  · exact .pure _ 2
  · exact ProbOracleComp.isCostBounded_query_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0

/-- Concrete zero-advantage instantiation of `e2e_P_CROSS_dynamic` on `dynIssueBatchAdv` (with
nontrivial `Bool` `IssueReq`s sampled via `issueBatch` and injective `dynPrivBind`). -/
theorem dynPriv_issueBatch_P_CROSS_eq_zero (rule : Credential.PairRule)
    (hrule : rule ≠ .individual) :
    e2ePrivAdv dynPrivIhat dynPrivAct dynCrossChallenge.plan rule dynIssueBatchAdv = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← NNReal.coe_le_coe, NNReal.coe_zero]
  have h := e2e_P_CROSS_dynamic dynPrivIhat dynPrivAct dynCrossChallenge rule hrule
    dynIssueBatchAdv
  refine h.trans_eq ?_
  have hact : actSimAdvMax dynPrivAct rule 2
      (e2eActAdv dynPrivIhat dynCrossChallenge.plan true dynIssueBatchAdv) = 0 := by
    simp [actSimAdvMax, dynPriv_actSimAdv_eq_zero]
  rw [hact, NNReal.coe_zero, mul_zero, add_zero, mul_eq_zero]
  right
  refine (tsum_congr fun snap => ?_).trans tsum_zero
  cases snap.reqs with
  | none => exact mul_zero _
  | some reqs =>
    dsimp only
    rw [show Endorsement.ihatSimAdv dynPrivIhat (withReqsCross dynCrossChallenge reqs).plan
        (dynIssueBatchAdv.issuers snap.pp snap.aux reqs)
        (e2eIhatDist dynPrivAct rule false dynIssueBatchAdv snap reqs) = 0 from
      toyIhatPriv_simAdv_eq_zero _ _ _, NNReal.coe_zero, mul_zero]

end MoleSpec.Composed.Witness
