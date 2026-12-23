module

public import MoleSpec.Composed.Security
public import MoleSpec.Composed.Privacy
public import MoleSpec.Credential.Attacks
public import MoleSpec.Deploy.Instances
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: VOLE-ACT bridge and consistency witnesses

This module connects `MoleSpec.Composed` to the concrete `Credential.voleAct` and `Deploy.lookup`
constructions and exhibits non-vacuous, multi-Anchor (`N = 2`), multi-Moderator (`M = 2`),
multi-Relying-Party (`RP = Fin 2 × Bool`, two per Moderator), 16-bit (`U16`) consistency models
inhabiting every hypothesis of the composed security and privacy theorems.

* `voleAct_publicNullifier`: every `Credential.voleAct` instance exposes its nullifier publicly
  (`Prod.fst`), discharging the `PublicNullifier` parameter of `revGame` and `e2e_S6`.
* `Witness.soundCfg` (per-RP keys) and `Witness.sharedCfg` (shared platform keys per Moderator):
  combine a salted, proof-free `IhatScheme` with key-dependent random-function-table nullifier
  derivation (`toyIhat`), an injective two-stage `Binding` (`soundBind_injective`), 16-bit
  `Credential.voleAct` over `Credential.Witness.soundPrims` (correct, with `crsAdvantage = 0`,
  `ksAdv = 0` and `bindAdv = 0`), and `Deploy.lookup` (complete, with `ufAdv = 0`).
  * **Honest-run non-degeneracy:** `honest_run_succeeds` executes a full `endorse → redeemIssue →
    challenge → spend → deliver → authorize → finalize` flow at Moderator `0` while corrupting
    Moderator `1`, succeeding with probability `1`. `honest_revoke_run_succeeds` executes
    `honestIssue → challenge → honestSpend (some 0) → deliver → reveal` in `revGame` and obtains
    a balance-`0` replacement Credential with probability `1`.
  * **Scope disclaimer:** `toyIhat` uses a trivial always-accepting signature and proof verifier,
    and `Credential.Witness.soundPrims` uses a trivial always-accepting signature. Those
    signatures are strictly correctness and inhabitation witnesses, **not** EUF-CMA-secure (no
    deterministic public-key verifier is unforgeable against unbounded adversaries), so
    `ihatOneMoreAdv`, `ihatMalleateAdv` and `sigUfAdv` are not claimed to be small on `soundCfg`
    (indeed, `soundPrims`'s always-accepting signature yields `sigUfAdv = 1` on trivial forgers,
    so `sound_rate_limit_u16` and `sound_S6_le_sigUfAdv` verify hypothesis inhabitation and
    vanishing of the other terms, not bound tightness).
    By contrast, `Deploy.lookup` genuinely has `ufAdv = 0`, so `S7`, `S7_cred`, `S9`, `S10`,
    `S10_nonce`, `S10_revoke` and `S10b` are all violated with probability literally `0` here.
* `Witness.privIhat` and `Witness.privAct`: `toyIhatPriv` draws each token's `NfKey` uniformly
  from the full function space `(Bool × Fin 65536) → Bool`, giving `ihatSimAdv = 0` for **every**
  `Endorsement.Schedule` (`toyIhatPriv_simAdv_eq_zero`), paired with 16-bit `voleAct` over
  `Credential.Witness.privPrims` (`actSimAdv = 0`). Under `PairRule.joint` and `PairRule.retire`,
  `e2ePrivAdv = 0` for every adversary — including concrete multi-Anchor `P_GRANT`,
  cross-Moderator `P_CROSS` (equal show indices `0` on both sides), and multishow `P_MULTI`
  challenges — while under `PairRule.individual`, `e2ePrivAdv = 1` on the exact same schemes.
  (Note: `Deploy.lookup` uses a global counter and is used only for unforgeability, not privacy.)
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### `PublicNullifier` for every `VOLE-ACT` instance -/

/-- Every `Credential.voleAct` instance has a public nullifier: `SpendRequest` (`VPres`) carries
its nullifier as its first component, and `verify` returns that exact component on acceptance. -/
def voleAct_publicNullifier {V : Credential.VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com]
    [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    (w : ℕ) (b : Credential.Binding) (P : Credential.VoleActPrims V) :
    PublicNullifier (Credential.voleAct w b P).toActScheme where
  nfOf pres := pres.1
  nfOf_eq _ _ _ _ _ _ _ h := by
    simp only [Credential.voleAct] at h
    split_ifs at h
    exact (Prod.mk.inj (Option.some.inj h)).1

namespace Witness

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
  have h02 : Endorsement.game0 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D) =
      Endorsement.game2 (toyIhatPriv Chal) P A b (P.direct b) (fun _ => D) := by
    simp only [Endorsement.game0, Endorsement.realView, Endorsement.viewProgram,
      Endorsement.game2, Endorsement.afterHiding, Endorsement.afterProofs, Endorsement.simView,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, bind_assoc]
    refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
    have hblind : P.blind k r = fun _ => () := rfl
    have hdummy : (fun i => (toyIhatPriv Chal).cfg.mint.com.eval (toyIhatPriv Chal).dummy (r i)) =
        fun _ => () := rfl
    rw [hblind, hdummy]
    refine congrArg _ (funext fun z => ?_)
    cases z.2 with
    | none => simp [ProbOracleComp.run_pure]
    | some s =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, bind_assoc, pure_bind, Function.comp_def,
        Endorsement.Schedule.direct, id_eq]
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

/-! ### Multi-Anchor, multi-Moderator, multi-RP 16-bit soundness/correctness model -/

/-- The `IssueReq` type of `Credential.Witness.soundTypes` (`Bool × Bool × ℕ`). -/
abbrev soundReq : Type := (Credential.voleActTypes Credential.Witness.soundTypes).IssueReq

/-- The 16-bit `voleAct` scheme over `Credential.Witness.soundPrims`. -/
noncomputable abbrev soundAct :
    Credential.ActScheme 16 (Credential.voleActTypes Credential.Witness.soundTypes) :=
  (Credential.voleAct 16 .full (Credential.Witness.soundPrims 16 .full)).toActScheme

/-- `PublicNullifier` witness for `soundAct`. -/
noncomputable def soundPnf : PublicNullifier soundAct :=
  voleAct_publicNullifier 16 .full (Credential.Witness.soundPrims 16 .full)

/-- Carriers for the 2-Anchor, 2-Moderator, 4-RP (`Fin 2 × Bool`) deployment with per-RP
authenticator keys and `ℕ` lookup identifiers. -/
abbrev soundCarriers : Carriers where
  endorse := toyIhatCarriers soundReq
  cred := Credential.voleActTypes Credential.Witness.soundTypes
  KeyIdx := Fin 2 × Bool
  AuthKey := Unit
  AuthPub := Unit
  RP := Fin 2 × Bool
  Tag := ℕ

/-- Carriers for the shared-platform-key variant (`KeyIdx = Fin 2`, so the two Relying Parties of
each Moderator share one authenticator key). -/
abbrev sharedCarriers : Carriers where
  endorse := toyIhatCarriers soundReq
  cred := Credential.voleActTypes Credential.Witness.soundTypes
  KeyIdx := Fin 2
  AuthKey := Unit
  AuthPub := Unit
  RP := Fin 2 × Bool
  Tag := ℕ

/-- Injective two-stage binding for `Fin 2` Moderators and `soundReq` issuance requests. -/
def soundBind : Endorsement.Binding (toyIhatCarriers soundReq) (Fin 2) soundReq where
  red m := decide (m = 1)
  digest _ req := req

/-- `soundBind.bind` is strictly injective (so `crAdv = 0`). -/
theorem soundBind_injective : Function.Injective soundBind.bind := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  simp only [Endorsement.Binding.bind, soundBind, Prod.mk.injEq] at h
  obtain ⟨hm, rfl⟩ := h
  fin_cases m₁ <;> fin_cases m₂ <;> simp_all

/-- Deduplicated two-Anchor policy with `presentationLimit = 2`, well formed and honest for every
pair of sampled Anchor public keys `pks : Fin 2 → Bool`. -/
def twoAnchorPolicy (pks : Fin 2 → Bool) : EndorsementPolicy Bool Bool :=
  ⟨TokenType.voleIhat, false, 2,
    if pks 0 = pks 1 then [⟨pks 0, ""⟩] else [⟨pks 0, ""⟩, ⟨pks 1, ""⟩]⟩

/-- `twoAnchorPolicy pks` is always well formed. -/
theorem twoAnchorPolicy_wf (pks : Fin 2 → Bool) : (twoAnchorPolicy pks).WellFormed := by
  refine ⟨by simp [twoAnchorPolicy], by simp [twoAnchorPolicy], ?_, ?_⟩
  · simp only [twoAnchorPolicy]; split_ifs <;> simp
  · simp only [twoAnchorPolicy, EndorsementPolicy.anchorSet]
    split_ifs with h <;> simp [h]

/-- `twoAnchorPolicy pks` contains only honest Anchor keys from `Fin 2`. -/
theorem twoAnchorPolicy_honest (pks : Fin 2 → Bool) :
    IHAT.allHonestAnchors pks (twoAnchorPolicy pks).anchorSet = true := by
  simp only [IHAT.allHonestAnchors, twoAnchorPolicy, EndorsementPolicy.anchorSet,
    List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  intro pk hpk
  split_ifs at hpk
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hpk
    exact ⟨0, hpk.symm⟩
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hpk
    exact hpk.elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)

/-- Concrete 2-Anchor, 2-Moderator, 4-RP composed configuration with per-RP `Deploy.lookup` keys.
(Uses trivial always-accepting signatures in `toyIhat` and `soundPrims`; inhabitation and
correctness witness only for those two layers, genuinely `ufAdv = 0` for `auth`.) -/
noncomputable def soundCfg (fixes : Moderation.Fixes) (initBal : U16) :
    Config soundCarriers 2 2 where
  ihat := toyIhat soundReq
  act := soundAct
  auth := Deploy.lookup (Fin 2 × Bool) (Msg soundCarriers 2)
  deploy := ⟨id, Prod.fst, fixes⟩
  rpsOf m := [(m, false), (m, true)]
  mem_rpsOf m r := by rcases r with ⟨m', b⟩; cases b <;> simp [eq_comm]
  bind := soundBind
  policy _ := twoAnchorPolicy
  credCtx m := decide (m = 1)
  initBal _ := initBal
  spendChal _ _ _ := ()

/-- Concrete 2-Anchor, 2-Moderator, 4-RP composed configuration with shared platform keys (one
`Deploy.lookup` key index per Moderator, shared by its two Relying Parties). -/
noncomputable def sharedCfg (fixes : Moderation.Fixes) (initBal : U16) :
    Config sharedCarriers 2 2 where
  ihat := toyIhat soundReq
  act := soundAct
  auth := Deploy.lookup (Fin 2) (Msg sharedCarriers 2)
  deploy := ⟨Prod.fst, id, fixes⟩
  rpsOf m := [(m, false), (m, true)]
  mem_rpsOf m r := by rcases r with ⟨m', b⟩; cases b <;> simp [eq_comm]
  bind := soundBind
  policy _ := twoAnchorPolicy
  credCtx m := decide (m = 1)
  initBal _ := initBal
  spendChal _ _ _ := ()

/-- `soundCfg` satisfies `PolicyHonest` at every Moderator for every Anchor key vector. -/
theorem sound_policyHonest (fixes : Moderation.Fixes) (initBal : U16) (m : Fin 2)
    (pks : Fin 2 → Bool) : (soundCfg fixes initBal).PolicyHonest m pks :=
  ⟨twoAnchorPolicy_wf pks, twoAnchorPolicy_honest pks⟩

/-- `soundCfg` has `maxRps = 2`, so `authAdv` makes at most `2 * q` queries. -/
theorem sound_maxRps (fixes : Moderation.Fixes) (initBal : U16) :
    (soundCfg fixes initBal).maxRps = 2 := by
  simp [Config.maxRps, soundCfg, List.finRange_succ, List.finRange_zero]

/-! ### Instantiations of the composed security theorems -/

/-- Hypothesis-inhabitation check for `e2e_rate_limit_u16` on `soundCfg`: `ufAdv`, `crsAdvantage`,
`ksAdv` and `bindAdv` all vanish, leaving only `ihatOneMoreAdv` and `sigUfAdv` (not claimed small
on `soundCfg`, whose toy signatures always accept). -/
theorem sound_rate_limit_u16 {β : Type} (initBal : U16) (m : Fin 2)
    (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.sigUfAdv (Credential.Witness.soundPrims 16 .full).sig
          (Credential.consSigReduction 16 (Credential.Witness.soundPrims 16 .full)
            Credential.Witness.soundExtractor (cfg.actAdv m A)) := by
  intro cfg
  have h := e2e_rate_limit_u16 cfg rfl rfl rfl (Or.inl rfl) m A
  rw [show cfg.auth.ufAdv (cfg.authAdv A) = 0 from Deploy.lookup_ufAdv _, add_zero] at h
  exact h.trans (add_le_add_right
    (Credential.Witness.sound_conservation_le_sigUfAdv (cfg.actAdv m A)) _)

/-- Non-vacuity of `e2e_rate_limit_binary` on `soundCfg` with `initBal = Standing.ok.toBalance`. -/
theorem sound_rate_limit_binary {β : Type} (m : Fin 2) (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all Standing.ok.toBalance
    Pr[binaryRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  intro cfg
  have h := e2e_rate_limit_binary cfg rfl rfl rfl (Or.inl rfl) m rfl A
  rwa [show cfg.auth.ufAdv (cfg.authAdv A) = 0 from Deploy.lookup_ufAdv _, add_zero] at h

/-- Two-Anchor policy with distinct keys `false` and `true` and `presentationLimit = 2`. -/
def distinctAnchorPolicy : EndorsementPolicy Bool Bool :=
  ⟨TokenType.voleIhat, false, 2, [⟨false, ""⟩, ⟨true, ""⟩]⟩

/-- `distinctAnchorPolicy` is well formed. -/
theorem distinctAnchorPolicy_wf : distinctAnchorPolicy.WellFormed :=
  ⟨by decide, by decide, by simp [distinctAnchorPolicy],
   by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩

/-- Concrete honest target redemption for `soundCfg`. -/
def soundTarget : Endorsement.Target (toyIhat soundReq) (Fin 2) soundReq where
  intent := (0, (false, false, 0))
  policy := distinctAnchorPolicy
  issuer := ⟨0, by simp [distinctAnchorPolicy, EndorsementPolicy.anchorSet]⟩
  index := ⟨0, by decide⟩
  valid := by decide
  showCap := rfl
  anchorCap := rfl

/-- Concrete `ComposedBinder` inhabiting the adversary type of `e2e_S3a` and `e2e_S3b`. -/
def soundBinder (fixes : Moderation.Fixes) (initBal : U16) :
    ComposedBinder (soundCfg fixes initBal) soundTarget Unit where
  issue _ _ := pure (⟨(false, ()), rfl⟩, ())
  run _ _ _ := pure ()

/-- Non-vacuity of `e2e_S3a_ideal` on `soundCfg` (injective `soundBind`, zero collision term). -/
theorem sound_S3a_ideal {σ : Type}
    (A : ComposedBinder (soundCfg Moderation.Fixes.all 1) soundTarget σ) :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.bindingExp soundTarget A Prod.snd] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind soundTarget
        (cfg.bindingRed soundTarget A Prod.snd) : ℝ) := by
  intro cfg
  exact e2e_S3a_ideal cfg soundBind_injective soundTarget A

/-- Non-vacuity of `e2e_S3b_ideal` on `soundCfg` (injective `soundBind`, zero collision term). -/
theorem sound_S3b_ideal {σ : Type}
    (A : ComposedBinder (soundCfg Moderation.Fixes.all 1) soundTarget σ) :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.bindingExp soundTarget A Prod.fst] ≤
      (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind soundTarget
        (cfg.bindingRed soundTarget A Prod.fst) : ℝ) := by
  intro cfg
  exact e2e_S3b_ideal cfg soundBind_injective soundTarget A

/-- On `soundCfg` with `Fixes.all`, `S5_game`, `S7_game`, `S7_cred_game`, `S8_game`, `S9_game`,
`S10_game`, `S10_revoke_game` and `S10b_game` are all won by the adversary with probability
zero. -/
theorem sound_moderation_games_eq_zero {β : Type} (initBal : U16)
    (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[S5_game cfg A] = 0 ∧ Pr[S7_game cfg A] = 0 ∧ Pr[S7_cred_game cfg A] = 0 ∧
      Pr[S8_game cfg A] = 0 ∧ Pr[S9_game cfg A] = 0 ∧ Pr[S10_game cfg A] = 0 ∧
      Pr[S10_revoke_game cfg A] = 0 ∧ Pr[S10b_game cfg A] = 0 := by
  intro cfg
  have huf : cfg.auth.ufAdv (cfg.authAdv A) = 0 := Deploy.lookup_ufAdv _
  have h0 : ∀ {e : Experiment}, Pr[e] ≤ cfg.auth.ufAdv (cfg.authAdv A) → Pr[e] = 0 :=
    fun h => le_antisymm (h.trans_eq huf) ENNReal.toReal_nonneg
  exact ⟨e2e_S5 cfg A, h0 (e2e_S7 cfg A), h0 (e2e_S7_cred cfg A), e2e_S8 cfg rfl A,
    e2e_S9_eq_zero cfg rfl A, h0 (e2e_S10 cfg rfl rfl A),
    h0 (e2e_S10_revoke cfg rfl rfl (Or.inl rfl) A), h0 (e2e_S10b cfg A)⟩

/-- On `soundCfg` with `FIX_ORIGIN` off, injective per-RP keys still make the adversary win
`S9_game` with probability zero. -/
theorem sound_S9_injective_eq_zero {β : Type} (A : Adversary soundCarriers 2 2 β) :
    Pr[S9_game (soundCfg { Moderation.Fixes.all with origin := false } 1) A] = 0 :=
  le_antisymm
    ((e2e_S9 _ (Or.inr Function.injective_id) A).trans_eq (Deploy.lookup_ufAdv _))
    ENNReal.toReal_nonneg

/-- On `sharedCfg` (shared platform keys, `keyOf` not injective) with `FIX_ONE_UPDATE` off,
`FIX_ZERO_DEFAULT + FIX_SPEND_NONCE + FIX_ORIGIN` still make the adversary win `S10_game` and
`S10_revoke_game` with probability zero. -/
theorem shared_S10_nonce_eq_zero {β : Type} (A : Adversary sharedCarriers 2 2 β) :
    let cfg := sharedCfg { Moderation.Fixes.all with oneUpdate := false } 1
    Pr[S10_game cfg A] = 0 ∧ Pr[S10_revoke_game cfg A] = 0 := by
  intro cfg
  have huf : cfg.auth.ufAdv (cfg.authAdv A) = 0 := Deploy.lookup_ufAdv _
  exact ⟨le_antisymm ((e2e_S10_nonce cfg rfl rfl (Or.inl rfl) A).trans_eq huf)
      ENNReal.toReal_nonneg,
    le_antisymm ((e2e_S10_revoke cfg rfl rfl (Or.inl rfl) A).trans_eq huf)
      ENNReal.toReal_nonneg⟩

/-- Hypothesis-inhabitation check for `e2e_S6` on `soundCfg`: `ufAdv`, `crsAdvantage`, `ksAdv` and
`bindAdv` all vanish, leaving only `sigUfAdv` (not claimed small on `soundCfg`, whose toy
signature always accepts). -/
theorem sound_S6_le_sigUfAdv {β : Type} (initBal : U16) (m : Fin 2)
    (A : RevAdversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[S6_game cfg soundPnf m A] ≤
      Credential.sigUfAdv (Credential.Witness.soundPrims 16 .full).sig
        (Credential.revSigReduction 16 (Credential.Witness.soundPrims 16 .full)
          Credential.Witness.soundExtractor (cfg.revActAdv soundPnf m A)) := by
  intro cfg
  have h := e2e_S6 cfg (Credential.Witness.sound_voleAct_correct 16 .full) soundPnf m A
  rw [show cfg.auth.ufAdv (cfg.revAuthAdv soundPnf A) = 0 from Deploy.lookup_ufAdv _,
    add_zero] at h
  exact h.trans (Credential.Witness.sound_revocation_le_sigUfAdv (cfg.revActAdv soundPnf m A))

/-! ### Non-degeneracy: complete honest three-layer executions succeed with probability 1 -/

private theorem forall_runState_bind {Q σ α β : Type} {spec : Q → Type}
    {p : ProbOracleComp spec α} {f : α → ProbOracleComp spec β}
    {O : (q : Q) → StateT σ ProbComp (spec q)} {s : σ} {P : β × σ → Prop}
    (h : ∀ a s', (a, s') ∈ (ProbComp.eval ((p.runState O).run s)).support →
      ∀ z ∈ (ProbComp.eval (((f a).runState O).run s')).support, P z) :
    ∀ z ∈ (ProbComp.eval (((p >>= f).runState O).run s)).support, P z := by
  intro z hz
  rw [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨a, s'⟩, ha, hz⟩ := hz
  exact h a s' ha z hz

private theorem runState_query_run {Q σ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q) (s : σ) :
    ((ProbOracleComp.query q).runState O).run s = O q s := by
  simp only [ProbOracleComp.runState_query]; rfl

private theorem runMod_eq {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]
    (cfg : Config K N M) (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag)
    (s : ModMem K M) (a : AuthState K M) :
    cfg.runMod mq s a =
      ((Moderation.handler cfg.deploy mq s).runState (Auth.oracle cfg.auth)).run a := rfl

/-- An honest Client program exercising all three layers of `soundCfg Fixes.all 1`:
`endorse` at Anchor `0`, `redeemIssue` at Moderator `0`, `challenge` at RP `(0, false)`, `spend`,
`deliver`, `authorize` (refund `1`), `finalize`, and `corruptModerator 1` (leaving Moderator `0`
honest). -/
noncomputable def honestRunAdv : Adversary soundCarriers 2 2 Bool := fun pub => do
  let _ ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.endorse ⟨0, ⟨(), ()⟩, false⟩)
  let (ist, req) ← ProbOracleComp.sample (soundAct.issueReq pub.actPP (pub.modPKs 0) false 1)
  let some resp ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.redeemIssue 0 req ⟨false, ()⟩) | pure false
  let some cred := soundAct.finalizeIssue pub.actPP (pub.modPKs 0) false 1 ist resp | pure false
  let (p, sctx) ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.challenge (0, false) 1 1)
  let some (ps, pres) ← ProbOracleComp.sample
    (soundAct.present pub.actPP (pub.modPKs 0) false () cred 1) | pure false
  let some (rcpt, _) ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.spend (0, false) p sctx pres false) | pure false
  let ok ← ProbOracleComp.query (spec := Spec soundCarriers 2 2) (.deliver (0, false) rcpt)
  let some rctx ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.authorize (0, false) rcpt 1) | pure false
  let some (amt, upd) ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.finalize rcpt (some (1, rctx))) | pure false
  let _ ← ProbOracleComp.query (spec := Spec soundCarriers 2 2) (.corruptModerator 1)
  pure (ok && decide (amt = 1) &&
    (soundAct.finalizeUpdate pub.actPP (pub.modPKs 0) false ps upd).isSome)

/-- `honestRunAdv` makes at most `8` oracle queries. -/
theorem isQueryBounded_honestRunAdv (pub : Pub soundCarriers 2 2) :
    (honestRunAdv pub).IsQueryBounded 8 := by
  have hq : ∀ {q : Query soundCarriers 2 2} {k : ℕ}
      {f : q.Reply → ProbOracleComp (Spec soundCarriers 2 2) Bool},
      (∀ a, (f a).IsQueryBounded k) →
      (ProbOracleComp.query (spec := Spec soundCarriers 2 2) q >>= f).IsQueryBounded (k + 1) :=
    fun hf => by simpa [Nat.add_comm] using (ProbOracleComp.IsQueryBounded.query _).bind hf
  have hs : ∀ {α : Type} {p : ProbComp α} {k : ℕ}
      {f : α → ProbOracleComp (Spec soundCarriers 2 2) Bool},
      (∀ a, (f a).IsQueryBounded k) →
      (ProbOracleComp.sample p >>= f).IsQueryBounded k :=
    fun hf => by simpa using (ProbOracleComp.IsQueryBounded.sample _).bind hf
  unfold honestRunAdv
  refine hq fun _ => hs fun ⟨ist, req⟩ => hq fun o => ?_
  rcases o with _ | resp; · exact .pure _ 6
  dsimp only
  cases soundAct.finalizeIssue pub.actPP (pub.modPKs 0) false 1 ist resp with
  | none => exact .pure _ 6
  | some cred =>
    refine hq fun ⟨p, sctx⟩ => hs fun op => ?_
    rcases op with _ | ⟨ps, pres⟩; · exact .pure _ 5
    refine hq fun os => ?_
    rcases os with _ | ⟨rcpt, _⟩; · exact .pure _ 4
    refine hq fun ok => hq fun oa => ?_
    rcases oa with _ | rctx; · exact .pure _ 2
    refine hq fun ofin => ?_
    rcases ofin with _ | ⟨amt, upd⟩; · exact .pure _ 1
    exact hq fun _ => .pure _ 0

private theorem toyIhat_verify_twoAnchor (pks : Fin 2 → Bool) (req : soundReq) :
    (toyIhat soundReq).scheme.verifyRedeem
      (soundBind.params (twoAnchorPolicy pks) (0, req)) ⟨false, ()⟩ = some false := by
  have hwf := twoAnchorPolicy_wf pks
  have hne : (twoAnchorPolicy pks).anchorSet ≠ [] :=
    List.ne_nil_of_length_pos hwf.length_anchorSet_pos
  have hval : IHAT.validAnchorSet (twoAnchorPolicy pks).anchorSet = true := by
    simp [IHAT.validAnchorSet, hne, hwf.nodup_anchorSet]
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT, Endorsement.Binding.params, hval]
  simp [IhatConfig.withinCaps, withinCap, toyIhat, toyIhatConfig, twoAnchorPolicy]

/-- **Honest end-to-end execution succeeds with probability 1.** Confirms that `jointGame` is
non-degenerate: one Anchor grant funds one initial Credential, one accepted RP session of spend
`1`, one authorized refund of `1`, and one finalized replacement Credential at Moderator `0`,
while Moderator `1` is corrupted and Moderator `0` stays uncorrupted with an honest policy. -/
theorem honest_run_succeeds :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.jointExp (fun ok st => ok && decide (
        st.redemptions.length = 1 ∧ st.anchorGrants cfg 0 = 1 ∧
        st.honestRpSpend cfg 0 = 1 ∧ st.honestRpRefunds cfg 0 = 1 ∧
        st.updCache.length = 1 ∧ (0 : Fin 2) ∉ st.cred.corrupted ∧
        (1 : Fin 2) ∈ st.cred.corrupted ∧ cfg.PolicyHonest 0 st.anchorPKs)) honestRunAdv] = 1 := by
  intro cfg
  have hcorr := Credential.Witness.sound_voleAct_correct 16 .full
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Config.jointExp, OracleGame.run, Config.jointGame, Config.jointInit] at hb
  supp_cases hb with ⟨⟨pub, s₀⟩, hs₀, z, hz, rfl⟩
  rcases hs₀ with ⟨pp, hpp, hs₀⟩
  simp only [Config.jointInitAt, Credential.multiGame, Credential.consGame] at hs₀
  supp_cases hs₀ with ⟨akeys, -, ⟨mpks, cred₀⟩, hcred, ⟨apub, authKeys⟩, -, hseq⟩
  rcases hseq with ⟨rfl, rfl⟩
  rcases hcred with ⟨f, hf, hfeq⟩; cases hfeq
  have hf0 := (ProbComp.mem_support_pi_iff _ f).mp hf 0
  supp_cases hf0 with ⟨⟨pk0, sk0⟩, hks0, hf0eq⟩
  have hkey0 : ((f 0).1, (f 0).2.sk) ∈ (ProbComp.eval (soundAct.keyGen pp)).support := by
    rw [hf0eq]; exact hks0
  have hled0 : (f 0).2.ledger = Credential.Ledger.empty := by rw [hf0eq]
  revert z hz
  unfold honestRunAdv
  -- 1. endorse
  refine forall_runState_bind fun _ s₁ h₁ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.jointOracle, IHAT.omufOracle,
    cfg, soundCfg, Endorsement.IhatScheme.issueResp, toyIhat, bind_assoc, pure_bind] at h₁
  supp_cases h₁ with ⟨salt, -, rfl, rfl⟩
  -- 2. sample issueReq
  refine forall_runState_bind fun ⟨ist, req⟩ s₂ h₂ => ?_
  rw [ProbOracleComp.runState_sample, StateT.run_lift] at h₂
  supp_cases h₂ with ⟨⟨ist', req'⟩, hreq, ⟨rfl, rfl⟩, rfl⟩
  -- 3. redeemIssue
  refine forall_runState_bind fun oresp s₃ h₃ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.jointOracle, cfg, soundCfg,
    List.not_mem_nil, ↓reduceIte, Credential.modOracle,
    show decide ((0 : Fin 2) = 1) = false from rfl] at h₃
  rw [toyIhat_verify_twoAnchor] at h₃
  dsimp only at h₃
  supp_cases h₃ with ⟨⟨_, _⟩, ⟨o, ho, hm⟩, h₃⟩
  obtain ⟨resp, cred, rfl, hfin, hv, hbal⟩ := hcorr.issue hpp hkey0 hreq ho
  supp_cases hm with ⟨rfl, rfl⟩
  supp_cases h₃ with ⟨rfl, rfl⟩
  simp only [hfin]
  -- 4. challenge
  refine forall_runState_bind fun ⟨p, sctx⟩ s₄ h₄ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq,
    Moderation.handler, Moderation.issue, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, Auth.oracle, Auth.issueOracle,
    cfg, soundCfg, Deploy.lookup, pure_bind] at h₄
  supp_cases h₄ with ⟨⟨rfl, rfl⟩, rfl⟩
  -- 5. sample present
  refine forall_runState_bind fun op s₅ h₅ => ?_
  rw [ProbOracleComp.runState_sample, StateT.run_lift] at h₅
  supp_cases h₅ with ⟨op', hop, rfl, rfl⟩
  obtain ⟨ps, pres, rfl, hver⟩ := hcorr.present hv (by simp [hbal]) hop
  -- 6. spend
  refine forall_runState_bind fun os s₆ h₆ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.jointOracle, cfg, soundCfg,
    Config.SpendPreOk, Moderation.Deployment.nextParams, Moderation.Fixes.all, id_eq,
    implies_true, and_self, ↓reduceIte, Auth.verifyOracle, Auth.issueOracle, Deploy.lookup,
    Auth.State.log_issued, Auth.State.log_init, List.nil_append, List.mem_singleton,
    decide_true, pure_bind, Credential.modOracle, Function.update_self, hled0,
    Credential.Ledger.grant, Credential.Ledger.empty,
    show decide ((0 : Fin 2) = 1) = false from rfl, show (1 : U16).val = 1 from rfl,
    hver, List.not_mem_nil, not_false_eq_true, Bool.false_eq_true] at h₆
  supp_cases h₆ with ⟨rfl, rfl⟩
  -- 7. deliver
  refine forall_runState_bind fun ok s₇ h₇ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq,
    Moderation.handler, Moderation.verify, Moderation.Deployment.DeliverOk,
    Moderation.State.Issued, Moderation.State.Answered, Moderation.Deployment.present,
    Moderation.State.addChallenge, Moderation.State.init,
    Moderation.Fixes.all, id_eq, cfg, soundCfg, Auth.oracle, Auth.verifyOracle, Deploy.lookup,
    Auth.State.log_issued, Auth.State.log_verified, Auth.State.log_init,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    List.nil_append, List.mem_append, List.mem_singleton, exists_eq_left, List.not_mem_nil,
    false_and, exists_false, not_false_eq_true, and_self, implies_true, ↓reduceIte, or_true,
    decide_true, pure_bind] at h₇
  supp_cases h₇ with ⟨rfl, rfl⟩
  -- 8. authorize
  refine forall_runState_bind fun oa s₈ h₈ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq,
    Moderation.handler, Moderation.issue, Moderation.State.AuthorizeOk,
    Moderation.State.grantCount, Moderation.State.sessionCount, Moderation.State.addSession,
    Moderation.State.init, id_eq, cfg, soundCfg, Auth.oracle, Auth.issueOracle, Deploy.lookup,
    Auth.State.log_issued, Auth.State.log_verified, Auth.State.log_init,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    List.nil_append, List.countP_nil, List.count_singleton_self, Nat.zero_lt_one, ↓reduceIte,
    pure_bind] at h₈
  supp_cases h₈ with ⟨rfl, rfl⟩
  -- 9. finalize
  refine forall_runState_bind fun ofin s₉ h₉ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.jointOracle, findPresIn,
    List.nil_append, List.find?_cons, decide_true, ↓reduceIte, cfg, soundCfg,
    Moderation.Deployment.CapOk, le_refl, and_self, Auth.verifyOracle, Deploy.lookup,
    Auth.State.log_issued, Auth.State.log_verified, Auth.State.log_init,
    List.mem_append, List.mem_singleton, or_true, pure_bind, Config.applyCredUpdate,
    findCachedIn, List.find?_nil, Option.map_none, hasUpdateIn, Moderation.State.addGrant,
    Moderation.State.init, id_eq, List.any_nil, Bool.false_eq_true, and_false,
    Function.update_self, show decide ((0 : Fin 2) = 1) = false from rfl,
    show (1 : U16).val = 1 from rfl] at h₉
  supp_cases h₉ with ⟨ou, hou, h₉⟩
  have hbupd : (soundAct.balance cred).update 1 1 = some (1 : U16) := by
    rw [Balance.update_eq_some_iff, hbal]; decide
  obtain ⟨upd, cred', rfl, -, hfin', -, -⟩ := hcorr.update hv hop hbupd hou
  supp_cases h₉ with ⟨rfl, rfl⟩
  -- 10. corruptModerator 1
  refine forall_runState_bind fun _ s₁₀ h₁₀ => ?_
  simp only [runState_query_run, Config.jointOracle] at h₁₀
  rw [runState_corruptRPList (K := soundCarriers), pure_bind] at h₁₀
  supp_cases h₁₀ with ⟨-, rfl⟩
  -- 11. pure
  intro z hz
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hz
  subst hz
  have hpol := sound_policyHonest Moderation.Fixes.all 1 0 (fun k => (akeys k).pk)
  have hgrants : (IHAT.OmufState.mk (T := ihatTypes (toyIhatCarriers soundReq))
      [(0, false)]).budgetOn (fun k => (akeys k).pk)
      (twoAnchorPolicy fun k => (akeys k).pk).anchorSet false = 1 := by
    simp only [IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount, List.finRange_succ,
      List.finRange_zero, twoAnchorPolicy, EndorsementPolicy.anchorSet]
    split_ifs with h <;> simp [h]
  refine Bool.and_eq_true_iff.mpr ⟨by simp [hfin'], decide_eq_true ?_⟩
  refine ⟨rfl, hgrants, ?_, ?_, rfl, by simp, by simp, hpol⟩
  · simp [cfg, soundCfg, JointState.honestRpSpend, JointState.honestSessions,
      Moderation.State.addCorrupted, Moderation.State.addUpdate]
  · simp [cfg, soundCfg, JointState.honestRpRefunds, JointState.honestGrants,
      Moderation.State.addCorrupted, Moderation.State.addUpdate]

/-- An honest revocation trace in `revGame`: issue a balance-`1` Credential to Client `0` at
Moderator `0`, spend `1` with revocation refund `some 0`, deliver the receipt, and reveal Client
`0`'s replacement Credential, checking that its balance is `0`. -/
noncomputable def honestRevokeAdv : RevAdversary soundCarriers 2 2 Bool := fun _ => do
  let some _ ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.honestIssue 0)
    | pure false
  let (p, sctx) ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.challenge (0, false) 1 1)
  let some (_, rcpt, _) ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.honestSpend (0, false) p sctx 0 (some 0)) | pure false
  let ok ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.deliver (0, false) rcpt)
  let some cred' ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.reveal 0 0)
    | pure false
  pure (ok && decide (soundAct.balance cred' = 0))

/-- **Honest revocation in `revGame` produces a balance-`0` replacement Credential with
probability 1.** -/
theorem honest_revoke_run_succeeds :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.revExp soundPnf (fun ok st => ok && decide (
        (0 : Fin 2) ∉ st.honest.corrupted ∧
        ∃ n ∈ (st.honest.inst 0).notes, n.bal = 0)) honestRevokeAdv] = 1 := by
  intro cfg
  have hcorr := Credential.Witness.sound_voleAct_correct 16 .full
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Config.revExp, OracleGame.run, Config.revGame, Config.revInit] at hb
  supp_cases hb with ⟨⟨pub, s₀⟩, hs₀, z, hz, rfl⟩
  rcases hs₀ with ⟨pp, hpp, hs₀⟩
  simp only [Config.revInitAt, Credential.multiGame, Credential.honestGame] at hs₀
  supp_cases hs₀ with ⟨akeys, -, ⟨mpks, h₀⟩, hh, ⟨apub, authKeys⟩, -, hseq⟩
  rcases hseq with ⟨rfl, rfl⟩
  rcases hh with ⟨f, hf, hfeq⟩; cases hfeq
  have hf0 := (ProbComp.mem_support_pi_iff _ f).mp hf 0
  supp_cases hf0 with ⟨⟨pk0, sk0⟩, hks0, hf0eq⟩
  have hst0 : (f 0).2 = ⟨pk0, sk0, [], [], [], []⟩ := by rw [hf0eq]
  revert z hz
  unfold honestRevokeAdv
  -- 1. honestIssue 0
  refine forall_runState_bind fun oi s₁ h₁ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.revOracle, Credential.honestOracle,
    cfg, soundCfg, hst0, show decide ((0 : Fin 2) = 1) = false from rfl] at h₁
  supp_cases h₁ with ⟨⟨_, _⟩, ⟨⟨ist, req⟩, hreq, o, ho, hm⟩, rfl, rfl⟩
  obtain ⟨resp, cred, rfl, hfin, hv, hbal⟩ := hcorr.issue hpp hks0 hreq ho
  simp only [hfin] at hm
  supp_cases hm with ⟨rfl, rfl⟩
  -- 2. challenge
  refine forall_runState_bind fun ⟨p, sctx⟩ s₂ h₂ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq,
    Moderation.handler, Moderation.issue, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, Auth.oracle, Auth.issueOracle,
    cfg, soundCfg, Deploy.lookup, pure_bind] at h₂
  supp_cases h₂ with ⟨⟨rfl, rfl⟩, rfl⟩
  -- 3. honestSpend with refund `some 0`
  refine forall_runState_bind fun os s₃ h₃ => ?_
  have hbupd : (soundAct.balance cred).update 1 0 = some (0 : U16) := by
    rw [Balance.update_eq_some_iff, hbal]; decide
  simp only [ProbOracleComp.runState_query, StateT.run, Config.revOracle, Option.getD_some,
    cfg, soundCfg, Config.SpendPreOk, Moderation.Deployment.CapOk,
    Moderation.Deployment.nextParams, Moderation.Fixes.all, id_eq, implies_true, Fin.zero_le,
    and_self, ↓reduceIte, Auth.verifyOracle, Deploy.lookup, Auth.State.log_issued,
    Auth.State.log_init, List.nil_append, List.mem_singleton, decide_true, pure_bind,
    Credential.honestOracle, Function.update_self, Credential.HonestState.addNote,
    List.getElem?_cons_zero, show (1 : U16).val = 1 from rfl, show (0 : U16).val = 0 from rfl,
    hbupd, Option.isSome_some] at h₃
  supp_cases h₃ with ⟨⟨ores, hst₁⟩, ⟨op, hop, hh⟩, h₃⟩
  obtain ⟨ps, pres, rfl, hver⟩ := hcorr.present hv (by simp [hbal]) hop
  simp only [hver, true_and, List.not_mem_nil, not_false_eq_true, ↓reduceIte] at hh
  supp_cases hh with ⟨ou, hou, hh⟩
  obtain ⟨upd, cred', rfl, -, hfin', -, hbal'⟩ := hcorr.update hv hop hbupd hou
  simp only [hfin'] at hh
  supp_cases hh with ⟨rfl, rfl⟩
  simp only [Auth.issueOracle, pure_bind] at h₃
  supp_cases h₃ with ⟨rfl, rfl⟩
  -- 4. deliver
  refine forall_runState_bind fun ok s₄ h₄ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq,
    Moderation.handler, Moderation.verify, Moderation.Deployment.DeliverOk,
    Moderation.State.Issued, Moderation.State.Answered, Moderation.Deployment.present,
    Moderation.State.addChallenge, Moderation.State.init,
    Moderation.Fixes.all, id_eq, cfg, soundCfg, Auth.oracle, Auth.verifyOracle, Deploy.lookup,
    Auth.State.log_issued, Auth.State.log_verified, Auth.State.log_init,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    List.nil_append, List.mem_append, List.mem_singleton, exists_eq_left, List.not_mem_nil,
    false_and, exists_false, not_false_eq_true, and_self, implies_true, ↓reduceIte, or_true,
    decide_true, pure_bind] at h₄
  supp_cases h₄ with ⟨rfl, rfl⟩
  -- 5. reveal 0 0
  refine forall_runState_bind fun oc s₅ h₅ => ?_
  simp only [ProbOracleComp.runState_query, StateT.run, Config.revOracle, Credential.honestOracle,
    Function.update_self, List.set_cons_zero, List.getElem?_cons_zero, pure_bind] at h₅
  supp_cases h₅ with ⟨rfl, rfl⟩
  -- 6. pure
  intro z hz
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hz
  subst hz
  simp [hbal']

/-! ### Perfect-privacy 16-bit witness and `PairRule` sharpness -/

/-- The perfectly simulatable Endorsement witness (`ihatSimAdv = 0`). -/
noncomputable abbrev privIhat : Endorsement.IhatPrivScheme (toyIhatCarriers Unit) :=
  toyIhatPriv Unit

/-- Carrier types of the 16-bit privacy-witness Credential scheme. -/
abbrev privActTypes : Credential.ActTypes :=
  Credential.voleActTypes Credential.Witness.privTypes

/-- The perfectly simulatable 16-bit `voleAct` witness (`actSimAdv = 0`). -/
noncomputable abbrev privAct : Credential.ActPrivScheme 16 privActTypes :=
  Credential.voleAct 16 .full Credential.Witness.privPrims

/-- Origin-separating binding for the privacy witness (`Fin 2` Moderators, `Unit` request). -/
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
        fin_cases i <;> fin_cases j <;> simp_all [privBind] }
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
        cases b <;> fin_cases i <;> fin_cases j <;> simp_all }
  multiple := le_rfl
  sameModerator _ _ := rfl
  sameGrant _ _ := rfl
  different _ _ h := h

/-- On `(privIhat, privAct)`, end-to-end unlinkability holds with advantage **zero** for every
schedule, every `rule ≠ .individual`, and every dynamic `E2EPrivAdversary`. -/
theorem priv_e2e_unlinkability_eq_zero {u v k : ℕ} {σ₁ σ₂ : Type}
    (P : Endorsement.Schedule privIhat.toIhatScheme privBind u v)
    (rule : Credential.PairRule) (hrule : rule ≠ .individual)
    (A : E2EPrivAdversary (CT := privActTypes) privIhat P 16 k σ₁ σ₂) :
    e2ePrivAdv privIhat privAct P rule A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := e2e_unlinkability_dynamic privIhat privAct P rule hrule A 0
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

/-- Sharpness of `rule ≠ .individual` on the very same `(privIhat, privAct)` pair: switching to
`PairRule.individual` yields end-to-end distinguishing advantage `1`. -/
theorem priv_e2e_selective_failure_eq_one (c : U16) (k : ℕ) :
    let A : SeqPrivAdversary privIhat crossChallenge.plan 16 (k + 2) Unit :=
      ⟨fun _ => pure ((), none),
       fun _ => Credential.selectiveFailureAdv privAct.toActScheme false () c k⟩
    e2ePrivAdv privIhat privAct crossChallenge.plan .individual A.toE2E = 1 :=
  e2e_selective_failure_links privIhat privAct
    (Credential.voleAct_correct 16 .full (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl))
    crossChallenge.plan false () c k

end Witness

end MoleSpec.Composed
