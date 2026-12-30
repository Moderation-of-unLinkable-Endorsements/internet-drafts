module

public import MoleSpec.Composed.Discharge
public import MoleSpec.Composed.Witness.Privacy
public import MoleSpec.Credential.Attacks
public import MoleSpec.Deploy.Instances
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: consistency witnesses and non-degeneracy checks

This module exhibits multi-Anchor (`N = 2`), multi-Moderator (`M = 2`), multi-Relying-Party
(`RP = Fin 2 × Bool`, two per Moderator), 16-bit (`U16`) consistency models inhabiting the
hypotheses of the composed security and privacy theorems, together with live-key binding and
dynamic-`IssueReq` privacy sanity checks. (The general `voleAct_publicNullifier` bridge and
polymorphic primitive-discharge theorems live in `MoleSpec.Composed.Discharge`.)

* `Witness.soundCfgOf` (parameterized by an arbitrary Credential signature scheme `sig` and
  `maxAllowedTopUp`), `Witness.soundCfg` (per-RP keys, `echoSig 16`, `maxAllowedTopUp = 0`), and
  `Witness.sharedCfg` (shared platform keys per Moderator, `echoSig 16`, `maxAllowedTopUp = 0`):
  combine a salted, proof-free `IhatScheme` with key-dependent random-function-table nullifier
  derivation (`toyIhat`), an injective two-stage `Binding` (`soundBind_injective`), 16-bit
  `Credential.voleAct` over `Credential.Witness.soundPrimsOf` (correct when `sig` is correct, with
  `distAdvantage = 0`, `ksAdv = 0` and `bindAdv = 0`), and `Deploy.lookup` (complete, with
  `ufAdv = 0`).
  * **Honest-run non-degeneracy:** `honest_run_succeeds` runs the honest Endorsement Client
    (`issueReq → endorse → finalizeIssue → redeemReq`) and Credential/Moderation flow
    (`redeemIssue → challenge → spend → deliver → authorize → finalize`) at Moderator `0` with
    `maxTopUp = 0` while corrupting Moderator `1`, checking `soundAct.balance cred' = 1` and
    succeeding with probability `1`. `honest_revoke_run_succeeds` runs
    `honestIssue → challenge → honestSpend (some 0) → deliver → authorize 0 → finalize → reveal`
    in `revGame`, obtaining a balance-`0` replacement Credential and `st.mod.updates.length = 1`
    with probability `1` (note `honestSpend` settles the Credential update atomically, while
    `finalize` exercises Moderation-layer `.refund` verification and bookkeeping only).
  * **Scope disclaimer (hypothesis inhabitation, not tightness):** `toyIhat` uses a trivial
    always-accepting signature and proof verifier, so a 1-query `redeemIssue` adversary achieves
    `ihatOneMoreAdv = 1` and a 1-query `ComposedBinder` achieves `Pr[bindingExp] = 1` (despite
    `soundBind_injective`). `Credential.Witness.soundPrims` uses `Credential.Witness.echoSig 16`
    (`Sg := Option (SoundTag 16)`, `default = none`), which is message-binding and rejects
    `dummyForgery` (so the 0-query adversary `fun _ => pure ()` gives `sigUfAdv = 0` in
    `sound_zero_query_cons_sigUfAdv_eq_zero` and `sound_zero_query_rev_sigUfAdv_eq_zero`), **not**
    EUF-CMA-secure (a 0-query forger `fun _ => pure (m, some m)` wins with probability `1`; no
    deterministic public-key verifier is unforgeable against unbounded adversaries). Thus
    `sound_rate_limit_u16*`, `sound_rate_limit_binary`, `sound_S3a_ideal*`, `sound_S3b_ideal`, and
    `sound_S6_le_sigUfAdv*` are hypothesis-inhabitation and term-vanishing checks, not tightness
    claims; `soundCfgOf` isolates `sig` cleanly for any EUF-CMA-secure signature scheme. By
    contrast, `Deploy.lookup` genuinely has `ufAdv = 0` (and hence `eufAdv = 0`), so all 13
    Moderation/single-use games in `sound_moderation_games_eq_zero` are won with probability `0`.
* **Live-key binding sanity check (`pkCfg`, `constBind`):** `pkIhat n` samples uniform Anchor keys
  in `Fin (n + 1)` with a key-checking signature and a complete `anchors`-checking redemption proof
  system (`pkIhat_redeem_complete`). On the `PolicyHonest` deployment `pkCfg n` with constant
  binding `constBind n`, `constBind_replay_S3a_eq_one` and `constBind_replay_S3b_eq_one` prove that
  direct replay wins `Config.bindingExp` with probability `1` for every `n : ℕ` (confirming that
  `bindingExp` does not mask a broken `cfg.bind` under high-entropy Anchor keys).
* **Perfect-privacy witnesses** (re-exported from `MoleSpec.Composed.Witness.Privacy`):
  `toyIhatPriv` draws each token's `NfKey` uniformly from `(Bool × Fin 65536) → Bool`, giving
  `ihatSimAdv = 0` for **every** `Endorsement.Schedule` (`toyIhatPriv_simAdv_eq_zero`). Paired with
  16-bit `voleAct` over `Credential.Witness.privPrims 16` (`actSimAdv = 0`, `IssueReq = Unit`),
  `e2ePrivAdv = 0` under `rule ≠ .individual` (including concrete `P_GRANT`, `P_CROSS`, and
  `P_MULTI` challenges), while under `PairRule.individual`, `e2ePrivAdv = 1` (including positive
  spend `s ≤ c.val`). Because `privBind` has `IssueReq = Unit`, `dynPrivAct` adds a `Com = Opn =
  Bool` perfectly hiding commitment (`com _ _ o = o`, `openGen = ProbComp.uniform Bool`) with
  injective `dynPrivBind` so `withReqs` is nontrivial (`dynPriv_withReqs_nontrivial`), and
  `dynPriv_issueBatch_P_CROSS_eq_zero` exercises `e2e_P_CROSS_dynamic` on `dynIssueBatchAdv`
  calling `issueBatch`. (Note: `Deploy.lookup` uses a global counter and is used only for
  unforgeability, not privacy.)
-/

@[expose] public section

namespace MoleSpec.Composed.Witness

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### Multi-Anchor, multi-Moderator, multi-RP 16-bit correctness and inhabitation model -/

/-- The `IssueReq` type of `Credential.Witness.soundTypesOf 16` (`Bool × Bool × Balance 16`). -/
abbrev soundReq : Type := Credential.Witness.SoundCom 16

/-- The 16-bit `voleAct` scheme over `Credential.Witness.soundPrimsOf 16 .full sig` for an
arbitrary signature scheme `sig`. -/
noncomputable abbrev soundActOf {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (Credential.Witness.SoundTag 16) Sg) :
    Credential.ActScheme 16
      (Credential.voleActTypes (Credential.Witness.soundTypesOf 16 SPK SSK Sg)) :=
  (Credential.voleAct 16 .full (Credential.Witness.soundPrimsOf 16 .full sig)).toActScheme

/-- `PublicNullifier` witness for `soundActOf sig`. -/
noncomputable def soundPnfOf {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (Credential.Witness.SoundTag 16) Sg) :
    PublicNullifier (soundActOf sig) :=
  voleAct_publicNullifier 16 .full (Credential.Witness.soundPrimsOf 16 .full sig)

/-- Carriers for the 2-Anchor, 2-Moderator, 4-RP (`Fin 2 × Bool`) deployment with per-RP
authenticator keys, `ℕ` lookup identifiers, and an arbitrary Credential signature scheme's key and
signature types. -/
abbrev soundCarriersOf (SPK SSK Sg : Type) : Carriers :=
  voleCarriers (toyIhatCarriers soundReq) (Credential.Witness.soundTypesOf 16 SPK SSK Sg)
    (Fin 2 × Bool) Unit Unit (Fin 2 × Bool) ℕ

/-- The 16-bit `voleAct` scheme over `Credential.Witness.soundPrims 16 .full` (instantiated with
the message-binding, non-EUF-CMA `echoSig 16`). -/
noncomputable abbrev soundAct :
    Credential.ActScheme 16 (Credential.voleActTypes (Credential.Witness.soundTypes 16)) :=
  soundActOf (Credential.Witness.echoSig 16)

/-- `PublicNullifier` witness for `soundAct`. -/
noncomputable def soundPnf : PublicNullifier soundAct :=
  soundPnfOf (Credential.Witness.echoSig 16)

/-- Carriers for the concrete `echoSig 16` 2-Anchor, 2-Moderator, 4-RP (`Fin 2 × Bool`) deployment
with per-RP authenticator keys and `ℕ` lookup identifiers. -/
abbrev soundCarriers : Carriers :=
  soundCarriersOf Unit Unit (Option (Credential.Witness.SoundTag 16))

/-- Carriers for the shared-platform-key variant (`KeyIdx = Fin 2`, so the two Relying Parties of
each Moderator share one authenticator key). -/
abbrev sharedCarriers : Carriers :=
  voleCarriers (toyIhatCarriers soundReq) (Credential.Witness.soundTypes 16)
    (Fin 2) Unit Unit (Fin 2 × Bool) ℕ

/-- Injective two-stage binding for `Fin 2` Moderators and `soundReq` issuance requests. -/
def soundBind : Endorsement.Binding (toyIhatCarriers soundReq) (Fin 2) soundReq where
  red m := decide (m = 1)
  digest _ req := req

/-- `soundBind.bind` is strictly injective (so `crAdv = 0`). -/
theorem soundBind_injective : Function.Injective soundBind.bind := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  simp only [Endorsement.Binding.bind, soundBind, Prod.mk.injEq] at h
  obtain ⟨hm, rfl⟩ := h
  fin_cases m₁ <;> fin_cases m₂ <;> simp at hm ⊢

/-- Deduplicated two-Anchor policy with `presentationLimit = 2`, well formed and honest for every
pair of sampled Anchor public keys `pks : Fin 2 → Bool`. Because `toySig.keyGen` samples uniform
`Bool` keys, `pks 0 = pks 1` occurs with probability `1/2`, collapsing `twoAnchorPolicy pks` to a
1-Anchor policy in that case (and `pks = (true, true)` occurs with probability `1/4`). -/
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

/-- 2-Anchor, 2-Moderator, 4-RP composed configuration with per-RP `Deploy.lookup` keys,
parameterized by an arbitrary Credential signature scheme `sig` and Moderator-side `maxTopUp` cap.
(`toyIhat` still uses an always-accepting signature and proof verifier, so the Endorsement layer is
an inhabitation/correctness witness only; `auth` genuinely has `ufAdv = 0`, and `spendChal` is
constant `()`.) -/
noncomputable def soundCfgOf {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (Credential.Witness.SoundTag 16) Sg)
    (fixes : Moderation.Fixes) (initBal maxTopUp : U16) :
    Config (soundCarriersOf SPK SSK Sg) 2 2 where
  ihat := toyIhat soundReq
  act := soundActOf sig
  auth := Deploy.lookup (Fin 2 × Bool) (Msg (soundCarriersOf SPK SSK Sg) 2)
  deploy := ⟨id, Prod.fst, fixes⟩
  rpsOf m := [(m, false), (m, true)]
  mem_rpsOf m r := by rcases r with ⟨m', b⟩; cases b <;> simp [eq_comm]
  rpsOf_nodup _ := by simp
  bind := soundBind
  policy _ := twoAnchorPolicy
  credCtx m := decide (m = 1)
  initBal _ := initBal
  maxAllowedTopUp _ _ := maxTopUp
  spendChal _ _ _ := ()

/-- Concrete 2-Anchor, 2-Moderator, 4-RP composed configuration with per-RP `Deploy.lookup` keys,
`Credential.Witness.echoSig 16` (message-binding, **not** EUF-CMA-secure), and `maxAllowedTopUp =
0`. (`toyIhat` uses an always-accepting signature and verifier; inhabitation and correctness
witness only for Endorsement and Credential, genuinely `ufAdv = 0` for `auth`.) -/
noncomputable def soundCfg (fixes : Moderation.Fixes) (initBal : U16) :
    Config soundCarriers 2 2 :=
  soundCfgOf (Credential.Witness.echoSig 16) fixes initBal 0

/-- Concrete 2-Anchor, 2-Moderator, 4-RP composed configuration with shared platform keys (one
`Deploy.lookup` key index per Moderator, shared by its two Relying Parties) and
`maxAllowedTopUp = 0`. -/
noncomputable def sharedCfg (fixes : Moderation.Fixes) (initBal : U16) :
    Config sharedCarriers 2 2 where
  ihat := toyIhat soundReq
  act := soundAct
  auth := Deploy.lookup (Fin 2) (Msg sharedCarriers 2)
  deploy := ⟨Prod.fst, id, fixes⟩
  rpsOf m := [(m, false), (m, true)]
  mem_rpsOf m r := by rcases r with ⟨m', b⟩; cases b <;> simp [eq_comm]
  rpsOf_nodup _ := by simp
  bind := soundBind
  policy _ := twoAnchorPolicy
  credCtx m := decide (m = 1)
  initBal _ := initBal
  maxAllowedTopUp _ _ := 0
  spendChal _ _ _ := ()

/-- `soundCfg` satisfies `PolicyHonest` at every Moderator for every Anchor key vector. -/
theorem sound_policyHonest (fixes : Moderation.Fixes) (initBal : U16) (m : Fin 2)
    (pks : Fin 2 → Bool) : (soundCfg fixes initBal).PolicyHonest m pks :=
  ⟨twoAnchorPolicy_wf pks, twoAnchorPolicy_honest pks⟩

/-- `soundCfg` has `maxRps = 2`, so `authAdv` makes at most `2 * q` queries. -/
theorem sound_maxRps (fixes : Moderation.Fixes) (initBal : U16) :
    (soundCfg fixes initBal).maxRps = 2 := by
  simp [Config.maxRps, soundCfg, soundCfgOf, List.finRange_succ, List.finRange_zero]

/-- On `soundCfg`, `authAdv` makes at most `2 * q` authenticator queries for any `q`-query
adversary `A`. -/
theorem sound_isQueryBounded_authAdv {β : Type} (fixes : Moderation.Fixes) (initBal : U16)
    {A : Adversary soundCarriers 2 2 β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apub : Unit) : ((soundCfg fixes initBal).authAdv A apub).IsQueryBounded (2 * q) := by
  simpa [sound_maxRps] using (soundCfg fixes initBal).isQueryBounded_authAdv hA apub

/-! ### Instantiations of the composed security theorems -/

/-- Hypothesis-inhabitation and term-vanishing check for `e2e_rate_limit_u16` on `soundCfgOf sig`
for an arbitrary Credential signature scheme `sig` and `maxTopUp` cap: `ufAdv`, `distAdvantage`,
`ksAdv` and `bindAdv` all vanish, leaving `ihatOneMoreAdv` and `sigUfAdv sig`. Note that `toyIhat`
has an always-accepting signature and verifier (so a 1-query `redeemIssue` adversary gets
`ihatOneMoreAdv = 1`); the Credential term `sigUfAdv sig` is small whenever `sig` is
EUF-CMA-secure against `consSigReduction`. -/
theorem sound_rate_limit_u16_of {SPK SSK Sg β : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (Credential.Witness.SoundTag 16) Sg)
    (initBal maxTopUp : U16) (m : Fin 2) (A : Adversary (soundCarriersOf SPK SSK Sg) 2 2 β) :
    let cfg := soundCfgOf sig Moderation.Fixes.all initBal maxTopUp
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.sigUfAdv sig
          (Credential.consSigReduction 16 (Credential.Witness.soundPrimsOf 16 .full sig)
            (pure ((), ())) Credential.Witness.soundExtractor (cfg.actAdv m A)) := by
  intro cfg
  have h := e2e_rate_limit_u16 cfg rfl rfl rfl (Or.inl rfl) m A
  rw [show cfg.auth.ufAdv (cfg.authAdv A) = 0 from Deploy.lookup_ufAdv _, add_zero] at h
  exact h.trans (add_le_add_right
    (Credential.Witness.sound_conservation_le_sigUfAdv sig (cfg.actAdv m A)) _)

/-- Hypothesis-inhabitation check for `e2e_rate_limit_u16` on `soundCfg` (`echoSig 16`,
`maxAllowedTopUp = 0`): `ufAdv`, `distAdvantage`, `ksAdv` and `bindAdv` all vanish, leaving only
`ihatOneMoreAdv` and `sigUfAdv (echoSig 16)`. Not a tightness claim: `toyIhat` always accepts
(1-query `ihatOneMoreAdv = 1`) and `echoSig 16` is message-binding, **not** EUF-CMA-secure. -/
theorem sound_rate_limit_u16 {β : Type} (initBal : U16) (m : Fin 2)
    (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[rateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.sigUfAdv (Credential.Witness.echoSig 16)
          (Credential.consSigReduction 16 (Credential.Witness.soundPrims 16 .full)
            (pure ((), ())) Credential.Witness.soundExtractor (cfg.actAdv m A)) :=
  sound_rate_limit_u16_of (Credential.Witness.echoSig 16) initBal 0 m A

/-- Hypothesis-inhabitation check for `e2e_rate_limit_u16_noTopUp` on `soundCfg` (which enforces
`maxAllowedTopUp = 0`, removing `corruptPresentedTopUp`). Not a tightness claim: `toyIhat` always
accepts and `echoSig 16` is message-binding, **not** EUF-CMA-secure. -/
theorem sound_rate_limit_u16_noTopUp {β : Type} (initBal : U16) (m : Fin 2)
    (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[noTopUpRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.sigUfAdv (Credential.Witness.echoSig 16)
          (Credential.consSigReduction 16 (Credential.Witness.soundPrims 16 .full)
            (pure ((), ())) Credential.Witness.soundExtractor (cfg.actAdv m A)) := by
  intro cfg
  have h := e2e_rate_limit_u16_noTopUp cfg rfl rfl rfl (Or.inl rfl) m (fun _ => rfl) A
  rw [show cfg.auth.ufAdv (cfg.authAdv A) = 0 from Deploy.lookup_ufAdv _, add_zero] at h
  exact h.trans (add_le_add_right
    (Credential.Witness.sound_conservation_le_sigUfAdv (Credential.Witness.echoSig 16)
      (cfg.actAdv m A)) _)

/-- Hypothesis-inhabitation check for `e2e_rate_limit_binary` on `soundCfg` with
`initBal = Standing.ok.toBalance` (`ufAdv` vanishes). Not a tightness claim: `toyIhat` always
accepts (1-query `ihatOneMoreAdv = 1`) and `echoSig 16` is message-binding, **not**
EUF-CMA-secure. -/
theorem sound_rate_limit_binary {β : Type} (m : Fin 2) (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all Standing.ok.toBalance
    Pr[binaryRateLimitGame cfg m A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  intro cfg
  have h := e2e_rate_limit_binary cfg rfl rfl rfl (Or.inl rfl) m rfl A
  rwa [show cfg.auth.ufAdv (cfg.authAdv A) = 0 from Deploy.lookup_ufAdv _, add_zero] at h

/-- On `soundCfg` (`echoSig 16`), the `sigUfAdv` term of `sound_rate_limit_u16` equals `0` for the
0-query adversary `fun _ => pure ()` because `dummyForgery` carries `default = none` (note
`echoSig 16` itself is **not** EUF-CMA-secure against arbitrary forgers). -/
theorem sound_zero_query_cons_sigUfAdv_eq_zero (initBal : U16) (m : Fin 2) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Credential.sigUfAdv (Credential.Witness.echoSig 16)
      (Credential.consSigReduction 16 (Credential.Witness.soundPrims 16 .full)
        (pure ((), ())) Credential.Witness.soundExtractor
        (cfg.actAdv m (fun _ => pure ()))) = 0 := by
  intro cfg
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [OracleGame.run, Credential.sigGame, Credential.consSigReduction,
    Credential.Reduction.adv, Credential.consLogRed, Credential.extractSetup,
    Config.actAdv, Config.actMultiAdv, Credential.multiConsReduction,
    Credential.Witness.soundPrims, Credential.Witness.soundPrimsOf, Credential.Witness.echoSig,
    ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
    ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_lift, bind_assoc, pure_bind] at ho
  supp_cases ho with ⟨_, -, _, -, _, -, rfl⟩
  rfl

/-- On `soundCfg` (`echoSig 16`), the `sigUfAdv` term of `sound_S6_le_sigUfAdv` equals `0` for the
0-query adversary `fun _ => pure ()` because `dummyForgery` carries `default = none` (note
`echoSig 16` itself is **not** EUF-CMA-secure against arbitrary forgers). -/
theorem sound_zero_query_rev_sigUfAdv_eq_zero (initBal : U16) (m : Fin 2) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Credential.sigUfAdv (Credential.Witness.echoSig 16)
      (Credential.revSigReduction 16 (Credential.Witness.soundPrims 16 .full)
        (pure ((), ())) Credential.Witness.soundExtractor
        (cfg.revActAdv soundPnf m (fun _ => pure ()))) = 0 := by
  intro cfg
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [OracleGame.run, Credential.sigGame, Credential.revSigReduction,
    Credential.Reduction.adv, Credential.revLogRed, Credential.extractSetup,
    Config.revActAdv, Config.revActMultiAdv, Credential.multiHonestReduction,
    Credential.Witness.soundPrims, Credential.Witness.soundPrimsOf, Credential.Witness.echoSig,
    ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
    ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_lift, bind_assoc, pure_bind] at ho
  supp_cases ho with ⟨_, -, _, -, _, -, rfl⟩
  rfl

/-- Live-key honest target redemption for `soundCfg` using `twoAnchorPolicy pks` and a given
Credential issuance request `req` at Moderator `0`. -/
def soundTargetAt (pks : Fin 2 → Bool) (req : soundReq) :
    Endorsement.Target (toyIhat soundReq) (Fin 2) soundReq where
  intent := (0, req)
  policy := twoAnchorPolicy pks
  issuer := ⟨0, (twoAnchorPolicy_wf pks).length_anchorSet_pos⟩
  index := ⟨0, by simp [twoAnchorPolicy]⟩
  valid := twoAnchorPolicy_wf pks
  showCap := rfl
  anchorCap := rfl

/-- Concrete three-phase `ComposedBinder` on `soundCfg`: stage 0 samples a fresh `soundAct.issueReq`
and selects the live `twoAnchorPolicy pub.anchorPKs` via `soundTargetAt`; stage 1 requests a
signature from live Anchor `0` via `Query.endorse`; stage 2 halts. -/
noncomputable def soundBinder (fixes : Moderation.Fixes) (initBal : U16) :
    ComposedBinder (soundCfg fixes initBal) Unit Unit where
  choose pub := do
    let (_, req) ← ProbOracleComp.sample (soundAct.issueReq pub.actPP (pub.modPKs 0) false initBal)
    pure ((), some (soundTargetAt pub.anchorPKs req))
  issue _ _ c := do
    let os ← ProbOracleComp.query (spec := Spec soundCarriers 2 2) (.endorse ⟨0, ⟨c, ()⟩, false⟩)
    match os with
    | none => pure ((), none)
    | some s => pure ((), some ⟨s, rfl⟩)
  run _ _ _ := pure ()

/-- Hypothesis-inhabitation check for `e2e_S3a_ideal` on `soundCfg` (injective `soundBind`, zero
collision term). Not a tightness claim: `toyIhat`'s redemption verifier always returns `true`, so a
1-query attacker achieves `Pr[bindingExp] = 1` (and `ihatMalleateAdv = 1`) on `soundCfg`. -/
theorem sound_S3a_ideal {σ₀ σ₁ : Type}
    (A : ComposedBinder (soundCfg Moderation.Fixes.all 1) σ₀ σ₁) :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.bindingExp A Prod.snd] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
            (cfg.bindingRedAt snap.state snap.aux T A Prod.snd) : ℝ) := by
  intro cfg
  refine (e2e_S3a_ideal cfg soundBind_injective A).trans_eq (tsum_congr fun snap => ?_)
  cases snap.target <;> rfl

/-- Hypothesis-inhabitation check for `e2e_S3b_ideal` on `soundCfg` (injective `soundBind`, zero
collision term). Not a tightness claim: `toyIhat`'s redemption verifier always returns `true`, so a
1-query attacker achieves `Pr[bindingExp] = 1` (and `ihatMalleateAdv = 1`) on `soundCfg`. -/
theorem sound_S3b_ideal {σ₀ σ₁ : Type}
    (A : ComposedBinder (soundCfg Moderation.Fixes.all 1) σ₀ σ₁) :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.bindingExp A Prod.fst] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
            (cfg.bindingRedAt snap.state snap.aux T A Prod.fst) : ℝ) := by
  intro cfg
  refine (e2e_S3b_ideal cfg soundBind_injective A).trans_eq (tsum_congr fun snap => ?_)
  cases snap.target <;> rfl

/-- Concrete instantiation of `sound_S3a_ideal` on `soundBinder` (confirming `ComposedBinder` is
inhabited by a live-key, `Query.endorse`-calling binder; same `toyIhat` disclaimer as
`sound_S3a_ideal`). -/
theorem sound_S3a_ideal_binder :
    let cfg := soundCfg Moderation.Fixes.all 1
    let A := soundBinder Moderation.Fixes.all 1
    Pr[cfg.bindingExp A Prod.snd] ≤
      ∑' snap, (ProbComp.eval (cfg.bindingPrep A) snap).toReal *
        match snap.target with
        | none => (0 : ℝ)
        | some T =>
          (Endorsement.ihatMalleateAdv cfg.ihat cfg.bind T
            (cfg.bindingRedAt snap.state snap.aux T A Prod.snd) : ℝ) :=
  sound_S3a_ideal (soundBinder Moderation.Fixes.all 1)

/-- On `soundCfg` with `Fixes.all`, all 13 single-use and Moderation-layer security games
(`S5_game`, `spendContext_game`, `S7_game`, `S7_payload_game`, `S7_cred_game`, `S7_origin_game`,
`S8_game`, `S8_nullifier_game`, `S9_game`, `S10_game`, `S10_revoke_game`, `S10_unfunded_game`, and
`S10b_game`) are won by the adversary with probability zero (since `Deploy.lookup` genuinely has
`ufAdv = 0`, and hence `eufAdv = 0` by `AuthScheme.eufAdv_le_ufAdv`). -/
theorem sound_moderation_games_eq_zero {β : Type} (initBal : U16)
    (A : Adversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[S5_game cfg A] = 0 ∧ Pr[spendContext_game cfg A] = 0 ∧ Pr[S7_game cfg A] = 0 ∧
      Pr[S7_payload_game cfg A] = 0 ∧ Pr[S7_cred_game cfg A] = 0 ∧ Pr[S7_origin_game cfg A] = 0 ∧
      Pr[S8_game cfg A] = 0 ∧ Pr[S8_nullifier_game cfg A] = 0 ∧ Pr[S9_game cfg A] = 0 ∧
      Pr[S10_game cfg A] = 0 ∧ Pr[S10_revoke_game cfg A] = 0 ∧ Pr[S10_unfunded_game cfg A] = 0 ∧
      Pr[S10b_game cfg A] = 0 := by
  intro cfg
  have huf : cfg.auth.ufAdv (cfg.authAdv A) = 0 := Deploy.lookup_ufAdv _
  have h0 : ∀ {e : Experiment}, Pr[e] ≤ cfg.auth.ufAdv (cfg.authAdv A) → Pr[e] = 0 :=
    fun h => le_antisymm (h.trans_eq huf) ENNReal.toReal_nonneg
  have he0 : ∀ {e : Experiment}, Pr[e] ≤ cfg.auth.eufAdv (cfg.authAdv A) → Pr[e] = 0 :=
    fun h => h0 (h.trans (cfg.auth.eufAdv_le_ufAdv _))
  exact ⟨e2e_S5 cfg A, h0 (e2e_spend_context cfg A), h0 (e2e_S7 cfg A),
    he0 (e2e_S7_payload cfg A), h0 (e2e_S7_cred cfg A), h0 (e2e_S7_origin cfg (Or.inl rfl) A),
    e2e_S8 cfg rfl A, he0 (e2e_S8_nullifier cfg rfl A), e2e_S9_eq_zero cfg rfl A,
    h0 (e2e_S10 cfg rfl rfl A), h0 (e2e_S10_revoke cfg rfl rfl (Or.inl rfl) A),
    h0 (e2e_S10_revoke_all_zero cfg rfl A), h0 (e2e_S10b cfg A)⟩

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

/-- Hypothesis-inhabitation and term-vanishing check for `e2e_S6` on `soundCfgOf sig` for an
arbitrary correct Credential signature scheme `sig` and `maxTopUp` cap: `ufAdv`, `distAdvantage`,
`ksAdv` and `bindAdv` all vanish, leaving `sigUfAdv sig` (small whenever `sig` is EUF-CMA-secure
against `revSigReduction`). -/
theorem sound_S6_le_sigUfAdv_of {SPK SSK Sg β : Type} [Inhabited Sg]
    {sig : Signature.Scheme SPK SSK (Credential.Witness.SoundTag 16) Sg} (hsig : sig.Correct)
    (initBal maxTopUp : U16) (m : Fin 2) (A : RevAdversary (soundCarriersOf SPK SSK Sg) 2 2 β) :
    let cfg := soundCfgOf sig Moderation.Fixes.all initBal maxTopUp
    Pr[S6_game cfg (soundPnfOf sig) m A] ≤
      Credential.sigUfAdv sig
        (Credential.revSigReduction 16 (Credential.Witness.soundPrimsOf 16 .full sig)
          (pure ((), ())) Credential.Witness.soundExtractor
          (cfg.revActAdv (soundPnfOf sig) m A)) := by
  intro cfg
  have h := e2e_S6 cfg (Credential.Witness.sound_voleAct_correct 16 .full hsig)
    (soundPnfOf sig) m A
  rw [show cfg.auth.ufAdv (cfg.revAuthAdv (soundPnfOf sig) A) = 0 from Deploy.lookup_ufAdv _,
    add_zero] at h
  exact h.trans
    (Credential.Witness.sound_revocation_le_sigUfAdv hsig (cfg.revActAdv (soundPnfOf sig) m A))

/-- Hypothesis-inhabitation check for `e2e_S6` on `soundCfg` (`echoSig 16`): `ufAdv`,
`distAdvantage`, `ksAdv` and `bindAdv` all vanish, leaving only `sigUfAdv (echoSig 16)`. Not a
tightness claim: `echoSig 16` is message-binding, **not** EUF-CMA-secure. -/
theorem sound_S6_le_sigUfAdv {β : Type} (initBal : U16) (m : Fin 2)
    (A : RevAdversary soundCarriers 2 2 β) :
    let cfg := soundCfg Moderation.Fixes.all initBal
    Pr[S6_game cfg soundPnf m A] ≤
      Credential.sigUfAdv (Credential.Witness.echoSig 16)
        (Credential.revSigReduction 16 (Credential.Witness.soundPrims 16 .full)
          (pure ((), ())) Credential.Witness.soundExtractor (cfg.revActAdv soundPnf m A)) :=
  sound_S6_le_sigUfAdv_of (Credential.Witness.echoSig_correct 16) initBal 0 m A

/-! ### Live-key binding sanity check: constant `Binding` fails `bindingExp` with probability 1 -/

/-- Carrier types for a `Fin (n + 1)`-keyed Endorsement scheme whose redemption verifier checks
`pf = stmt.anchors` (so a proof is accepted only under the exact Anchor Set it was generated for,
while ignoring `ctxRed` and `chal`). -/
abbrev pkIhatCarriers (n : ℕ) : IhatCarriers where
  PK := Fin (n + 1)
  SK := Fin (n + 1)
  Context := Bool
  Challenge := Unit
  NfKey := Unit
  Nullifier := Unit
  Com := Unit
  Opening := Unit
  Target := Unit
  Sig := Bool × Fin (n + 1)
  IssueProof := Unit
  RedeemProof := List (Fin (n + 1))

/-- Salted key-checking signature over `Fin (n + 1)` (uniform key pair `(k, k)`, `verify` checks
`s.2 = pk`). Sanity-check witness only; not EUF-CMA-secure. -/
noncomputable def pkSig (n : ℕ) :
    Signature.Scheme (Fin (n + 1)) (Fin (n + 1)) Unit (Bool × Fin (n + 1)) :=
  ⟨(fun k => (k, k)) <$> ProbComp.uniform (Fin (n + 1)),
   fun sk _ => do
     let salt ← ProbComp.uniform Bool
     return (salt, sk),
   fun pk _ s => decide (s.2 = pk)⟩

/-- `IhatConfig` for `pkIhatCarriers n` whose `redeemSys` outputs and checks `stmt.anchors`. -/
noncomputable def pkIhatConfig (n : ℕ) : IhatConfig (pkIhatCarriers n) where
  nfKeyGen := pure ()
  deriveNf _ _ _ := ()
  proofFreeIssue := true
  mint := ⟨⟨pure (), fun _ _ => ()⟩, fun _ _ => (), pkSig n,
    ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩⟩
  redeemSys := ⟨IhatRedeemRel (C := pkIhatCarriers n) none none (fun _ _ _ => ())
    ⟨pure (), fun _ _ => ()⟩ (fun _ _ => ()) (pkSig n),
    fun stmt _ => pure stmt.anchors, fun stmt pf => decide (pf = stmt.anchors),
    fun stmt => pure stmt.anchors⟩
  issueRel_iff _ _ := by simp [IhatIssueRel]
  redeemRel_iff _ _ := Iff.rfl

/-- Salted, proof-free `IhatScheme` over `pkIhatCarriers n`. -/
noncomputable def pkIhat (n : ℕ) : Endorsement.IhatScheme (pkIhatCarriers n) where
  cfg := pkIhatConfig n
  proofFree := rfl
  emptyProof := inferInstanceAs (Subsingleton Unit)
  acceptIssue _ _ := rfl
  Salt := Bool
  Body := Fin (n + 1)
  pack := Equiv.refl _
  saltGen := ProbComp.uniform Bool
  saltUniform := ⟨inferInstance, inferInstance, by simp, rfl⟩
  signBody sk _ _ := pure sk
  verifyBody pk _ _ b := decide (b = pk)
  sign_eq _ _ := by simp [pkIhatConfig, pkSig]
  verify_eq _ _ _ _ := rfl

/-- `pkIhat n`'s `anchors`-checking redemption proof system is perfectly complete. -/
theorem pkIhat_redeem_complete (n : ℕ) : (pkIhat n).cfg.redeemSys.Complete := by
  intro stmt _ _ pf hpf
  simp only [pkIhat, pkIhatConfig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpf
  subst hpf
  exact decide_eq_true rfl

/-- Completely constant (broken) two-stage binding on `pkIhatCarriers n`. -/
def constBind (n : ℕ) : Endorsement.Binding (pkIhatCarriers n) (Fin 2) soundReq where
  red _ := false
  digest _ _ := ()

/-- Single-Anchor live policy trusting `pks 0` with `presentationLimit = 1`. -/
def pkPolicy (n : ℕ) (pks : Fin 1 → Fin (n + 1)) : EndorsementPolicy (Fin (n + 1)) Bool :=
  ⟨TokenType.voleIhat, false, 1, [⟨pks 0, ""⟩]⟩

/-- `pkPolicy n pks` is well formed for every `pks`. -/
theorem pkPolicy_wf (n : ℕ) (pks : Fin 1 → Fin (n + 1)) : (pkPolicy n pks).WellFormed :=
  ⟨by simp [pkPolicy], by simp [pkPolicy], by simp [pkPolicy],
   by simp [pkPolicy, EndorsementPolicy.anchorSet]⟩

/-- Carriers for the 1-Anchor, 2-Moderator, 4-RP live-key binding sanity check. -/
abbrev pkCarriers (n : ℕ) : Carriers :=
  voleCarriers (pkIhatCarriers n) (Credential.Witness.soundTypes 16)
    (Fin 2 × Bool) Unit Unit (Fin 2 × Bool) ℕ

/-- `PolicyHonest` deployment with uniform `Fin (n + 1)` Anchor key, `anchors`-checking `pkIhat n`,
and broken constant binding `constBind n`. -/
noncomputable def pkCfg (n : ℕ) : Config (pkCarriers n) 1 2 where
  ihat := pkIhat n
  act := soundAct
  auth := Deploy.lookup (Fin 2 × Bool) (Msg (pkCarriers n) 2)
  deploy := ⟨id, Prod.fst, Moderation.Fixes.all⟩
  rpsOf m := [(m, false), (m, true)]
  mem_rpsOf m r := by rcases r with ⟨m', b⟩; cases b <;> simp [eq_comm]
  rpsOf_nodup _ := by simp
  bind := constBind n
  policy _ := pkPolicy n
  credCtx m := decide (m = 1)
  initBal _ := 1
  maxAllowedTopUp _ _ := 0
  spendChal _ _ _ := ()

/-- `pkCfg n` satisfies `PolicyHonest` at every Moderator for every Anchor key vector. -/
theorem pkCfg_policyHonest (n : ℕ) (m : Fin 2) (pks : Fin 1 → Fin (n + 1)) :
    (pkCfg n).PolicyHonest m pks := by
  refine ⟨pkPolicy_wf n pks, ?_⟩
  simp [pkCfg, pkPolicy, EndorsementPolicy.anchorSet, IHAT.allHonestAnchors]

/-- Direct-replay `ComposedBinder` on `pkCfg n`: stage 0 samples a fresh `soundAct.issueReq` and
targets the live `pkPolicy n pub.anchorPKs` at Moderator `0`; stage 1 obtains the live Anchor's
signature via `Query.endorse`; stage 2 replays `(nf, pf)` verbatim at Moderator `1` under the
flipped request `(!req.1, req.2)`. -/
noncomputable def constBindReplayBinder (n : ℕ) : ComposedBinder (pkCfg n) soundReq soundReq where
  choose pub := do
    let (_, req) ← ProbOracleComp.sample (soundAct.issueReq pub.actPP (pub.modPKs 0) false 1)
    pure (req, some ⟨(0, req), pkPolicy n pub.anchorPKs,
      ⟨0, by simp [pkPolicy, EndorsementPolicy.anchorSet]⟩, ⟨0, Nat.zero_lt_one⟩,
      pkPolicy_wf n pub.anchorPKs, rfl, rfl⟩)
  issue req T c := do
    let os ← ProbOracleComp.query (spec := Spec (pkCarriers n) 1 2) (.endorse ⟨0, ⟨c, ()⟩, false⟩)
    match os with
    | none => pure (req, none)
    | some s =>
      if h : (pkCfg n).ihat.cfg.mint.sig.verify (T.policy.anchorSet[T.issuer])
          ((pkCfg n).ihat.cfg.mint.tag c T.policy.issuanceContext) s = true then
        pure (req, some ⟨s, h⟩)
      else pure (req, none)
  run req nf pf := do
    let _ ← ProbOracleComp.query (spec := Spec (pkCarriers n) 1 2)
      (.redeemIssue 1 (!req.1, req.2) ⟨nf, pf⟩)
    pure ()

private theorem runState_query_run {Q σ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q) (s : σ) :
    ((ProbOracleComp.query q).runState O).run s = O q s := by
  simp only [ProbOracleComp.runState_query]; rfl

open scoped Endorsement in
private theorem constBind_replay_eq_one (n : ℕ) {X : Type} [DecidableEq X]
    (field : Fin 2 × soundReq → X)
    (hne : ∀ req : soundReq, field (0, req) ≠ field (1, (!req.1, req.2))) :
    Pr[(pkCfg n).bindingExp (constBindReplayBinder n) field] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Config.bindingExp, Config.bindingPrep, Config.jointInit, Config.jointInitAt,
    constBindReplayBinder, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, -, akeys, hak, ⟨mpks, cred₀⟩, -, ⟨apub, authKeys⟩, -,
    ⟨ist, req⟩, -, hb⟩
  have hak0 : (akeys 0).sk = (akeys 0).pk := by
    rw [OracleComp.replicateFin_eq_pi] at hak
    have h0 := (ProbComp.mem_support_pi_iff _ akeys).mp hak 0
    simp only [pkCfg, Endorsement.IhatScheme.scheme, commitProveIHAT, pkIhat, pkIhatConfig,
      pkSig, Functor.map_map, ProbComp.eval_map, PMF.mem_support_map_iff] at h0
    obtain ⟨k, -, hk⟩ := h0
    rw [← hk]
  simp only [Config.bindingExpAt, ProbOracleComp.runState_bind,
    runState_query_run, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    Config.jointOracle, IHAT.omufOracle, Endorsement.IhatScheme.scheme, commitProveIHAT,
    pkCfg, pkIhat, pkIhatConfig, pkSig, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ← bind_pure_comp, bind_assoc, pure_bind] at hb
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨salt, -, hb'⟩ := hb
  simp only [pkPolicy, EndorsementPolicy.anchorSet, List.map_cons, List.map_nil, Fin.getElem_fin,
    List.getElem_cons_zero, hak0, decide_true, ↓reduceDIte, ProbOracleComp.runState_pure,
    StateT.run_pure, pure_bind, JointState.anchorPKs, Endorsement.Target.input,
    Endorsement.Target.stmt, Endorsement.Target.derive, Endorsement.deriveAt,
    Endorsement.Binding.params, IhatRedeemStmt.ofParams,
    IHAT.validAnchorSet, IhatConfig.withinCaps, withinCap, List.isEmpty_cons, Bool.not_false,
    List.nodup_singleton, Bool.and_self, le_refl, ↓reduceIte, List.not_mem_nil,
    Credential.modOracle, soundAct, soundActOf, Credential.voleAct,
    Credential.Witness.soundPrimsOf, Credential.Witness.echoSig, bind_assoc] at hb'
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb'
  obtain ⟨_, -, hb''⟩ := hb'
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb''
  subst hb''
  apply decide_eq_true
  exact ⟨_, List.mem_singleton_self _, pkPolicy_wf n (fun k => (akeys k).pk), trivial, hne req⟩

/-- **Live-key `S3a` sanity check:** on `pkCfg n` (uniform `Fin (n + 1)` Anchor key, `PolicyHonest`,
complete `anchors`-checking `redeemSys`, and broken constant `constBind n`), direct replay wins
`Config.bindingExp` for `Prod.snd` with probability `1` for every `n : ℕ`. -/
theorem constBind_replay_S3a_eq_one (n : ℕ) :
    Pr[(pkCfg n).bindingExp (constBindReplayBinder n) Prod.snd] = 1 :=
  constBind_replay_eq_one n Prod.snd fun req h => by
    have h1 := congrArg Prod.fst h
    cases req.1 <;> simp at h1

/-- **Live-key `S3b` sanity check:** on `pkCfg n` (uniform `Fin (n + 1)` Anchor key, `PolicyHonest`,
complete `anchors`-checking `redeemSys`, and broken constant `constBind n`), direct replay wins
`Config.bindingExp` for `Prod.fst` with probability `1` for every `n : ℕ`. -/
theorem constBind_replay_S3b_eq_one (n : ℕ) :
    Pr[(pkCfg n).bindingExp (constBindReplayBinder n) Prod.fst] = 1 :=
  constBind_replay_eq_one n Prod.fst fun _ => by dsimp only; decide

/-! ### Non-degeneracy: complete honest three-layer executions succeed with probability 1 -/

private theorem runMod_eq {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
    [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]
    (cfg : Config K N M) (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag)
    (s : ModMem K M) (a : AuthState K M) :
    cfg.runMod mq s a =
      ((Moderation.handler cfg.deploy mq s).runState (Auth.oracle cfg.auth)).run a := rfl

/-- An honest Client program exercising all three layers of `soundCfg Fixes.all 1`: runs
`toyIhat.scheme.issueReq`, `endorse` at Anchor `0`, `finalizeIssue` on `pub.anchorPKs 0`,
`soundAct.issueReq`, `toyIhat.scheme.redeemReq`, `redeemIssue` at Moderator `0`,
`challenge (0, false) 1 0` (no top-up), `spend`, `deliver`, `authorize` (refund `1`), `finalize`,
and `corruptModerator 1` (leaving Moderator `0` honest), then checks `finalizeUpdate` yields a
replacement Credential of balance `1`. (Because `toySig.verify` always returns `true`,
`commitProveIHAT.redeemReq`'s `findLastMatchIdx?` selects the last entry of `twoAnchorPolicy`, and
`spendChal` is constant `()`.) -/
noncomputable def honestRunAdv : Adversary soundCarriers 2 2 Bool := fun pub => do
  let (ipend, ireq) ← ProbOracleComp.sample ((toyIhat soundReq).scheme.issueReq false)
  let some iresp ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.endorse ⟨0, ireq, false⟩) | pure false
  let some tok := (toyIhat soundReq).scheme.finalizeIssue ipend (pub.anchorPKs 0) false iresp
    | pure false
  let (ist, req) ← ProbOracleComp.sample (soundAct.issueReq pub.actPP (pub.modPKs 0) false 1)
  let some rreq ← ProbOracleComp.sample
    ((toyIhat soundReq).scheme.redeemReq tok
      (soundBind.params (twoAnchorPolicy pub.anchorPKs) (0, req)) 0) | pure false
  let some resp ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.redeemIssue 0 req rreq) | pure false
  let some cred := soundAct.finalizeIssue pub.actPP (pub.modPKs 0) false 1 ist resp | pure false
  let (p, sctx) ← ProbOracleComp.query (spec := Spec soundCarriers 2 2)
    (.challenge (0, false) 1 0)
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
    match soundAct.finalizeUpdate pub.actPP (pub.modPKs 0) false ps upd with
    | some cred' => decide (soundAct.balance cred' = 1)
    | none => false)

/-- `honestRunAdv` makes at most `8` oracle queries. -/
theorem isQueryBounded_honestRunAdv (pub : Pub soundCarriers 2 2) :
    (honestRunAdv pub).IsQueryBounded 8 := by
  unfold honestRunAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ipend, _⟩ => ?_
  refine ProbOracleComp.isCostBounded_query_bind fun oi => ?_
  rcases oi with _ | iresp; · exact .pure _ 7
  dsimp only
  cases (toyIhat soundReq).scheme.finalizeIssue ipend (pub.anchorPKs 0) false iresp with
  | none => exact .pure _ 7
  | some _ =>
    refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ist, _⟩ => ?_
    refine ProbOracleComp.isCostBounded_sample_bind fun orr => ?_
    rcases orr with _ | _; · exact .pure _ 7
    refine ProbOracleComp.isCostBounded_query_bind fun o => ?_
    rcases o with _ | resp; · exact .pure _ 6
    dsimp only
    cases soundAct.finalizeIssue pub.actPP (pub.modPKs 0) false 1 ist resp with
    | none => exact .pure _ 6
    | some _ =>
      refine ProbOracleComp.isCostBounded_query_bind fun ⟨_, _⟩ => ?_
      refine ProbOracleComp.isCostBounded_sample_bind fun op => ?_
      rcases op with _ | ⟨_, _⟩; · exact .pure _ 5
      refine ProbOracleComp.isCostBounded_query_bind fun os => ?_
      rcases os with _ | ⟨_, _⟩; · exact .pure _ 4
      refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_
      refine ProbOracleComp.isCostBounded_query_bind fun oa => ?_
      rcases oa with _ | _; · exact .pure _ 2
      refine ProbOracleComp.isCostBounded_query_bind fun ofin => ?_
      rcases ofin with _ | ⟨_, _⟩; · exact .pure _ 1
      exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0

private theorem toyIhat_redeem_twoAnchor (pks : Fin 2 → Bool) (req : soundReq)
    (tok : IhatToken (toyIhatCarriers soundReq).NfKey Unit (Bool × Unit)) :
    (toyIhat soundReq).scheme.redeemReq tok
        (soundBind.params (twoAnchorPolicy pks) (0, req)) 0 =
      pure (some ⟨toyDeriveNf tok.nfKey false 0, ()⟩) := by
  have hwf := twoAnchorPolicy_wf pks
  let lastIdx : Fin (twoAnchorPolicy pks).anchorSet.length :=
    ⟨(twoAnchorPolicy pks).anchorSet.length - 1,
      Nat.sub_lt hwf.length_anchorSet_pos Nat.zero_lt_one⟩
  rw [(toyIhat soundReq).redeemReq_eq tok
    (soundBind.params (twoAnchorPolicy pks) (0, req)) lastIdx 0 hwf.validAnchorSet
    (by simp [IhatConfig.withinCaps, withinCap, toyIhat, toyIhatConfig])
    (by simp [Endorsement.Binding.params, twoAnchorPolicy]) rfl
    (fun j hj => by
      exfalso
      have hjlt : j.val < (twoAnchorPolicy pks).anchorSet.length := j.isLt
      change (twoAnchorPolicy pks).anchorSet.length - 1 < j.val at hj
      omega)]
  simp [toyIhat, toyIhatConfig, Endorsement.Binding.params, soundBind]

private theorem toyIhat_verify_twoAnchor (pks : Fin 2 → Bool) (req : soundReq)
    (rreq : (ihatTypes (toyIhatCarriers soundReq)).RedeemRequest) :
    (toyIhat soundReq).scheme.verifyRedeem
      (soundBind.params (twoAnchorPolicy pks) (0, req)) rreq = some rreq.nf := by
  have hval := (twoAnchorPolicy_wf pks).validAnchorSet
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT, Endorsement.Binding.params, hval]
  simp [IhatConfig.withinCaps, withinCap, toyIhat, toyIhatConfig, twoAnchorPolicy]

private theorem twoAnchor_budgetOn_one (pks : Fin 2 → Bool) :
    (IHAT.OmufState.mk (T := ihatTypes (toyIhatCarriers soundReq))
      [(0, false)]).budgetOn pks (twoAnchorPolicy pks).anchorSet false = 1 := by
  simp only [IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount, List.finRange_succ,
    List.finRange_zero, twoAnchorPolicy, EndorsementPolicy.anchorSet]
  split_ifs with h <;> simp [h]

/-- **Honest end-to-end execution succeeds with probability 1.** Confirms that `jointGame` is
non-degenerate: one honest Endorsement issuance and redemption (`issueReq`, `endorse`,
`finalizeIssue`, `redeemReq`) funds one initial Credential, one accepted RP session of spend `1`
(`maxTopUp = 0`), one authorized refund of `1`, and one finalized replacement Credential of balance
`1` at Moderator `0`, while Moderator `1` is corrupted and Moderator `0` stays uncorrupted with an
honest policy. -/
theorem honest_run_succeeds :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.jointExp (fun ok st => ok && decide (
        st.redemptions.length = 1 ∧ st.anchorGrants cfg 0 = 1 ∧
        st.honestRpSpend cfg 0 = 1 ∧ st.honestRpRefunds cfg 0 = 1 ∧
        st.updCache.length = 1 ∧ (0 : Fin 2) ∉ st.cred.corrupted ∧
        (1 : Fin 2) ∈ st.cred.corrupted ∧ cfg.PolicyHonest 0 st.anchorPKs)) honestRunAdv] = 1 := by
  intro cfg
  have hcorr := Credential.Witness.sound_voleAct_correct 16 .full
    (Credential.Witness.echoSig_correct 16)
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Config.jointExp, OracleGame.run, Config.jointGame, Config.jointInit] at hb
  supp_cases hb with ⟨⟨pub, s₀⟩, ⟨pp, hpp, hs₀⟩, z, hz, rfl⟩
  simp only [Config.jointInitAt, Credential.multiGame, Credential.consGame] at hs₀
  supp_cases hs₀ with ⟨akeys, -, ⟨mpks, cred₀⟩, ⟨f, hf, hfeq⟩, ⟨apub, authKeys⟩, -, rfl, rfl⟩
  cases hfeq
  have hf0 := (ProbComp.mem_support_pi_iff _ f).mp hf 0
  supp_cases hf0 with ⟨⟨pk0, sk0⟩, hks0, hf0eq⟩
  have hkey0 : ((f 0).1, (f 0).2.sk) ∈ (ProbComp.eval (soundAct.keyGen pp)).support := by
    rw [hf0eq]; exact hks0
  have hled0 : (f 0).2.ledger = Credential.Ledger.empty := by rw [hf0eq]
  revert z hz; unfold honestRunAdv
  -- 1. IHAT issueReq, endorse, finalizeIssue
  refine Credential.forall_mem_support_runState_bind fun ⟨ipend, ireq⟩ _ h0 => ?_
  obtain ⟨h0', rfl⟩ := Credential.mem_support_runState_sample h0
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT, toyIhat, toyIhatConfig, toyCom,
    pure_bind] at h0'
  supp_cases h0' with ⟨nfk, -, rfl, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun oi _ h₁ => ?_
  simp only [runState_query_run, Config.jointOracle, IHAT.omufOracle, cfg, soundCfg, soundCfgOf,
    Endorsement.IhatScheme.scheme, commitProveIHAT, toyIhat, toyIhatConfig, toySig,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind] at h₁
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h₁
  obtain ⟨salt, -, h₁'⟩ := h₁
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁'
  obtain ⟨rfl, rfl⟩ := h₁'
  have hfinI : (toyIhat soundReq).scheme.finalizeIssue ⟨nfk, (), ()⟩ (akeys 0).pk false
      (salt, ()) = some ⟨nfk, (), (salt, ())⟩ := rfl
  simp only [hfinI]
  -- 2. ACT issueReq, IHAT redeemReq, redeemIssue, ACT finalizeIssue
  refine Credential.forall_mem_support_runState_bind fun ⟨ist, req⟩ _ h₂ => ?_
  obtain ⟨hreq, rfl⟩ := Credential.mem_support_runState_sample h₂
  refine Credential.forall_mem_support_runState_bind fun orr _ hrr => ?_
  obtain ⟨hrr', rfl⟩ := Credential.mem_support_runState_sample hrr
  rw [toyIhat_redeem_twoAnchor] at hrr'
  supp_cases hrr' with rfl
  refine Credential.forall_mem_support_runState_bind fun oresp _ h₃ => ?_
  simp only [runState_query_run, Config.jointOracle, cfg, soundCfg, soundCfgOf,
    List.not_mem_nil, ↓reduceIte, Credential.modOracle,
    show decide ((0 : Fin 2) = 1) = false from rfl] at h₃
  rw [toyIhat_verify_twoAnchor] at h₃
  dsimp only at h₃
  supp_cases h₃ with ⟨⟨_, _⟩, ⟨o, ho, hm⟩, h₃⟩
  obtain ⟨resp, cred, rfl, hfin, hv, hbal⟩ := hcorr.issue hpp hkey0 hreq ho
  supp_cases hm with ⟨rfl, rfl⟩; supp_cases h₃ with ⟨rfl, rfl⟩
  simp only [hfin]
  -- 3. challenge, present, spend
  refine Credential.forall_mem_support_runState_bind fun ⟨p, sctx⟩ _ h₄ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq, Moderation.handler,
    Moderation.issue, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_pure, Auth.oracle, Auth.issueOracle, cfg, soundCfg, soundCfgOf, Deploy.lookup,
    pure_bind] at h₄
  supp_cases h₄ with ⟨⟨rfl, rfl⟩, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun op _ h₅ => ?_
  obtain ⟨hop, rfl⟩ := Credential.mem_support_runState_sample h₅
  obtain ⟨ps, pres, rfl, hver⟩ := hcorr.present hv (by simp [hbal]) hop
  refine Credential.forall_mem_support_runState_bind fun os _ h₆ => ?_
  simp only [runState_query_run, Config.jointOracle, cfg, soundCfg, soundCfgOf,
    Config.SpendPreOk, Moderation.Deployment.nextParams, Moderation.Fixes.all, id_eq,
    implies_true, le_refl, and_self, ↓reduceIte, Auth.verifyOracle, Auth.issueOracle,
    Deploy.lookup, Auth.State.log_issued, Auth.State.log_init, List.nil_append,
    List.mem_singleton, decide_true, pure_bind, Credential.modOracle, Function.update_self, hled0,
    Credential.Ledger.grant, Credential.Ledger.empty,
    show decide ((0 : Fin 2) = 1) = false from rfl, show (1 : U16).val = 1 from rfl,
    hver, List.not_mem_nil, not_false_eq_true, Bool.false_eq_true] at h₆
  supp_cases h₆ with ⟨rfl, rfl⟩
  -- 4. deliver, authorize, finalize, corruptModerator 1
  refine Credential.forall_mem_support_runState_bind fun ok _ h₇ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq, Moderation.handler,
    Moderation.verify, Moderation.Deployment.DeliverOk, Moderation.State.Issued,
    Moderation.State.Answered, Moderation.Deployment.present, Moderation.State.addChallenge,
    Moderation.State.init, Moderation.Fixes.all, id_eq, cfg, soundCfg, soundCfgOf, Auth.oracle,
    Auth.verifyOracle, Deploy.lookup, Auth.State.log_issued, Auth.State.log_verified,
    Auth.State.log_init, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure, List.nil_append, List.mem_append, List.mem_singleton,
    exists_eq_left, List.not_mem_nil, false_and, exists_false, not_false_eq_true, and_self,
    implies_true, ↓reduceIte, or_true, decide_true, pure_bind] at h₇
  supp_cases h₇ with ⟨rfl, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun oa _ h₈ => ?_
  simp only [runState_query_run, Config.jointOracle, runMod_eq, Moderation.handler,
    Moderation.issue, Moderation.State.AuthorizeOk, Moderation.State.grantCount,
    Moderation.State.sessionCount, Moderation.State.addSession, Moderation.State.init, id_eq, cfg,
    soundCfg, soundCfgOf, Auth.oracle, Auth.issueOracle, Deploy.lookup, Auth.State.log_issued,
    Auth.State.log_verified, Auth.State.log_init, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, List.nil_append,
    List.countP_nil, List.count_singleton_self, Nat.zero_lt_one, ↓reduceIte, pure_bind] at h₈
  supp_cases h₈ with ⟨rfl, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun ofin _ h₉ => ?_
  simp only [runState_query_run, Config.jointOracle, findPresIn, List.nil_append, List.find?_cons,
    decide_true, ↓reduceIte, cfg, soundCfg, soundCfgOf, Moderation.Deployment.CapOk,
    Nat.le_add_right, Auth.verifyOracle, Deploy.lookup, Auth.State.log_issued,
    Auth.State.log_verified, Auth.State.log_init, List.mem_append, List.mem_singleton, or_true,
    pure_bind, Config.applyCredUpdate, findCachedIn, List.find?_nil, Option.map_none, hasUpdateIn,
    Moderation.State.addGrant, Moderation.State.init, id_eq, List.any_nil, Bool.false_eq_true,
    and_false, Function.update_self, show decide ((0 : Fin 2) = 1) = false from rfl,
    show (1 : U16).val = 1 from rfl] at h₉
  supp_cases h₉ with ⟨ou, hou, h₉⟩
  have hbupd : (soundAct.balance cred).update 1 1 = some (1 : U16) := by
    rw [Balance.update_eq_some_iff, hbal]; decide
  obtain ⟨upd, cred', rfl, -, hfin', -, hbal'⟩ := hcorr.update hv hop hbupd hou
  supp_cases h₉ with ⟨rfl, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun _ _ h₁₀ => ?_
  simp only [runState_query_run, Config.jointOracle] at h₁₀
  rw [runState_corruptRPList (K := soundCarriers), pure_bind] at h₁₀
  supp_cases h₁₀ with ⟨-, rfl⟩
  intro z hz; rw [Credential.mem_support_runState_pure hz]
  refine Bool.and_eq_true_iff.mpr ⟨by simp [hfin', hbal'], decide_eq_true ?_⟩
  refine ⟨rfl, twoAnchor_budgetOn_one _, ?_, ?_, rfl, by simp, by simp,
    sound_policyHonest Moderation.Fixes.all 1 0 _⟩
  · simp [cfg, soundCfg, soundCfgOf, JointState.honestRpSpend, JointState.honestSessions,
      Moderation.State.addCorrupted, Moderation.State.addUpdate]
  · simp [cfg, soundCfg, soundCfgOf, JointState.honestRpRefunds, JointState.honestGrants,
      Moderation.State.addCorrupted, Moderation.State.addUpdate]

/-- An honest revocation trace in `revGame`: issue a balance-`1` Credential to Client `0` at
Moderator `0`, request a no-top-up challenge `(1, 0)`, call `honestSpend` with revocation refund
`some 0` (which settles the Credential update atomically), deliver the receipt, authorize refund
`0`, call `RevQuery.finalize` (exercising Moderation-layer `.refund` tag verification and
`mod.updates` bookkeeping only; it does not call `act.update`), and reveal Client `0`'s replacement
Credential, checking that its balance is `0`. -/
noncomputable def honestRevokeAdv : RevAdversary soundCarriers 2 2 Bool := fun _ => do
  let some _ ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.honestIssue 0)
    | pure false
  let (p, sctx) ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.challenge (0, false) 1 0)
  let some (_, some (rcpt, _)) ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.honestSpend (0, false) p sctx 0 (some 0)) | pure false
  let ok ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.deliver (0, false) rcpt)
  let some rctx ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.authorize (0, false) rcpt 0) | pure false
  let some famt ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2)
    (.finalize rcpt (some (0, rctx))) | pure false
  let some cred' ← ProbOracleComp.query (spec := RevSpec soundCarriers 2 2) (.reveal 0 0)
    | pure false
  pure (ok && decide (famt = 0) && decide (soundAct.balance cred' = 0))

/-- `honestRevokeAdv` makes at most `7` oracle queries. -/
theorem isQueryBounded_honestRevokeAdv (pub : Pub soundCarriers 2 2) :
    (honestRevokeAdv pub).IsQueryBounded 7 := by
  unfold honestRevokeAdv
  refine ProbOracleComp.isCostBounded_query_bind fun oi => ?_
  rcases oi with _ | _; · exact .pure _ 6
  refine ProbOracleComp.isCostBounded_query_bind fun ⟨_, _⟩ => ?_
  refine ProbOracleComp.isCostBounded_query_bind fun os => ?_
  rcases os with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact .pure _ 4
  · exact .pure _ 4
  refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind fun oa => ?_
  rcases oa with _ | _; · exact .pure _ 2
  refine ProbOracleComp.isCostBounded_query_bind fun ofin => ?_
  rcases ofin with _ | _; · exact .pure _ 1
  refine ProbOracleComp.isCostBounded_query_bind fun oc => ?_
  rcases oc with _ | _ <;> exact .pure _ 0

/-- **Honest revocation in `revGame` produces a balance-`0` replacement Credential and records a
Moderation-layer update with probability 1.** Note that `honestSpend` settles the Credential update
atomically (while `RevQuery.finalize` exercises `.refund` verification and `st.mod.updates`
bookkeeping only), and this theorem asserts `∃ n ∈ notes, n.bal = 0` rather than
`Credential.SpendsRevoked` because `(soundTypes 16).Nf = Bool` is sampled uniformly, so the
balance-`0` replacement note collides on `nf` with the balance-`1` initial note with probability
`1/2`. -/
theorem honest_revoke_run_succeeds :
    let cfg := soundCfg Moderation.Fixes.all 1
    Pr[cfg.revExp soundPnf (fun ok st => ok && decide (
        (0 : Fin 2) ∉ st.honest.corrupted ∧ st.mod.updates.length = 1 ∧
        ∃ n ∈ (st.honest.inst 0).notes, n.bal = 0)) honestRevokeAdv] = 1 := by
  intro cfg
  have hcorr := Credential.Witness.sound_voleAct_correct 16 .full
    (Credential.Witness.echoSig_correct 16)
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Config.revExp, OracleGame.run, Config.revGame, Config.revInit] at hb
  supp_cases hb with ⟨⟨pub, s₀⟩, ⟨pp, hpp, hs₀⟩, z, hz, rfl⟩
  simp only [Config.revInitAt, Credential.multiGame, Credential.honestGame] at hs₀
  supp_cases hs₀ with ⟨akeys, -, ⟨mpks, h₀⟩, ⟨f, hf, hfeq⟩, ⟨apub, authKeys⟩, -, rfl, rfl⟩
  cases hfeq
  have hf0 := (ProbComp.mem_support_pi_iff _ f).mp hf 0
  supp_cases hf0 with ⟨⟨pk0, sk0⟩, hks0, hf0eq⟩
  have hst0 : (f 0).2 = ⟨pk0, sk0, [], [], [], []⟩ := by rw [hf0eq]
  revert z hz; unfold honestRevokeAdv
  -- 1. honestIssue 0
  refine Credential.forall_mem_support_runState_bind fun oi _ h₁ => ?_
  simp only [runState_query_run, Config.revOracle, Credential.honestOracle, cfg, soundCfg,
    soundCfgOf, hst0, show decide ((0 : Fin 2) = 1) = false from rfl] at h₁
  supp_cases h₁ with ⟨⟨_, _⟩, ⟨⟨ist, req⟩, hreq, o, ho, hm⟩, rfl, rfl⟩
  obtain ⟨resp, cred, rfl, hfin, hv, hbal⟩ := hcorr.issue hpp hks0 hreq ho
  simp only [hfin] at hm
  supp_cases hm with ⟨rfl, rfl⟩
  -- 2. challenge (0, false) 1 0
  refine Credential.forall_mem_support_runState_bind fun ⟨p, sctx⟩ _ h₂ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq, Moderation.handler,
    Moderation.issue, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_pure, Auth.oracle, Auth.issueOracle, cfg, soundCfg, soundCfgOf, Deploy.lookup,
    pure_bind] at h₂
  supp_cases h₂ with ⟨⟨rfl, rfl⟩, rfl⟩
  -- 3. honestSpend with refund `some 0`
  refine Credential.forall_mem_support_runState_bind fun os _ h₃ => ?_
  have hbupd : (soundAct.balance cred).update 1 0 = some (0 : U16) := by
    rw [Balance.update_eq_some_iff, hbal]; decide
  simp only [runState_query_run, Config.revOracle, Option.getD_some, cfg, soundCfg, soundCfgOf,
    Config.SpendPreOk, Moderation.Deployment.CapOk, Moderation.Deployment.nextParams,
    Moderation.Fixes.all, id_eq, implies_true, le_refl, Nat.zero_le, and_self, ↓reduceIte,
    Auth.verifyOracle, Deploy.lookup, Auth.State.log_issued, Auth.State.log_init, List.nil_append,
    List.mem_singleton, decide_true, pure_bind, Credential.honestOracle, Function.update_self,
    Credential.HonestState.addNote, List.getElem?_cons_zero, show (1 : U16).val = 1 from rfl,
    show (0 : U16).val = 0 from rfl, hbupd, Option.isSome_some] at h₃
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
  refine Credential.forall_mem_support_runState_bind fun ok _ h₄ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq, Moderation.handler,
    Moderation.verify, Moderation.Deployment.DeliverOk, Moderation.State.Issued,
    Moderation.State.Answered, Moderation.Deployment.present, Moderation.State.addChallenge,
    Moderation.State.init, Moderation.Fixes.all, id_eq, cfg, soundCfg, soundCfgOf, Auth.oracle,
    Auth.verifyOracle, Deploy.lookup, Auth.State.log_issued, Auth.State.log_verified,
    Auth.State.log_init, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure, List.nil_append, List.mem_append, List.mem_singleton,
    exists_eq_left, List.not_mem_nil, false_and, exists_false, not_false_eq_true, and_self,
    implies_true, ↓reduceIte, or_true, decide_true, pure_bind] at h₄
  supp_cases h₄ with ⟨rfl, rfl⟩
  -- 5. authorize 0 and finalize (Moderation-layer .refund verification)
  refine Credential.forall_mem_support_runState_bind fun oa _ h₅ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq, Moderation.handler,
    Moderation.issue, Moderation.State.AuthorizeOk, Moderation.State.grantCount,
    Moderation.State.sessionCount, Moderation.State.addSession, Moderation.State.init, id_eq, cfg,
    soundCfg, soundCfgOf, Auth.oracle, Auth.issueOracle, Deploy.lookup, Auth.State.log_issued,
    Auth.State.log_verified, Auth.State.log_init, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, List.nil_append,
    List.countP_nil, List.count_singleton_self, Nat.zero_lt_one, ↓reduceIte, pure_bind] at h₅
  supp_cases h₅ with ⟨rfl, rfl⟩
  refine Credential.forall_mem_support_runState_bind fun ofin _ h₆ => ?_
  simp only [runState_query_run, Config.revOracle, runMod_eq, Moderation.handler,
    Moderation.verify, Moderation.State.presentationOf, Moderation.State.addGrant,
    Moderation.State.init, Moderation.Deployment.CapOk, Moderation.Deployment.applyUpdate,
    Moderation.State.addUpdate, Moderation.Fixes.all, id_eq, cfg, soundCfg, soundCfgOf,
    Auth.oracle, Auth.verifyOracle,
    Deploy.lookup, Auth.State.log_issued, Auth.State.log_verified, Auth.State.log_init,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    List.nil_append, List.find?_cons, List.mem_append, List.mem_singleton,
    or_true, decide_true, show (0 : U16).val = 0 from rfl,
    Nat.zero_le, ↓reduceIte, pure_bind] at h₆
  supp_cases h₆ with ⟨rfl, rfl⟩
  -- 6. reveal 0 0
  refine Credential.forall_mem_support_runState_bind fun oc _ h₇ => ?_
  simp only [runState_query_run, Config.revOracle, Credential.honestOracle, Function.update_self,
    List.set_cons_zero, List.getElem?_cons_zero, pure_bind] at h₇
  supp_cases h₇ with ⟨rfl, rfl⟩
  intro z hz; rw [Credential.mem_support_runState_pure hz]
  simp [hbal']

end MoleSpec.Composed.Witness
