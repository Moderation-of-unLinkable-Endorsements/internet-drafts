module

public import MoleSpec.Composed.RevInvariant
public import MoleSpec.Composed.Reductions.Credential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: revocation-game reductions

Explicit, computable single-layer reductions from `Config.revGame` to `Credential.honestGame`
(`revActMultiAdv`, `revActAdv`, at most `q` queries) and to `Auth.game` (`revAuthAdv`, at most
`max 2 cfg.maxRps * q` queries, counting `issue`, `verify`, and `corrupt` together), with exact
distribution equalities and lossless single-position planting via `eval_run_multiGame_at_le`.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal ENNReal

private theorem qb_sample_bind {Q α β : Type} {spec : Q → Type} {k : ℕ} (p : ProbComp α)
    {f : α → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded k :=
  ProbOracleComp.isCostBounded_sample_bind hf

private theorem qb_query_bind {Q β : Type} {spec : Q → Type} {k : ℕ} (q : Q)
    {f : spec q → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.query (spec := spec) q >>= f).IsQueryBounded (1 + k) :=
  (ProbOracleComp.IsQueryBounded.query q).bind hf

private theorem pr_bind_le_of_eval {α : Type} (setup : ProbComp α) {X Y : α → Experiment}
    (h : ∀ a, ProbComp.eval (X a) true ≤ ProbComp.eval (Y a) true) :
    Pr[setup >>= X] ≤ Pr[setup >>= Y] := by
  refine pr_le_of_eval_le ?_
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le

private theorem eval_run_eq_of_law_map {Q σ₀ σ₁ Pub' Out : Type} {spec : Q → Type}
    (G₀ : OracleGame spec σ₀ Pub' Out) (G₁ : OracleGame spec σ₁ Pub' Out)
    (rep : σ₀ → σ₁) (A : Pub' → ProbOracleComp spec Out)
    (hlaw : (G₀.law A).map (Prod.map id rep) = G₁.law A)
    (hfin : ∀ o s, G₀.finish o s = G₁.finish o (rep s)) :
    ProbComp.eval (G₀.run A) = ProbComp.eval (G₁.run A) := by
  rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  exact congrArg (fun f => PMF.map f (G₀.law A)) (funext fun z => hfin z.1 z.2)

private theorem runState_sample_bind_eq {Q σ α β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α)
    (f : α → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.sample p >>= f).runState O).run s) =
      p >>= fun a => ((f a).runState O).run s := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind]

private theorem runState_query_bind_eq {Q σ β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.query q >>= f).runState O).run s) =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

private theorem runState_pure_eq {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    (((pure a : ProbOracleComp spec α).runState O).run s) = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

private theorem oracleLaw_eq {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (q : Q) (s : σ) :
    G.oracleLaw q s = ProbComp.eval (G.oracle q s) := rfl

private theorem red_oracleLaw_eq {Q Q' ρ σ Pub' Pub'' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (R : Credential.Reduction spec spec' ρ Pub' Pub'' Out Out')
    (P : OracleGame spec' σ Pub'' Out') (q : Q) (rs : ρ × σ) :
    (R.game P).oracleLaw q rs =
      ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
        (((R.handler q rs.1).runState P.oracle).run rs.2)) := rfl

/-! ### Reduction 5: Revocation game (`revGame` → `honestGame` and `Auth.game`) -/

/-- Internal simulation state of the Credential revocation reduction for `revGame`. -/
structure RevActSimState (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Locally maintained Moderation memory. -/
  mod : ModMem K M
  /-- Locally simulated authenticator challenger state. -/
  auth : AuthState K M
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `RevState` into the Credential revocation reduction's state and the
multi-Moderator `honestGame` state. -/
def splitRevAct {K : Carriers} {N M : ℕ} (st : RevState K N M) :
    RevActSimState K N M × Credential.MultiState M (Credential.HonestState K.cred) :=
  (⟨st.anchorKeys, st.omuf, st.mod, st.auth, st.directCorruptRPs⟩, st.honest)

/-- Internal simulation state of the authenticator reduction for `revGame`. -/
structure RevAuthSimState (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated multi-Moderator honest-Client Credential state. -/
  honest : Credential.MultiState M (Credential.HonestState K.cred)
  /-- Locally maintained Moderation memory. -/
  mod : ModMem K M
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `RevState` into the authenticator reduction's state and the `Auth.game` state. -/
def splitRevAuth {K : Carriers} {N M : ℕ} (st : RevState K N M) :
    RevAuthSimState K N M × AuthState K M :=
  (⟨st.anchorKeys, st.omuf, st.actPP, st.honest, st.mod, st.directCorruptRPs⟩, st.auth)

/-- The Moderator-level revocation bad event at `m` (`zero = true` for `SpendsRevoked`,
`zero = false` for `¬Covered`), evaluated against `m`'s final `notes`. -/
def revActBad {K : Carriers} {N M : ℕ} [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
    (zero : Bool) (m : Fin M) (st : RevState K N M) : Bool :=
  decide (m ∉ st.honest.corrupted) &&
    if zero then
      decide (∃ a ∈ (st.honest.inst m).accepted,
        Credential.SpendsRevoked (st.honest.inst m).notes a.1 a.2.1 a.2.2)
    else
      decide (∃ a ∈ (st.honest.inst m).accepted,
        ¬Credential.Covered (st.honest.inst m).notes a.1 a.2.1 a.2.2)

namespace Config

section RevReductions

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

private theorem revOracle_actPP (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (q : RevQuery K N M) (st : RevState K N M) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf q st)).support, z.2.actPP = st.actPP := by
  intro z hz
  cases q with
  | endorse _ | honestIssue _ | reveal _ _ | challenge _ _ _ | deliver _ _ | authorize _ _ _
  | finalize _ _ | corruptRP _ | forge _ _ | corruptModerator _ =>
    simp only [revOracle] at hz
    supp_cases hz with ⟨_, -, rfl⟩; rfl
  | honestSpend _ _ _ _ _ =>
    simp only [revOracle] at hz
    split_ifs at hz
    · supp_cases hz with ⟨⟨ok, _⟩, -, hz⟩
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
      · simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨ores, _⟩, -, hz⟩
        rcases ores with _ | ⟨_, _ | _⟩
        · supp_cases hz; rfl
        · supp_cases hz; rfl
        · supp_cases hz with ⟨_, -, rfl⟩; rfl
    · supp_cases hz; rfl
  | submitSpend _ _ _ _ =>
    simp only [revOracle] at hz
    split_ifs at hz
    · supp_cases hz with ⟨⟨ok, _⟩, -, hz⟩
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
      · simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨acc, _⟩, -, hz⟩
        cases acc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
        · simp only [↓reduceIte] at hz; supp_cases hz with ⟨_, -, rfl⟩; rfl
    · supp_cases hz; rfl

/-- The explicit stateful reduction from `revGameAt pp` to `Credential.multiGame` of
`Credential.honestGame`, targeting Moderator `m`. -/
def revActMultiRed {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (pp : K.cred.PP) (m : Fin M) :
    Credential.Reduction (RevSpec K N M) (MultiHonestSpec K M) (RevActSimState K N M)
      (Pub K N M) (Fin M → K.cred.PK) β (Fin M × Unit) where
  init mpks := do
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, Moderation.State.init, Auth.State.init authKeys, ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .honestIssue m' => fun ρ => do
      let resp ← ProbOracleComp.query (spec := MultiHonestSpec K M)
        (.inst m' (.issue (cfg.credCtx m') (cfg.initBal m')))
      pure (resp, ρ)
    | .challenge r s mt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.challenge r s mt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .honestSpend origin p spendCtx i refund => fun ρ =>
      let amt := refund.getD (cfg.deploy.defaultRefund p)
      if cfg.SpendPreOk origin p ∧ Moderation.Deployment.CapOk amt p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let ores ← ProbOracleComp.query (spec := MultiHonestSpec K M)
            (.inst p.moderator (.present i (cfg.spendChal origin p spendCtx) p.spend.val amt.val))
          match ores with
          | some (pres, some upd) => do
            let nf := pnf.nfOf pres
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            pure (some (pres, some (rcpt, upd)), { ρ with
              mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false, auth := a₂ })
          | some (pres, none) => pure (some (pres, none), { ρ with auth := a₁ })
          | none => pure (none, { ρ with auth := a₁ })
        else pure (none, { ρ with auth := a₁ })
      else pure (none, ρ)
    | .reveal m' i => fun ρ => do
      let resp ← ProbOracleComp.query (spec := MultiHonestSpec K M) (.inst m' (.reveal i))
      pure (resp, ρ)
    | .submitSpend origin p spendCtx pres => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let acc ← ProbOracleComp.query (spec := MultiHonestSpec K M)
            (.inst p.moderator (.submit (cfg.credCtx p.moderator)
              (cfg.spendChal origin p spendCtx) p.spend.val pres))
          if acc then do
            let nf := pnf.nfOf pres
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            pure (some rcpt, { ρ with
              mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false, auth := a₂ })
          else pure (none, { ρ with auth := a₁ })
        else pure (none, { ρ with auth := a₁ })
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.deliver r x) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .authorize r x amt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.authorize r x amt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .finalize x ref => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.finalize x ref) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptRP r => fun ρ => do
      let ((k, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.corrupt r) ρ.mod ρ.auth)
      pure (k, { ρ with
        mod := mod', auth := auth', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let ((resp, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.forge r v) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptModerator m' => fun ρ => do
      let sk ← ProbOracleComp.query (spec := MultiHonestSpec K M) (.corrupt m')
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with mod := mod', auth := auth' })
  out _ _ := (m, ())

/-- The multi-Moderator `Credential.MultiHonestAdversary` obtained from `A` for target `m`. -/
def revActMultiAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Credential.MultiHonestAdversary 16 K.cred M :=
  fun pp => (cfg.revActMultiRed pnf pp m).adv A

/-- The single-Moderator `Credential.HonestAdversary` planting `honestGame` at Moderator `m`. -/
def revActAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act) (m : Fin M)
    (A : RevAdversary K N M β) : Credential.HonestAdversary 16 K.cred :=
  Credential.multiHonestReduction cfg.act M true m (cfg.revActMultiAdv pnf m A)

omit [DecidableEq K.cred.Ctx] in
/-- `revActMultiAdv` makes at most `q` queries to the multi-Moderator `honestGame` for a `q`-query
adversary `A`. -/
theorem isQueryBounded_revActMultiAdv {β : Type} (cfg : Config K N M)
    (pnf : PublicNullifier cfg.act) (m : Fin M) {A : RevAdversary K N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pp : K.cred.PP) (mpks : Fin M → K.cred.PK) :
    (cfg.revActMultiAdv pnf m A pp mpks).IsQueryBounded q := by
  have h := (cfg.revActMultiRed pnf pp m).isQueryBounded_adv (k := 1) (fun qry ρ => ?_) hA mpks
  · rwa [Nat.one_mul] at h
  · cases qry with
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | finalize _ _ | corruptRP _
    | forge _ _ =>
      exact qb_sample_bind _ fun _ => .pure _ 1
    | honestIssue _ | reveal _ _ => exact qb_query_bind _ fun _ => .pure _ 0
    | honestSpend _ _ _ _ _ =>
      dsimp only [revActMultiRed]; split_ifs
      · refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
        split_ifs
        · refine qb_query_bind (k := 0) _ fun ores => ?_
          rcases ores with _ | ⟨_, _ | _⟩
          · exact .pure _ 0
          · exact .pure _ 0
          · exact qb_sample_bind _ fun _ => .pure _ 0
        · exact .pure _ 1
      · exact .pure _ 1
    | submitSpend _ _ _ _ =>
      dsimp only [revActMultiRed]; split_ifs
      · refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
        split_ifs
        · refine qb_query_bind (k := 0) _ fun acc => ?_
          split_ifs
          · exact qb_sample_bind _ fun _ => .pure _ 0
          · exact .pure _ 0
        · exact .pure _ 1
      · exact .pure _ 1
    | corruptModerator _ =>
      exact qb_query_bind (k := 0) _ fun _ => qb_sample_bind _ fun _ => .pure _ 0

/-- `revActAdv` makes at most `q` queries to `honestGame` for a `q`-query adversary `A`. -/
theorem isQueryBounded_revActAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (m : Fin M) {A : RevAdversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pp : K.cred.PP) (pk : K.cred.PK) :
    (cfg.revActAdv pnf m A pp pk).IsQueryBounded q :=
  Credential.isQueryBounded_multiHonestReduction cfg.act M true m
    (cfg.isQueryBounded_revActMultiAdv pnf m hA) pp pk

/-- **Exact distribution equality for the multi-Moderator revocation reduction.** -/
theorem eval_revActBad_eq_multiHonest {β : Type} (cfg : Config K N M)
    (pnf : PublicNullifier cfg.act) (zero : Bool) (m : Fin M) (A : RevAdversary K N M β) :
    ProbComp.eval (cfg.revExp pnf (fun _ st => revActBad zero m st) A) =
      ProbComp.eval (Credential.multiHonestExperiment cfg.act M zero
        (cfg.revActMultiAdv pnf m A)) := by
  rw [revExp, run_revGame_eq_bind, Credential.multiHonestExperiment]
  refine eval_bind_congr_of_support cfg.act.setup fun pp _ => ?_
  rw [revActMultiAdv, ← Credential.Reduction.run_game]
  refine eval_run_eq_of_law_map _ _ splitRevAct A ?_ (fun _ _ => rfl)
  refine OracleGame.law_map_of_represent_of_invariant _ _ splitRevAct
    (fun st => st.actPP = pp) ?_ ?_ ?_ A
  · simp only [revGameAt, revInitAt, Credential.Reduction.game, revActMultiRed,
      Credential.multiGame, Credential.honestGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    rfl
  · intro ps hps
    simp only [revGameAt, revInitAt] at hps
    supp_cases hps with ⟨_, -, ⟨_, _⟩, -, ⟨_, _⟩, -, rfl⟩; rfl
  · intro q st hpp
    refine ⟨?_, fun z hz => (cfg.revOracle_actPP pnf q st z hz).trans hpp⟩
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | finalize _ _ | corruptRP _
    | forge _ _ =>
      simp only [revGameAt, revOracle, revActMultiRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | honestIssue _ | reveal _ _ =>
      simp only [revGameAt, revOracle, revActMultiRed, runState_query_bind_eq, runState_pure_eq,
        Credential.multiGame, Credential.honestGame, hpp, bind_assoc, pure_bind, map_bind,
        map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | honestSpend o p _ _ ref =>
      simp only [revGameAt, revOracle, revActMultiRed]
      by_cases hpre : cfg.SpendPreOk o p ∧
          Moderation.Deployment.CapOk (ref.getD (cfg.deploy.defaultRefund p)) p
      · simp only [ite_eq_left hpre, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAct]
        | true =>
          simp only [↓reduceIte, runState_query_bind_eq, Credential.multiGame,
            Credential.honestGame, hpp, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, hst₁⟩ => ?_)
          rcases ores with _ | ⟨pres, _ | upd⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitRevAct]
          · simp [ProbComp.eval_pure, PMF.pure_map, splitRevAct]
          · simp only [runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
            rfl
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | submitSpend o p _ _ =>
      simp only [revGameAt, revOracle, revActMultiRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAct]
        | true =>
          simp only [↓reduceIte, runState_query_bind_eq, Credential.multiGame,
            Credential.honestGame, hpp, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨acc, hst₁⟩ => ?_)
          cases acc with
          | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAct]
          | true =>
            simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
            rfl
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | corruptModerator _ =>
      simp only [revGameAt, revOracle, revActMultiRed, runState_query_bind_eq,
        Credential.multiGame, pure_bind, runState_sample_bind_eq, runState_pure_eq, map_bind,
        map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl

private theorem pr_revActBad_le {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (zero : Bool) (m : Fin M) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => revActBad zero m st) A] ≤
      Pr[Credential.honestExperiment cfg.act zero (cfg.revActAdv pnf m A)] := by
  rw [cfg.eval_revActBad_eq_multiHonest pnf zero m A, Credential.multiHonestExperiment,
    Credential.honestExperiment]
  refine pr_bind_le_of_eval cfg.act.setup fun pp => ?_
  have hout : ∀ z ∈ ((Credential.multiGame M (Credential.honestGame cfg.act pp zero) (·.sk)).law
      (cfg.revActMultiAdv pnf m A pp)).support, z.1.1 = m := by
    intro z hz
    simp only [OracleGame.law, revActMultiAdv, Credential.Reduction.adv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hz
    rfl
  have hred : cfg.revActAdv pnf m A pp =
      (Credential.multiReduction M (Credential.honestGame cfg.act pp zero) (·.sk) m).adv
        (cfg.revActMultiAdv pnf m A pp) := rfl
  rw [hred]
  refine le_trans ?_ (eval_run_multiGame_at_le M (Credential.honestGame cfg.act pp zero) (·.sk) m
    (cfg.revActMultiAdv pnf m A pp))
  have himp := OracleGame.eval_run_true_le_of_imp
    (Credential.multiGame M (Credential.honestGame cfg.act pp zero) (·.sk))
    (Credential.multiGame M (Credential.honestGame cfg.act pp zero) (·.sk)).finish
    (fun out st => decide (m ∉ st.corrupted) &&
      (Credential.honestGame cfg.act pp zero).finish out.2 (st.inst m))
    (cfg.revActMultiAdv pnf m A pp) fun z hz hf => by
      simpa only [Credential.multiGame, hout z hz] using hf
  rwa [OracleGame.withFinish_finish] at himp

/-- **Exact probability equality for the multi-Moderator revocation reduction** (the `Pr[...]`
counterpart of `eval_revActBad_eq_multiHonest`, parallel to `pr_actBad_eq_multiCons`). -/
theorem pr_revActBad_eq_multiHonest {β : Type} (cfg : Config K N M)
    (pnf : PublicNullifier cfg.act) (zero : Bool) (m : Fin M) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => revActBad zero m st) A] =
      Pr[Credential.multiHonestExperiment cfg.act M zero (cfg.revActMultiAdv pnf m A)] := by
  rw [cfg.eval_revActBad_eq_multiHonest pnf zero m A]

/-- Single-Moderator revocation transfer to `actHonestZeroForgeAdv` (no factor-`M` loss). -/
theorem pr_revActBad_le_zeroForge {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (m : Fin M) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => revActBad true m st) A] ≤
      Credential.actHonestZeroForgeAdv cfg.act (cfg.revActAdv pnf m A) :=
  cfg.pr_revActBad_le pnf true m A

/-- Single-Moderator coverage transfer to `actHonestForgeAdv` (no factor-`M` loss). -/
theorem pr_revActBad_le_forge {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (m : Fin M) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => revActBad false m st) A] ≤
      Credential.actHonestForgeAdv cfg.act (cfg.revActAdv pnf m A) :=
  cfg.pr_revActBad_le pnf false m A

/-- The explicit stateful reduction from `revGame` to `Auth.game`. -/
def revAuthRed {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act) :
    Credential.Reduction (RevSpec K N M) (AuthSpec K M) (RevAuthSimState K N M)
      (Pub K N M) K.AuthPub β Unit where
  init apub := do
    let pp ← cfg.act.setup
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (mpks, honest) ←
      (Credential.multiGame M (Credential.honestGame cfg.act pp true) (·.sk)).init
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, pp, honest, Moderation.State.init, ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .honestIssue m' => fun ρ => do
      let (resp, hst') ← ProbOracleComp.sample
        (Credential.honestOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m'))
          (ρ.honest.inst m'))
      pure (resp, { ρ with
        honest := { ρ.honest with inst := Function.update ρ.honest.inst m' hst' } })
    | .challenge r s mt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.challenge r s mt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .honestSpend origin p spendCtx i refund => fun ρ =>
      let amt := refund.getD (cfg.deploy.defaultRefund p)
      if cfg.SpendPreOk origin p ∧ Moderation.Deployment.CapOk amt p then do
        let ok ← Moderation.verify (cfg.deploy.keyOf origin) (.spend p) spendCtx
        if ok then
          let m' := p.moderator
          let (ores, hst₁) ← ProbOracleComp.sample
            (Credential.honestOracle cfg.act ρ.actPP
              (.present i (cfg.spendChal origin p spendCtx) p.spend.val amt.val)
              (ρ.honest.inst m'))
          let honest₁ := { ρ.honest with inst := Function.update ρ.honest.inst m' hst₁ }
          match ores with
          | some (pres, some upd) => do
            let nf := pnf.nfOf pres
            let rt ← Moderation.issue (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            pure (some (pres, some (rcpt, upd)), { ρ with
              honest := honest₁, mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false })
          | some (pres, none) => pure (some (pres, none), { ρ with honest := honest₁ })
          | none => pure (none, { ρ with honest := honest₁ })
        else pure (none, ρ)
      else pure (none, ρ)
    | .reveal m' i => fun ρ => do
      let (resp, hst') ← ProbOracleComp.sample
        (Credential.honestOracle cfg.act ρ.actPP (.reveal i) (ρ.honest.inst m'))
      pure (resp, { ρ with
        honest := { ρ.honest with inst := Function.update ρ.honest.inst m' hst' } })
    | .submitSpend origin p spendCtx pres => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let ok ← Moderation.verify (cfg.deploy.keyOf origin) (.spend p) spendCtx
        if ok then
          let m' := p.moderator
          let (acc, hst₁) ← ProbOracleComp.sample
            (Credential.honestOracle cfg.act ρ.actPP
              (.submit (cfg.credCtx m') (cfg.spendChal origin p spendCtx) p.spend.val pres)
              (ρ.honest.inst m'))
          let honest₁ := { ρ.honest with inst := Function.update ρ.honest.inst m' hst₁ }
          if acc then do
            let nf := pnf.nfOf pres
            let rt ← Moderation.issue (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            pure (some rcpt, { ρ with
              honest := honest₁, mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false })
          else pure (none, { ρ with honest := honest₁ })
        else pure (none, ρ)
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.deliver r x)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .authorize r x amt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.authorize r x amt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .finalize x ref => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.finalize x ref)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .corruptRP r => fun ρ => do
      let (k, mod') ← (Moderation.handler cfg.deploy (.corrupt r)).run ρ.mod
      pure (k, { ρ with mod := mod', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.forge r v)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.honest.inst m').sk
      let (ks, mod') ← corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod
      pure ((sk, ks), { ρ with
        honest := { ρ.honest with corrupted := insert m' ρ.honest.corrupted }
        mod := mod' })
  out _ _ := ()

/-- The `Auth.Adversary` obtained by running a revocation adversary `A` inside `revAuthRed`. -/
def revAuthAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) :
    Auth.Adversary K.KeyIdx K.AuthKey K.AuthPub (Msg K M) K.Tag Unit :=
  (cfg.revAuthRed pnf).adv A

omit [DecidableEq K.KeyIdx] in
/-- `revAuthAdv` makes at most `max 2 cfg.maxRps * q` authenticator queries (counting `issue`,
`verify` and `corrupt` queries together; repeated `corruptModerator` calls are not cached) for a
`q`-query adversary `A`. -/
theorem isQueryBounded_revAuthAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    {A : RevAdversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apub : K.AuthPub) :
    (cfg.revAuthAdv pnf A apub).IsQueryBounded (max 2 cfg.maxRps * q) := by
  have h2 : 2 ≤ max 2 cfg.maxRps := le_max_left _ _
  have hmod : ∀ (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag) (s : ModMem K M)
      {γ : Type} (f : mq.Resp K.AuthKey × ModMem K M → γ),
      (((Moderation.handler cfg.deploy mq).run s) >>= fun z =>
        (pure (f z) : ProbOracleComp (AuthSpec K M) γ)).IsQueryBounded (max 2 cfg.maxRps) :=
    fun mq s _ f =>
      ((Moderation.handler_isQueryBounded cfg.deploy mq s).bind fun _ => .pure _ 0).mono
        (by simp)
  refine (cfg.revAuthRed pnf).isQueryBounded_adv (k := max 2 cfg.maxRps) (fun qry ρ => ?_) hA apub
  cases qry with
  | endorse _ | honestIssue _ | reveal _ _ => exact qb_sample_bind _ fun _ => .pure _ _
  | challenge r s mt => exact hmod (.challenge r s mt) ρ.mod _
  | deliver r x => exact hmod (.deliver r x) ρ.mod _
  | authorize r x amt => exact hmod (.authorize r x amt) ρ.mod _
  | finalize x ref => exact hmod (.finalize x ref) ρ.mod _
  | corruptRP r => exact hmod (.corrupt r) ρ.mod _
  | forge r v => exact hmod (.forge r v) ρ.mod _
  | honestSpend _ _ _ _ _ =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [revAuthRed]; split_ifs
    · refine qb_query_bind (k := 1) _ fun ok => ?_
      split_ifs
      · refine qb_sample_bind _ fun ⟨ores, _⟩ => ?_
        rcases ores with _ | ⟨_, _ | _⟩
        · exact .pure _ 1
        · exact .pure _ 1
        · exact qb_query_bind (k := 0) _ fun _ => .pure _ 0
      · exact .pure _ 1
    · exact .pure _ 2
  | submitSpend _ _ _ _ =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [revAuthRed]; split_ifs
    · refine qb_query_bind (k := 1) _ fun ok => ?_
      split_ifs
      · refine qb_sample_bind _ fun ⟨acc, _⟩ => ?_
        split_ifs
        · exact qb_query_bind (k := 0) _ fun _ => .pure _ 0
        · exact .pure _ 1
      · exact .pure _ 1
    · exact .pure _ 2
  | corruptModerator m' =>
    have hc := (isQueryBounded_corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).bind
      fun z => OracleComp.IsCostBounded.pure (((ρ.honest.inst m').sk, z.1),
        { ρ with
          honest := { ρ.honest with corrupted := insert m' ρ.honest.corrupted }
          mod := z.2 }) 0
    exact hc.mono (by simpa using (cfg.length_rpsOf_le_maxRps m').trans (le_max_right 2 _))

/-- **Exact distribution equality for the revocation-game authenticator reduction.** -/
theorem eval_revAuth_eq {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (win : AuthState K M → Bool) (A : RevAdversary K N M β) :
    ProbComp.eval (cfg.revExp pnf (fun _ st => win st.auth) A) =
      ProbComp.eval (Auth.exp cfg.auth (fun _ a => win a) (cfg.revAuthAdv pnf A)) := by
  rw [revExp, Auth.exp, revAuthAdv, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _ splitRevAuth ?_ ?_ (fun _ _ => rfl) A
  · simp only [revGame, revInit, revInitAt, Credential.Reduction.game, revAuthRed, Auth.game,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    calc _ = (ProbComp.eval cfg.act.setup).bind fun pp =>
            (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
            (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
            (ProbComp.eval (Credential.multiGame M (Credential.honestGame cfg.act pp true)
              (·.sk)).init).bind fun mh => _ := by
          refine congrArg _ (funext fun pp => ?_)
          rw [show ((ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind
              fun akeys => (ProbComp.eval (Credential.multiGame M
                (Credential.honestGame cfg.act pp true) (·.sk)).init).bind fun mh =>
                (ProbComp.eval cfg.auth.keyGen).bind fun ak => _) =
              (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
                (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
                (ProbComp.eval (Credential.multiGame M (Credential.honestGame cfg.act pp true)
                  (·.sk)).init).bind fun mh => _ from
            congrArg _ (funext fun _ => PMF.bind_comm _ _ _)]
          exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  · intro q st
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse _ | honestIssue _ | reveal _ _ =>
      simp only [revGame, revOracle, revAuthRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | finalize _ _ | corruptRP _ | forge _ _ =>
      simp only [revGame, revOracle, runMod, revAuthRed, Auth.game, ProbOracleComp.runState_bind,
        StateT.run_bind, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | honestSpend o p _ _ ref =>
      simp only [revGame, revOracle, revAuthRed, Auth.game]
      by_cases hpre : cfg.SpendPreOk o p ∧
          Moderation.Deployment.CapOk (ref.getD (cfg.deploy.defaultRefund p)) p
      · simp only [ite_eq_left hpre, Moderation.verify, runState_query_bind_eq, Auth.oracle,
          map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAuth]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, hst₁⟩ => ?_)
          rcases ores with _ | ⟨pres, _ | upd⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitRevAuth]
          · simp [ProbComp.eval_pure, PMF.pure_map, splitRevAuth]
          · simp only [Moderation.issue, runState_query_bind_eq, runState_pure_eq, Auth.oracle,
              map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
              PMF.pure_map]
            rfl
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | submitSpend o p _ _ =>
      simp only [revGame, revOracle, revAuthRed, Auth.game]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, Moderation.verify, runState_query_bind_eq, Auth.oracle,
          map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAuth]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨acc, hst₁⟩ => ?_)
          cases acc with
          | false => simp [ProbComp.eval_pure, PMF.pure_map, splitRevAuth]
          | true =>
            simp only [↓reduceIte, Moderation.issue, runState_query_bind_eq, runState_pure_eq,
              Auth.oracle, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map_bind, PMF.pure_map]
            rfl
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | corruptModerator _ =>
      simp only [revGame, revOracle, revAuthRed, Auth.game, ProbOracleComp.runState_bind,
        StateT.run_bind, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl

/-- The probability of an authenticator forgery in `revGame` equals `cfg.auth.ufAdv` of
`cfg.revAuthAdv pnf A`. -/
theorem pr_revAuthForged_eq_ufAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => st.auth.forged) A] =
      cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  rw [AuthScheme.ufAdv, AuthScheme.ufExp, cfg.eval_revAuth_eq pnf (fun a => a.forged) A]

/-- The probability of an authenticator tag collision in `revGame` equals `cfg.auth.collAdv` of
`cfg.revAuthAdv pnf A`. -/
theorem pr_revAuthCollided_eq_collAdv {β : Type} (cfg : Config K N M)
    (pnf : PublicNullifier cfg.act) (A : RevAdversary K N M β) :
    Pr[cfg.revExp pnf (fun _ st => st.auth.collided) A] =
      cfg.auth.collAdv (cfg.revAuthAdv pnf A) := by
  rw [AuthScheme.collAdv, AuthScheme.collExp, cfg.eval_revAuth_eq pnf (fun a => a.collided) A]

end RevReductions

end Config

end MoleSpec.Composed
