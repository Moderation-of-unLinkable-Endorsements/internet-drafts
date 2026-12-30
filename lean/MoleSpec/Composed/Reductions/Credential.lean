module

public import MoleSpec.Composed.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: Credential-layer conservation reduction

Lossless single-position planting for `Credential.multiGame` (`eval_run_multiGame_at_le`) and the
explicit, computable single-layer reduction from `Config.jointGame` (under `FIX_ONE_UPDATE`) to
`Credential.multiConsExperiment` and `Credential.actConservationAdv`, simulating the Endorsement
and authenticator layers internally. For a `q`-query adversary `A`, `actMultiAdv` and `actAdv`
make at most `2 * q` queries (`spend` with `immediate = true` makes one `spend` and one `refund`
query; every other query makes at most one).
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal ENNReal

/-! ### Single-position planting in `Credential.multiGame` -/

section SinglePlant

variable {Q : Type} {spec : Q → Type} {σ Pub' Out Key : Type}

private structure SinglePlantState (n : ℕ) (σ : Type) where
  inst : Fin n → σ
  corrupted : Finset (Fin n)
  spare : σ

private def SinglePlantState.forget {n : ℕ} (st : SinglePlantState n σ) :
    Credential.MultiState n σ := ⟨st.inst, st.corrupted⟩

private def SinglePlantState.split {n : ℕ} (m : Fin n) (st : SinglePlantState n σ) :
    (Fin n → σ) × σ := (Function.update st.inst m st.spare, st.inst m)

private def singlePlantGame (n : ℕ) (G : OracleGame spec σ Pub' Out) (key : σ → Key) (m : Fin n)
    (useSpare : Bool) :
    OracleGame (Credential.MultiQuery.Reply (n := n) spec Key) (SinglePlantState n σ)
      (Fin n → Pub') (Fin n × Out) where
  init := G.init >>= fun ps => OracleComp.pi (fun _ : Fin n => G.init) >>= fun f =>
    pure (Function.update (fun i => (f i).1) m ps.1,
      ⟨Function.update (fun i => (f i).2) m ps.2, ∅, (f m).2⟩)
  oracle
    | .inst m' q => fun st => G.oracle q (st.inst m') >>= fun z =>
        pure (z.1, { st with inst := Function.update st.inst m' z.2 })
    | .corrupt m' => fun st =>
        pure (key (if m' = m ∧ useSpare = true then st.spare else st.inst m'),
          { st with corrupted := insert m' st.corrupted })
  finish out st := decide (out.1 ∉ st.corrupted) && G.finish out.2 (st.inst out.1)

private theorem law_singlePlant_false (n : ℕ) (G : OracleGame spec σ Pub' Out) (key : σ → Key)
    (m : Fin n)
    (A : (Fin n → Pub') →
      ProbOracleComp (Credential.MultiQuery.Reply (n := n) spec Key) (Fin n × Out)) :
    ((singlePlantGame n G key m false).law A).map (Prod.map id SinglePlantState.forget) =
      (Credential.multiGame n G key).law A := by
  refine OracleGame.law_map_of_represent _ _ SinglePlantState.forget ?_ ?_ A
  · have hupd := ProbComp.eval_bind_pi_update (fun _ : Fin n => G.init) m
    have hfst (f : Fin n → Pub' × σ) (ps : Pub' × σ) :
        Function.update (fun i => (f i).1) m ps.1 = fun i => (Function.update f m ps i).1 :=
      funext fun i => (Function.apply_update (fun _ => Prod.fst) f m ps i).symm
    have hsnd (f : Fin n → Pub' × σ) (ps : Pub' × σ) :
        Function.update (fun i => (f i).2) m ps.2 = fun i => (Function.update f m ps i).2 :=
      funext fun i => (Function.apply_update (fun _ => Prod.snd) f m ps i).symm
    calc (ProbComp.eval (singlePlantGame n G key m false).init).map
            (Prod.map id SinglePlantState.forget)
        = ((ProbComp.eval G.init).bind fun t =>
            (ProbComp.eval (OracleComp.pi fun _ : Fin n => G.init)).map fun r =>
              Function.update r m t).map fun f =>
                (fun i => (f i).1, (⟨fun i => (f i).2, ∅⟩ : Credential.MultiState n σ)) := by
          simp only [singlePlantGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, PMF.map_comp, hfst, hsnd]
          rfl
      _ = ProbComp.eval (Credential.multiGame n G key).init := by
          rw [hupd]
          simp only [Credential.multiGame, ProbComp.eval_bind, ProbComp.eval_pure]
          rfl
  · rintro (⟨m', q⟩ | m') s
    · simp only [OracleGame.oracleLaw, singlePlantGame, Credential.multiGame, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    · simp only [OracleGame.oracleLaw, singlePlantGame, Credential.multiGame, ProbComp.eval_pure,
        PMF.pure_map, Bool.false_eq_true, and_false, ↓reduceIte]
      rfl

private theorem iub_singlePlant (n : ℕ) (G : OracleGame spec σ Pub' Out) (key : σ → Key)
    (m : Fin n) :
    ProbOracleComp.IdenticalUntilBad (singlePlantGame n G key m false).oracleLaw
      (singlePlantGame n G key m true).oracleLaw (fun st => m ∈ st.corrupted) := by
  have hmono (b : Bool) (q : Credential.MultiQuery n Q) (s : SinglePlantState n σ)
      (hs : m ∈ s.corrupted) :
      ∀ x ∈ ((singlePlantGame n G key m b).oracleLaw q s).support, m ∈ x.2.corrupted := by
    intro x hx
    rcases q with ⟨m', q⟩ | m'
    · simp only [OracleGame.oracleLaw, singlePlantGame] at hx
      supp_cases hx with ⟨_, -, rfl⟩; exact hs
    · simp only [OracleGame.oracleLaw, singlePlantGame] at hx
      supp_cases hx; exact Finset.mem_insert_of_mem hs
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, hmono false, hmono true⟩
  rintro (⟨m', q⟩ | m') s - a s' hs'
  · rfl
  · by_cases hm : m' = m
    · have hz (b : Bool) : (singlePlantGame n G key m b).oracleLaw (.corrupt m') s (a, s') = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hs' (by
          simp only [OracleGame.oracleLaw, singlePlantGame] at hmem
          supp_cases hmem; exact Finset.mem_insert.mpr (Or.inl hm.symm))
      rw [hz, hz]
    · simp only [OracleGame.oracleLaw, singlePlantGame, hm, false_and, ↓reduceIte]

private theorem law_singlePlant_true (n : ℕ) (G : OracleGame spec σ Pub' Out) (key : σ → Key)
    (m : Fin n)
    (A : (Fin n → Pub') →
      ProbOracleComp (Credential.MultiQuery.Reply (n := n) spec Key) (Fin n × Out)) :
    ((singlePlantGame n G key m true).law A).map (Prod.map id (SinglePlantState.split m)) =
      ((Credential.multiReduction n G key m).game G).law A := by
  refine OracleGame.law_map_of_represent _ _ (SinglePlantState.split m) ?_ ?_ A
  · simp only [singlePlantGame, Credential.Reduction.game, Credential.multiReduction,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    refine congrArg _ (funext fun ps => congrArg _ (funext fun f => congrArg PMF.pure ?_))
    simp only [SinglePlantState.split, Prod.map, id, Function.update_idem, Function.update_self,
      Function.update_eq_self]
  · rintro (⟨m', q⟩ | m') s
    · have hrun (arr : Fin n → σ) :
          ((Credential.multiReduction n G key m).handler (.inst m' q)).run arr =
            if m' = m then ProbOracleComp.query q >>= fun a => pure (a, arr)
            else ProbOracleComp.sample (G.oracle q (arr m')) >>= fun z =>
              pure (z.1, Function.update arr m' z.2) := rfl
      simp only [OracleGame.oracleLaw, singlePlantGame, Credential.Reduction.game, hrun]
      by_cases hm : m' = m
      · subst hm
        simp only [ite_true, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
          id_eq, SinglePlantState.split, Function.update_idem, Function.update_self]
        rfl
      · simp only [hm, ite_false, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, SinglePlantState.split,
          Function.update_of_ne hm, Function.update_of_ne (Ne.symm hm), Function.update_comm hm]
    · have hrun (arr : Fin n → σ) :
          ((Credential.multiReduction n G key m).handler (.corrupt m')).run arr =
            (pure (key (arr m'), arr) : ProbOracleComp spec (Key × (Fin n → σ))) := rfl
      simp only [OracleGame.oracleLaw, singlePlantGame, Credential.Reduction.game, hrun,
        SinglePlantState.split, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, Function.update_apply, and_true]

/-- **Single-position planting without a factor-`n` loss.** For a fixed copy `m : Fin n`, the
probability that `m` stays uncorrupted and `G` accepts `out.2` at `m` in `Credential.multiGame`
is at most the probability that `Credential.multiReduction n G key m` wins `G` directly. -/
theorem eval_run_multiGame_at_le (n : ℕ) (G : OracleGame spec σ Pub' Out) (key : σ → Key)
    (m : Fin n)
    (A : (Fin n → Pub') →
      ProbOracleComp (Credential.MultiQuery.Reply (n := n) spec Key) (Fin n × Out)) :
    ProbComp.eval (((Credential.multiGame n G key).withFinish fun out st =>
        decide (m ∉ st.corrupted) && G.finish out.2 (st.inst m)).run A) true ≤
      ProbComp.eval (G.run ((Credential.multiReduction n G key m).adv A)) true := by
  calc ProbComp.eval (((Credential.multiGame n G key).withFinish fun out st =>
          decide (m ∉ st.corrupted) && G.finish out.2 (st.inst m)).run A) true
      = ((singlePlantGame n G key m false).law A).toOuterMeasure
          (Prod.map id SinglePlantState.forget ⁻¹'
            {z | (decide (m ∉ z.2.corrupted) && G.finish z.1.2 (z.2.inst m)) = true}) := by
        rw [OracleGame.eval_run_true, OracleGame.law_withFinish,
          ← law_singlePlant_false n G key m A, PMF.toOuterMeasure_map_apply]
        rfl
    _ = ((singlePlantGame n G key m true).law A).toOuterMeasure
          (Prod.map id SinglePlantState.forget ⁻¹'
            {z | (decide (m ∉ z.2.corrupted) && G.finish z.1.2 (z.2.inst m)) = true}) :=
        OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad
          (singlePlantGame n G key m false) (singlePlantGame n G key m true) _ rfl
          (iub_singlePlant n G key m) A _ fun _ hz =>
            of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
    _ ≤ ((singlePlantGame n G key m true).law A).toOuterMeasure
          (Prod.map id (SinglePlantState.split m) ⁻¹'
            {z | ((Credential.multiReduction n G key m).game G).finish z.1 z.2 = true}) :=
        PMF.toOuterMeasure_mono _ fun _ hz => (Bool.and_eq_true_iff.mp hz.1).2
    _ = ProbComp.eval (G.run ((Credential.multiReduction n G key m).adv A)) true := by
        rw [← Credential.Reduction.run_game, OracleGame.eval_run_true,
          ← law_singlePlant_true n G key m A, PMF.toOuterMeasure_map_apply]

end SinglePlant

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

private theorem pmf_map_eq_bind {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

/-! ### Reduction 2: Credential conservation (`VOLE-ACT`) -/

/-- The internal simulation state of the Credential conservation reduction: everything in
`JointState` except `actPP` (passed as a parameter) and `cred` (held by the Credential
challenger). -/
structure ActSimState (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions, most recent first. -/
  redemptions : List (Redemption K M)
  /-- Locally maintained Moderation memory. -/
  mod : ModMem K M
  /-- Locally simulated authenticator challenger state. -/
  auth : AuthState K M
  /-- Presentation-to-handle link table. -/
  presTable : List (PresEntry K M)
  /-- Cached Credential updates. -/
  updCache : List (Update K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `JointState` into the Credential reduction's state and the multi-Moderator
Credential challenger's state. -/
def splitAct {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    ActSimState K N M × Credential.MultiState M (Credential.ModState K.cred) :=
  (⟨st.anchorKeys, st.omuf, st.endLedger, st.redemptions, st.mod, st.auth,
    st.presTable, st.updCache, st.directCorruptRPs⟩, st.cred)

namespace Config

section ActReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Nf]
  [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Update step inside the Credential reduction, forwarding fresh updates to the challenger's
`ModQuery.refund` oracle. -/
def actApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (ρ : ActSimState K N M) :
    ProbOracleComp (MultiCredSpec K M) (Option (U16 × K.cred.Upd) × ActSimState K N M) :=
  let pr := e.presentation
  match findCachedIn ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      do
        match ← ProbOracleComp.query (spec := MultiCredSpec K M)
            (.inst m (.refund e.handle amt.val)) with
        | none => pure (none, ρ)
        | some upd =>
          let u : Update K M := ⟨pr, amt, byRP⟩
          pure (some (amt, upd), { ρ with
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

private theorem isQueryBounded_actApplyUpdate (cfg : Config K N M) (e : PresEntry K M)
    (amt : U16) (byRP : Bool) (ρ : ActSimState K N M) :
    (cfg.actApplyUpdate e amt byRP ρ).IsQueryBounded 1 := by
  dsimp only [actApplyUpdate]
  cases findCachedIn ρ.updCache e.presentation amt with
  | some _ => exact .pure _ 1
  | none =>
    split_ifs
    · exact .pure _ 1
    · refine qb_query_bind (k := 0) _ fun o => ?_
      cases o <;> exact .pure _ 0

private theorem map_actApplyUpdate [DecidableEq K.cred.Ctx] (cfg : Config K N M) (pp : K.cred.PP)
    (hone : cfg.deploy.fixes.oneUpdate = true) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (st : JointState K N M) (hpp : st.actPP = pp)
    (hpend : hasUpdateIn st.mod e.presentation = false →
      (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending[e.handle]? =
        some (some (cfg.credCtx e.presentation.receipt.spent.params.moderator, e.pres))) :
    (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).map (Prod.map id splitAct) =
      ProbComp.eval ((fun ⟨⟨a, r⟩, s⟩ => (a, r, s)) <$>
        (((cfg.actApplyUpdate e amt byRP (splitAct st).1).runState
          (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).oracle).run
            (splitAct st).2)) := by
  simp only [applyCredUpdate, actApplyUpdate, splitAct]
  cases findCachedIn st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
  | none =>
    dsimp only
    by_cases hhu : hasUpdateIn st.mod e.presentation = true
    · simp [hone, hhu, ProbComp.eval_pure, PMF.pure_map, splitAct]
    · have hhu' : hasUpdateIn st.mod e.presentation = false := Bool.eq_false_iff.mpr hhu
      have hp := hpend hhu'
      simp only [hhu', Bool.false_eq_true, and_false, ↓reduceIte, runState_query_bind_eq,
        Credential.multiGame, Credential.consGame, Credential.modOracle, hp, hpp, bind_assoc,
        pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none =>
        simp [ProbComp.eval_pure, PMF.pure_map, Function.update_eq_self, splitAct]
      | some upd =>
        simp [ProbComp.eval_pure, PMF.pure_map, splitAct]

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx]

/-- The explicit stateful reduction from `jointGameAt pp` to `Credential.multiGame` of
`Credential.consGame`, targeting Moderator `m` in context `cfg.credCtx m`. It samples and runs
`ihat` and `auth` internally. -/
def actMultiRed {β : Type} (cfg : Config K N M) (pp : K.cred.PP) (m : Fin M) :
    Credential.Reduction (Spec K N M) (MultiCredSpec K M) (ActSimState K N M)
      (Pub K N M) (Fin M → K.cred.PK) β (Fin M × K.cred.Ctx) where
  init mpks := do
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], Moderation.State.init,
        Auth.State.init authKeys, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' (fun k => (ρ.anchorKeys k).pk)
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let oresp ← ProbOracleComp.query (spec := MultiCredSpec K M)
            (.inst m' (.issue (cfg.credCtx m') (cfg.initBal m') req))
          match oresp with
          | none => pure (none, ρ)
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions })
    | .challenge r s mt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.challenge r s mt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let ores ← ProbOracleComp.query (spec := MultiCredSpec K M)
            (.inst m' (.spend (cfg.credCtx m') chal p.spend.val pres))
          match ores with
          | none => pure (none, { ρ with auth := a₁ })
          | some (nf, h) => do
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : Presentation K M := ⟨origin, rcpt⟩
            let e : PresEntry K M := ⟨pr, h, pres⟩
            let ρ₁ : ActSimState K N M := { ρ with
              mod := cfg.deploy.present ρ.mod pr false
              auth := a₂
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← cfg.actApplyUpdate e (cfg.deploy.defaultRefund p) false ρ₁
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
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
    | .finalize x refund => fun ρ =>
      match findPresIn ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        cfg.actApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false ρ
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOk amt x.spent.params then do
          let (ok, a₁) ← ProbOracleComp.sample
            (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
              (.refund amt x) t ρ.auth)
          if ok then cfg.actApplyUpdate e amt true { ρ with auth := a₁ }
          else pure (none, { ρ with auth := a₁ })
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let ((k, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.corrupt r) ρ.mod ρ.auth)
      pure (k, { ρ with
        mod := mod', auth := auth', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let ((resp, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.forge r v) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptModerator m' => fun ρ => do
      let sk ← ProbOracleComp.query (spec := MultiCredSpec K M) (.corrupt m')
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with mod := mod', auth := auth' })
  out _ _ := (m, cfg.credCtx m)

/-- The multi-Moderator `Credential.MultiConsAdversary` obtained from `A` for target `m`. -/
def actMultiAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Credential.MultiConsAdversary 16 K.cred M :=
  fun pp => (cfg.actMultiRed pp m).adv A

/-- The single-Moderator `Credential.ConsAdversary` obtained by planting the single `consGame`
challenger at Moderator `m` and simulating all other `M - 1` Moderators, all `N` Anchors, and all
authenticator keys internally. -/
def actAdv {β : Type} [DecidableEq K.cred.Ctx] (cfg : Config K N M) (m : Fin M)
    (A : Adversary K N M β) :
    Credential.ConsAdversary 16 K.cred :=
  Credential.multiConsReduction cfg.act M m (cfg.actMultiAdv m A)

/-- `actMultiAdv` makes at most `2 * q` queries for a `q`-query adversary `A`. -/
theorem isQueryBounded_actMultiAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pp : K.cred.PP) (mpks : Fin M → K.cred.PK) :
    (cfg.actMultiAdv m A pp mpks).IsQueryBounded (2 * q) := by
  refine (cfg.actMultiRed pp m).isQueryBounded_adv (k := 2) (fun qry ρ => ?_) hA mpks
  cases qry with
  | endorse _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | redeemIssue m' req tok =>
    dsimp only [actMultiRed]
    cases cfg.ihat.scheme.verifyRedeem _ tok with
    | none => exact .pure _ 2
    | some _ =>
      dsimp only; split_ifs
      · exact .pure _ 2
      · refine qb_query_bind (k := 1) _ fun o => ?_
        cases o <;> exact .pure _ 1
  | challenge _ _ _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | spend o p ctx pres imm =>
    dsimp only [actMultiRed]
    by_cases hpre : cfg.SpendPreOk o p
    · simp only [ite_eq_left hpre]
      refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
      cases ok with
      | false => exact .pure _ 2
      | true =>
        simp only [↓reduceIte]
        refine qb_query_bind (k := 1) _ fun ores => ?_
        rcases ores with _ | ⟨nf, h⟩
        · exact .pure _ 1
        · refine qb_sample_bind _ fun _ => ?_
          cases imm with
          | false => exact .pure _ 1
          | true =>
            exact (cfg.isQueryBounded_actApplyUpdate _ _ _ _).bind fun _ => .pure _ 0
    · simp only [ite_eq_right hpre]; exact .pure _ 2
  | deliver _ _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | authorize _ _ _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | finalize x ref =>
    dsimp only [actMultiRed]
    cases findPresIn ρ.presTable x with
    | none => exact .pure _ 2
    | some e =>
      rcases ref with _ | ⟨amt, t⟩
      · exact (cfg.isQueryBounded_actApplyUpdate _ _ _ _).mono (by omega)
      · dsimp only; split_ifs
        · refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
          split_ifs
          · exact (cfg.isQueryBounded_actApplyUpdate _ _ _ _).mono (by omega)
          · exact .pure _ 2
        · exact .pure _ 2
  | corruptRP _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | forge _ _ => exact qb_sample_bind _ fun _ => .pure _ 2
  | corruptModerator _ =>
    exact qb_query_bind (k := 1) _ fun _ => qb_sample_bind _ fun _ => .pure _ 1

variable [DecidableEq K.cred.Ctx]

/-- `actAdv` makes at most `2 * q` queries to the single-Moderator `consGame` for a `q`-query
adversary `A`. -/
theorem isQueryBounded_actAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pp : K.cred.PP) (pk : K.cred.PK) :
    (cfg.actAdv m A pp pk).IsQueryBounded (2 * q) :=
  Credential.isQueryBounded_multiConsReduction cfg.act M m
    (cfg.isQueryBounded_actMultiAdv m hA) pp pk

/-- The Credential conservation bad event at Moderator `m`: `m` is uncorrupted and violated
credit conservation in `cfg.credCtx m`. -/
def actBad (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Bool :=
  decide (m ∉ st.cred.corrupted) && !decide ((st.cred.inst m).ledger.Conserved (cfg.credCtx m))

private theorem law_map_splitAct {β : Type} (cfg : Config K N M)
    (hone : cfg.deploy.fixes.oneUpdate = true) (pp : K.cred.PP) (m : Fin M)
    (fin₀ : β → JointState K N M → Bool) (A : Adversary K N M β) :
    ((cfg.jointGameAt pp fin₀).law A).map (Prod.map id splitAct) =
      ((cfg.actMultiRed pp m).game
        (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk))).law A := by
  refine OracleGame.law_map_of_represent_of_invariant _ _ splitAct
    (fun st => JInv cfg st ∧ st.actPP = pp) ?_ (jinv_initAt cfg pp) ?_ A
  · simp only [jointGameAt, jointInitAt, Credential.Reduction.game, actMultiRed,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
    rfl
  · intro q st ⟨hinv, hpp⟩
    refine ⟨?_, fun z hz =>
      let ⟨h1, h2⟩ := jinv_oracle cfg q st hinv z hz
      ⟨h1, h2.trans hpp⟩⟩
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
      simp only [jointGameAt, jointOracle, actMultiRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | redeemIssue m' req tok =>
      simp only [jointGameAt, jointOracle, actMultiRed, splitAct,
        show st.anchorPKs = fun k => (st.anchorKeys k).pk from rfl]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, ProbComp.eval_pure, PMF.pure_map, splitAct]
        · simp only [ite_eq_right hmem, runState_query_bind_eq, Credential.multiGame,
            Credential.consGame, hpp, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
    | spend o p ctx pres imm =>
      simp only [jointGameAt, jointOracle, actMultiRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
        | true =>
          simp only [↓reduceIte, runState_query_bind_eq, Credential.multiGame, Credential.consGame,
            Credential.modOracle, hpp, splitAct]
          cases cfg.act.verify pp (st.cred.inst p.moderator).sk (cfg.credCtx p.moderator)
              (cfg.spendChal o p ctx) pres with
          | none => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
          | some ns =>
            obtain ⟨nf, s'⟩ := ns
            dsimp only
            by_cases hc : s' = p.spend.val ∧
                (cfg.credCtx p.moderator, nf) ∉ (st.cred.inst p.moderator).ledger.seen
            · simp only [ite_eq_left hc, pure_bind, runState_sample_bind_eq, map_bind,
                ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
              cases imm with
              | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
              | true =>
                simp only [↓reduceIte, ProbOracleComp.runState_bind, StateT.run_bind,
                  runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
                  PMF.map_bind, PMF.pure_map]
                let h := (st.cred.inst p.moderator).ledger.pending.length
                let mst₁ : Credential.ModState K.cred :=
                  { st.cred.inst p.moderator with
                    ledger := (st.cred.inst p.moderator).ledger.accept
                      (cfg.credCtx p.moderator) nf p.spend.val pres }
                let st₁ : JointState K N M :=
                  { st with
                    actPP := pp
                    cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                    mod := cfg.deploy.present st.mod ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false
                    auth := a₂
                    presTable := st.presTable ++ [⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩] }
                have hu := cfg.map_actApplyUpdate pp hone
                  ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩ (cfg.deploy.defaultRefund p) false st₁ rfl
                  (fun _ => by simp [st₁, mst₁, h, Credential.Ledger.accept])
                have h1 := congrArg (fun μ => μ.map fun z =>
                  (some ((⟨⟨p, ctx, nf⟩, rt⟩ : Receipt K M), z.1.map Prod.snd), z.2)) hu
                simp only [ProbComp.eval_map, pmf_map_eq_bind, PMF.bind_bind,
                  PMF.pure_bind] at h1
                exact h1
            · simp [ite_eq_right hc, ProbComp.eval_pure, PMF.pure_map, splitAct]
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | finalize x ref =>
      simp only [jointGameAt, jointOracle, actMultiRed,
        show (splitAct st).1.presTable = st.presTable from rfl]
      cases hfp : findPresIn st.presTable x with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some e =>
        have he := (hinv.spend.of_findPres_eq_some hfp).1
        rcases ref with _ | ⟨amt, t⟩
        · exact cfg.map_actApplyUpdate pp hone e (cfg.deploy.defaultRefund x.spent.params) false
            st hpp (hinv.spend.pending_of_no_update e he)
        · dsimp only
          by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
          · simp only [ite_eq_left hcap, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
              PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAct]
            | true =>
              simp only [↓reduceIte]
              exact cfg.map_actApplyUpdate pp hone e amt true { st with auth := a₁ } hpp
                (hinv.spend.pending_of_no_update e he)
          · simp [ite_eq_right hcap, ProbComp.eval_pure, PMF.pure_map]
    | corruptModerator m' =>
      simp only [jointGameAt, jointOracle, actMultiRed, runState_query_bind_eq,
        Credential.multiGame, pure_bind, runState_sample_bind_eq, runState_pure_eq, map_bind,
        map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl

/-- **Exact distribution equality for the multi-Moderator Credential reduction** (under
`FIX_ONE_UPDATE`). -/
theorem eval_actBad_eq_multiCons {β : Type} (cfg : Config K N M)
    (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M) (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st => cfg.actBad m st) A) =
      ProbComp.eval (Credential.multiConsExperiment cfg.act M (cfg.actMultiAdv m A)) := by
  rw [jointExp, run_jointGame_eq_bind, Credential.multiConsExperiment]
  refine eval_bind_congr_of_support cfg.act.setup fun pp _ => ?_
  rw [actMultiAdv, ← Credential.Reduction.run_game]
  exact eval_run_eq_of_law_map _ _ splitAct A
    (cfg.law_map_splitAct hone pp m _ A) (fun _ _ => rfl)

/-- Under `FIX_ONE_UPDATE`, `Pr[actBad m]` equals the multi-Moderator conservation probability of
`actMultiAdv m A`. -/
theorem pr_actBad_eq_multiCons {β : Type} (cfg : Config K N M)
    (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.actBad m st) A] =
      Pr[Credential.multiConsExperiment cfg.act M (cfg.actMultiAdv m A)] := by
  rw [cfg.eval_actBad_eq_multiCons hone m A]

/-- **Single-Moderator Credential reduction (no factor-`M` loss).** Under `FIX_ONE_UPDATE`, the
probability that `m` stays uncorrupted and violates credit conservation in `jointGame` is at most
`actConservationAdv` of the single-Moderator reduction `actAdv m A`. -/
theorem pr_actBad_le_actConservationAdv {β : Type} (cfg : Config K N M)
    (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.actBad m st) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdv m A) := by
  rw [cfg.pr_actBad_eq_multiCons hone m A, Credential.multiConsExperiment,
    Credential.actConservationAdv, Credential.consExperiment]
  refine pr_bind_le_of_eval cfg.act.setup fun pp => ?_
  have hout : ∀ z ∈ ((Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).law
      (cfg.actMultiAdv m A pp)).support, z.1.1 = m := by
    intro z hz
    simp only [OracleGame.law, actMultiAdv, Credential.Reduction.adv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hz
    rfl
  refine le_trans ?_ (eval_run_multiGame_at_le M (Credential.consGame cfg.act pp) (·.sk) m
    (cfg.actMultiAdv m A pp))
  have himp := OracleGame.eval_run_true_le_of_imp
    (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk))
    (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).finish
    (fun out st => decide (m ∉ st.corrupted) &&
      (Credential.consGame cfg.act pp).finish out.2 (st.inst m))
    (cfg.actMultiAdv m A pp) fun z hz hf => by
      simpa only [Credential.multiGame, hout z hz] using hf
  rwa [OracleGame.withFinish_finish] at himp

end ActReduction

end Config

end MoleSpec.Composed
