module

public import MoleSpec.Composed.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: explicit single-primitive reductions

Every security bound of the composed three-layer MOLE protocol is proved by an explicit stateful
reduction (`MoleSpec.Credential.Reduction`) that wraps an arbitrary composed adversary `A` and
simulates the other two primitives internally with explicit randomness via `ProbComp` and
`ProbOracleComp.sample`. There are no unformalized hybrid or "standard reduction" steps.

For each reduction we prove **exact distribution equality** (or exact equality to the
multi-Moderator game followed by lossless single-position planting) and an **explicit query-count
bound**:

* **Endorsement (`ihatGrantAdv`, `ihatAdv`):** simulates `act` (all `M` Moderators) and `auth`
  (all Relying Parties) internally, forwarding only `Query.endorse` to `IHAT.omufExperiment`.
  Makes at most `q` queries for a `q`-query adversary `A`.
* **Credential conservation (`actMultiAdv`, `actAdv`):** under `FIX_ONE_UPDATE`, simulates `ihat`
  (all `N` Anchors) and `auth` internally, forwarding `redeemIssue`, `spend`, `finalize` and
  `corruptModerator` to `Credential.multiConsExperiment`, and then plants a single `consGame` at
  target Moderator `m` via `Credential.multiConsReduction` (with **no** factor-`M` loss for a
  fixed target `m`). Makes at most `2 * q` queries (`spend` with `immediate = true` makes one
  `spend` and one `refund` query; every other query makes at most one).
* **Authenticator (`authAdv`):** simulates `ihat` and `act` internally, forwarding authenticator
  operations to `Auth.game`. Exact equality holds for every terminal predicate `win` of the
  authenticator state (so `ufAdv`, `ufRoleAdv`, `roleSepAdv` and `bindAdv` all transfer). Makes at
  most `max 2 cfg.maxRps * q` queries (`corruptModerator m` reveals `(rpsOf m).length` keys;
  `spend` makes at most `2`; every other query makes at most `1`).
* **Endorsement binding (`bindingRed`):** simulates the entire three-layer deployment inside
  `Endorsement.Binder`, extracting the first accepted `Redemption` whose nullifier matches the
  target and whose projected field differs. Exact distribution equality with
  `Endorsement.bindingGame`.
* **Revocation (`revActMultiAdv`, `revActAdv`, `revAuthAdv`):** the matching single-primitive
  reductions for `Config.revGame`, reducing to `Credential.actHonestZeroForgeAdv` /
  `Credential.actHonestForgeAdv` (at most `q` queries) and `AuthScheme.ufAdv` (at most
  `max 2 cfg.maxRps * q` queries).

## Main results

* `MoleSpec.Composed.eval_run_multiGame_at_le`: single-position planting bound for
  `Credential.multiGame` (no sum over `Fin n` when the target `m` is fixed).
* `MoleSpec.Composed.Config.eval_ihatOmuf_eq`, `pr_ihatOmuf_eq`, `eval_ihatRate_eq`,
  `pr_ihatOverflow_le`, `isQueryBounded_ihatAdv`.
* `MoleSpec.Composed.Config.eval_actBad_eq_multiCons`, `pr_actBad_eq_multiCons`,
  `pr_actBad_le_actConservationAdv`, `isQueryBounded_actAdv`.
* `MoleSpec.Composed.Config.eval_auth_eq`, `pr_authForged_eq_ufAdv`, `isQueryBounded_authAdv`.
* `MoleSpec.Composed.Config.eval_bindingExp_eq`.
* `MoleSpec.Composed.Config.eval_revActBad_eq_multiHonest`, `pr_revActBad_le_zeroForge`,
  `pr_revActBad_le_forge`, `isQueryBounded_revActAdv`, `eval_revAuth_eq`,
  `pr_revAuthForged_eq_ufAdv`, `isQueryBounded_revAuthAdv`.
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

/-! ### Small query-bound and PMF helpers -/

private theorem qb_sample_bind {Q α β : Type} {spec : Q → Type} {k : ℕ} (p : ProbComp α)
    {f : α → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded k := by
  simpa using (ProbOracleComp.IsQueryBounded.sample (spec := spec) p).bind hf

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

private theorem anchorPKs_eq {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    st.anchorPKs = fun k => (st.anchorKeys k).pk := rfl

private theorem pmf_map_eq_bind {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

private theorem eval_map_runState_sample {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α) (s : σ) (g : α × σ → γ) :
    ProbComp.eval (g <$> ((ProbOracleComp.sample p).runState O).run s) =
      (ProbComp.eval p).map fun a => g (a, s) := by
  simp only [ProbOracleComp.runState_sample, StateT.run_lift, map_bind, map_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-! ### Wrapping `IHAT.omufOracle` as an `OracleGame` -/

/-- The challenger state of the `OracleGame` wrapper around `IHAT.omufOracle`. -/
abbrev IhatGameState (C : IhatCarriers) (N : ℕ) : Type :=
  (Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N

/-- `IHAT.omufOracle` packaged as a `MoleSpec.OracleGame` with an arbitrary terminal predicate. -/
def ihatOracleGame {C : IhatCarriers} [DecidableEq C.PK] (S : Endorsement.IhatScheme C)
    (N : ℕ) {Out : Type} (finish : Out → IhatGameState C N → Bool) :
    OracleGame (Endorsement.Issue C N) (IhatGameState C N) (Fin N → C.PK) Out where
  init := do
    let keys ← OracleComp.replicateFin N S.scheme.keyGen
    pure (fun k => (keys k).pk, (keys, ⟨[]⟩))
  oracle q := fun st => do
    let (r, omuf') ← IHAT.omufOracle S.scheme st.1 q st.2
    pure (r, (st.1, omuf'))
  finish := finish

/-- Evaluating `ihatOracleGame` agrees with running `IHAT.omufOracle` on freshly sampled Anchor
keys and applying `finish`. -/
theorem eval_run_ihatOracleGame {C : IhatCarriers} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) (N : ℕ) {Out : Type}
    (finish : Out → IhatGameState C N → Bool)
    (B : (Fin N → C.PK) → ProbOracleComp (Endorsement.Issue C N) Out) :
    ProbComp.eval ((ihatOracleGame S N finish).run B) =
      ProbComp.eval (do
        let keys ← OracleComp.replicateFin N S.scheme.keyGen
        let z ← ((B fun k => (keys k).pk).runState (IHAT.omufOracle S.scheme keys)).run ⟨[]⟩
        pure (finish z.1 (keys, z.2))) := by
  simp only [OracleGame.run, ihatOracleGame, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbOracleComp.eval_runState]
  refine congrArg _ (funext fun keys => ?_)
  have hmap := ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval (IHAT.omufOracle S.scheme keys q s))
    (fun q (st : IhatGameState C N) =>
      (ProbComp.eval (IHAT.omufOracle S.scheme st.1 q st.2)).bind fun a =>
        PMF.pure (a.1, st.1, a.2))
    (fun o => (keys, o)) (fun _ _ => rfl)
    (B fun k => (keys k).pk) ⟨[]⟩
  rw [← hmap, PMF.bind_map]
  rfl

/-! ### Reduction 1: Endorsement (`VOLE-IHAT`) -/

/-- The internal simulation state of the Endorsement reduction: everything in `JointState` except
the honest Anchors' secret keys and `omuf` log (retaining only their public keys). -/
structure IhatSimState (K : Carriers) (N M : ℕ) where
  /-- Public keys of the `N` honest Anchors, supplied by the `IHAT` challenger. -/
  anchorPKs : Fin N → K.endorse.PK
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions, most recent first. -/
  redemptions : List (Redemption K M)
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated multi-Moderator Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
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

/-- Project a `JointState` into the Endorsement reduction's state and the `IHAT` challenger's
state. -/
def splitIhat {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    IhatSimState K N M × IhatGameState K.endorse N :=
  (⟨st.anchorPKs, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod, st.auth,
    st.presTable, st.updCache, st.directCorruptRPs⟩, (st.anchorKeys, st.omuf))

namespace Config

section IhatReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
/-- Local update step inside the Endorsement reduction, mirroring `Config.applyCredUpdate`. -/
def ihatApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (ρ : IhatSimState K N M) : ProbComp (Option (U16 × K.cred.Upd) × IhatSimState K N M) :=
  let pr := e.presentation
  match findCachedIn ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := ρ.cred.inst m
      do
        match ← cfg.act.update ρ.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, ρ)
        | some upd =>
          let u : Update K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { ρ with
            cred := { ρ.cred with inst := Function.update ρ.cred.inst m mst' }
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
private theorem map_ihatApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16)
    (byRP : Bool) (st : JointState K N M) :
    (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).map (Prod.map id splitIhat) =
      (ProbComp.eval (cfg.ihatApplyUpdate e amt byRP (splitIhat st).1)).map
        fun z => (z.1, z.2, (splitIhat st).2) := by
  simp only [applyCredUpdate, ihatApplyUpdate, splitIhat]
  cases findCachedIn st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn st.mod e.presentation = true
    · simp [h1, ProbComp.eval_pure, PMF.pure_map, splitIhat]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]

/-- The explicit stateful reduction from `jointGame` to the `IHAT` issuance oracle, outputting the
accepted redemption attempts at Moderator `m`. It samples and runs `act` and `auth` internally. -/
def ihatRed {β : Type} (cfg : Config K N M) (m : Fin M) :
    Credential.Reduction (Spec K N M) (Endorsement.Issue K.endorse N) (IhatSimState K N M)
      (Pub K N M) (Fin N → K.endorse.PK) β
      (Endorsement.Attempts K.endorse K.cred.IssueReq) where
  init pks := do
    let pp ← cfg.act.setup
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨pks, pp, mpks, apub⟩,
      ⟨pks, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.State.init,
        Auth.State.init authKeys, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let resp ← ProbOracleComp.query q
      pure (resp, ρ)
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' ρ.anchorPKs
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let (oresp, mst') ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m') req)
              (ρ.cred.inst m'))
          let cred' := { ρ.cred with inst := Function.update ρ.cred.inst m' mst' }
          match oresp with
          | none => pure (none, { ρ with cred := cred' })
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions
              cred := cred' })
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
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁, auth := a₁ })
          | some (nf, h) => do
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : Presentation K M := ⟨origin, rcpt⟩
            let e : PresEntry K M := ⟨pr, h, pres⟩
            let ρ₁ : IhatSimState K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.present ρ.mod pr false
              auth := a₂
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.ihatApplyUpdate e (cfg.deploy.defaultRefund p) false ρ₁)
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
        ProbOracleComp.sample
          (cfg.ihatApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOk amt x.spent.params then do
          let (ok, a₁) ← ProbOracleComp.sample
            (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
              (.refund amt x) t ρ.auth)
          if ok then
            ProbOracleComp.sample (cfg.ihatApplyUpdate e amt true { ρ with auth := a₁ })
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
      let sk := (ρ.cred.inst m').sk
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
        mod := mod', auth := auth' })
  out _ ρ := attemptsOf ρ.redemptions m

/-- The `Endorsement.GrantAdversary` obtained by running `A` inside `ihatRed cfg m`. -/
def ihatGrantAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Endorsement.GrantAdversary K.endorse N K.cred.IssueReq :=
  (cfg.ihatRed m).adv A

/-- The `IHAT.OmufAdversary` obtained by composing `ihatGrantAdv` with
`Endorsement.oneMoreReduction`. -/
def ihatAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    IHAT.OmufAdversary (ihatTypes K.endorse) N :=
  Endorsement.oneMoreReduction cfg.ihat cfg.bind m (cfg.policy m) (cfg.ihatGrantAdv m A)

/-- `ihatGrantAdv` makes at most `q` Endorsement issuance queries for a `q`-query adversary. -/
theorem isQueryBounded_ihatGrantAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pks : Fin N → K.endorse.PK) : (cfg.ihatGrantAdv m A pks).IsQueryBounded q := by
  have h := (cfg.ihatRed m).isQueryBounded_adv (k := 1) (fun qry ρ => ?_) hA pks
  · rwa [Nat.one_mul] at h
  · cases qry with
    | endorse q' =>
      exact (qb_query_bind q' fun _ => .pure _ 0)
    | redeemIssue m' req tok =>
      dsimp only [ihatRed]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => exact .pure _ 1
      | some enf =>
        dsimp only; split_ifs
        · exact .pure _ 1
        · exact qb_sample_bind _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ 1
    | challenge r s mt => exact qb_sample_bind _ fun _ => .pure _ 1
    | spend o p ctx pres imm =>
      dsimp only [ihatRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre]
        refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => exact .pure _ 1
        | true =>
          simp only [↓reduceIte]
          refine qb_sample_bind _ fun ⟨ores, _⟩ => ?_
          rcases ores with _ | ⟨nf, h⟩
          · exact .pure _ 1
          · refine qb_sample_bind _ fun _ => ?_
            cases imm with
            | false => exact .pure _ 1
            | true => exact qb_sample_bind _ fun _ => .pure _ 1
      · simp only [ite_eq_right hpre]; exact .pure _ 1
    | deliver r x => exact qb_sample_bind _ fun _ => .pure _ 1
    | authorize r x amt => exact qb_sample_bind _ fun _ => .pure _ 1
    | finalize x ref =>
      dsimp only [ihatRed]
      cases findPresIn ρ.presTable x with
      | none => exact .pure _ 1
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
        · dsimp only; split_ifs
          · refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
            split_ifs
            · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
            · exact .pure _ 1
          · exact .pure _ 1
    | corruptRP r => exact qb_sample_bind _ fun _ => .pure _ 1
    | forge r v => exact qb_sample_bind _ fun _ => .pure _ 1
    | corruptModerator m' => exact qb_sample_bind _ fun _ => .pure _ 1

/-- `ihatAdv` makes at most `q` Endorsement issuance queries for a `q`-query adversary. -/
theorem isQueryBounded_ihatAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pks : Fin N → K.endorse.PK) : (cfg.ihatAdv m A pks).IsQueryBounded q :=
  Endorsement.oneMoreReduction_queries _ _ _ _ _ (cfg.isQueryBounded_ihatGrantAdv m hA) pks

private theorem law_map_splitIhat {β : Type} (cfg : Config K N M) (m : Fin M)
    (fin₀ : β → JointState K N M → Bool)
    (fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool)
    (A : Adversary K N M β) :
    ((cfg.jointGame fin₀).law A).map (Prod.map id splitIhat) =
      ((cfg.ihatRed m).game (ihatOracleGame cfg.ihat N fin₁)).law A := by
  refine OracleGame.law_map_of_represent _ _ splitIhat ?_ ?_ A
  · simp only [jointGame, jointInit, jointInitAt, Credential.Reduction.game, ihatRed,
      ihatOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    rfl
  · intro q st
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse q' =>
      simp only [jointGame, jointOracle, ihatRed, ihatOracleGame, runState_query_bind_eq,
        runState_pure_eq, map_bind, map_pure, bind_assoc, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | redeemIssue m' req tok =>
      simp only [jointGame, jointOracle, ihatRed, splitIhat]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, ProbComp.eval_pure, PMF.pure_map, splitIhat]
        · simp only [ite_eq_right hmem, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _
    | corruptModerator _ =>
      simp only [jointGame, jointOracle, ihatRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend o p ctx pres imm =>
      simp only [jointGame, jointOracle, ihatRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          rcases ores with _ | ⟨nf, h⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
          · simp only [runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases imm with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              have hu := cfg.map_ihatApplyUpdate ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩
                (cfg.deploy.defaultRefund p) false
                { st with
                  cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                  mod := cfg.deploy.present st.mod ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false
                  auth := a₂
                  presTable := st.presTable ++ [⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩] }
              have h1 := congrArg (fun μ => μ.map fun z =>
                (some ((⟨⟨p, ctx, nf⟩, rt⟩ : Receipt K M), z.1.map Prod.snd), z.2)) hu
              simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind] at h1
              exact h1
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | finalize x ref =>
      simp only [jointGame, jointOracle, ihatRed,
        show (splitIhat st).1.presTable = st.presTable from rfl]
      cases findPresIn st.presTable x with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · simp only [eval_map_runState_sample]
          exact cfg.map_ihatApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false st
        · dsimp only
          by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
          · simp only [ite_eq_left hcap, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
              PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
            | true =>
              simp only [↓reduceIte, eval_map_runState_sample]
              exact cfg.map_ihatApplyUpdate e amt true { st with auth := a₁ }
          · simp [ite_eq_right hcap, ProbComp.eval_pure, PMF.pure_map]

variable [DecidableEq K.endorse.Context]

/-- The `IHAT-OMUF` winning event evaluated on a composed `JointState` for Moderator `m`. -/
def ihatOmufWin (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Bool :=
  IHAT.omufAccept cfg.ihat.scheme st.anchorPKs st.omuf
    (Endorsement.evidence cfg.ihat.scheme (cfg.policy m st.anchorPKs) (cfg.bind.red m)
      (Endorsement.candidates cfg.bind m (st.attempts m)))

/-- The Endorsement overflow bad event at Moderator `m`: `m`'s policy is honest and well formed,
and `m` accepted strictly more than `L * anchorGrants` Endorsement redemptions. -/
def ihatOverflow (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Bool :=
  decide (cfg.PolicyHonest m st.anchorPKs ∧
    st.showLimit cfg m * st.anchorGrants cfg m < (st.endLedger m).accepted.length)

/-- **Exact distribution equality for the Endorsement `rateGame` reduction.** -/
theorem eval_ihatRate_eq {β : Type} (cfg : Config K N M) (m : Fin M)
    (bad : ℕ → ℕ → ℕ → Prop) (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st =>
        Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
          ⟨st.anchorPKs, st.attempts m, st.omuf⟩) A) =
      ProbComp.eval (Endorsement.rateGame cfg.ihat cfg.bind m (cfg.policy m)
        (cfg.ihatGrantAdv m A) bad) := by
  let fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool := fun rs s =>
    Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
      ⟨fun k => (s.1 k).pk, rs, s.2⟩
  have h1 := eval_run_eq_of_law_map _ _ splitIhat A
    (cfg.law_map_splitIhat m (fun _ st =>
      Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
        ⟨st.anchorPKs, st.attempts m, st.omuf⟩) fin₁ A) (fun _ _ => rfl)
  rw [jointExp, h1, Credential.Reduction.run_game, eval_run_ihatOracleGame]
  simp only [Endorsement.rateGame, Endorsement.grantTrace, ihatGrantAdv, ← bind_pure_comp,
    bind_assoc, pure_bind, fin₁]

/-- **Exact distribution equality for the Endorsement `IHAT-OMUF` reduction.** -/
theorem eval_ihatOmuf_eq {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st => cfg.ihatOmufWin m st) A) =
      ProbComp.eval (IHAT.omufExperiment cfg.ihat.scheme N (cfg.ihatAdv m A)) := by
  let fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool := fun rs s =>
    IHAT.omufAccept cfg.ihat.scheme (fun k => (s.1 k).pk) s.2
      (Endorsement.evidence cfg.ihat.scheme (cfg.policy m fun k => (s.1 k).pk) (cfg.bind.red m)
        (Endorsement.candidates cfg.bind m rs))
  have h1 := eval_run_eq_of_law_map _ _ splitIhat A
    (cfg.law_map_splitIhat m (fun _ st => cfg.ihatOmufWin m st) fin₁ A) (fun _ _ => rfl)
  rw [jointExp, h1, Credential.Reduction.run_game, eval_run_ihatOracleGame]
  simp only [IHAT.omufExperiment, ihatAdv, Endorsement.oneMoreReduction, ihatGrantAdv,
    ← bind_pure_comp, ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eq,
    bind_assoc, pure_bind, fin₁]

/-- The probability of `ihatOmufWin m` in `jointGame` equals `ihatOneMoreAdv` of `ihatAdv m A`. -/
theorem pr_ihatOmuf_eq {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.ihatOmufWin m st) A] =
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  rw [Endorsement.ihatOneMoreAdv, Experiment.coe_succProbability, cfg.eval_ihatOmuf_eq m A]

/-- The probability of `ihatOverflow m` in `jointGame` is at most `ihatOneMoreAdv` of
`ihatAdv m A`. -/
theorem pr_ihatOverflow_le {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.ihatOverflow m st) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  rw [← cfg.pr_ihatOmuf_eq m A]
  refine pr_le_of_eval_le (OracleGame.eval_run_true_le_of_imp
    (cfg.jointGame fun _ _ => false) _ _ A fun z hz hbad => ?_)
  have hinv := jinv_of_mem_support cfg _ A z hz
  obtain ⟨⟨hwf, hhon⟩, hover⟩ := of_decide_eq_true hbad
  refine Endorsement.oneMore_of_overflow _ _ _ _ _ _ hwf hhon ?_
  change z.2.showLimit cfg m * z.2.anchorGrants cfg m <
    (Endorsement.replay (cfg.endCheck z.2.anchorPKs m)
      (Endorsement.candidates cfg.bind m (z.2.attempts m))).accepted.length
  rw [← hinv.endorse.ledger_eq m]
  exact hover

end IhatReduction

end Config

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

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.KeyIdx] in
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

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.KeyIdx] in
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

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
private theorem map_actApplyUpdate (cfg : Config K N M) (pp : K.cred.PP)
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
def actAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Credential.ConsAdversary 16 K.cred :=
  Credential.multiConsReduction cfg.act M m (cfg.actMultiAdv m A)

omit [DecidableEq K.cred.Ctx] in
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

/-! ### Reduction 3: Authenticator (`AuthScheme`) -/

/-- The internal simulation state of the authenticator reduction: everything in `JointState`
except `auth` (held by the `Auth.game` challenger). -/
structure AuthSimState (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions, most recent first. -/
  redemptions : List (Redemption K M)
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated multi-Moderator Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Locally maintained Moderation memory. -/
  mod : ModMem K M
  /-- Presentation-to-handle link table. -/
  presTable : List (PresEntry K M)
  /-- Cached Credential updates. -/
  updCache : List (Update K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `JointState` into the authenticator reduction's state and the `Auth.game`
challenger's state. -/
def splitAuth {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    AuthSimState K N M × AuthState K M :=
  (⟨st.anchorKeys, st.omuf, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod,
    st.presTable, st.updCache, st.directCorruptRPs⟩, st.auth)

namespace Config

section AuthReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
/-- Local update step inside the authenticator reduction, mirroring `Config.applyCredUpdate`. -/
def authApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (ρ : AuthSimState K N M) : ProbComp (Option (U16 × K.cred.Upd) × AuthSimState K N M) :=
  let pr := e.presentation
  match findCachedIn ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := ρ.cred.inst m
      do
        match ← cfg.act.update ρ.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, ρ)
        | some upd =>
          let u : Update K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { ρ with
            cred := { ρ.cred with inst := Function.update ρ.cred.inst m mst' }
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
private theorem map_authApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16)
    (byRP : Bool) (st : JointState K N M) :
    (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).map (Prod.map id splitAuth) =
      (ProbComp.eval (cfg.authApplyUpdate e amt byRP (splitAuth st).1)).map
        fun z => (z.1, z.2, (splitAuth st).2) := by
  simp only [applyCredUpdate, authApplyUpdate, splitAuth]
  cases findCachedIn st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn st.mod e.presentation = true
    · simp [h1, ProbComp.eval_pure, PMF.pure_map, splitAuth]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]

/-- The explicit stateful reduction from `jointGame` to `Auth.game`. It samples and runs `ihat`
and `act` internally and works for every setting of `Moderation.Fixes`. -/
def authRed {β : Type} (cfg : Config K N M) :
    Credential.Reduction (Spec K N M) (AuthSpec K M) (AuthSimState K N M)
      (Pub K N M) K.AuthPub β Unit where
  init apub := do
    let pp ← cfg.act.setup
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.State.init, [], [], ∅⟩)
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
          let (oresp, mst') ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m') req)
              (ρ.cred.inst m'))
          let cred' := { ρ.cred with inst := Function.update ρ.cred.inst m' mst' }
          match oresp with
          | none => pure (none, { ρ with cred := cred' })
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions
              cred := cred' })
    | .challenge r s mt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.challenge r s mt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let ok ← Moderation.verify (cfg.deploy.keyOf origin) (.spend p) spendCtx
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁ })
          | some (nf, h) => do
            let rt ← Moderation.issue (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : Presentation K M := ⟨origin, rcpt⟩
            let e : PresEntry K M := ⟨pr, h, pres⟩
            let ρ₁ : AuthSimState K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.present ρ.mod pr false
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.authApplyUpdate e (cfg.deploy.defaultRefund p) false ρ₁)
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, ρ)
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.deliver r x)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .authorize r x amt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.authorize r x amt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .finalize x refund => fun ρ =>
      match findPresIn ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        ProbOracleComp.sample
          (cfg.authApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOk amt x.spent.params then do
          let ok ← Moderation.verify (cfg.deploy.keyOf e.presentation.origin) (.refund amt x) t
          if ok then ProbOracleComp.sample (cfg.authApplyUpdate e amt true ρ)
          else pure (none, ρ)
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let (k, mod') ← (Moderation.handler cfg.deploy (.corrupt r)).run ρ.mod
      pure (k, { ρ with mod := mod', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.forge r v)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.cred.inst m').sk
      let (ks, mod') ← corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
        mod := mod' })
  out _ _ := ()

/-- The `Auth.Adversary` obtained by running `A` inside `authRed`. -/
def authAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Auth.Adversary K.KeyIdx K.AuthKey K.AuthPub (Msg K M) K.Tag Unit :=
  cfg.authRed.adv A

omit [DecidableEq K.KeyIdx] in
/-- `authAdv` makes at most `max 2 cfg.maxRps * q` authenticator queries for a `q`-query
adversary `A`. -/
theorem isQueryBounded_authAdv {β : Type} (cfg : Config K N M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apub : K.AuthPub) :
    (cfg.authAdv A apub).IsQueryBounded (max 2 cfg.maxRps * q) := by
  have h2 : 2 ≤ max 2 cfg.maxRps := le_max_left _ _
  have hmod : ∀ (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag) (s : ModMem K M)
      {γ : Type} (f : mq.Resp K.AuthKey × ModMem K M → γ),
      (((Moderation.handler cfg.deploy mq).run s) >>= fun z =>
        (pure (f z) : ProbOracleComp (AuthSpec K M) γ)).IsQueryBounded (max 2 cfg.maxRps) :=
    fun mq s _ f =>
      ((Moderation.handler_isQueryBounded cfg.deploy mq s).bind fun _ => .pure _ 0).mono
        (by simp)
  refine cfg.authRed.isQueryBounded_adv (k := max 2 cfg.maxRps) (fun qry ρ => ?_) hA apub
  cases qry with
  | endorse _ => exact qb_sample_bind _ fun _ => .pure _ _
  | redeemIssue m' req tok =>
    dsimp only [authRed]
    cases cfg.ihat.scheme.verifyRedeem _ tok with
    | none => exact .pure _ _
    | some _ =>
      dsimp only; split_ifs
      · exact .pure _ _
      · exact qb_sample_bind _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ _
  | challenge r s mt => exact hmod (.challenge r s mt) ρ.mod _
  | spend o p ctx pres imm =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [authRed]
    by_cases hpre : cfg.SpendPreOk o p
    · simp only [ite_eq_left hpre]
      refine qb_query_bind (k := 1) _ fun ok => ?_
      cases ok with
      | false => exact .pure _ 1
      | true =>
        simp only [↓reduceIte]
        refine qb_sample_bind _ fun ⟨ores, _⟩ => ?_
        rcases ores with _ | ⟨nf, h⟩
        · exact .pure _ 1
        · refine qb_query_bind (k := 0) _ fun _ => ?_
          cases imm with
          | false => exact .pure _ 0
          | true => exact qb_sample_bind _ fun _ => .pure _ 0
    · simp only [ite_eq_right hpre]; exact .pure _ 2
  | deliver r x => exact hmod (.deliver r x) ρ.mod _
  | authorize r x amt => exact hmod (.authorize r x amt) ρ.mod _
  | finalize x ref =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [authRed]
    cases findPresIn ρ.presTable x with
    | none => exact .pure _ 2
    | some e =>
      rcases ref with _ | ⟨amt, t⟩
      · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
      · dsimp only; split_ifs
        · refine qb_query_bind (k := 1) _ fun ok => ?_
          split_ifs
          · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
          · exact .pure _ 1
        · exact .pure _ 2
  | corruptRP r => exact hmod (.corrupt r) ρ.mod _
  | forge r v => exact hmod (.forge r v) ρ.mod _
  | corruptModerator m' =>
    have hc := (isQueryBounded_corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).bind
      fun z => OracleComp.IsCostBounded.pure (((ρ.cred.inst m').sk, z.1),
        { ρ with
          cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
          mod := z.2 }) 0
    exact hc.mono (by simpa using (cfg.length_rpsOf_le_maxRps m').trans (le_max_right 2 _))

/-- **Exact distribution equality for the authenticator reduction**, for every terminal predicate
`win` of the authenticator challenger's state. -/
theorem eval_auth_eq {β : Type} (cfg : Config K N M) (win : AuthState K M → Bool)
    (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st => win st.auth) A) =
      ProbComp.eval (Auth.exp cfg.auth (fun _ a => win a) (cfg.authAdv A)) := by
  rw [jointExp, Auth.exp, authAdv, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _ splitAuth ?_ ?_ (fun _ _ => rfl) A
  · simp only [jointGame, jointInit, jointInitAt, Credential.Reduction.game, authRed, Auth.game,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    calc _ = (ProbComp.eval cfg.act.setup).bind fun pp =>
            (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
            (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
            (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
              (·.sk)).init).bind fun mc => _ := by
          refine congrArg _ (funext fun pp => ?_)
          rw [show ((ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind
              fun akeys => (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
                (·.sk)).init).bind fun mc => (ProbComp.eval cfg.auth.keyGen).bind fun ak => _) =
              (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
                (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
                (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
                  (·.sk)).init).bind fun mc => _ from
            congrArg _ (funext fun _ => PMF.bind_comm _ _ _)]
          exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  · intro q st
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse _ =>
      simp only [jointGame, jointOracle, authRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | redeemIssue m' req tok =>
      simp only [jointGame, jointOracle, authRed, splitAuth,
        show st.anchorPKs = fun k => (st.anchorKeys k).pk from rfl]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, ProbComp.eval_pure, PMF.pure_map, splitAuth]
        · simp only [ite_eq_right hmem, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
      simp only [jointGame, jointOracle, runMod, authRed, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend o p ctx pres imm =>
      simp only [jointGame, jointOracle, authRed, Auth.game]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, Moderation.verify, runState_query_bind_eq, Auth.oracle,
          map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          rcases ores with _ | ⟨nf, h⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
          · simp only [Moderation.issue, runState_query_bind_eq, Auth.oracle, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases imm with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              have hu := cfg.map_authApplyUpdate ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩
                (cfg.deploy.defaultRefund p) false
                { st with
                  cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                  mod := cfg.deploy.present st.mod ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false
                  auth := a₂
                  presTable := st.presTable ++ [⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩] }
              have h1 := congrArg (fun μ => μ.map fun z =>
                (some ((⟨⟨p, ctx, nf⟩, rt⟩ : Receipt K M), z.1.map Prod.snd), z.2)) hu
              simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind] at h1
              exact h1
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | finalize x ref =>
      simp only [jointGame, jointOracle, authRed, Auth.game,
        show (splitAuth st).1.presTable = st.presTable from rfl]
      cases findPresIn st.presTable x with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · simp only [eval_map_runState_sample]
          exact cfg.map_authApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false st
        · dsimp only
          by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
          · simp only [ite_eq_left hcap, Moderation.verify, runState_query_bind_eq, Auth.oracle,
              map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
            | true =>
              simp only [↓reduceIte, eval_map_runState_sample]
              exact cfg.map_authApplyUpdate e amt true { st with auth := a₁ }
          · simp [ite_eq_right hcap, ProbComp.eval_pure, PMF.pure_map]
    | corruptModerator _ =>
      simp only [jointGame, jointOracle, authRed, Auth.game, ProbOracleComp.runState_bind,
        StateT.run_bind, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl

/-- The probability of an authenticator forgery in `jointGame` equals `cfg.auth.ufAdv` of
`cfg.authAdv A`. -/
theorem pr_authForged_eq_ufAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => st.auth.forged) A] = cfg.auth.ufAdv (cfg.authAdv A) := by
  rw [AuthScheme.ufAdv, AuthScheme.ufExp, cfg.eval_auth_eq (fun a => a.forged) A]

end AuthReduction

/-! ### Reduction 4: Endorsement binding (`S3a`, `S3b`) -/

section BindingReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- The explicit `Endorsement.Binder` reduction wrapping a `ComposedBinder` by sampling and running
the entire three-layer deployment internally and returning the first accepted redemption whose
nullifier matches the target's and whose projected `field` differs (or the target itself as a
non-winning fallback). -/
def bindingRed (cfg : Config K N M)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
    {σ X : Type} [DecidableEq X] (A : ComposedBinder cfg T σ)
    (field : Fin M × K.cred.IssueReq → X) :
    Endorsement.Binder cfg.ihat T (σ × JointState K N M) where
  issue c := do
    let (pub, st₀) ← cfg.jointInit
    let ((sig, aux), st₁) ← ((A.issue pub c).runState cfg.jointOracle).run st₀
    pure (sig, (aux, st₁))
  finish s nf pf := do
    let (_, st₂) ← ((A.run s.1 nf pf).runState cfg.jointOracle).run s.2
    match st₂.redemptions.find? fun rd =>
        decide (rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req)) with
    | some rd =>
      pure ⟨(rd.moderator, rd.req), cfg.policy rd.moderator st₂.anchorPKs, rd.token.proof⟩
    | none => pure ⟨T.intent, T.policy, pf⟩

/-- **Exact distribution equality for the three-layer binding reduction.** -/
theorem eval_bindingExp_eq (cfg : Config K N M)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
    {σ X : Type} [DecidableEq X] (A : ComposedBinder cfg T σ)
    (field : Fin M × K.cred.IssueReq → X) :
    ProbComp.eval (cfg.bindingExp T A field) =
      ProbComp.eval (Endorsement.bindingGame cfg.ihat cfg.bind T
        (cfg.bindingRed T A field) field) := by
  simp only [bindingExp, Endorsement.bindingGame, Endorsement.bindingTrace, Endorsement.prepare,
    bindingRed, Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pub, st₀⟩ hst₀ => ?_
  have hinv₀ := jinv_init cfg (pub, st₀) hst₀
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨sig, aux⟩, st₁⟩ hst₁ => ?_
  have hinv₁ := jinv_runState cfg _ hinv₀ _ hst₁
  refine congrArg _ (funext fun pf => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hst₂ => ?_
  have hinv₂ := jinv_runState cfg _ hinv₁ _ hst₂
  set nf := (Endorsement.Target.input cfg.ihat cfg.bind T k r sig.val sig.property).val.1.nf
  cases hfind : st₂.redemptions.find? fun rd =>
      decide (rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req)) with
  | none =>
    have hno : ¬∃ rd ∈ st₂.redemptions,
        rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req) := by
      rintro ⟨rd, hrd, hp⟩
      exact List.find?_eq_none.mp hfind rd hrd (decide_eq_true hp)
    simp [hno, PMF.pure_bind]
  | some rd =>
    have hrd := List.mem_of_find?_eq_some hfind
    have hd := List.find?_some hfind
    obtain ⟨hnf, hne⟩ := of_decide_eq_true hd
    have hver := hinv₂.endorse.redemption_valid rd hrd
    have htnf : rd.token.nf = nf := (hinv₂.endorse.redemption_token_nf hrd).trans hnf
    have htok : (⟨nf, rd.token.proof⟩ : (ihatTypes K.endorse).RedeemRequest) = rd.token := by
      cases ht : rd.token; simp_all
    have hacc : Endorsement.accepts cfg.ihat cfg.bind
        (nf, ⟨(rd.moderator, rd.req), cfg.policy rd.moderator st₂.anchorPKs, rd.token.proof⟩) =
        true := by
      simp only [Endorsement.accepts, htok, hver, Option.isSome_some]
    have hex : ∃ rd ∈ st₂.redemptions,
        rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req) := ⟨rd, hrd, hnf, hne⟩
    simp [hex, hacc, hne, PMF.pure_bind]

end BindingReduction

end Config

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
  | corruptRP _ | forge _ _ | corruptModerator _ =>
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
            pure (some (pres, rcpt, upd), { ρ with
              mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false, auth := a₂ })
          | _ => pure (none, { ρ with auth := a₁ })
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

/-- `revActAdv` makes at most `q` queries to `honestGame` for a `q`-query adversary `A`. -/
theorem isQueryBounded_revActAdv {β : Type} (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (m : Fin M) {A : RevAdversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pp : K.cred.PP) (pk : K.cred.PK) :
    (cfg.revActAdv pnf m A pp pk).IsQueryBounded q := by
  refine Credential.isQueryBounded_multiHonestReduction cfg.act M true m (fun pp' mpks => ?_) pp pk
  have h := (cfg.revActMultiRed pnf pp' m).isQueryBounded_adv (k := 1) (fun qry ρ => ?_) hA mpks
  · rwa [Nat.one_mul] at h
  · cases qry with
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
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

/-- The Moderator-level revocation bad event at `m` (`zero = true` for `SpendsRevoked`,
`zero = false` for `¬Covered`). -/
def revActBad (zero : Bool) (m : Fin M) (st : RevState K N M) : Bool :=
  decide (m ∉ st.honest.corrupted) &&
    if zero then
      decide (∃ a ∈ (st.honest.inst m).accepted,
        Credential.SpendsRevoked (st.honest.inst m).notes a.1 a.2.1 a.2.2)
    else
      decide (∃ a ∈ (st.honest.inst m).accepted,
        ¬Credential.Covered (st.honest.inst m).notes a.1 a.2.1 a.2.2)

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
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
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
            pure (some (pres, rcpt, upd), { ρ with
              honest := honest₁, mod := cfg.deploy.present ρ.mod ⟨origin, rcpt⟩ false })
          | _ => pure (none, { ρ with honest := honest₁ })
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
/-- `revAuthAdv` makes at most `max 2 cfg.maxRps * q` authenticator queries for a `q`-query
adversary `A`. -/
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
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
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

end RevReductions

end Config

end MoleSpec.Composed
