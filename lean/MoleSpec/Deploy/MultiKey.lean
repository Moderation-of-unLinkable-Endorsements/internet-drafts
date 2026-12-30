module

public import MoleSpec.Deploy.Instances
public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Multi-key to single-key reductions (with adaptive corruption)

`MoleSpec.Deploy.Instances` states `Mac.sufAdv` and `Sig.sufAdv` over an arbitrary multi-key
generator `keyGen : ProbComp (I → K)` with adaptive `corrupt` queries. This module discharges
those multi-key assumptions, when `keyGen` draws `N` independent and identically distributed
keys via `OracleComp.replicateFin`, to the Turing-machine-free single-key forgery experiments of
`cslib-frontier`:

* **MACs (`Mac.sufAdv_le_vqForge`):** `N`-key `Mac.sufAdv` with adaptive corruption reduces with
  factor `N` to `Cslib.Crypto.vqForgeExperiment` (Attack Game 6.2, signing + verification
  queries), and further with factor `N * Q_v` to `Cslib.Crypto.forgeExperiment`
  (`Mac.sufAdv_le_forge`). Specializations give loss `N` for `macTagged`
  (`macTagged_ufAdv_le_vqForge`) and loss `3 * N` for `macPerRole` over `3 * N` independent keys
  (`macPerRole_ufAdv_le_vqForge`).
* **Signatures (`Sig.sufAdv_le_sufCma`):** `N`-key `Sig.sufAdv` with adaptive corruption reduces
  with factor `N` (no verification-query loss, because the reduction verifies locally using the
  public verification key) to `Cslib.Crypto.Signature.Scheme.sufCmaExperiment`. Specializations
  give loss `N` for `sigTagged` (`sigTagged_ufAdv_le_sufCma`) and loss `2 * N` for `sigAsym` over
  `2 * N` independent key pairs (`sigAsym_ufAdv_le_sufCma`).

Both reductions guess a target slot `slot : Fin N` uniformly at random, sample a local tuple of
keys `localKeys : Fin N → K` for all other slots (using `localKeys slot` as a dummy fallback key
upon abort, avoiding any `Inhabited K` assumption), and forward slot `slot` to the single-key
challenger. If the adversary calls `corrupt slot`, the reduction stops forwarding queries and
returns local defaults; because `Auth.State.verified` never records a forgery on an already
corrupted slot, the probability of a forgery on `slot` before corruption is preserved identically.
For signatures, the reduction also stops forwarding as soon as it observes the first fresh valid
pair `(w, t)` on `slot`, ensuring no later signing query invalidates `(w, t)`'s freshness in
`sufCmaExperiment`.

## Main definitions

* `MoleSpec.Deploy.Mac.toVqForger`: single-key `vqForgeExperiment` reduction for `Mac`.
* `MoleSpec.Deploy.Sig.toScheme`, `MoleSpec.Deploy.Sig.ofScheme`: conversions between `Sig` and
  `Cslib.Crypto.Signature.Scheme`.
* `MoleSpec.Deploy.Sig.toSufForger`: single-key `sufCmaExperiment` reduction for `Sig`.
* `MoleSpec.Deploy.iidPerRoleKeyGen`, `MoleSpec.Deploy.iidPerIssuerKeyGen`: independent key
  generators over `Fin N → AuthRole → K` (`3 * N` draws) and `Fin N → AuthIssuer → SK × VK`
  (`2 * N` draws).

## Main results

* `MoleSpec.Deploy.Mac.sufAdv_le_vqForge`, `MoleSpec.Deploy.Mac.isQueryBounded_toVqForger`,
  `MoleSpec.Deploy.Mac.sufAdv_le_forge`, `MoleSpec.Deploy.Mac.ofDet_vqForge_eq_freshMessage`.
* `MoleSpec.Deploy.macTagged_ufAdv_le_vqForge`, `MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge`.
* `MoleSpec.Deploy.Sig.sufAdv_le_sufCma`, `MoleSpec.Deploy.Sig.ofScheme_sufAdv_le_sufCma`,
  `MoleSpec.Deploy.Sig.isQueryBounded_toSufForger`.
* `MoleSpec.Deploy.sigTagged_ufAdv_le_sufCma`, `MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma`.
-/

@[expose] public section

namespace MoleSpec.Deploy

open Cslib Cslib.Crypto Cslib.Probability Auth
open scoped ENNReal

/-! ### Shared slot-stopping and guessing machinery -/

section SlotHelpers

private theorem runWith_map_eq_of_terminal_abort {Q S R α : Type} {spec : Q → Type}
    (first second : (q : Q) → StateT S PMF (spec q)) (obs : S → Option R)
    (hstep : ∀ q s, obs s = none →
      first q s = second q s ∨
      ∃ r, (∀ z ∈ (first q s).support, obs z.2 = some r) ∧
           (∀ z ∈ (second q s).support, obs z.2 = some r))
    (h₁ : ∀ q s r, obs s = some r → ∀ z ∈ (first q s).support, obs z.2 = some r)
    (h₂ : ∀ q s r, obs s = some r → ∀ z ∈ (second q s).support, obs z.2 = some r)
    (prog : ProbOracleComp spec α) (s : S) :
    (ProbOracleComp.runWith first prog s).map (fun x => obs x.2) =
      (ProbOracleComp.runWith second prog s).map (fun x => obs x.2) := by
  have settled (o : (q : Q) → StateT S PMF (spec q))
      (hs : ∀ q s r, obs s = some r → ∀ z ∈ (o q s).support, obs z.2 = some r)
      (p : ProbOracleComp spec α) (s : S) (r : R) (hr : obs s = some r) :
      (ProbOracleComp.runWith o p s).map (fun x => obs x.2) = PMF.pure (some r) := by
    simpa only [hr] using ProbOracleComp.map_runWith_of_frozen o (fun t => obs t = some r)
      obs (fun q t ht a t' hm => let hn := hs q t r ht (a, t') hm; ⟨hn, hn.trans ht.symm⟩) p s hr
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun c => ih c s)
  | query_bind q next ih =>
    cases hs : obs s with
    | some r =>
      exact (settled first h₁ _ s r hs).trans (settled second h₂ _ s r hs).symm
    | none =>
      rcases hstep q s hs with heq | ⟨r, hr₁, hr₂⟩
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind, heq]
        exact congrArg _ (funext fun (a, t) => ih a t)
      · have hl : (ProbOracleComp.runWith first (ProbOracleComp.query q >>= next) s).map
            (fun x => obs x.2) = PMF.pure (some r) := by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some r))
            fun z hz => settled first h₁ (next z.1) z.2 r (hr₁ z hz)).trans (PMF.bind_const _ _)
        have hr : (ProbOracleComp.runWith second (ProbOracleComp.query q >>= next) s).map
            (fun x => obs x.2) = PMF.pure (some r) := by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some r))
            fun z hz => settled second h₂ (next z.1) z.2 r (hr₂ z hz)).trans (PMF.bind_const _ _)
        exact hl.trans hr.symm

variable {I K P W T β : Type} [DecidableEq I]

private def projectLog (slot : I) (log : List (Issued I W T)) : List (W × T) :=
  log.filterMap fun x => if x.key = slot then some (x.value, x.tag) else none

private theorem mem_projectLog_iff (slot : I) (log : List (Issued I W T)) (w : W) (t : T) :
    (w, t) ∈ projectLog slot log ↔ (⟨slot, w, t⟩ : Issued I W T) ∈ log := by
  simp only [projectLog, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, w', t'⟩, hmem, h⟩
    by_cases hi : i = slot
    · simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi ▸ hmem
    · simp [hi] at h
  · intro h
    exact ⟨⟨slot, w, t⟩, h, by simp⟩

private def forgedAt (slot : I) (a : State I K W T) : Bool :=
  a.forgeries.any fun f => decide (f.record.key = slot)

private def firstAt (slot : I) (a : State I K W T) : Option (W × T) :=
  (a.forgeries.find? fun f => decide (f.record.key = slot)).map
    fun f => (f.record.value, f.record.tag)

private theorem isSome_firstAt (slot : I) (a : State I K W T) :
    (firstAt slot a).isSome = forgedAt slot a := by
  apply Bool.eq_iff_iff.mpr
  simp [firstAt, forgedAt, List.find?_isSome]

private def slotOutcome (slot : I) (a : State I K W T) : Option Bool :=
  if forgedAt slot a then some true
  else if slot ∈ a.corrupted then some false
  else none

private theorem decide_slotOutcome_true (slot : I) (a : State I K W T) :
    decide (slotOutcome slot a = some true) = forgedAt slot a := by
  unfold slotOutcome
  cases hf : forgedAt slot a <;> by_cases hc : slot ∈ a.corrupted <;> simp [hc]

private theorem slotOutcome_corrupt_of_some {slot i : I} {a : State I K W T} {r : Bool}
    (h : slotOutcome slot a = some r) : slotOutcome slot (a.corrupt i) = some r := by
  unfold slotOutcome at h ⊢
  have hf : forgedAt slot (a.corrupt i) = forgedAt slot a := rfl
  rw [hf]
  cases hfa : forgedAt slot a
  · rw [hfa] at h
    by_cases hc : slot ∈ a.corrupted
    · simp only [Bool.false_eq_true, ↓reduceIte, hc] at h
      simp [State.corrupted_corrupt, hc, h]
    · simp [hc] at h
  · simpa [hfa] using h

variable [DecidableEq W] [DecidableEq T]

private theorem slotOutcome_step {S : AuthScheme I K P W T} {slot : I} {q : Query I W T}
    {a : State I K W T} {r : Bool} (h : slotOutcome slot a = some r) :
    ∀ z ∈ (Auth.step S q a).support, slotOutcome slot z.2 = some r := by
  intro z hz
  cases q with
  | issue i w =>
    rw [(mem_support_step_issue.mp hz).2]
    exact h
  | corrupt i =>
    rw [mem_support_step_corrupt.mp hz]
    exact slotOutcome_corrupt_of_some h
  | verify i w t =>
    rw [(mem_support_step_verify.mp hz).2]
    unfold slotOutcome at h ⊢
    cases hfa : forgedAt slot a
    · rw [hfa] at h
      by_cases hc : slot ∈ a.corrupted
      · simp only [Bool.false_eq_true, ↓reduceIte, hc] at h
        have hfa' : forgedAt slot (a.verified ⟨i, w, t⟩ z.1) = false := by
          unfold State.verified
          split_ifs with hcond
          · have hne : i ≠ slot := fun heq => hcond.2.1 (heq ▸ hc)
            simpa [forgedAt, hne] using hfa
          · exact hfa
        simp [hfa', hc, h]
      · simp [hc] at h
    · rw [hfa] at h
      simp only [↓reduceIte] at h
      have hfa' : forgedAt slot (a.verified ⟨i, w, t⟩ z.1) = true := by
        unfold State.verified
        split_ifs
        · simp [forgedAt, show ∃ f ∈ a.forgeries, f.record.key = slot by
            simpa [forgedAt] using hfa]
        · exact hfa
      simp [hfa', h]

private def dummyReply [Inhabited T] (dummyK : K) : (q : Query I W T) → q.Resp K
  | .issue _ _ => default
  | .verify _ _ _ => false
  | .corrupt _ => dummyK

private noncomputable def stopOracle [Inhabited T] (S : AuthScheme I K P W T) (slot : I)
    (dummyK : K) (stopOnWin : Bool) (q : Query I W T) : StateT (State I K W T) PMF (q.Resp K) :=
  fun a =>
    if (stopOnWin && forgedAt slot a) || decide (slot ∈ a.corrupted) then
      PMF.pure (dummyReply dummyK q, a)
    else
      match q with
      | .corrupt i =>
        if i = slot then PMF.pure (dummyK, a.corrupt slot) else Auth.step S (.corrupt i) a
      | .issue i w => Auth.step S (.issue i w) a
      | .verify i w t => Auth.step S (.verify i w t) a

private theorem stopOracle_keys [Inhabited T] (S : AuthScheme I K P W T) (slot : I) (dummyK : K)
    (stopOnWin : Bool) (keys : I → K) (q : Query I W T) (a : State I K W T) (hk : a.keys = keys) :
    ∀ r a', (r, a') ∈ (stopOracle S slot dummyK stopOnWin q a).support → a'.keys = keys := by
  intro r a' hm
  unfold stopOracle at hm
  split_ifs at hm with hstop
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hk
  · cases q with
    | issue i w =>
      have ha' : a' = _ := (mem_support_step_issue.mp hm).2
      rw [ha', State.keys_issued, hk]
    | verify i w t =>
      have ha' : a' = _ := (mem_support_step_verify.mp hm).2
      rw [ha', State.keys_verified, hk]
    | corrupt i =>
      dsimp only at hm
      split_ifs at hm
      · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2, State.keys_corrupt, hk]
      · rw [(Prod.mk.inj (mem_support_step_corrupt.mp hm)).2, State.keys_corrupt, hk]

private theorem runWith_stopOracle_forgedAt [Inhabited T] (S : AuthScheme I K P W T) (slot : I)
    (dummyK : K) (stopOnWin : Bool) (prog : ProbOracleComp (Spec I K W T) β)
    (a : State I K W T) :
    (ProbOracleComp.runWith (Auth.step S) prog a).map (fun z => forgedAt slot z.2) =
      (ProbOracleComp.runWith (stopOracle S slot dummyK stopOnWin) prog a).map
        (fun z => forgedAt slot z.2) := by
  have hobs := runWith_map_eq_of_terminal_abort (Auth.step S)
    (stopOracle S slot dummyK stopOnWin) (slotOutcome slot)
    (fun q s hs => by
      have hfa : forgedAt slot s = false := by
        by_contra h; simp [slotOutcome, show forgedAt slot s = true by simpa using h] at hs
      have hc : slot ∉ s.corrupted := by
        intro h; simp [slotOutcome, hfa, h] at hs
      have hstop : ((stopOnWin && forgedAt slot s) || decide (slot ∈ s.corrupted)) = false := by
        simp [hfa, hc]
      cases q with
      | issue i w => exact Or.inl (by simp [stopOracle, hstop])
      | verify i w t => exact Or.inl (by simp [stopOracle, hstop])
      | corrupt i =>
        by_cases hi : i = slot
        · subst hi
          refine Or.inr ⟨false, fun z hz => ?_, fun z hz => ?_⟩
          · rw [mem_support_step_corrupt.mp hz]
            simp [slotOutcome, show forgedAt i (s.corrupt i) = false from hfa]
          · simp only [stopOracle, hstop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hz
            rw [hz]
            simp [slotOutcome, show forgedAt i (s.corrupt i) = false from hfa]
        · exact Or.inl (by simp [stopOracle, hstop, hi]))
    (fun _ _ _ hr => slotOutcome_step hr)
    (fun q s r hr z hz => by
      unfold stopOracle at hz
      split_ifs at hz
      · rw [(PMF.mem_support_pure_iff _ _).mp hz]; exact hr
      · cases q with
        | issue _ _ => exact slotOutcome_step hr z hz
        | verify _ _ _ => exact slotOutcome_step hr z hz
        | corrupt i =>
          dsimp only at hz
          split_ifs at hz
          · rw [(PMF.mem_support_pure_iff _ _).mp hz]
            exact slotOutcome_corrupt_of_some hr
          · exact slotOutcome_step hr z hz)
    prog a
  have hmap := congrArg (PMF.map fun o : Option Bool => decide (o = some true)) hobs
  simpa only [PMF.map_comp, Function.comp_def, decide_slotOutcome_true] using hmap

private theorem ufAdv_fin_zero (S : AuthScheme (Fin 0) K P W T)
    (A : Adversary (Fin 0) K P W T β) : S.ufAdv A = 0 := by
  refine pr_exp_eq_zero fun z _ => ?_
  cases hf : z.2.forgeries with
  | nil => simp [State.forged, hf]
  | cons f _ => exact f.record.key.elim0

private theorem eval_ufExp_le_mul_forgedAt {n : ℕ} (S : AuthScheme (Fin (n + 1)) K P W T)
    (A : Adversary (Fin (n + 1)) K P W T β) :
    ProbComp.eval (S.ufExp A) true ≤
      ((n + 1 : ℕ) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin (n + 1))).bind fun slot =>
          (Auth.law S A).map fun z => forgedAt slot z.2) true := by
  let μ : PMF (Bool × Fin (n + 1)) :=
    (Auth.law S A).map fun z =>
      (z.2.forged, (z.2.forgeries.head?.map fun f => f.record.key).getD 0)
  have hguess := Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ
  have hfst : μ.map Prod.fst = ProbComp.eval (S.ufExp A) := by
    simp only [μ, PMF.map_comp, Function.comp_def, AuthScheme.ufExp, Auth.exp,
      OracleGame.eval_run, Auth.law, Auth.game, OracleGame.law]
    rfl
  rw [hfst, Fintype.card_fin] at hguess
  rw [hguess]
  refine mul_le_mul_of_nonneg_left
    (PMF.bind_apply_mono_on_support _ true fun slot _ => ?_) zero_le
  simp only [μ, PMF.map_comp, Function.comp_def]
  refine PMF.map_true_mono _ fun z _ hz => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  cases hfs : z.2.forgeries with
  | nil => simp [State.forged, hfs] at hz
  | cons f fs =>
    simp only [hfs, List.head?_cons, Option.map_some, Option.getD_some] at hz
    exact List.any_eq_true.mpr ⟨f, by simp [hfs], by simp [hz.2]⟩

private theorem toReal_le_nat_mul {e₁ e₂ : Experiment} {N : ℕ}
    (h : ProbComp.eval e₁ true ≤ (N : ℝ≥0∞) * ProbComp.eval e₂ true) :
    Pr[e₁] ≤ (N : ℝ) * Pr[e₂] := by
  have hne : (N : ℝ≥0∞) * ProbComp.eval e₂ true ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono hne h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr

end SlotHelpers

/-! ### Reindexing key indices along an equivalence -/

section Reindex

variable {I J K W T β : Type}

/-- Forward a query indexed by `I` to one indexed by `J` along an equivalence `e : I ≃ J`. -/
def reindexQuery (e : I ≃ J) : (q : Query I W T) → ProbOracleComp (Spec J K W T) (q.Resp K)
  | .issue i w => ProbOracleComp.query (spec := Spec J K W T) (.issue (e i) w)
  | .verify i w t => ProbOracleComp.query (spec := Spec J K W T) (.verify (e i) w t)
  | .corrupt i => ProbOracleComp.query (spec := Spec J K W T) (.corrupt (e i))

private def reindexIssued (e : I ≃ J) (x : Issued I W T) : Issued J W T :=
  ⟨e x.key, x.value, x.tag⟩

private theorem reindexIssued_injective (e : I ≃ J) :
    Function.Injective (reindexIssued (W := W) (T := T) e) := by
  rintro ⟨i, w, t⟩ ⟨i', w', t'⟩ h
  simp only [reindexIssued, Issued.mk.injEq] at h
  obtain ⟨hi, rfl, rfl⟩ := h
  rw [e.injective hi]

private def reindexState (e : I ≃ J) (a : State I K W T) : State J K W T where
  keys := a.keys ∘ e.symm
  log := a.log.map (reindexIssued e)
  corrupted := a.corrupted.map e
  forgeries := a.forgeries.map fun f => ⟨reindexIssued e f.record, f.before.map (reindexIssued e)⟩

private theorem reindexState_verified [DecidableEq I] [DecidableEq J] [DecidableEq W]
    [DecidableEq T] (e : I ≃ J) (a : State I K W T) (x : Issued I W T) (ok : Bool) :
    reindexState e (a.verified x ok) = (reindexState e a).verified (reindexIssued e x) ok := by
  have hfresh : (reindexState e a).Fresh (reindexIssued e x) ↔ a.Fresh x := by
    simp only [State.Fresh, reindexState, reindexIssued,
      List.mem_map_of_injective e.injective]
    exact and_congr_right fun _ => not_congr
      (List.mem_map_of_injective (reindexIssued_injective e) (a := x))
  simp only [State.verified, hfresh]
  split_ifs
  · simp [reindexState]
  · rfl

/-- Reindex a MAC adversary along `e : I ≃ J`. Preserves the query budget. -/
def Mac.reindexAdversary (e : I ≃ J) (A : Adversary I K Unit W T β) :
    Adversary J K Unit W T β :=
  fun pub => ProbOracleComp.simulate (reindexQuery e) (A pub)

/-- `Mac.reindexAdversary` preserves the query budget. -/
theorem Mac.isQueryBounded_reindexAdversary (e : I ≃ J) {A : Adversary I K Unit W T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pub : Unit) :
    (Mac.reindexAdversary e A pub).IsQueryBounded q :=
  OracleGame.isQueryBounded_simulate
    (fun q => by cases q <;> exact ProbOracleComp.IsQueryBounded.query _) hA pub

/-- Reindexing a MAC's keys along an equivalence `e : I ≃ J` preserves `Mac.sufAdv` whenever the
key-generator distributions agree up to `· ∘ e`. -/
theorem Mac.sufAdv_reindex [DecidableEq I] [DecidableEq J] [DecidableEq W] [DecidableEq T]
    (mac : Mac K W T) (e : I ≃ J) {kg₁ : ProbComp (I → K)} {kg₂ : ProbComp (J → K)}
    (hkg : ProbComp.eval kg₁ = (ProbComp.eval kg₂).map (· ∘ e))
    (A : Adversary I K Unit W T β) :
    mac.sufAdv kg₁ A = mac.sufAdv kg₂ (Mac.reindexAdversary e A) := by
  unfold Mac.sufAdv AuthScheme.ufAdv AuthScheme.ufExp exp
  have hop : ProbComp.eval ((game (mac.auth kg₁) fun _ a => a.forged).run A) =
      ProbComp.eval (((game (mac.auth kg₂) fun _ a => a.forged).comap
        (reindexQuery (K := K) e)).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ (reindexState e) ?_ ?_ ?_ A
    · simp only [game, OracleGame.init_comap, Mac.auth, ProbComp.eval_map, hkg, PMF.map_comp]
      congr 1; funext ks
      simp only [Function.comp_apply, Prod.map_apply, id_eq, Prod.mk.injEq, true_and,
        reindexState, State.init, List.map_nil, State.mk.injEq, and_true]
      funext j; simp
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      cases q with
      | issue i w =>
        simp only [OracleGame.oracleLaw, game, oracle, reindexQuery, ProbOracleComp.runWith_query,
          issueOracle, Mac.auth, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map, Prod.map_apply, id_eq, reindexState, Function.comp_apply,
          Equiv.symm_apply_apply]
        congr 1; funext t
        simp [reindexIssued, State.issued]
      | verify i w t =>
        simp only [OracleGame.oracleLaw, game, oracle, reindexQuery, ProbOracleComp.runWith_query,
          verifyOracle, Mac.auth, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_map, Prod.map_apply, id_eq, reindexState_verified]
        simp [reindexState, reindexIssued]
      | corrupt i =>
        simp only [OracleGame.oracleLaw, game, oracle, reindexQuery, ProbOracleComp.runWith_query,
          corruptOracle, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        simp [reindexState, State.corrupt]
    · intro _ a
      simp [game, State.forged, reindexState]
  rw [hop, OracleGame.eval_run_comap]
  rfl

/-- Reindex a signature adversary along `e : I ≃ J`. Preserves the query budget. -/
def Sig.reindexAdversary {SK VK : Type} (e : I ≃ J)
    (A : Adversary I (SK × VK) (I → VK) W T β) :
    Adversary J (SK × VK) (J → VK) W T β :=
  fun vks => ProbOracleComp.simulate (reindexQuery e) (A (vks ∘ e))

/-- `Sig.reindexAdversary` preserves the query budget. -/
theorem Sig.isQueryBounded_reindexAdversary {SK VK : Type} (e : I ≃ J)
    {A : Adversary I (SK × VK) (I → VK) W T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (vks : J → VK) :
    (Sig.reindexAdversary e A vks).IsQueryBounded q :=
  OracleGame.isQueryBounded_simulate
    (fun q => by cases q <;> exact ProbOracleComp.IsQueryBounded.query _) hA (vks ∘ e)

/-- Reindexing a signature scheme's keys along an equivalence `e : I ≃ J` preserves `Sig.sufAdv`
whenever the key-generator distributions agree up to `· ∘ e`. -/
theorem Sig.sufAdv_reindex {SK VK : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]
    [DecidableEq T] (sig : Sig SK VK W T) (e : I ≃ J)
    {kg₁ : ProbComp (I → SK × VK)} {kg₂ : ProbComp (J → SK × VK)}
    (hkg : ProbComp.eval kg₁ = (ProbComp.eval kg₂).map (· ∘ e))
    (A : Adversary I (SK × VK) (I → VK) W T β) :
    sig.sufAdv kg₁ A = sig.sufAdv kg₂ (Sig.reindexAdversary e A) := by
  unfold Sig.sufAdv AuthScheme.ufAdv AuthScheme.ufExp exp
  let G₁ : OracleGame (Spec J (SK × VK) W T) (State J (SK × VK) W T) (I → VK) β :=
    { init := (fun ks => (fun i => (ks (e i)).2, State.init ks)) <$> kg₂
      oracle := oracle (sig.auth kg₂)
      finish := fun _ a => a.forged }
  have hop : ProbComp.eval ((game (sig.auth kg₁) fun _ a => a.forged).run A) =
      ProbComp.eval ((G₁.comap (reindexQuery (K := SK × VK) e)).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ (reindexState e) ?_ ?_ ?_ A
    · simp only [game, G₁, OracleGame.init_comap, Sig.auth, ProbComp.eval_map, hkg, PMF.map_comp]
      congr 1; funext ks
      simp only [Function.comp_apply, Prod.map_apply, id_eq, Prod.mk.injEq, true_and,
        reindexState, State.init, List.map_nil, State.mk.injEq, and_true]
      funext j; simp
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      cases q with
      | issue i w =>
        simp only [OracleGame.oracleLaw, game, G₁, oracle, reindexQuery,
          ProbOracleComp.runWith_query, issueOracle, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, reindexState,
          Function.comp_apply, Equiv.symm_apply_apply]
        congr 1; funext t
        simp [reindexIssued, State.issued]
      | verify i w t =>
        simp only [OracleGame.oracleLaw, game, G₁, oracle, reindexQuery,
          ProbOracleComp.runWith_query, verifyOracle, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          reindexState_verified]
        simp [reindexState, reindexIssued]
      | corrupt i =>
        simp only [OracleGame.oracleLaw, game, G₁, oracle, reindexQuery,
          ProbOracleComp.runWith_query, corruptOracle, ProbComp.eval_pure, PMF.pure_map,
          Prod.map_apply, id_eq]
        simp [reindexState, State.corrupt]
    · intro _ a
      simp [game, G₁, State.forged, reindexState]
  rw [hop, OracleGame.eval_run_comap]
  simp only [OracleGame.run, G₁, game, Sig.auth, Sig.reindexAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]

end Reindex

/-! ### MAC: `Fin N` i.i.d. reduction to `vqForgeExperiment` -/

namespace Mac

variable {K W T β : Type}

/-- Stateful handler routing slot `slot` of an `N`-key MAC adversary to the single-key
`forgeVqSpec` oracle, answering all other slots with `localKeys`, and aborting to local defaults
once `corrupt slot` is queried. The Boolean state records whether `corrupt slot` has occurred. -/
def slotHandler [Inhabited T] (mac : Mac K W T) {N : ℕ} (slot : Fin N)
    (localKeys : Fin N → K) (q : Query (Fin N) W T) :
    StateT Bool (ProbOracleComp (forgeVqSpec W T)) (q.Resp K) := fun aborted =>
  if aborted then
    match q with
    | .issue _ _ => pure (default, true)
    | .verify _ _ _ => pure (false, true)
    | .corrupt _ => pure (localKeys slot, true)
  else
    match q with
    | .issue i w =>
      if i = slot then do
        let t ← ProbOracleComp.query (spec := forgeVqSpec W T) (Sum.inl w)
        pure (t, false)
      else do
        let t ← ProbOracleComp.sample (mac.tag (localKeys i) w)
        pure (t, false)
    | .verify i w t =>
      if i = slot then do
        let ok ← ProbOracleComp.query (spec := forgeVqSpec W T) (Sum.inr (w, t))
        pure (ok, false)
      else pure (mac.verify (localKeys i) w t, false)
    | .corrupt i =>
      if i = slot then pure (localKeys slot, true)
      else pure (localKeys i, false)

/-- Single-key `vqForgeExperiment` reduction from an `N`-key MAC adversary with adaptive
corruption: guess `slot : Fin N` uniformly, sample `localKeys` independently from `keyGen`, and
run `A` through `Mac.slotHandler`. (For `N = 0`, immediately returns `()`.) -/
def toVqForger [Inhabited T] (mac : Mac K W T) (keyGen : ProbComp K) :
    (N : ℕ) → Adversary (Fin N) K Unit W T β →
      Unit → ProbOracleComp (forgeVqSpec W T) Unit
  | 0, _, _ => pure ()
  | n + 1, A, _ => do
    let slot ← ProbOracleComp.sample (ProbComp.unifFin n)
    let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin (n + 1) keyGen)
    let _ ← (ProbOracleComp.simulateState (mac.slotHandler slot localKeys) (A ())).run false
    pure ()

/-- `Mac.toVqForger` makes at most as many external oracle queries as `A` (each `issue` or `verify`
on the guessed slot makes one query; all other queries and all `corrupt` queries make zero). -/
theorem isQueryBounded_toVqForger [Inhabited T] (mac : Mac K W T) (keyGen : ProbComp K)
    (N : ℕ) {A : Adversary (Fin N) K Unit W T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : Unit) :
    (mac.toVqForger keyGen N A pk).IsQueryBounded q := by
  cases N with
  | zero => exact .pure () q
  | succ n =>
    refine ProbOracleComp.isCostBounded_sample_bind fun slot =>
      ProbOracleComp.isCostBounded_sample_bind fun localKeys =>
        OracleComp.IsCostBounded.bind_pure ?_
    simpa only [Nat.one_mul] using ProbOracleComp.simulateState_isQueryBounded
      (mac.slotHandler slot localKeys) (k := 1) (fun qr ab => by
        unfold slotHandler
        split_ifs
        · cases qr <;> exact .pure _ 1
        · cases qr with
          | issue i w =>
            dsimp only; split_ifs
            · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
            · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (by omega)
          | verify i w t =>
            dsimp only; split_ifs
            · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
            · exact .pure _ 1
          | corrupt i =>
            dsimp only; split_ifs <;> exact .pure _ 1) (hA ()) false

private theorem eval_macSlot_eq [Inhabited T] [DecidableEq W] [DecidableEq T]
    (mac : Mac K W T) (keyGen : ProbComp K) {N : ℕ} (slot : Fin N)
    (A : Adversary (Fin N) K Unit W T β) :
    (Auth.law (mac.auth (OracleComp.replicateFin N keyGen)) A).map (fun z => forgedAt slot z.2) =
      ProbComp.eval (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (fun () => do
          let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin N keyGen)
          let _ ← (ProbOracleComp.simulateState (mac.slotHandler slot localKeys) (A ())).run false
          pure ())) := by
  have hupd : ProbComp.eval (OracleComp.replicateFin N keyGen) =
      (ProbComp.eval keyGen).bind fun k =>
        (ProbComp.eval (OracleComp.replicateFin N keyGen)).map fun r =>
          Function.update r slot k :=
    (ProbComp.eval_bind_pi_update (fun _ : Fin N => keyGen) slot).symm
  conv_lhs =>
    rw [Auth.law_eq]
    simp only [Mac.auth, ProbComp.eval_map]
    rw [hupd]
  simp only [vqForgeExperimentWithFreshness, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, Function.comp_def,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun k => congrArg _ (funext fun localKeys => ?_))
  let keys := Function.update localKeys slot k
  let S := mac.auth (OracleComp.replicateFin N keyGen)
  let oOuter := fun q st =>
    ProbComp.eval (vqOracle (Signer.ofSign mac.tag) (fun () => mac.verify) () k q st)
  let oJoint : (q : Query (Fin N) W T) → StateT (Bool × VqOracleState W T) PMF (q.Resp K) :=
    fun q st =>
      (ProbOracleComp.runWith oOuter ((mac.slotHandler slot localKeys q).run st.1) st.2).map
        fun ⟨⟨r, b'⟩, e'⟩ => (r, b', e')
  let rep : State (Fin N) K W T → Bool × VqOracleState W T :=
    fun a => (decide (slot ∈ a.corrupted), ⟨projectLog slot a.log, forgedAt slot a⟩)
  have hstop := runWith_stopOracle_forgedAt S slot (localKeys slot) false (A ()) (State.init keys)
  have hsim : (ProbOracleComp.runWith (stopOracle S slot (localKeys slot) false) (A ())
        (State.init keys)).map (fun (r, a') => (r, rep a')) =
      ProbOracleComp.runWith oJoint (A ()) (rep (State.init keys)) := by
    refine ProbOracleComp.runWith_map_state_of_invariant _ _ rep (fun a => a.keys = keys)
      (stopOracle_keys S slot (localKeys slot) false keys) (fun q a hk => ?_) (A ()) _ rfl
    by_cases hc : slot ∈ a.corrupted
    · cases q <;> simp [stopOracle, oJoint, slotHandler, rep, hc, dummyReply, StateT.run,
        ProbOracleComp.runWith_pure]
    · cases q with
      | issue i w =>
        by_cases hi : i = slot
        · subst hi
          simp only [stopOracle, oJoint, slotHandler, rep, hc, Bool.false_and, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step, oracle,
            issueOracle, S, Mac.auth, hk, keys, Function.update_self, oOuter, vqOracle,
            vqOracleWithFreshness, ProbOracleComp.logOracle, Signer.ofSign,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_issued, State.log_issued,
            projectLog, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          rfl
        · simp only [stopOracle, oJoint, slotHandler, rep, hc, hi, Bool.false_and, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step, oracle,
            issueOracle, S, Mac.auth, hk, keys, Function.update_of_ne hi,
            ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm,
            State.corrupted_issued, State.log_issued, projectLog, List.filterMap_append,
            List.filterMap_cons, List.filterMap_nil, List.append_nil]
          rfl
      | verify i w t =>
        by_cases hi : i = slot
        · subst hi
          have hwon : ∀ ok : Bool, forgedAt i (a.verified ⟨i, w, t⟩ ok) =
              (forgedAt i a || (ok && freshPair w t (projectLog i a.log))) := by
            intro ok
            cases ok
            · simp
            · by_cases hmem : (⟨i, w, t⟩ : Issued (Fin N) W T) ∈ a.log
              · have hpm := (mem_projectLog_iff i a.log w t).mpr hmem
                simp [State.verified, State.Fresh, hmem, freshPair, hpm]
              · have hpm : (w, t) ∉ projectLog i a.log :=
                  fun h => hmem ((mem_projectLog_iff i a.log w t).mp h)
                simp [State.verified, State.Fresh, hc, hmem, freshPair, hpm, forgedAt]
          simp only [stopOracle, oJoint, slotHandler, rep, hc, Bool.false_and, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step, oracle,
            verifyOracle, S, Mac.auth, hk, keys, Function.update_self, oOuter, vqOracle,
            vqOracleWithFreshness, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_verified, State.log_verified,
            hwon]
        · have hwon : ∀ ok : Bool, forgedAt slot (a.verified ⟨i, w, t⟩ ok) = forgedAt slot a := by
            intro ok
            unfold State.verified
            split_ifs
            · simp [forgedAt, hi]
            · rfl
          simp only [stopOracle, oJoint, slotHandler, rep, hc, hi, Bool.false_and, decide_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step, oracle,
            verifyOracle, S, Mac.auth, hk, keys, Function.update_of_ne hi,
            ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_verified, State.log_verified,
            hwon]
      | corrupt i =>
        by_cases hi : i = slot
        · subst hi
          simp [stopOracle, oJoint, slotHandler, rep, hc, StateT.run,
            ProbOracleComp.runWith_pure, forgedAt]
        · simp [stopOracle, oJoint, slotHandler, rep, hc, hi, Ne.symm hi, StateT.run, Auth.step,
            oracle, corruptOracle, hk, keys, ProbOracleComp.runWith_pure, forgedAt]
  change (ProbOracleComp.runWith (Auth.step S) (A ()) (State.init keys)).map
      (fun z => forgedAt slot z.2) =
    (ProbOracleComp.runWith oOuter
      ((ProbOracleComp.simulateState (mac.slotHandler slot localKeys) (A ())).run false)
      ⟨[], false⟩).bind fun x => PMF.pure x.2.won
  rw [hstop, ProbOracleComp.runWith_simulateState, PMF.bind_map]
  have hinit : rep (State.init keys) = (false, ⟨[], false⟩) := by
    simp [rep, projectLog, forgedAt]
  have hmap := congrArg (PMF.map fun x : β × Bool × VqOracleState W T => x.2.2.won) hsim
  rw [hinit, PMF.map_comp] at hmap
  simpa only [oJoint, Function.comp_def, rep, PMF.map] using hmap

/-- **Multi-key MAC to single-key `vqForgeExperiment` (loss `N`).** When `N` keys are sampled
independently from `keyGen`, the strong unforgeability advantage of any `N`-key MAC adversary `A`
(with verification queries and adaptive key corruption) is at most `N` times the single-key
`Cslib.Crypto.vqForgeExperiment` success probability of `mac.toVqForger keyGen N A`. -/
theorem sufAdv_le_vqForge [Inhabited T] [DecidableEq W] [DecidableEq T]
    (mac : Mac K W T) (keyGen : ProbComp K) (N : ℕ) (A : Adversary (Fin N) K Unit W T β) :
    mac.sufAdv (OracleComp.replicateFin N keyGen) A ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (mac.toVqForger keyGen N A)] := by
  cases N with
  | zero =>
    simp [Mac.sufAdv, ufAdv_fin_zero]
  | succ n =>
    refine toReal_le_nat_mul ?_
    refine (eval_ufExp_le_mul_forgedAt (mac.auth (OracleComp.replicateFin (n + 1) keyGen))
      A).trans_eq ?_
    congr 2
    have hslot : ∀ slot : Fin (n + 1),
        (Auth.law (mac.auth (OracleComp.replicateFin (n + 1) keyGen)) A).map
          (fun z => forgedAt slot z.2) = _ :=
      fun slot => eval_macSlot_eq mac keyGen slot A
    simp_rw [hslot]
    simp only [vqForgeExperimentWithFreshness, toVqForger, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
      ProbComp.eval_unifFin, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    pmf_swap with k
    rfl

/-- **Multi-key MAC to single-key `forgeExperiment` (loss `N * Q_v`).** Combining
`Mac.sufAdv_le_vqForge` with `Cslib.Crypto.succProbability_vqForgeExperiment_ofSign_le_mul`
eliminates verification queries for any complete MAC at an extra factor of `Q_v`. -/
theorem sufAdv_le_forge [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    {mac : Mac K W T} (hmac : mac.Complete) (keyGen : ProbComp K) (N Q_v : ℕ)
    {A : Adversary (Fin N) K Unit W T β} (hA : ∀ pub, (A pub).IsQueryBounded Q_v) :
    mac.sufAdv (OracleComp.replicateFin N keyGen) A ≤
      (N : ℝ) * ((Q_v : ℝ) * Pr[forgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) freshPair
        (vqToForger (Fin.val <$> ProbComp.unifFin (Q_v - 1))
          (mac.toVqForger keyGen N A))]) := by
  have hvq := succProbability_vqForgeExperiment_ofSign_le_mul (((), ·) <$> keyGen) mac.tag
    (fun () => mac.verify) (fun ks _ m σ hσ => hmac ks.2 m σ hσ) Q_v
    (fun pk => IsVerificationQueryBounded.of_isQueryBounded
      (mac.isQueryBounded_toVqForger keyGen N hA pk))
  have hvqR : Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (mac.toVqForger keyGen N A)] ≤
      (Q_v : ℝ) * Pr[forgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) freshPair
        (vqToForger (Fin.val <$> ProbComp.unifFin (Q_v - 1))
          (mac.toVqForger keyGen N A))] := by
    exact_mod_cast hvq
  exact (mac.sufAdv_le_vqForge keyGen N A).trans
    (mul_le_mul_of_nonneg_left hvqR (Nat.cast_nonneg N))

/-- For a deterministic MAC `Mac.ofDet tag`, single-key `vqForgeExperiment` (strong `freshPair`)
has the exact same outcome distribution as `vqForgeExperimentWithFreshness` with existential
`freshMessage`. -/
theorem ofDet_vqForge_eq_freshMessage [Inhabited T] [DecidableEq W] [DecidableEq T]
    (tag : K → W → T) (keyGen : ProbComp K)
    (B : Unit → ProbOracleComp (forgeVqSpec W T) Unit) :
    ProbComp.eval (vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign (ofDet tag).tag)
      (fun () => (ofDet tag).verify) B) =
    ProbComp.eval (vqForgeExperimentWithFreshness (((), ·) <$> keyGen)
      (Signer.ofSign (ofDet tag).tag) (fun () => (ofDet tag).verify) freshMessage B) :=
  eval_vqForgeExperiment_eq_freshMessage_of_unique (fun ks _ m σ hv _ prog hprog σ' hσ' => by
    obtain rfl := Option.some.inj hprog
    have h₁ : tag ks.2 m = σ := of_decide_eq_true hv
    have h₂ : σ' = tag ks.2 m := by simpa [ofDet] using hσ'
    exact h₂.trans h₁) B

end Mac

/-! ### Signatures: `Fin N` i.i.d. reduction to `Signature.Scheme.sufCmaExperiment` -/

namespace Sig

variable {SK VK W T β : Type}

/-- View a `Deploy.Sig` together with a single-key generator `keyGen : ProbComp (SK × VK)` as a
`Cslib.Crypto.Signature.Scheme`. -/
def toScheme (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) :
    Signature.Scheme VK SK W T where
  keyGen := Prod.swap <$> keyGen
  sign := sig.sign
  verify := sig.verify

/-- View a `Cslib.Crypto.Signature.Scheme` as a `Deploy.Sig` (forgetting its key generator). -/
def ofScheme (S : Signature.Scheme VK SK W T) : Sig SK VK W T where
  sign := S.sign
  verify := S.verify

/-- Local state of `Sig.slotHandler` for the guessed slot: signatures obtained from the external
signing oracle, the first fresh valid `(message, signature)` observed on the guessed slot, and
whether the guessed slot has been corrupted. -/
structure SlotState (W T : Type) where
  /-- Pairs `(w, t)` answered by the external signing oracle on the guessed slot. -/
  slotLog : List (W × T) := []
  /-- The first fresh valid pair verified on the guessed slot before corruption, if any. -/
  found : Option (W × T) := none
  /-- Whether `corrupt` has been called on the guessed slot. -/
  aborted : Bool := false

/-- Stateful handler routing slot `slot` of an `N`-key signature adversary to a single-key signing
oracle, verifying slot `slot` locally using the challenge public key `vk`, simulating all other
slots with `localKeys`, and stopping all external queries once either a fresh valid pair is found
on `slot` or `corrupt slot` is called. -/
def slotHandler [Inhabited T] [DecidableEq W] [DecidableEq T] (sig : Sig SK VK W T) {N : ℕ}
    (slot : Fin N) (vk : VK) (localKeys : Fin N → SK × VK) (q : Query (Fin N) W T) :
    StateT (SlotState W T) (ProbOracleComp (fun _ : W => T)) (q.Resp (SK × VK)) := fun st =>
  if st.found.isSome || st.aborted then
    match q with
    | .issue _ _ => pure (default, st)
    | .verify _ _ _ => pure (false, st)
    | .corrupt _ => pure (localKeys slot, st)
  else
    match q with
    | .issue i w =>
      if i = slot then do
        let t ← ProbOracleComp.query (spec := fun _ : W => T) w
        pure (t, { st with slotLog := st.slotLog ++ [(w, t)] })
      else do
        let t ← ProbOracleComp.sample (sig.sign (localKeys i).1 w)
        pure (t, st)
    | .verify i w t =>
      if i = slot then
        let ok := sig.verify vk w t
        let found := if ok && decide ((w, t) ∉ st.slotLog) then some (w, t) else none
        pure (ok, { st with found := found })
      else pure (sig.verify (localKeys i).2 w t, st)
    | .corrupt i =>
      if i = slot then pure (localKeys slot, { st with aborted := true })
      else pure (localKeys i, st)

/-- Single-key `Signature.Scheme.sufCmaExperiment` forger built from an `N`-key signature
adversary with adaptive corruption. Guesses `slot : Fin N` uniformly, embeds `vk` at `slot`,
samples `localKeys` from `keyGen`, runs `A` through `Sig.slotHandler`, and outputs the first
captured fresh valid pair (or `(default, default)` if none was captured). -/
def toSufForger [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) :
    (N : ℕ) → Adversary (Fin N) (SK × VK) (Fin N → VK) W T β → Signature.Forger VK W T
  | 0, _, _ => pure (default, default)
  | n + 1, A, vk => do
    let slot ← ProbOracleComp.sample (ProbComp.unifFin n)
    let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin (n + 1) keyGen)
    let vks := Function.update (fun i => (localKeys i).2) slot vk
    let (_, st) ← (ProbOracleComp.simulateState (sig.slotHandler slot vk localKeys) (A vks)).run {}
    pure (st.found.getD (default, default))

/-- `Sig.toSufForger` makes at most as many signing queries as `A` makes total queries (only
`issue` queries on the guessed slot before stopping call the external signing oracle). -/
theorem isQueryBounded_toSufForger [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    {A : Adversary (Fin N) (SK × VK) (Fin N → VK) W T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (vk : VK) :
    (sig.toSufForger keyGen N A vk).IsQueryBounded q := by
  cases N with
  | zero => exact .pure _ q
  | succ n =>
    refine ProbOracleComp.isCostBounded_sample_bind fun slot =>
      ProbOracleComp.isCostBounded_sample_bind fun localKeys =>
        OracleComp.IsCostBounded.bind_pure ?_
    simpa only [Nat.one_mul] using ProbOracleComp.simulateState_isQueryBounded
      (sig.slotHandler slot vk localKeys) (k := 1) (fun qr st => by
        unfold slotHandler
        split_ifs
        · cases qr <;> exact .pure _ 1
        · cases qr with
          | issue i w =>
            dsimp only; split_ifs
            · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
            · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (by omega)
          | verify i w t =>
            dsimp only; split_ifs <;> exact .pure _ 1
          | corrupt i =>
            dsimp only; split_ifs <;> exact .pure _ 1) (hA _) {}

private theorem stopSig_found_valid [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (keys : Fin N → SK × VK) (dummyK : SK × VK)
    (prog : ProbOracleComp (Spec (Fin N) (SK × VK) W T) β) :
    ∀ z ∈ (ProbOracleComp.runWith
      (stopOracle (sig.auth (OracleComp.replicateFin N keyGen)) slot dummyK true)
      prog (State.init keys)).support,
      ∀ w t, firstAt slot z.2 = some (w, t) →
        sig.verify (keys slot).2 w t = true ∧ (w, t) ∉ projectLog slot z.2.log := by
  intro z hz
  refine (ProbOracleComp.runWith_invariant _
    (fun a => a.keys = keys ∧ ∀ w t, firstAt slot a = some (w, t) →
      sig.verify (keys slot).2 w t = true ∧ (w, t) ∉ projectLog slot a.log)
    (fun q a ⟨hk, hinv⟩ r a' hm => ?_) prog (State.init keys)
    ⟨rfl, fun _ _ h => by simp [firstAt] at h⟩ z.1 z.2 hz).2
  refine ⟨stopOracle_keys _ slot dummyK true keys q a hk r a' hm, ?_⟩
  unfold stopOracle at hm
  split_ifs at hm with hstop
  · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2]; exact hinv
  · simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or,
      Bool.not_eq_true] at hstop
    obtain ⟨hfa, hc⟩ := hstop
    have hnone : firstAt slot a = none := by
      rw [← Option.not_isSome_iff_eq_none, isSome_firstAt, hfa]; simp
    have hfind : a.forgeries.find? (fun f => decide (f.record.key = slot)) = none := by
      simpa [firstAt] using hnone
    cases q with
    | issue i w =>
      have ha' : a' = _ := (mem_support_step_issue.mp hm).2
      rw [ha']
      intro w' t' h; simp [firstAt, hfind] at h
    | corrupt i =>
      dsimp only at hm
      split_ifs at hm
      · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2]
        intro w' t' h; simp [firstAt, hfind] at h
      · rw [(Prod.mk.inj (mem_support_step_corrupt.mp hm)).2]
        intro w' t' h; simp [firstAt, hfind] at h
    | verify i w t =>
      obtain ⟨hok, ha'⟩ := mem_support_step_verify.mp hm
      have hok : r = sig.verify (keys i).2 w t := by
        simpa [Verdict, Sig.auth, hk] using hok
      dsimp only at ha'
      rw [ha']
      unfold State.verified
      split_ifs with hcond
      · obtain ⟨hr1, -, hnot⟩ := hcond
        by_cases hi : i = slot
        · subst hi
          intro w' t' h
          simp only [firstAt, List.find?_append, hfind, Option.none_or, List.find?_cons,
            decide_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hok.symm.trans hr1, fun hpm => hnot ((mem_projectLog_iff i a.log w t).mp hpm)⟩
        · intro w' t' h
          simp [firstAt, List.find?_append, hfind, hi] at h
      · intro w' t' h; simp [firstAt, hfind] at h

private theorem stopSig_sim [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (sk : SK) (vk : VK) (localKeys : Fin N → SK × VK)
    (prog : ProbOracleComp (Spec (Fin N) (SK × VK) W T) β) :
    let keys := Function.update localKeys slot (sk, vk)
    let oOuter : (w : W) → StateT (List (W × T)) PMF T :=
      fun w log => (ProbComp.eval (sig.sign sk w)).map fun t => (t, log ++ [(w, t)])
    let oJoint : (q : Query (Fin N) W T) →
        StateT (SlotState W T × List (W × T)) PMF (q.Resp (SK × VK)) :=
      fun q st =>
        (ProbOracleComp.runWith oOuter ((sig.slotHandler slot vk localKeys q).run st.1) st.2).map
          fun ⟨⟨r, s'⟩, e'⟩ => (r, s', e')
    let rep : State (Fin N) (SK × VK) W T → SlotState W T × List (W × T) :=
      fun a => (⟨projectLog slot a.log, firstAt slot a, decide (slot ∈ a.corrupted)⟩,
        projectLog slot a.log)
    (ProbOracleComp.runWith
        (stopOracle (sig.auth (OracleComp.replicateFin N keyGen)) slot (localKeys slot) true)
        prog (State.init keys)).map (fun (r, a') => (r, rep a')) =
      ProbOracleComp.runWith oJoint prog ({}, []) := by
  intro keys oOuter oJoint rep
  have hinit : rep (State.init keys) = ({}, []) := by simp [rep, projectLog, firstAt]
  rw [← hinit]
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ rep (fun a => a.keys = keys)
    (stopOracle_keys _ slot (localKeys slot) true keys) (fun q a hk => ?_) prog _ rfl
  by_cases hs : (forgedAt slot a || decide (slot ∈ a.corrupted)) = true
  · cases q <;> simp only [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, Bool.true_and,
      hs, ↓reduceIte, dummyReply, StateT.run, ProbOracleComp.runWith_pure, PMF.pure_map]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hs
    obtain ⟨hfa, hc⟩ := hs
    have hfind : a.forgeries.find? (fun f => decide (f.record.key = slot)) = none := by
      have : (firstAt slot a).isSome = false := by rw [isSome_firstAt, hfa]
      simpa [firstAt] using this
    cases q with
    | issue i w =>
      by_cases hi : i = slot
      · subst hi
        simp only [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, Bool.true_and,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          oracle, issueOracle, Sig.auth, hk, keys, Function.update_self, oOuter,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_issued, State.log_issued,
          projectLog, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        rfl
      · simp only [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, hi,
          Bool.true_and, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run,
          Auth.step, oracle, issueOracle, Sig.auth, hk, keys, Function.update_of_ne hi,
          ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm,
          State.corrupted_issued, State.log_issued, projectLog, List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, List.append_nil]
        rfl
    | verify i w t =>
      by_cases hi : i = slot
      · subst hi
        have hfst : ∀ ok : Bool, firstAt i (a.verified ⟨i, w, t⟩ ok) =
            if ok && decide ((w, t) ∉ projectLog i a.log) then some (w, t) else none := by
          intro ok
          cases ok
          · simp [firstAt, hfind]
          · by_cases hmem : (⟨i, w, t⟩ : Issued (Fin N) W T) ∈ a.log
            · have hpm := (mem_projectLog_iff i a.log w t).mpr hmem
              simp [State.verified, State.Fresh, hmem, hpm, firstAt, hfind]
            · have hpm : (w, t) ∉ projectLog i a.log :=
                fun h => hmem ((mem_projectLog_iff i a.log w t).mp h)
              simp [State.verified, State.Fresh, hc, hmem, hpm, firstAt, List.find?_append, hfind]
        simp only [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, Bool.true_and,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          oracle, verifyOracle, Sig.auth, hk, keys, Function.update_self,
          ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_verified, State.log_verified,
          hfst]
      · have hfst : ∀ ok : Bool, firstAt slot (a.verified ⟨i, w, t⟩ ok) = firstAt slot a := by
          intro ok
          unfold State.verified
          split_ifs
          · simp [firstAt, List.find?_append, hfind, hi]
          · rfl
        simp only [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, hi,
          Bool.true_and, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run,
          Auth.step, oracle, verifyOracle, Sig.auth, hk, keys, Function.update_of_ne hi,
          ProbOracleComp.runWith_pure, pmf_norm, State.corrupted_verified, State.log_verified,
          hfst]
    | corrupt i =>
      by_cases hi : i = slot
      · subst hi
        simp [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, StateT.run,
          ProbOracleComp.runWith_pure, show firstAt i (a.corrupt i) = firstAt i a from rfl]
      · simp [stopOracle, oJoint, slotHandler, rep, isSome_firstAt, hfa, hc, hi, Ne.symm hi,
          StateT.run, Auth.step, oracle, corruptOracle, hk, keys, ProbOracleComp.runWith_pure,
          show firstAt slot (a.corrupt i) = firstAt slot a from rfl]

private theorem eval_sigSlot_le [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (A : Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    ((Auth.law (sig.auth (OracleComp.replicateFin N keyGen)) A).map
      (fun z => forgedAt slot z.2)) true ≤
    ProbComp.eval ((sig.toScheme keyGen).sufCmaExperiment (fun vk => do
      let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin N keyGen)
      let vks := Function.update (fun i => (localKeys i).2) slot vk
      let (_, st) ←
        (ProbOracleComp.simulateState (sig.slotHandler slot vk localKeys) (A vks)).run {}
      pure (st.found.getD (default, default)))) true := by
  have hupd : ProbComp.eval (OracleComp.replicateFin N keyGen) =
      (ProbComp.eval keyGen).bind fun kp =>
        (ProbComp.eval (OracleComp.replicateFin N keyGen)).map fun r =>
          Function.update r slot kp :=
    (ProbComp.eval_bind_pi_update (fun _ : Fin N => keyGen) slot).symm
  conv_lhs =>
    rw [Auth.law_eq]
    simp only [Sig.auth, ProbComp.eval_map]
    rw [hupd]
  simp only [Signature.Scheme.sufCmaExperiment, forgeExperiment, toScheme,
    show ∀ sk : SK, Signer.ofSign sig.sign sk = fun _ m => some (sig.sign sk m) from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨sk, vk⟩ _ =>
    PMF.bind_apply_mono_on_support _ true fun localKeys _ => ?_
  let keys := Function.update localKeys slot (sk, vk)
  let vks := Function.update (fun i => (localKeys i).2) slot vk
  have hvks : (fun i => (keys i).2) = vks := by
    funext i; by_cases hi : i = slot <;> simp [keys, vks, hi]
  let S := sig.auth (OracleComp.replicateFin N keyGen)
  let oOuter : (w : W) → StateT (List (W × T)) PMF T :=
    fun w log => (ProbComp.eval (sig.sign sk w)).map fun t => (t, log ++ [(w, t)])
  let oJoint : (q : Query (Fin N) W T) →
      StateT (SlotState W T × List (W × T)) PMF (q.Resp (SK × VK)) :=
    fun q st =>
      (ProbOracleComp.runWith oOuter ((sig.slotHandler slot vk localKeys q).run st.1) st.2).map
        fun ⟨⟨r, s'⟩, e'⟩ => (r, s', e')
  have hstop := runWith_stopOracle_forgedAt S slot (localKeys slot) true (A vks) (State.init keys)
  have hsim := stopSig_sim sig keyGen slot sk vk localKeys (A vks)
  have hrhs : (ProbOracleComp.runWith oOuter
        ((ProbOracleComp.simulateState (sig.slotHandler slot vk localKeys) (A vks)).run {})
        []).bind (fun x => PMF.pure
          (sig.verify vk (x.1.2.found.getD (default, default)).1
            (x.1.2.found.getD (default, default)).2 &&
            freshPair (x.1.2.found.getD (default, default)).1
              (x.1.2.found.getD (default, default)).2 x.2)) =
      (ProbOracleComp.runWith (stopOracle S slot (localKeys slot) true) (A vks)
        (State.init keys)).map (fun z =>
          sig.verify vk ((firstAt slot z.2).getD (default, default)).1
            ((firstAt slot z.2).getD (default, default)).2 &&
            freshPair ((firstAt slot z.2).getD (default, default)).1
              ((firstAt slot z.2).getD (default, default)).2 (projectLog slot z.2.log)) := by
    rw [ProbOracleComp.runWith_simulateState, PMF.bind_map]
    change (ProbOracleComp.runWith oJoint (A vks) ({}, [])).map _ = _
    rw [← hsim, PMF.map_comp]
    rfl
  dsimp only
  rw [show (fun i => (Function.update localKeys slot (sk, vk) i).2) = vks from hvks]
  change ((ProbOracleComp.runWith (Auth.step S) (A vks) (State.init keys)).map
      (fun z => forgedAt slot z.2)) true ≤
    ((ProbOracleComp.runWith oOuter
      ((ProbOracleComp.simulateState (sig.slotHandler slot vk localKeys) (A vks)).run {})
      []).bind _) true
  rw [hstop, hrhs]
  refine PMF.map_true_mono _ fun z hz hfa => ?_
  have hsome : (firstAt slot z.2).isSome = true := by rwa [isSome_firstAt]
  obtain ⟨⟨w, t⟩, hwt⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hv, hfresh⟩ := stopSig_found_valid sig keyGen slot keys (localKeys slot) (A vks)
    z hz w t hwt
  simp only [keys, Function.update_self] at hv
  simp [hwt, hv, freshPair, hfresh]

/-- **Multi-key signature to single-key `sufCmaExperiment` (loss `N`).** When `N` key pairs are
sampled independently from `keyGen`, the strong unforgeability advantage of any `N`-key signature
adversary `A` (with verification queries and adaptive key corruption) is at most `N` times the
single-key `Cslib.Crypto.Signature.Scheme.sufCmaExperiment` success probability of
`sig.toSufForger keyGen N A`. There is no verification-query loss because the reduction verifies
locally with the public key. -/
theorem sufAdv_le_sufCma [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (A : Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    sig.sufAdv (OracleComp.replicateFin N keyGen) A ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment (sig.toSufForger keyGen N A)] := by
  cases N with
  | zero =>
    simp [Sig.sufAdv, ufAdv_fin_zero]
  | succ n =>
    refine toReal_le_nat_mul ?_
    refine (eval_ufExp_le_mul_forgedAt (sig.auth (OracleComp.replicateFin (n + 1) keyGen))
      A).trans ?_
    have hsingle : ProbComp.eval ((sig.toScheme keyGen).sufCmaExperiment
          (sig.toSufForger keyGen (n + 1) A)) =
        (PMF.uniformOfFintype (Fin (n + 1))).bind fun slot =>
          ProbComp.eval ((sig.toScheme keyGen).sufCmaExperiment (fun vk => do
            let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin (n + 1) keyGen)
            let vks := Function.update (fun i => (localKeys i).2) slot vk
            let (_, st) ←
              (ProbOracleComp.simulateState (sig.slotHandler slot vk localKeys) (A vks)).run {}
            pure (st.found.getD (default, default)))) := by
      simp only [Signature.Scheme.sufCmaExperiment, forgeExperiment, toScheme, toSufForger,
        show ∀ sk : SK, Signer.ofSign sig.sign sk = fun _ m => some (sig.sign sk m)
          from fun _ => rfl,
        ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, ProbOracleComp.eval_runState,
        ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin, PMF.bind_map, PMF.bind_bind,
        Function.comp_def]
      pmf_swap with slot
      rfl
    rw [hsingle]
    exact mul_le_mul_of_nonneg_left
      (PMF.bind_apply_mono_on_support _ true fun slot _ =>
        eval_sigSlot_le sig keyGen slot A) zero_le

/-- `Sig.sufAdv_le_sufCma` stated directly for a `Cslib.Crypto.Signature.Scheme`. -/
theorem ofScheme_sufAdv_le_sufCma [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (S : Signature.Scheme VK SK W T) (N : ℕ)
    (A : Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    (ofScheme S).sufAdv (OracleComp.replicateFin N (Prod.swap <$> S.keyGen)) A ≤
      (N : ℝ) * Pr[S.sufCmaExperiment
        ((ofScheme S).toSufForger (Prod.swap <$> S.keyGen) N A)] := by
  refine (sufAdv_le_sufCma (ofScheme S) (Prod.swap <$> S.keyGen) N A).trans_eq ?_
  congr 2
  have hkg : ProbComp.eval ((ofScheme S).toScheme (Prod.swap <$> S.keyGen)).keyGen =
      ProbComp.eval S.keyGen := by
    simp [toScheme]
  simp only [Signature.Scheme.sufCmaExperiment, forgeExperiment, ProbComp.eval_bind]
  rw [hkg]
  rfl

end Sig

/-! ### Specializations to `macTagged`, `macPerRole`, `sigTagged`, and `sigAsym` -/

section Deployments

/-- Explicit bijection `Fin N × AuthRole ≃ Fin (3 * N)` indexing the three role keys of each slot
consecutively. -/
def roleIndexEquiv (N : ℕ) : Fin N × AuthRole ≃ Fin (3 * N) where
  toFun p :=
    let r : ℕ := match p.2 with
      | .spendContext => 0
      | .receipt => 1
      | .refundContext => 2
    ⟨3 * p.1.val + r, by
      have hi := p.1.isLt
      dsimp only [r]; split <;> omega⟩
  invFun k :=
    (⟨k.val / 3, by have := k.isLt; omega⟩,
      if k.val % 3 = 0 then .spendContext
      else if k.val % 3 = 1 then .receipt
      else .refundContext)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, r⟩
    cases r <;> simp only [Prod.mk.injEq, Fin.mk.injEq] <;> refine ⟨by omega, ?_⟩ <;>
      split_ifs <;> first | rfl | omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    simp only [Fin.mk.injEq]
    split_ifs <;> dsimp only <;> omega

/-- Explicit bijection `Fin N × AuthIssuer ≃ Fin (2 * N)` indexing the Relying Party and Moderator
key pairs of each slot consecutively. -/
def issuerIndexEquiv (N : ℕ) : Fin N × AuthIssuer ≃ Fin (2 * N) where
  toFun p :=
    let u : ℕ := match p.2 with
      | .relyingParty => 0
      | .moderator => 1
    ⟨2 * p.1.val + u, by
      have hi := p.1.isLt
      dsimp only [u]; split <;> omega⟩
  invFun k :=
    (⟨k.val / 2, by have := k.isLt; omega⟩,
      if k.val % 2 = 0 then .relyingParty else .moderator)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, u⟩
    cases u <;> simp only [Prod.mk.injEq, Fin.mk.injEq] <;> refine ⟨by omega, ?_⟩ <;>
      split_ifs <;> first | rfl | omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    simp only [Fin.mk.injEq]
    split_ifs <;> dsimp only <;> omega

/-- Sample `3 * N` independent keys from `keyGen`, one for each `(index, role)` pair. -/
def iidPerRoleKeyGen {K : Type} (N : ℕ) (keyGen : ProbComp K) :
    ProbComp (Fin N → AuthRole → K) :=
  (fun ks i r => ks (roleIndexEquiv N (i, r))) <$> OracleComp.replicateFin (3 * N) keyGen

/-- Sample `2 * N` independent key pairs from `keyGen`, one for each `(index, issuer)` pair. -/
def iidPerIssuerKeyGen {SK VK : Type} (N : ℕ) (keyGen : ProbComp (SK × VK)) :
    ProbComp (Fin N → AuthIssuer → SK × VK) :=
  (fun ks i u => ks (issuerIndexEquiv N (i, u))) <$> OracleComp.replicateFin (2 * N) keyGen

variable {K SK VK T β : Type} [Inhabited T] [DecidableEq T]

/-- **`macTagged` with `N` i.i.d. keys reduces to single-key `vqForgeExperiment` (loss `N`).** -/
theorem macTagged_ufAdv_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (A : Adversary (Fin N) K Unit WireMsg T β) :
    (macTagged mac (OracleComp.replicateFin N keyGen)).ufAdv A ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (mac.toVqForger keyGen N (A.comap taggedEnc))] := by
  rw [macTagged_ufAdv]
  exact mac.sufAdv_le_vqForge keyGen N (A.comap taggedEnc)

/-- Single-key `vqForgeExperiment` reduction for `macPerRole` over `Fin N`. -/
def macPerRoleVqForger (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (A : Adversary (Fin N) (AuthRole → K) Unit WireMsg T β) :
    Unit → ProbOracleComp (forgeVqSpec OctetString T) Unit :=
  mac.toVqForger keyGen (3 * N)
    (Mac.reindexAdversary (roleIndexEquiv N)
      (Mac.uncurryAdversary (A.comap fun x => (x.role, draftEnc x))))

omit [DecidableEq T] in
/-- `macPerRoleVqForger` makes at most `3 * q` oracle queries when `A` makes at most `q`. -/
theorem isQueryBounded_macPerRoleVqForger (mac : Mac K OctetString T) (keyGen : ProbComp K)
    (N : ℕ) {A : Adversary (Fin N) (AuthRole → K) Unit WireMsg T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : Unit) :
    (macPerRoleVqForger mac keyGen N A pk).IsQueryBounded (3 * q) :=
  mac.isQueryBounded_toVqForger keyGen (3 * N)
    (Mac.isQueryBounded_reindexAdversary (roleIndexEquiv N)
      (Mac.isQueryBounded_uncurryAdversary
        (Adversary.isQueryBounded_comap _ hA))) pk

/-- **`macPerRole` with `3 * N` i.i.d. keys reduces to single-key `vqForgeExperiment`
(loss `3 * N`).** -/
theorem macPerRole_ufAdv_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (A : Adversary (Fin N) (AuthRole → K) Unit WireMsg T β) :
    (macPerRole mac (iidPerRoleKeyGen N keyGen)).ufAdv A ≤
      ((3 * N : ℕ) : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (macPerRoleVqForger mac keyGen N A)] := by
  rw [macPerRole_ufAdv_eq_sufAdv,
    Mac.sufAdv_reindex mac (roleIndexEquiv N) (kg₂ := OracleComp.replicateFin (3 * N) keyGen)
      (by simp only [iidPerRoleKeyGen, ProbComp.eval_map, PMF.map_comp, Function.comp_def]; rfl)]
  exact mac.sufAdv_le_vqForge keyGen (3 * N) _

/-- **`sigTagged` with `N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `N`).** -/
theorem sigTagged_ufAdv_le_sufCma (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK))
    (N : ℕ) (A : Adversary (Fin N) (SK × VK) (Fin N → VK) WireMsg T β) :
    (sigTagged sig (OracleComp.replicateFin N keyGen)).ufAdv A ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sig.toSufForger keyGen N (A.comap taggedEnc))] := by
  rw [sig_suf_ufAdv]
  exact sig.sufAdv_le_sufCma keyGen N (A.comap taggedEnc)

/-- Single-key `sufCmaExperiment` reduction for `sigAsym` over `Fin N`. -/
def sigAsymSufForger (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (A : Adversary (Fin N) (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK) WireMsg T β) :
    Signature.Forger VK OctetString T :=
  sig.toSufForger keyGen (2 * N)
    (Sig.reindexAdversary (issuerIndexEquiv N)
      (Sig.uncurryIssuerAdversary
        (A.comap fun x => (AuthIssuer.ofRole x.role, taggedEnc x))))

/-- `sigAsymSufForger` makes at most `2 * q` signing queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_sigAsymSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    {A : Adversary (Fin N) (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK) WireMsg T β}
    {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) (vk : VK) :
    (sigAsymSufForger sig keyGen N A vk).IsQueryBounded (2 * q) :=
  sig.isQueryBounded_toSufForger keyGen (2 * N)
    (Sig.isQueryBounded_reindexAdversary (issuerIndexEquiv N)
      (Sig.isQueryBounded_uncurryIssuerAdversary
        (Adversary.isQueryBounded_comap _ hA))) vk

/-- **`sigAsym` with `2 * N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `2 * N`).** -/
theorem sigAsym_ufAdv_le_sufCma (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK))
    (N : ℕ)
    (A : Adversary (Fin N) (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK) WireMsg T β) :
    (sigAsym sig (iidPerIssuerKeyGen N keyGen)).ufAdv A ≤
      ((2 * N : ℕ) : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sigAsymSufForger sig keyGen N A)] := by
  rw [sigAsym_ufAdv_eq_sufAdv,
    Sig.sufAdv_reindex sig (issuerIndexEquiv N) (kg₂ := OracleComp.replicateFin (2 * N) keyGen)
      (by simp only [iidPerIssuerKeyGen, ProbComp.eval_map, PMF.map_comp, Function.comp_def]; rfl)]
  exact sig.sufAdv_le_sufCma keyGen (2 * N) _

/-- **`macAsciiTagged` with `N` i.i.d. keys reduces to single-key `vqForgeExperiment`
(loss `N`).** -/
theorem macAsciiTagged_ufAdv_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (A : Adversary (Fin N) K Unit WireMsg T β) :
    (macAsciiTagged mac (OracleComp.replicateFin N keyGen)).ufAdv A ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (mac.toVqForger keyGen N (A.comap asciiTaggedEnc))] := by
  rw [macAsciiTagged_ufAdv]
  exact mac.sufAdv_le_vqForge keyGen N (A.comap asciiTaggedEnc)

/-- **`sigAsciiTagged` with `N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `N`).** -/
theorem sigAsciiTagged_ufAdv_le_sufCma (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (A : Adversary (Fin N) (SK × VK) (Fin N → VK) WireMsg T β) :
    (sigAsciiTagged sig (OracleComp.replicateFin N keyGen)).ufAdv A ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sig.toSufForger keyGen N (A.comap asciiTaggedEnc))] := by
  rw [sigAsciiTagged_ufAdv]
  exact sig.sufAdv_le_sufCma keyGen N (A.comap asciiTaggedEnc)

/-- Single-key `sufCmaExperiment` reduction for `sigPerRole` over `Fin N`. -/
def sigPerRoleSufForger (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (A : Adversary (Fin N) (AuthRole → SK × VK) (Fin N → AuthRole → VK) WireMsg T β) :
    Signature.Forger VK OctetString T :=
  sig.toSufForger keyGen (3 * N)
    (Sig.reindexAdversary (roleIndexEquiv N)
      (Sig.uncurryRoleAdversary (A.comap fun x => (x.role, draftEnc x))))

/-- `sigPerRoleSufForger` makes at most `3 * q` signing queries when `A` makes at most `q`
queries. -/
theorem isQueryBounded_sigPerRoleSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    {A : Adversary (Fin N) (AuthRole → SK × VK) (Fin N → AuthRole → VK) WireMsg T β}
    {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) (vk : VK) :
    (sigPerRoleSufForger sig keyGen N A vk).IsQueryBounded (3 * q) :=
  sig.isQueryBounded_toSufForger keyGen (3 * N)
    (Sig.isQueryBounded_reindexAdversary (roleIndexEquiv N)
      (Sig.isQueryBounded_uncurryRoleAdversary
        (Adversary.isQueryBounded_comap _ hA))) vk

/-- **`sigPerRole` with `3 * N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `3 * N`).** -/
theorem sigPerRole_ufAdv_le_sufCma (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK))
    (N : ℕ)
    (A : Adversary (Fin N) (AuthRole → SK × VK) (Fin N → AuthRole → VK) WireMsg T β) :
    (sigPerRole sig (iidPerRoleKeyGen N keyGen)).ufAdv A ≤
      ((3 * N : ℕ) : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sigPerRoleSufForger sig keyGen N A)] := by
  rw [sigPerRole_ufAdv_eq_sufAdv,
    Sig.sufAdv_reindex sig (roleIndexEquiv N) (kg₂ := OracleComp.replicateFin (3 * N) keyGen)
      (by simp only [iidPerRoleKeyGen, ProbComp.eval_map, PMF.map_comp, Function.comp_def]; rfl)]
  exact sig.sufAdv_le_sufCma keyGen (3 * N) _

end Deployments

end MoleSpec.Deploy
