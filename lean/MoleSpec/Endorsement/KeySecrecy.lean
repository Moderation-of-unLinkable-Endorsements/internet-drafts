module

public import MoleSpec.Endorsement.Hybrid
public import MoleSpec.Endorsement.Guess
public import MoleSpec.Endorsement.Reserve
public import CslibFrontier.Crypto.Game.Linear

/-!
# H1: endorsement key secrecy

Anchor Protocol `#privacy-considerations`. A PRF distinguisher cannot inspect the challenger's
key. It can, however, check a claimed key at a **fresh** coordinate. Reserve the first coordinate
for that check; only the tail is disclosed. A correct key always passes, whereas in Game 3
the check succeeds with probability at most `1 / |Nullifier|`. A guessing probability, unlike
a distinguishing advantage, must include its baseline.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken.MintPresent
open scoped NNReal

variable {C : IhatCarriers} [DecidableEq C.PK] [Fintype C.NfKey] [Nonempty C.NfKey]
  {M R σ : Type} {u v : ℕ} {H : Binding C M R} (S : IhatPrivScheme C)
  (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (b : Bool)
  (L : Layout P b (v + 1)) (G : View C v σ → ProbComp C.NfKey)

/-- The verification point is the head, never a visible presentation. -/
def keyTest [DecidableEq C.Nullifier] (ys : Fin (v + 1) → C.Nullifier) (view : View C v σ) :
    Experiment := do
  let guess ← G view
  return decide (deriveAt S.toIhatScheme guess (L.query 0).2 = ys 0)

/-- The success event is exact equality with the real secret of the designated token. -/
noncomputable def keyGame [DecidableEq C.NfKey] (j : Fin u) : Experiment := do
  let z ← realView S P A b
  let guess ← G z.2
  return decide (guess = z.1 j)

/-- Game 0's internal check accepts every correct guess. It may also accept wrong guesses;
no injectivity assumption is used. -/
theorem keyGame_le_check [DecidableEq C.NfKey] [DecidableEq C.Nullifier] :
    Experiment.succProbability (keyGame S P A b G (L.query 0).1) ≤
      Experiment.succProbability (game0 S P A b L (keyTest S P b L G)) := by
  simp only [keyGame, game0, keyTest, Experiment.succProbability, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine Game.succProbability_bind_mono_on_support _ fun z _ => ?_
  apply Game.succProbability_mono
  refine PMF.map_true_mono (G z.2).eval (E := fun k => decide (k = z.1 (L.query 0).1))
    (F := fun k => decide (deriveAt S.toIhatScheme k (L.query 0).2 =
      outputs (deriveAt S.toIhatScheme) L.query z.1 0)) fun k _ hk => ?_
  rw [of_decide_eq_true hk]
  exact decide_eq_true rfl

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- In Game 3 no key is used to form the transcript. Sample it independently of the view and
compare the observer's guess with it. This is the ideal baseline, not a PRF distinguisher. -/
noncomputable def idealKeyGame [DecidableEq C.NfKey] : Experiment :=
  game3 S P A b (P.direct b) fun _ view => do
    let g ← G view
    let k ← ProbComp.uniform C.NfKey
    return decide (g = k)

/-- **H1, ideal world.** The bound includes aborts and arbitrary randomized guesses. -/
theorem H1_ideal [DecidableEq C.NfKey] :
    Experiment.succProbability (idealKeyGame S P A b G) ≤ 1 / (Fintype.card C.NfKey : ℝ≥0) := by
  unfold idealKeyGame game3 afterHiding afterProofs
  iterate 4 (refine Experiment.succProbability_bind_le_of_support _ _ fun x _ => ?_)
  simp only [Experiment.succProbability, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, uniform_match, one_div, le_refl]

variable [DecidableEq C.Nullifier]

/-- In the ideal experiment, the check is independent of the visible tail and the retained
Anchor state, including in the abort branch. -/
theorem keyTest_ideal (hidden : L.visible = Fin.succ) :
    Experiment.succProbability (game3 S P A b L (keyTest S P b L G)) ≤
      (Fintype.card C.Nullifier : ℝ≥0)⁻¹ := by
  let predict : (Fin v → C.Nullifier) → ProbComp C.Nullifier := fun ys => do
    let rs ← OracleComp.replicateFin u S.cfg.mint.com.openSample
    let view ← simView S P A (fun j => S.cfg.mint.com.eval S.dummy (rs j)) ys
    let k ← G view
    return deriveAt S.toIhatScheme k (L.query 0).2
  unfold game3 afterHiding afterProofs keyTest
  simpa only [hidden, Function.comp_def, predict, bind_assoc, pure_bind] using uniform_head predict

/-- **H1.** A joint Anchor/Moderator key guess costs one extra PRF query. When the output
space is at least as large as the key space, the ideal check costs at most `1 / |Key|`.
The simulation gap is bounded by `simGap_le`, with `w = v + 1`. -/
theorem H1 [DecidableEq C.NfKey] (hidden : L.visible = Fin.succ)
    (size : Fintype.card C.NfKey ≤ Fintype.card C.Nullifier) :
    Experiment.succProbability (keyGame S P A b G (L.query 0).1) ≤
      1 / (Fintype.card C.NfKey : ℝ≥0) + simGap S P A b L (keyTest S P b L G) := by
  refine (keyGame_le_check S P A b L G).trans ?_
  unfold simGap
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (game3 S P A b L (keyTest S P b L G)).eval) le_rfl).trans (add_le_add ?_ le_rfl)
  refine (keyTest_ideal S P A b L G hidden).trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast Fintype.card_pos (α := C.NfKey))
    (by exact_mod_cast size)

/-- **H1, primitive bound for any grant.** The upper limit on wire show indices supplies the
extra check point automatically. The bound does not require the observer to leave a show unused. -/
theorem H1_discharge [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] [Fintype C.Context] [DecidableEq C.Context]
    (j : Fin u) (size : Fintype.card C.NfKey ≤ Fintype.card C.Nullifier) :
    Experiment.succProbability (keyGame S P A b G j) ≤
      1 / (Fintype.card C.NfKey : ℝ≥0) +
        primitiveCost S P A b (P.reserve b j) (keyTest S P b (P.reserve b j) G) := by
  have h := H1 S P A b (P.reserve b j) G rfl size
  rw [P.reserve_slot] at h
  exact h.trans (add_le_add le_rfl (simGap_le _ _ _ _ _ _))

end MoleSpec.Endorsement
