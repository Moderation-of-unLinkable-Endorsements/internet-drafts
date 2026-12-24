module

public import MoleSpec.Endorsement.Hybrid
public import MoleSpec.Endorsement.Guess
public import MoleSpec.Endorsement.Reserve
public import CslibFrontier.Crypto.Game.Linear

/-!
# H1: endorsement key secrecy

Anchor Protocol `{#privacy-considerations}`. A PRF distinguisher cannot inspect the challenger's
key. It can, however, check a claimed key at a **fresh** coordinate. Reserve the first coordinate
for that check; only the tail is disclosed. A correct key always passes, whereas in Game 3
the check succeeds with probability at most `1 / |Nullifier|`. A guessing probability, unlike
a distinguishing advantage, must include its baseline.

`H1` and `H1_discharge` expose the unconditional `1 / |Nullifier|` baseline (so they still apply
when `|NfKey| > |Nullifier|`, such as a 256-bit key paired with a 192-bit nullifier);
`H1_of_card_le` and `H1_discharge_of_card_le` weaken it to `1 / |NfKey|` when
`|NfKey| ≤ |Nullifier|`. Because `H1_discharge` instantiates `Schedule.reserve` at
`(P.epoch j, 65535)`, it requires `deriveNf` to be a PRF on the full `C.Context × Fin 65536`
domain including index `65535` (even when `maxShowsCap = some c` with `c ≤ 65535`, so `65535` is
not `< c`), and places an
issuance context in the `ctx_red` slot; callers with an unused coordinate inside `maxShowsCap`
may apply `H1` directly with a custom `Layout`. As in `Schedule`, the game is a static batch with
all-or-nothing issuance abort.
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
def keyGame [DecidableEq C.NfKey] (j : Fin u) : Experiment := do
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

/-- **H1.** A joint Anchor/Moderator key guess in the static batch game (with all-or-nothing
abort) is bounded by the unconditional `1 / |Nullifier|` baseline plus the simulation gap for any
layout reserving one hidden check coordinate (`w = v + 1`). No `|NfKey| ≤ |Nullifier|` assumption
is needed; see `H1_of_card_le` for the `1 / |NfKey|` corollary and `simGap_le` to discharge the
gap. -/
theorem H1 [DecidableEq C.NfKey] (hidden : L.visible = Fin.succ) :
    Experiment.succProbability (keyGame S P A b G (L.query 0).1) ≤
      1 / (Fintype.card C.Nullifier : ℝ≥0) + simGap S P A b L (keyTest S P b L G) := by
  refine (keyGame_le_check S P A b L G).trans ?_
  unfold simGap
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (game3 S P A b L (keyTest S P b L G)).eval) le_rfl).trans (add_le_add ?_ le_rfl)
  rw [one_div]
  exact keyTest_ideal S P A b L G hidden

/-- Optional corollary of `H1` weakening the `1 / |Nullifier|` baseline to `1 / |NfKey|` when the
nullifier space is at least as large as the key space. -/
theorem H1_of_card_le [DecidableEq C.NfKey] (hidden : L.visible = Fin.succ)
    (size : Fintype.card C.NfKey ≤ Fintype.card C.Nullifier) :
    Experiment.succProbability (keyGame S P A b G (L.query 0).1) ≤
      1 / (Fintype.card C.NfKey : ℝ≥0) + simGap S P A b L (keyTest S P b L G) :=
  (H1 S P A b L G hidden).trans <| add_le_add
    (one_div_le_one_div_of_le (by exact_mod_cast Fintype.card_pos (α := C.NfKey))
      (by exact_mod_cast size)) le_rfl

/-- **H1, primitive bound for any grant.** Uses `Schedule.reserve` to place the hidden check at
`(P.epoch j, 65535)` without requiring an unused show or `|NfKey| ≤ |Nullifier|`. Because index
`65535` lies above every valid show index (and outside `S.cfg.maxShowsCap` whenever
`maxShowsCap = some c` with `c ≤ 65535`, so `65535` is not `< c`) and `P.epoch j` is an issuance
context in the `ctx_red` slot, this
requires `deriveNf` to be a PRF on the full `C.Context × Fin 65536` domain including `65535`. It
also reuses `primitiveCost` over all `u` slots (a factor-`u` looseness compared with sampling the
other `u - 1` keys locally). -/
theorem H1_discharge [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] [Fintype C.Context] [DecidableEq C.Context]
    (j : Fin u) :
    Experiment.succProbability (keyGame S P A b G j) ≤
      1 / (Fintype.card C.Nullifier : ℝ≥0) +
        primitiveCost S P A b (P.reserve b j) (keyTest S P b (P.reserve b j) G) := by
  have h := H1 S P A b (P.reserve b j) G rfl
  rw [P.reserve_slot] at h
  exact h.trans (add_le_add le_rfl (simGap_le _ _ _ _ _ _))

/-- Optional corollary of `H1_discharge` weakening the `1 / |Nullifier|` baseline to `1 / |NfKey|`
when `|NfKey| ≤ |Nullifier|`, under the same full `C.Context × Fin 65536` PRF domain requirement. -/
theorem H1_discharge_of_card_le [DecidableEq C.NfKey] [DecidableEq C.Com]
    [Nontrivial (IhatComMsg C.NfKey C.Context)] [Fintype C.Context] [DecidableEq C.Context]
    (j : Fin u) (size : Fintype.card C.NfKey ≤ Fintype.card C.Nullifier) :
    Experiment.succProbability (keyGame S P A b G j) ≤
      1 / (Fintype.card C.NfKey : ℝ≥0) +
        primitiveCost S P A b (P.reserve b j) (keyTest S P b (P.reserve b j) G) :=
  (H1_discharge S P A b G j).trans <| add_le_add
    (one_div_le_one_div_of_le (by exact_mod_cast Fintype.card_pos (α := C.NfKey))
      (by exact_mod_cast size)) le_rfl

end MoleSpec.Endorsement
