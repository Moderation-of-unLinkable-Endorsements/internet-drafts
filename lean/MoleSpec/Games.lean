module

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.Hop
public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Event

/-!
# Game hopping for MOLE

The security statements of this specification are concrete bounds in the code-based style of
Bellare and Rogaway: a game is a challenger with private state and a set of oracle procedures, an
adversary is a program that calls them, and a proof moves from one game to the next while
accounting for what each move costs. This module fixes that vocabulary and the three moves every
later proof uses.

It adds no probability theory of its own. Programs, distributions and advantages are those of
`cslib-frontier`: an adversary is a `ProbOracleComp`, a program with private coins and typed
oracle calls; an experiment is a `ProbComp Bool`; `Pr[e]` is its success probability, a real
number; and `Adv[e₀, e₁]` is the distinguishing advantage `|Pr[e₀] - Pr[e₁]|`, a nonnegative
real number. A chain of hops can be written as a `calc` block over `≈[ε]`, whose errors add.
Statements bound probabilities and count oracle queries; none refers to a machine model or to
running time.

## Main definitions

* `MoleSpec.OracleGame`: a game, given by how its state and the adversary's input are
  initialized, how each oracle query reads and updates the state, and how the outcome is decided.
* `MoleSpec.OracleGame.run`: the experiment that runs an adversary against a game.
* `MoleSpec.OracleGame.law`: the joint distribution of the adversary's output and the final
  state, on which events such as "the bad flag is set" are measured.
* `MoleSpec.OracleGame.comap`: a game whose oracles are answered by programs over the oracles of
  another game, as a reduction does.

## Main results

* `MoleSpec.advantage_triangle`, `MoleSpec.abs_pr_sub_le`, `MoleSpec.advantage_triangle_ennreal`:
  the triangle inequality for advantages, over `ℝ≥0`, `ℝ` and `ℝ≥0∞`.
* `MoleSpec.OracleGame.eval_run_eq_of_represent`: a hop that changes how the state is represented
  changes nothing.
* `MoleSpec.OracleGame.advantage_le_of_identicalUntilBad`: two games that are identical until a
  bad event differ by at most the probability of that event.
* `MoleSpec.OracleGame.toOuterMeasure_bad_le_of_queryBounded`: if each query sets the bad flag
  with probability at most `ε`, an adversary making `n` queries sets it with probability at most
  `n * ε`.
* `MoleSpec.OracleGame.eval_run_comap`, `MoleSpec.OracleGame.isQueryBounded_simulate`: an
  adversary against a wrapped game is, with the same success probability (and the same query
  budget when each handler makes at most one query), an adversary against the game underneath.

## References

* M. Bellare, P. Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs*, EUROCRYPT 2006.
* V. Shoup, *Sequences of Games: A Tool for Taming Complexity in Security Proofs*, 2004.
-/

@[expose] public section

namespace MoleSpec

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Advantage -/

section Advantage

variable (e₀ e₁ e₂ : Experiment)

/-- As a real number, the advantage between two experiments is the distance between their
success probabilities. -/
theorem coe_advantage : ((Adv[e₀, e₁] : ℝ≥0) : ℝ) = |Pr[e₀] - Pr[e₁]| :=
  Experiment.coe_advantage e₀ e₁

/-- As an extended nonnegative real number, the advantage between two experiments is the
distance between their success probabilities. -/
theorem coe_advantage_ennreal :
    ((Adv[e₀, e₁] : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal |Pr[e₀] - Pr[e₁]| := by
  rw [← coe_advantage, ENNReal.ofReal_coe_nnreal]

/-- The triangle inequality for advantages: the cost of two hops is at most the sum of their
costs. -/
theorem advantage_triangle : Adv[e₀, e₂] ≤ Adv[e₀, e₁] + Adv[e₁, e₂] :=
  Game.advantage_triangle _ _ _

/-- The triangle inequality for advantages, as a statement about real success probabilities. -/
theorem abs_pr_sub_le : |Pr[e₀] - Pr[e₂]| ≤ |Pr[e₀] - Pr[e₁]| + |Pr[e₁] - Pr[e₂]| :=
  abs_sub_le _ _ _

/-- The triangle inequality for advantages, over the extended nonnegative reals in which
probability masses are measured. -/
theorem advantage_triangle_ennreal :
    ((Adv[e₀, e₂] : ℝ≥0) : ℝ≥0∞) ≤ Adv[e₀, e₁] + Adv[e₁, e₂] := by
  exact_mod_cast advantage_triangle e₀ e₁ e₂

variable {e₀ e₁}

/-- If each of two experiments succeeds at most as often as the other plus `B`, their advantage
is at most `B`. -/
theorem advantage_le_of_eval_le_add {B : ℝ≥0∞}
    (h₀ : ProbComp.eval e₀ true ≤ ProbComp.eval e₁ true + B)
    (h₁ : ProbComp.eval e₁ true ≤ ProbComp.eval e₀ true + B) :
    ((Adv[e₀, e₁] : ℝ≥0) : ℝ≥0∞) ≤ B := by
  by_cases hB : B = ⊤
  · exact hB ▸ le_top
  · have h := Game.advantage_le_of_apply_le hB h₀ h₁
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal h

end Advantage

/-! ### Oracle games -/

/-- A game in the code-based style of Bellare and Rogaway. The challenger keeps a state of type
`σ`. It starts by handing the adversary an input of type `Pub`, such as the public keys of the
honest parties. The adversary may then call the oracle procedures of the interface `spec`, where
a query `q : Query` is answered by a value of type `spec q`, and finally returns an output of
type `Out`, from which the challenger decides the outcome of the game.

An oracle procedure is a program that reads and updates the state and may flip coins. An
adversary sees the state only through its input and the answers. -/
structure OracleGame {Query : Type} (spec : Query → Type) (σ Pub Out : Type) where
  /-- `Initialize`: sample the adversary's input and the challenger's initial state. -/
  init : ProbComp (Pub × σ)
  /-- The oracle procedures: answer the query `q`, reading and updating the state. -/
  oracle : (q : Query) → StateT σ ProbComp (spec q)
  /-- `Finalize`: decide the outcome from the adversary's output and the final state. -/
  finish : Out → σ → Bool

namespace OracleGame

variable {Query Query' : Type} {spec : Query → Type} {spec' : Query' → Type}
  {σ σ₀ σ₁ Pub Out : Type}

/-- Run the adversary `A` against the game `G`: initialize, give `A` its input, let it query
the oracle procedures, and decide the outcome. The result is an experiment, so `Pr[G.run A]` is
the probability that the game outputs `true`, and `Adv[G₀.run A, G₁.run A]` is the advantage of
`A` in telling `G₀` from `G₁`. -/
def run (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) : Experiment :=
  G.init >>= fun ps =>
    ((A ps.1).runState G.oracle).run ps.2 >>= fun z => pure (G.finish z.1 z.2)

/-- The oracle procedures of a game as transition laws: the joint distribution of the answer and
the next state, for each query and each state. -/
noncomputable def oracleLaw (G : OracleGame spec σ Pub Out) (q : Query) : StateT σ PMF (spec q) :=
  fun s => ProbComp.eval (G.oracle q s)

/-- The joint distribution of the adversary's output and the challenger's final state. Events
of a game, such as its bad event, are sets of such pairs. -/
noncomputable def law (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    PMF (Out × σ) :=
  (ProbComp.eval G.init).bind fun ps => ProbOracleComp.runWith G.oracleLaw (A ps.1) ps.2

/-- The distribution of a game's outcome is the image of its law under `Finalize`. -/
theorem eval_run (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G.run A) = (G.law A).map fun z => G.finish z.1 z.2 := by
  simp only [run, law, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
    PMF.map_bind]
  rfl

/-- The probability that a game outputs `true` is the probability, under its law, of the
outputs and final states that `Finalize` accepts. -/
theorem eval_run_true (G : OracleGame spec σ Pub Out) (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G.run A) true =
      (G.law A).toOuterMeasure {z | G.finish z.1 z.2 = true} := by
  rw [eval_run, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-! ### Perfect hops: changing the representation of the state -/

/-- If the state of `G₁` is a function `represent` of the state of `G₀`, and initialization and
every oracle procedure commute with `represent`, then the law of `G₁` is the image of the law
of `G₀`. -/
theorem law_map_of_represent (G₀ : OracleGame spec σ₀ Pub Out) (G₁ : OracleGame spec σ₁ Pub Out)
    (represent : σ₀ → σ₁)
    (hinit : (ProbComp.eval G₀.init).map (Prod.map id represent) = ProbComp.eval G₁.init)
    (horacle : ∀ q s,
      (G₀.oracleLaw q s).map (Prod.map id represent) = G₁.oracleLaw q (represent s))
    (A : Pub → ProbOracleComp spec Out) :
    (G₀.law A).map (Prod.map id represent) = G₁.law A := by
  have hrun (ps : Pub × σ₀) :
      (ProbOracleComp.runWith G₀.oracleLaw (A ps.1) ps.2).map (Prod.map id represent) =
        ProbOracleComp.runWith G₁.oracleLaw (A ps.1) (represent ps.2) :=
    ProbOracleComp.runWith_map_state G₀.oracleLaw G₁.oracleLaw represent horacle (A ps.1) ps.2
  simp only [law, PMF.map_bind, hrun, ← hinit, PMF.bind_map, Function.comp_def, Prod.map_fst,
    Prod.map_snd, id_eq]

/-- **A perfect hop.** Two games whose states are related by a function `represent` that
commutes with initialization, with every oracle procedure and with `Finalize` have the same
outcome distribution against every adversary. Typical uses are dropping state the game never
reads, changing a list to a map with the same entries, and renaming. -/
theorem eval_run_eq_of_represent (G₀ : OracleGame spec σ₀ Pub Out)
    (G₁ : OracleGame spec σ₁ Pub Out) (represent : σ₀ → σ₁)
    (hinit : (ProbComp.eval G₀.init).map (Prod.map id represent) = ProbComp.eval G₁.init)
    (horacle : ∀ q s,
      (G₀.oracleLaw q s).map (Prod.map id represent) = G₁.oracleLaw q (represent s))
    (hfinish : ∀ out s, G₀.finish out s = G₁.finish out (represent s))
    (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G₀.run A) = ProbComp.eval (G₁.run A) := by
  rw [eval_run, eval_run, ← law_map_of_represent G₀ G₁ represent hinit horacle A, PMF.map_comp]
  exact congrArg (fun f => PMF.map f (G₀.law A)) (funext fun z => hfinish z.1 z.2)

/-- A perfect hop costs nothing. -/
theorem advantage_eq_zero_of_represent (G₀ : OracleGame spec σ₀ Pub Out)
    (G₁ : OracleGame spec σ₁ Pub Out) (represent : σ₀ → σ₁)
    (hinit : (ProbComp.eval G₀.init).map (Prod.map id represent) = ProbComp.eval G₁.init)
    (horacle : ∀ q s,
      (G₀.oracleLaw q s).map (Prod.map id represent) = G₁.oracleLaw q (represent s))
    (hfinish : ∀ out s, G₀.finish out s = G₁.finish out (represent s))
    (A : Pub → ProbOracleComp spec Out) :
    Adv[G₀.run A, G₁.run A] = 0 := by
  rw [eval_run_eq_of_represent G₀ G₁ represent hinit horacle hfinish A]
  exact Game.advantage_self _

/-! ### Hops that are identical until bad -/

/-- **The fundamental lemma of game playing.** Let two games share their initialization and
`Finalize`, and let their oracle procedures be identical until `bad`: from a state that is not
bad they give the same probability to every answer with a next state that is not bad, and a bad
state stays bad. Then no adversary tells them apart with advantage more than the probability
that the first game ends in a bad state. -/
theorem advantage_le_of_identicalUntilBad (G₀ G₁ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (hinit : G₀.init = G₁.init) (hfinish : G₀.finish = G₁.finish)
    (h : ProbOracleComp.IdenticalUntilBad G₀.oracleLaw G₁.oracleLaw bad)
    (A : Pub → ProbOracleComp spec Out) :
    ((Adv[G₀.run A, G₁.run A] : ℝ≥0) : ℝ≥0∞) ≤ (G₀.law A).toOuterMeasure {z | bad z.2} := by
  set next : Out × σ → PMF Bool := fun z => PMF.pure (G₀.finish z.1 z.2) with hnext
  have heval₀ : ProbComp.eval (G₀.run A) = (ProbComp.eval G₀.init).bind fun ps =>
      (ProbOracleComp.runWith G₀.oracleLaw (A ps.1) ps.2).bind next := by
    rw [eval_run, law, PMF.map_bind]; rfl
  have heval₁ : ProbComp.eval (G₁.run A) = (ProbComp.eval G₀.init).bind fun ps =>
      (ProbOracleComp.runWith G₁.oracleLaw (A ps.1) ps.2).bind next := by
    rw [eval_run, law, PMF.map_bind, hinit, hnext, hfinish]; rfl
  have hbad : (G₀.law A).toOuterMeasure {z | bad z.2} =
      ∑' ps, ProbComp.eval G₀.init ps *
        (ProbOracleComp.runWith G₀.oracleLaw (A ps.1) ps.2).toOuterMeasure {z | bad z.2} := by
    rw [law, PMF.toOuterMeasure_bind_apply]
  refine advantage_le_of_eval_le_add ?_ ?_
  · rw [heval₀, heval₁, hbad, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun ps => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.bind_apply_le (A ps.1) ps.2 next true) zero_le
  · rw [heval₀, heval₁, hbad, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun ps => ?_
    rw [← mul_add, h.bad_eq (A ps.1) ps.2]
    exact mul_le_mul_of_nonneg_left (h.symm.bind_apply_le (A ps.1) ps.2 next true) zero_le

/-- The fundamental lemma of game playing, as a bound on a real advantage by a real
probability. -/
theorem coe_advantage_le_of_identicalUntilBad (G₀ G₁ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (hinit : G₀.init = G₁.init) (hfinish : G₀.finish = G₁.finish)
    (h : ProbOracleComp.IdenticalUntilBad G₀.oracleLaw G₁.oracleLaw bad)
    (A : Pub → ProbOracleComp spec Out) :
    ((Adv[G₀.run A, G₁.run A] : ℝ≥0) : ℝ) ≤ Pr[G₀.law A, {z | bad z.2}] := by
  have hle := advantage_le_of_identicalUntilBad G₀ G₁ bad hinit hfinish h A
  have hne := Probability.PMF.toOuterMeasure_ne_top (G₀.law A) {z | bad z.2}
  have hreal := ENNReal.toReal_mono hne hle
  rwa [ENNReal.coe_toReal] at hreal

/-! ### Query budgets -/

/-- **The union bound over queries.** Suppose a game starts in a state that is not bad, and each
oracle query from a state that is not bad leads to a bad state with probability at most `ε`.
Then an adversary that makes at most `n` queries, whatever its input, ends in a bad state with
probability at most `n * ε`. -/
theorem toOuterMeasure_bad_le_of_queryBounded (G : OracleGame spec σ Pub Out) (bad : σ → Prop)
    (ε : ℝ≥0∞) (hinit : ∀ ps ∈ (ProbComp.eval G.init).support, ¬bad ps.2)
    (hstep : ∀ q s, ¬bad s → (G.oracleLaw q s).toOuterMeasure {x | bad x.2} ≤ ε)
    {A : Pub → ProbOracleComp spec Out} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) :
    (G.law A).toOuterMeasure {z | bad z.2} ≤ n * ε := by
  rw [law, PMF.toOuterMeasure_bind_apply]
  calc ∑' ps, ProbComp.eval G.init ps *
          (ProbOracleComp.runWith G.oracleLaw (A ps.1) ps.2).toOuterMeasure {z | bad z.2}
      ≤ ∑' ps, ProbComp.eval G.init ps * (n * ε) := by
        refine tsum_le_tsum fun ps => ?_
        by_cases hps : ps ∈ (ProbComp.eval G.init).support
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hrun := ProbOracleComp.toOuterMeasure_bad_le (handler := G.oracleLaw) (bad := bad)
            (fun _ => 1) (fun _ => ε) 0 (fun q s hs => by simpa using hstep q s hs)
            (fun _ _ _ _ _ _ => by simp) (hA ps.1) (hA ps.1) (hinit ps hps)
          simpa using hrun
        · rw [(PMF.apply_eq_zero_iff _ ps).mpr hps, zero_mul, zero_mul]
    _ = n * ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The fundamental lemma combined with the union bound over queries: if two games are identical
until `bad`, start in a state that is not bad, and set `bad` with probability at most `ε` at each
query, then an adversary that makes at most `n` queries has advantage at most `n * ε`. -/
theorem advantage_le_mul_of_identicalUntilBad (G₀ G₁ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (ε : ℝ≥0∞) (hinit : G₀.init = G₁.init) (hfinish : G₀.finish = G₁.finish)
    (h : ProbOracleComp.IdenticalUntilBad G₀.oracleLaw G₁.oracleLaw bad)
    (hgood : ∀ ps ∈ (ProbComp.eval G₀.init).support, ¬bad ps.2)
    (hstep : ∀ q s, ¬bad s → (G₀.oracleLaw q s).toOuterMeasure {x | bad x.2} ≤ ε)
    {A : Pub → ProbOracleComp spec Out} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) :
    ((Adv[G₀.run A, G₁.run A] : ℝ≥0) : ℝ≥0∞) ≤ n * ε :=
  (advantage_le_of_identicalUntilBad G₀ G₁ bad hinit hfinish h A).trans
    (toOuterMeasure_bad_le_of_queryBounded G₀ bad ε hgood hstep hA)

/-- **Counting through the state.** If a measure `μ` of the state, such as the length of a log
or the number of grants recorded, is at most `m₀` initially and each oracle query raises it by at
most one, then against an adversary that makes at most `n` queries it ends at most `m₀ + n`. -/
theorem measure_le_of_queryBounded (G : OracleGame spec σ Pub Out) (μ : σ → ℕ) (m₀ : ℕ)
    (hinit : ∀ ps ∈ (ProbComp.eval G.init).support, μ ps.2 ≤ m₀)
    (hstep : ∀ q s, ∀ z ∈ (G.oracleLaw q s).support, μ z.2 ≤ μ s + 1)
    {A : Pub → ProbOracleComp spec Out} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) :
    ∀ z ∈ (G.law A).support, μ z.2 ≤ m₀ + n := by
  intro z hz
  obtain ⟨ps, hps, hzs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  have hrun := ProbOracleComp.measure_runState_le (hA ps.1) G.oracle μ
    (fun q s z hz => hstep q s z hz) ps.2 z (by rw [ProbOracleComp.eval_runState]; exact hzs)
  exact hrun.trans (Nat.add_le_add_right (hinit ps hps) n)

/-! ### Reductions: answering one game's queries with another's -/

/-- The game `P` seen through a wrapper: a query `q` of the interface `spec` is answered by
running the program `handler q`, which may flip coins and query the oracle procedures of `P`.
A reduction that keeps no state of its own has this shape. -/
def comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) : OracleGame spec σ Pub Out where
  init := P.init
  oracle q := (handler q).runState P.oracle
  finish := P.finish

/-- Wrapping a game keeps its initialization. -/
@[simp] theorem init_comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) :
    (P.comap handler).init = P.init := rfl

/-- Wrapping a game keeps its `Finalize` procedure. -/
@[simp] theorem finish_comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) :
    (P.comap handler).finish = P.finish := rfl

/-- An oracle procedure of the wrapped game runs its handler against the game underneath. -/
theorem oracleLaw_comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) (q : Query) (s : σ) :
    (P.comap handler).oracleLaw q s = ProbOracleComp.runWith P.oracleLaw (handler q) s :=
  ProbOracleComp.eval_runState (handler q) P.oracle s

/-- An adversary `A` against the wrapped game has the law of the adversary that runs `A` and
answers its queries itself, `ProbOracleComp.simulate handler (A pub)` on input `pub`, against
the game underneath. -/
theorem law_comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) (A : Pub → ProbOracleComp spec Out) :
    (P.comap handler).law A = P.law fun pub => ProbOracleComp.simulate handler (A pub) := by
  have horacle : (P.comap handler).oracleLaw = fun q =>
      ProbOracleComp.runWith P.oracleLaw (handler q) :=
    funext fun q => funext fun s => oracleLaw_comap P handler q s
  simp only [law, init_comap, horacle, ProbOracleComp.runWith_simulate]

/-- **A reduction.** Running `A` against the wrapped game is, in distribution, running the
adversary `fun pub => ProbOracleComp.simulate handler (A pub)` against the game underneath: a
bound on every adversary against `P` is a bound on every adversary against `P.comap handler`. -/
theorem eval_run_comap (P : OracleGame spec' σ Pub Out)
    (handler : (q : Query) → ProbOracleComp spec' (spec q)) (A : Pub → ProbOracleComp spec Out) :
    ProbComp.eval ((P.comap handler).run A) =
      ProbComp.eval (P.run fun pub => ProbOracleComp.simulate handler (A pub)) := by
  rw [eval_run, eval_run, law_comap, finish_comap]

/-- The reduction of `eval_run_comap` keeps the query budget when each handler makes at most
one query. -/
theorem isQueryBounded_simulate {handler : (q : Query) → ProbOracleComp spec' (spec q)}
    (hhandler : ∀ q, (handler q).IsQueryBounded 1) {A : Pub → ProbOracleComp spec Out} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : Pub) :
    (ProbOracleComp.simulate handler (A pub)).IsQueryBounded n :=
  ProbOracleComp.IsQueryBounded.simulate hhandler (hA pub)

end OracleGame

end MoleSpec
