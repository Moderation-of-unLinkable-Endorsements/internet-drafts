import VersoManual
import MoleSpec.Games

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal
open MoleSpec

#doc (Manual) "Games" =>
%%%
tag := "games"
%%%

The security statements of this specification are concrete bounds, proved by sequences of games
in the code-based style of Bellare and Rogaway. A statement names a game, an adversary and the
number of queries the adversary makes, and bounds the probability that the adversary wins by an
explicit expression: the advantages of explicitly constructed adversaries against the
underlying primitives, plus terms such as a collision probability. No statement refers to a
machine model or to running time.

This chapter fixes the vocabulary and proves the moves a proof is assembled from. The
probability theory underneath, including programs with random choices and oracle calls and
their distributions, comes from the `cslib-frontier` library.

# Experiments and advantage
%%%
tag := "advantage"
%%%

An {deftech}_experiment_ is a program that flips coins and returns a bit. Its success
probability `Pr[e]` is the probability that the bit is `true`, a real number. The
{deftech}_advantage_ `Adv[e₀, e₁]` between two experiments is the distance between their
success probabilities, a nonnegative real number:

```lean
example (e₀ e₁ : Experiment) :
    ((Adv[e₀, e₁] : ℝ≥0) : ℝ) = |Pr[e₀] - Pr[e₁]| :=
  coe_advantage e₀ e₁
```

Advantages add along a sequence of games. This is the triangle inequality, and it is all that
holds a game-hopping proof together.

{docstring MoleSpec.advantage_triangle}

A proof can also be laid out as a chain of hops, each with its cost, and Lean adds the costs:

```lean
example (e₀ e₁ e₂ : Experiment) (ε₁ ε₂ : ℝ)
    (h₁ : Pr[e₀] ≈[ε₁] Pr[e₁]) (h₂ : Pr[e₁] ≈[ε₂] Pr[e₂]) :
    Pr[e₀] ≈[ε₁ + ε₂] Pr[e₂] :=
  calc Pr[e₀] ≈[ε₁] Pr[e₁] := h₁
    _ ≈[ε₂] Pr[e₂] := h₂
```

Probabilities of events inside a game are measured as extended nonnegative reals, so the same
inequality is available there, together with the way advantages are usually bounded:

{docstring MoleSpec.advantage_triangle_ennreal}

{docstring MoleSpec.advantage_le_of_eval_le_add}

# Games with oracles
%%%
tag := "oracle-games"
%%%

{docstring MoleSpec.OracleGame}

An adversary against a game is a function of type `Pub → ProbOracleComp spec Out`. Given its
input, it is a program that may flip its own coins, call the oracle procedures of the interface
`spec` in any order and any finite number of times, choosing each query after seeing the earlier
answers, and that returns an `Out`.

{docstring MoleSpec.OracleGame.run}

Most arguments are about what happened during the run, not only about the final bit, so a game
also has a law:

{docstring MoleSpec.OracleGame.law}

{docstring MoleSpec.OracleGame.eval_run}

# Three moves
%%%
tag := "moves"
%%%

## A perfect hop
%%%
tag := "perfect-hop"
%%%

The cheapest move rewrites a game without changing what the adversary sees.

{docstring MoleSpec.OracleGame.eval_run_eq_of_represent}

## Identical until bad
%%%
tag := "identical-until-bad"
%%%

The move that pays for most of a proof replaces an oracle procedure by one that behaves
differently only after some unlikely event.

{docstring MoleSpec.OracleGame.advantage_le_of_identicalUntilBad}

## Counting queries
%%%
tag := "counting-queries"
%%%

Bounds depend on how many queries the adversary makes. A program `A` makes at most `n`
queries on every run, whatever answers it receives, when `A.IsQueryBounded n` holds. The bad
event of the previous move is then bounded one query at a time:

{docstring MoleSpec.OracleGame.toOuterMeasure_bad_le_of_queryBounded}

{docstring MoleSpec.OracleGame.advantage_le_mul_of_identicalUntilBad}

The same budget bounds any state counter that grows by at most `1` per query—such as the number of
Credentials a Moderator has issued or the number of presentations accepted (unlike multi-credit
spend totals, which can grow by up to `65535` in a single query).

{docstring MoleSpec.OracleGame.measure_le_of_queryBounded}

# Reductions
%%%
tag := "reductions"
%%%

A reduction turns an adversary against one game into an adversary against another. Here a
reduction is a program, and the adversary it produces is written down, so a bound can say
exactly which adversary against which primitive it refers to and how many queries that
adversary makes.

{docstring MoleSpec.OracleGame.comap}

{docstring MoleSpec.OracleGame.eval_run_comap}

{docstring MoleSpec.OracleGame.isQueryBounded_simulate}

# Assembling a bound
%%%
tag := "assembling"
%%%

A proof by game hopping fixes an adversary, moves through intermediate games, and adds the
costs. With two hops:

```lean
example {Query : Type} {spec : Query → Type}
    {σ Pub Out : Type}
    (G₀ G₁ G₂ : OracleGame spec σ Pub Out)
    (A : Pub → ProbOracleComp spec Out) (ε₁ ε₂ : ℝ≥0)
    (h₁ : Adv[G₀.run A, G₁.run A] ≤ ε₁)
    (h₂ : Adv[G₁.run A, G₂.run A] ≤ ε₂) :
    Adv[G₀.run A, G₂.run A] ≤ ε₁ + ε₂ :=
  (advantage_triangle _ _ _).trans (add_le_add h₁ h₂)
```

When the second hop is identical until a bad event that each query triggers with probability at
most `ε`, its cost is the number of queries times `ε`:

```lean
example {Query : Type} {spec : Query → Type}
    {σ Pub Out : Type}
    (G₁ G₂ : OracleGame spec σ Pub Out)
    (bad : σ → Prop) (ε : ℝ≥0∞)
    (hinit : G₁.init = G₂.init)
    (hfinish : G₁.finish = G₂.finish)
    (h : ProbOracleComp.IdenticalUntilBad
      G₁.oracleLaw G₂.oracleLaw bad)
    (hgood : ∀ ps ∈ (ProbComp.eval G₁.init).support,
      ¬bad ps.2)
    (hstep : ∀ q s, ¬bad s →
      (G₁.oracleLaw q s).toOuterMeasure
        {x | bad x.2} ≤ ε)
    (A : Pub → ProbOracleComp spec Out) (n : ℕ)
    (hA : ∀ pub, (A pub).IsQueryBounded n) :
    ((Adv[G₁.run A, G₂.run A] : ℝ≥0) : ℝ≥0∞) ≤ n * ε :=
  OracleGame.advantage_le_mul_of_identicalUntilBad
    G₁ G₂ bad ε hinit hfinish h hgood hstep hA
```
