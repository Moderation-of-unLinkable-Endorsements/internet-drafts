module

public import MoleSpec.Credential.Reduction
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Tactic.SuppCases

/-!
# Many Moderators, some of them corrupted

A deployment has many Moderators, each with its own key, and an adversary may corrupt some of
them and take their keys (`MoleSpec.CorruptQuery.moderator`). The security statements of the
Credential layer are proved for one Moderator. This module lifts them: it puts `n` independent
copies of a one-Moderator game side by side, adds a query that reveals a copy's key and marks it
corrupted, and shows that winning at a Moderator that is not corrupted is no easier than winning
one of the copies alone.

## Main definitions

* `MoleSpec.Credential.MultiQuery`, `MoleSpec.Credential.multiGame`: `n` copies of a game with
  corruption. The adversary names a copy at the end and wins if that copy is not corrupted and
  its `Finalize` accepts.
* `MoleSpec.Credential.multiReduction`: the reduction that plants a single copy at position `m`
  and plays the other `n - 1` copies itself.

## Main results

* `MoleSpec.Credential.eval_run_multiGame_le`: the adversary wins the `n`-copy game with
  probability at most the sum, over the positions `m`, of the probability that the reduction
  for `m` wins the single game.
* `MoleSpec.Credential.isQueryBounded_multiReduction`: the reduction makes at most as many
  queries as the adversary.
* `MoleSpec.Credential.forall_mem_support_law_multiGame`: an invariant of the single game holds
  at every copy.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability

variable {Query : Type} {spec : Query → Type} {σ Pub Out K : Type}

/-- The queries of `n` copies of a game with queries `Query`: a query to the copy `m`, or the
corruption of the copy `m`. -/
inductive MultiQuery (n : ℕ) (Query : Type) where
  /-- Send the query `q` to the copy `m`. -/
  | inst (m : Fin n) (q : Query)
  /-- Corrupt the copy `m` and receive its key. -/
  | corrupt (m : Fin n)

/-- The answer to a query of the `n`-copy game: the copy's answer, or the copy's key. -/
abbrev MultiQuery.Reply {n : ℕ} (spec : Query → Type) (K : Type) : MultiQuery n Query → Type
  | .inst _ q => spec q
  | .corrupt _ => K

/-- The state of the `n`-copy game: the state of each copy, and the copies corrupted so far. -/
structure MultiState (n : ℕ) (σ : Type) where
  /-- The state of each copy. -/
  inst : Fin n → σ
  /-- The corrupted copies. -/
  corrupted : Finset (Fin n)

/-- **Many copies with corruption.** Run `n` independent copies of the game `G`. The adversary
receives every copy's public input, may query any copy, and may corrupt a copy, which reveals
`key` of its state. It names a copy with its output, and wins when it never corrupted that copy
and `G` accepts the output there. -/
def multiGame (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K) :
    OracleGame (MultiQuery.Reply (n := n) spec K) (MultiState n σ) (Fin n → Pub) (Fin n × Out)
    where
  init := OracleComp.pi (fun _ : Fin n => G.init) >>= fun f =>
    pure (fun m => (f m).1, ⟨fun m => (f m).2, ∅⟩)
  oracle
    | .inst m q => fun st => G.oracle q (st.inst m) >>= fun z =>
        pure (z.1, { st with inst := Function.update st.inst m z.2 })
    | .corrupt m => fun st =>
        pure (key (st.inst m), { st with corrupted := insert m st.corrupted })
  finish out st := decide (out.1 ∉ st.corrupted) && G.finish out.2 (st.inst out.1)

/-- The reduction from the `n`-copy game to the single game that plants the single game at
position `m`. It runs `n` copies of its own, of which it never uses the one at position `m`
except to answer a corruption of `m`; it forwards queries to the copy `m` to the game it is
given, and answers every other query from its own copies. -/
def multiReduction (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K) (m : Fin n) :
    Reduction (MultiQuery.Reply (n := n) spec K) spec (Fin n → σ) (Fin n → Pub) Pub
      (Fin n × Out) Out where
  init pub := OracleComp.pi (fun _ : Fin n => G.init) >>= fun f =>
    pure (Function.update (fun i => (f i).1) m pub, fun i => (f i).2)
  handler
    | .inst m' q => fun arr =>
      if m' = m then ProbOracleComp.query q >>= fun a => pure (a, arr)
      else ProbOracleComp.sample (G.oracle q (arr m')) >>= fun z =>
        pure (z.1, Function.update arr m' z.2)
    | .corrupt m' => fun arr => pure (key (arr m'), arr)
  out o _ := o.2

/-! ### Planting one copy

The proof of `eval_run_multiGame_le` fixes a position `m` and passes from the `n`-copy game to
the game of the reduction for `m` through two games over one state. -/

/-- The state of the games between the `n`-copy game and the game of the reduction for one
position: the state of the `n`-copy game, and a spare state for the planted position, which
stands for the copy that the reduction runs there and never uses. -/
private structure PlantState (n : ℕ) (σ : Type) where
  /-- The state of each copy. -/
  inst : Fin n → σ
  /-- The corrupted copies. -/
  corrupted : Finset (Fin n)
  /-- The spare state for the planted position. -/
  spare : σ

/-- Forget the spare state. -/
private def PlantState.forget {n : ℕ} (st : PlantState n σ) : MultiState n σ :=
  ⟨st.inst, st.corrupted⟩

/-- The state of the reduction's game for the position `m`: the reduction holds the spare state
at `m`, and the game underneath holds the state of the copy `m`. -/
private def PlantState.split {n : ℕ} (m : Fin n) (st : PlantState n σ) : (Fin n → σ) × σ :=
  (Function.update st.inst m st.spare, st.inst m)

/-- The `n`-copy game with a spare state for the position `m`, sampled with the copies. If
`useSpare` is `false`, the spare is never read. If `useSpare` is `true`, corrupting `m` reveals
the key of the spare instead of the key of the copy `m`, as the reduction for `m` does. -/
private def plantGame (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K) (m : Fin n)
    (useSpare : Bool) :
    OracleGame (MultiQuery.Reply (n := n) spec K) (PlantState n σ) (Fin n → Pub) (Fin n × Out)
    where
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

/-- Without the spare, the game is the `n`-copy game: sampling the copy `m` apart from the
others, and a spare with them, does not change the law. -/
private theorem law_plantGame_false (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K)
    (m : Fin n)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)) :
    ((plantGame n G key m false).law A).map (Prod.map id PlantState.forget) =
      (multiGame n G key).law A := by
  refine OracleGame.law_map_of_represent _ _ PlantState.forget ?_ ?_ A
  · -- Initialization: resampling the coordinate `m` of the tuple of copies changes nothing.
    have hupd := ProbComp.eval_bind_pi_update (fun _ : Fin n => G.init) m
    have hfst (f : Fin n → Pub × σ) (ps : Pub × σ) :
        Function.update (fun i => (f i).1) m ps.1 = fun i => (Function.update f m ps i).1 :=
      funext fun i => (Function.apply_update (fun _ => Prod.fst) f m ps i).symm
    have hsnd (f : Fin n → Pub × σ) (ps : Pub × σ) :
        Function.update (fun i => (f i).2) m ps.2 = fun i => (Function.update f m ps i).2 :=
      funext fun i => (Function.apply_update (fun _ => Prod.snd) f m ps i).symm
    calc (ProbComp.eval (plantGame n G key m false).init).map (Prod.map id PlantState.forget)
        = ((ProbComp.eval G.init).bind fun t =>
            (ProbComp.eval (OracleComp.pi fun _ : Fin n => G.init)).map fun r =>
              Function.update r m t).map fun f =>
                (fun i => (f i).1, (⟨fun i => (f i).2, ∅⟩ : MultiState n σ)) := by
          simp only [plantGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, PMF.map_comp, hfst, hsnd]
          rfl
      _ = ProbComp.eval (multiGame n G key).init := by
          rw [hupd]
          simp only [multiGame, ProbComp.eval_bind, ProbComp.eval_pure]
          rfl
  · rintro (⟨m', q⟩ | m') s
    · simp only [OracleGame.oracleLaw, plantGame, multiGame, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    · simp only [OracleGame.oracleLaw, plantGame, multiGame, ProbComp.eval_pure, PMF.pure_map,
        Bool.false_eq_true, and_false, ↓reduceIte]
      rfl

/-- The two games are identical until the position `m` is corrupted. -/
private theorem identicalUntilBad_plantGame (n : ℕ) (G : OracleGame spec σ Pub Out)
    (key : σ → K) (m : Fin n) :
    ProbOracleComp.IdenticalUntilBad (plantGame n G key m false).oracleLaw
      (plantGame n G key m true).oracleLaw (fun st => m ∈ st.corrupted) := by
  -- No oracle procedure of either game removes a position from the corrupted ones.
  have hmono (b : Bool) (q : MultiQuery n Query) (s : PlantState n σ) (hs : m ∈ s.corrupted) :
      ∀ x ∈ ((plantGame n G key m b).oracleLaw q s).support, m ∈ x.2.corrupted := by
    intro x hx
    rcases q with ⟨m', q⟩ | m'
    · simp only [OracleGame.oracleLaw, plantGame] at hx
      supp_cases hx with ⟨y, -, rfl⟩
      exact hs
    · simp only [OracleGame.oracleLaw, plantGame] at hx
      supp_cases hx
      exact Finset.mem_insert_of_mem hs
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, hmono false, hmono true⟩
  rintro (⟨m', q⟩ | m') s - a s' hs'
  · rfl
  · by_cases hm : m' = m
    · -- Corrupting `m` leads to a bad state in both games.
      have hzero (b : Bool) : (plantGame n G key m b).oracleLaw (.corrupt m') s (a, s') = 0 := by
        refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => hs' ?_
        simp only [OracleGame.oracleLaw, plantGame] at hmem
        supp_cases hmem
        exact Finset.mem_insert.mpr (Or.inl hm.symm)
      rw [hzero, hzero]
    · -- Corrupting another position reveals the same key in both games.
      simp only [OracleGame.oracleLaw, plantGame, hm, false_and, ↓reduceIte]

/-- With the spare, the game is the game of the reduction for `m`. -/
private theorem law_plantGame_true (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K)
    (m : Fin n)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)) :
    ((plantGame n G key m true).law A).map (Prod.map id (PlantState.split m)) =
      ((multiReduction n G key m).game G).law A := by
  refine OracleGame.law_map_of_represent _ _ (PlantState.split m) ?_ ?_ A
  · simp only [plantGame, Reduction.game, multiReduction, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun ps => congrArg _ (funext fun f => congrArg PMF.pure ?_))
    simp only [PlantState.split, Prod.map, id, Function.update_idem, Function.update_self,
      Function.update_eq_self]
  · rintro (⟨m', q⟩ | m') s
    · have hrun (arr : Fin n → σ) :
          ((multiReduction n G key m).handler (.inst m' q)).run arr =
            if m' = m then ProbOracleComp.query q >>= fun a => pure (a, arr)
            else ProbOracleComp.sample (G.oracle q (arr m')) >>= fun z =>
              pure (z.1, Function.update arr m' z.2) := rfl
      simp only [OracleGame.oracleLaw, plantGame, Reduction.game, hrun]
      by_cases hm : m' = m
      · -- A query to the planted copy goes to the game underneath.
        subst hm
        simp only [ite_true, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
          id_eq, PlantState.split, Function.update_idem, Function.update_self]
        rfl
      · -- A query to another copy is answered from the reduction's own copies.
        simp only [hm, ite_false, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, PlantState.split,
          Function.update_of_ne hm, Function.update_of_ne (Ne.symm hm), Function.update_comm hm]
    · have hrun (arr : Fin n → σ) :
          ((multiReduction n G key m).handler (.corrupt m')).run arr =
            (pure (key (arr m'), arr) : ProbOracleComp spec (K × (Fin n → σ))) := rfl
      simp only [OracleGame.oracleLaw, plantGame, Reduction.game, hrun, PlantState.split,
        ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, id_eq, Function.update_apply, and_true]

/-- **Security at every Moderator that is not corrupted.** An adversary wins the `n`-copy game
with probability at most the sum, over the positions `m`, of the probability that the reduction
planting the single game at `m` wins it. -/
theorem eval_run_multiGame_le (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)) :
    ProbComp.eval ((multiGame n G key).run A) true ≤
      ∑ m : Fin n, ProbComp.eval (G.run ((multiReduction n G key m).adv A)) true := by
  -- The adversary names one copy, so it wins at one of the `n` positions.
  have hsum := OracleGame.eval_run_true_le_sum Finset.univ (multiGame n G key)
    (multiGame n G key).finish
    (fun m out st => decide (out.1 = m ∧ m ∉ st.corrupted ∧ G.finish out.2 (st.inst m) = true))
    A fun z _ hz => ⟨z.1.1, Finset.mem_univ _, by simpa [multiGame] using hz⟩
  rw [OracleGame.withFinish_finish] at hsum
  refine hsum.trans (Finset.sum_le_sum fun m _ => ?_)
  -- Fix the position `m`. Winning there is an event of the game with a spare state, on which
  -- `m` is not corrupted, so it is as likely when corrupting `m` reveals the spare's key; and
  -- that game is the game of the reduction for `m`.
  calc ProbComp.eval (((multiGame n G key).withFinish fun out st =>
          decide (out.1 = m ∧ m ∉ st.corrupted ∧ G.finish out.2 (st.inst m) = true)).run A) true
      = ((plantGame n G key m false).law A).toOuterMeasure (Prod.map id PlantState.forget ⁻¹'
          {z | decide (z.1.1 = m ∧ m ∉ z.2.corrupted ∧ G.finish z.1.2 (z.2.inst m) = true) =
            true}) := by
        rw [OracleGame.eval_run_true, OracleGame.law_withFinish,
          ← law_plantGame_false n G key m A, PMF.toOuterMeasure_map_apply]
        rfl
    _ = ((plantGame n G key m true).law A).toOuterMeasure (Prod.map id PlantState.forget ⁻¹'
          {z | decide (z.1.1 = m ∧ m ∉ z.2.corrupted ∧ G.finish z.1.2 (z.2.inst m) = true) =
            true}) :=
        OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad (plantGame n G key m false)
          (plantGame n G key m true) _ rfl (identicalUntilBad_plantGame n G key m) A _
          fun z hz => (of_decide_eq_true hz).2.1
    _ ≤ ((plantGame n G key m true).law A).toOuterMeasure (Prod.map id (PlantState.split m) ⁻¹'
          {z | ((multiReduction n G key m).game G).finish z.1 z.2 = true}) :=
        PMF.toOuterMeasure_mono _ fun z hz => (of_decide_eq_true hz.1).2.2
    _ = ProbComp.eval (G.run ((multiReduction n G key m).adv A)) true := by
        rw [← Reduction.run_game, OracleGame.eval_run_true, ← law_plantGame_true n G key m A,
          PMF.toOuterMeasure_map_apply]

/-- The reduction of `eval_run_multiGame_le` makes at most as many queries as the adversary. -/
theorem isQueryBounded_multiReduction (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K)
    (m : Fin n) {q : ℕ}
    {A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)}
    (hA : ∀ pubs, (A pubs).IsQueryBounded q) (pub : Pub) :
    ((multiReduction n G key m).adv A pub).IsQueryBounded q := by
  have h := (multiReduction n G key m).isQueryBounded_adv (k := 1) (fun q arr => ?_) hA pub
  · rwa [Nat.one_mul] at h
  · rcases q with ⟨m', q⟩ | m'
    · by_cases hm : m' = m
      · simp only [multiReduction, hm, ite_true]
        exact (ProbOracleComp.IsQueryBounded.query q).bind fun a =>
          OracleComp.IsCostBounded.pure _ 0
      · simp only [multiReduction, hm, ite_false]
        exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun z =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · exact OracleComp.IsCostBounded.pure _ 1

/-- An invariant of the single game holds at every copy of the `n`-copy game, on every run. -/
theorem forall_mem_support_law_multiGame (n : ℕ) (G : OracleGame spec σ Pub Out) (key : σ → K)
    (Inv : σ → Prop) (hinit : ∀ ps ∈ (ProbComp.eval G.init).support, Inv ps.2)
    (hstep : ∀ q s, Inv s → ∀ z ∈ (G.oracleLaw q s).support, Inv z.2)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)) :
    ∀ z ∈ ((multiGame n G key).law A).support, ∀ m, Inv (z.2.inst m) := by
  refine OracleGame.forall_mem_support_law (multiGame n G key) (fun st => ∀ m, Inv (st.inst m))
    ?_ ?_ A
  · intro ps hps i
    simp only [multiGame] at hps
    supp_cases hps with ⟨f, hf, rfl⟩
    exact hinit _ ((ProbComp.mem_support_pi_iff _ f).mp hf i)
  · rintro (⟨m', q⟩ | m') s hs z hz i
    · simp only [OracleGame.oracleLaw, multiGame] at hz
      supp_cases hz with ⟨y, hy, rfl⟩
      by_cases hi : i = m'
      · subst hi
        simp only [Function.update_self]
        exact hstep q _ (hs i) y hy
      · simp only [Function.update_of_ne hi]
        exact hs i
    · simp only [OracleGame.oracleLaw, multiGame] at hz
      supp_cases hz
      exact hs i

/-! ### Simultaneous (`∃ m`) winning condition -/

/-- **Many copies with corruption, without naming the winning copy.** Like `multiGame`, but for a
single-copy game `G` with `Unit` output and an adversary returning an arbitrary `β`: the adversary
wins whenever *some* uncorrupted copy `m : Fin n` satisfies `G.finish () (st.inst m) = true` at the
end of the run, even if the adversary cannot tell which copy won (for example in `honestGame`
without calling `reveal`). -/
def multiGameAny {β : Type} (n : ℕ) (G : OracleGame spec σ Pub Unit) (key : σ → K) :
    OracleGame (MultiQuery.Reply (n := n) spec K) (MultiState n σ) (Fin n → Pub) β where
  init := (multiGame n G key).init
  oracle := (multiGame n G key).oracle
  finish _ st := decide (∃ m : Fin n, m ∉ st.corrupted ∧ G.finish () (st.inst m) = true)

/-- The single-copy adversary obtained by planting `G` at position `m` and discarding `A`'s output
in favor of `(m, ())`. -/
def multiReductionAny {β : Type} (n : ℕ) (G : OracleGame spec σ Pub Unit) (key : σ → K)
    (m : Fin n)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) β) :
    Pub → ProbOracleComp spec Unit :=
  (multiReduction n G key m).adv fun pubs => (fun _ => (m, ())) <$> A pubs

/-- **Simultaneous security across all uncorrupted copies.** Winning `multiGameAny` at *any*
uncorrupted copy (without naming it) has probability at most the sum over `m : Fin n` of winning
`G` with `multiReductionAny n G key m A`. -/
theorem eval_run_multiGameAny_le {β : Type} (n : ℕ) (G : OracleGame spec σ Pub Unit)
    (key : σ → K)
    (A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) β) :
    ProbComp.eval ((multiGameAny n G key).run A) true ≤
      ∑ m : Fin n, ProbComp.eval (G.run (multiReductionAny n G key m A)) true := by
  have hsum := OracleGame.eval_run_true_le_sum Finset.univ (multiGameAny (β := β) n G key)
    (multiGameAny (β := β) n G key).finish
    (fun m _ st => decide (m ∉ st.corrupted ∧ G.finish () (st.inst m) = true))
    A fun z _ hz => by
      obtain ⟨m, hm⟩ := of_decide_eq_true hz
      exact ⟨m, Finset.mem_univ _, decide_eq_true hm⟩
  rw [OracleGame.withFinish_finish] at hsum
  refine hsum.trans (Finset.sum_le_sum fun m _ => ?_)
  let Am : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Unit) :=
    fun pubs => (fun _ => (m, ())) <$> A pubs
  have hrun :
      ((multiGameAny (β := β) n G key).withFinish fun _ st =>
        decide (m ∉ st.corrupted ∧ G.finish () (st.inst m) = true)).run A =
      ((multiGame n G key).withFinish fun out st =>
        decide (out.1 = m ∧ m ∉ st.corrupted ∧ G.finish out.2 (st.inst m) = true)).run Am := by
    simp only [OracleGame.run, OracleGame.withFinish, multiGameAny, Am,
      ProbOracleComp.runState_map, StateT.run_map]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    simp
  rw [hrun]
  calc ProbComp.eval (((multiGame n G key).withFinish fun out st =>
          decide (out.1 = m ∧ m ∉ st.corrupted ∧ G.finish out.2 (st.inst m) = true)).run Am) true
      = ((plantGame n G key m false).law Am).toOuterMeasure (Prod.map id PlantState.forget ⁻¹'
          {z | decide (z.1.1 = m ∧ m ∉ z.2.corrupted ∧ G.finish z.1.2 (z.2.inst m) = true) =
            true}) := by
        rw [OracleGame.eval_run_true, OracleGame.law_withFinish,
          ← law_plantGame_false n G key m Am, PMF.toOuterMeasure_map_apply]
        rfl
    _ = ((plantGame n G key m true).law Am).toOuterMeasure (Prod.map id PlantState.forget ⁻¹'
          {z | decide (z.1.1 = m ∧ m ∉ z.2.corrupted ∧ G.finish z.1.2 (z.2.inst m) = true) =
            true}) :=
        OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad (plantGame n G key m false)
          (plantGame n G key m true) _ rfl (identicalUntilBad_plantGame n G key m) Am _
          fun z hz => (of_decide_eq_true hz).2.1
    _ ≤ ((plantGame n G key m true).law Am).toOuterMeasure (Prod.map id (PlantState.split m) ⁻¹'
          {z | ((multiReduction n G key m).game G).finish z.1 z.2 = true}) :=
        PMF.toOuterMeasure_mono _ fun z hz => (of_decide_eq_true hz.1).2.2
    _ = ProbComp.eval (G.run (multiReductionAny n G key m A)) true := by
        change _ = ProbComp.eval (G.run ((multiReduction n G key m).adv Am)) true
        rw [← Reduction.run_game, OracleGame.eval_run_true, ← law_plantGame_true n G key m Am,
          PMF.toOuterMeasure_map_apply]

/-- `multiReductionAny` makes at most as many queries as `A`. -/
theorem isQueryBounded_multiReductionAny {β : Type} (n : ℕ) (G : OracleGame spec σ Pub Unit)
    (key : σ → K) (m : Fin n) {q : ℕ}
    {A : (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) β}
    (hA : ∀ pubs, (A pubs).IsQueryBounded q) (pub : Pub) :
    (multiReductionAny n G key m A pub).IsQueryBounded q :=
  isQueryBounded_multiReduction n G key m
    (fun pubs => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA pubs)) pub

end MoleSpec.Credential
