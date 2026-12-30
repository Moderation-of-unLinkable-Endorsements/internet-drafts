module

public import MoleSpec.Auth.Defs
import CslibFrontier.Probability.PMF.Event

/-!
# Unforgeability of an authenticator

The security of an authenticator is one game. A challenger samples the keys and answers three
kinds of query: issue a tag for a value under a key index, verify a value against a tag, and
corrupt a key index, which reveals its key. The challenger records every value it issues. When
it accepts, under a key that is not corrupted, a value with a tag that it had not issued for
that value under that key, it records a *forgery*, together with the records issued before it.

The game has no final forgery output: a forgery is counted when it is verified. This is the form
a protocol needs, where the two parties verify many values during a run and the first accepted
forgery already breaks the protocol. Tags are part of the record, so the notion is *strong*
unforgeability: a new tag for an old value is a forgery.

Forgeries are of two kinds. Either the exact same tag was issued, under the same key, for a value
of a different role, so that the adversary replayed a tag from one role to another; or it was
not. The first kind is a failure of *role separation* (`roleSepAdv`) and the second is measured
by `ufRoleAdv` (which still runs the adversary in the full multi-role game with `issue` and
`verify` access to all roles under the same key, so it excludes only exact-tag cross-role replays
and is stronger than single-role-oracle unforgeability). A third question, *binding*, is whether
a tag issued for one value of a role is accepted for another value of that role. The three are
measured on the same run of the same game, so the split of the unforgeability advantage is a
union bound and needs no reduction. Finally, `eufAdv` measures *existential* unforgeability on
the same game: a forgery on a value that was never issued under that key with *any* tag.

## Main definitions

* `MoleSpec.Auth.Query`, `MoleSpec.Auth.State`, `MoleSpec.Auth.game`: the queries, the
  challenger's state, and the game.
* `MoleSpec.Auth.exp`, `MoleSpec.Auth.law`: the experiment that runs an adversary and decides
  the outcome by a predicate of the final state, and the law of the final state.
* `MoleSpec.AuthScheme.ufAdv`: the probability of a strong (pair-fresh) forgery.
* `MoleSpec.AuthScheme.eufAdv`: the probability of an existential (value-fresh) forgery.
* `MoleSpec.AuthScheme.ufRoleAdv`, `MoleSpec.AuthScheme.roleSepAdv`,
  `MoleSpec.AuthScheme.bindAdv`: the probabilities of a forgery within a role, of a forgery
  across roles, and of a forgery that breaks binding.

## Main results

* `MoleSpec.Auth.pr_exp_mono`, `MoleSpec.Auth.pr_exp_eq_zero`, `MoleSpec.Auth.pr_exp_eq_one`:
  outcomes of the game are compared, excluded or forced by looking at the reachable final states.
* `MoleSpec.Auth.law_invariant`: a property that initialization establishes and every query
  preserves holds of every reachable final state.
* `MoleSpec.AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv`: unforgeability is unforgeability
  within a role together with role separation.
* `MoleSpec.AuthScheme.ufRoleAdv_le_ufAdv`, `MoleSpec.AuthScheme.roleSepAdv_le_ufAdv`,
  `MoleSpec.AuthScheme.bindAdv_le_ufAdv`, `MoleSpec.AuthScheme.eufAdv_le_ufAdv`: each is implied
  by strong unforgeability.
-/

@[expose] public section

namespace MoleSpec

open Cslib Cslib.Crypto Cslib.Probability

namespace Auth

variable {I K P V T β : Type}

/-! ### Queries and state -/

/-- The queries of the unforgeability game. -/
inductive Query (I V T : Type) where
  /-- Issue a tag for the value `v` under the key of index `i`. -/
  | issue (i : I) (v : V)
  /-- Verify the value `v` against the tag `t` under the key of index `i`. -/
  | verify (i : I) (v : V) (t : T)
  /-- Corrupt the index `i`: reveal its key. -/
  | corrupt (i : I)

/-- The answer to a query: a tag, a verdict, or a key. -/
@[reducible] def Query.Resp (K : Type) : Query I V T → Type
  | .issue _ _ => T
  | .verify _ _ _ => Bool
  | .corrupt _ => K

/-- The interface of the unforgeability game: the answer type of each query. -/
abbrev Spec (I K V T : Type) : Query I V T → Type := Query.Resp K

/-- A forgery: a record that was accepted without having been issued, and the records that had
been issued when it was accepted. -/
structure Forgery (I V T : Type) where
  /-- The accepted key index, value and tag. -/
  record : Issued I V T
  /-- The records issued before the forgery was accepted. -/
  before : List (Issued I V T)

/-- Whether a forgery is on a value that was never issued before under the same key, ignoring the
tag (existential freshness). -/
def Forgery.newValue [DecidableEq I] [DecidableEq V] (f : Forgery I V T) : Bool :=
  !f.before.any fun y => decide (y.key = f.record.key) && decide (y.value = f.record.value)

/-- The challenger's state in the unforgeability game. -/
structure State (I K V T : Type) where
  /-- The key of every index. -/
  keys : I → K
  /-- The records of the values issued so far, oldest first. -/
  log : List (Issued I V T) := []
  /-- The corrupted indices. -/
  corrupted : List I := []
  /-- The forgeries accepted so far, oldest first. -/
  forgeries : List (Forgery I V T) := []

namespace State

/-- The state at the start of the game. -/
def init (keys : I → K) : State I K V T := { keys := keys }

/-- The initial state stores the sampled keys. -/
@[simp] theorem keys_init (keys : I → K) : (init keys : State I K V T).keys = keys := rfl

/-- The initial state has an empty issuance log. -/
@[simp] theorem log_init (keys : I → K) : (init keys : State I K V T).log = [] := rfl

/-- The initial state has no corrupted key indices. -/
@[simp] theorem corrupted_init (keys : I → K) : (init keys : State I K V T).corrupted = [] := rfl

/-- The initial state has no recorded forgeries. -/
@[simp] theorem forgeries_init (keys : I → K) : (init keys : State I K V T).forgeries = [] := rfl

/-- Whether a forgery has been accepted. -/
def forged (a : State I K V T) : Bool := !a.forgeries.isEmpty

/-- Whether an existential (value-fresh) forgery has been accepted. -/
def eufForged [DecidableEq I] [DecidableEq V] (a : State I K V T) : Bool :=
  a.forgeries.any Forgery.newValue

/-- No forgery has been accepted in the initial state. -/
@[simp] theorem forged_init (keys : I → K) : (init keys : State I K V T).forged = false := rfl

/-- No existential forgery has been accepted in the initial state. -/
@[simp] theorem eufForged_init [DecidableEq I] [DecidableEq V] (keys : I → K) :
    (init keys : State I K V T).eufForged = false := rfl

/-- `forged` is `false` exactly when the list of recorded forgeries is empty. -/
theorem forged_eq_false_iff {a : State I K V T} : a.forged = false ↔ a.forgeries = [] := by
  simp [forged]

/-- `eufForged` is `false` exactly when every recorded forgery reuses a value that had already been
issued under the same key index. -/
theorem eufForged_eq_false_iff [DecidableEq I] [DecidableEq V] {a : State I K V T} :
    a.eufForged = false ↔
      ∀ f ∈ a.forgeries, ∃ y ∈ f.before, y.key = f.record.key ∧ y.value = f.record.value := by
  simp [eufForged, Forgery.newValue]

/-- Record an issued value. -/
def issued (a : State I K V T) (x : Issued I V T) : State I K V T :=
  { a with log := a.log ++ [x] }

/-- Recording an issued value leaves the keys unchanged. -/
@[simp] theorem keys_issued (a : State I K V T) (x : Issued I V T) :
    (a.issued x).keys = a.keys := rfl

/-- Recording an issued value appends it to the issuance log. -/
@[simp] theorem log_issued (a : State I K V T) (x : Issued I V T) :
    (a.issued x).log = a.log ++ [x] := rfl

/-- Recording an issued value leaves the corrupted indices unchanged. -/
@[simp] theorem corrupted_issued (a : State I K V T) (x : Issued I V T) :
    (a.issued x).corrupted = a.corrupted := rfl

/-- Recording an issued value leaves the recorded forgeries unchanged. -/
@[simp] theorem forgeries_issued (a : State I K V T) (x : Issued I V T) :
    (a.issued x).forgeries = a.forgeries := rfl

/-- Recording an issued value leaves `forged` unchanged. -/
@[simp] theorem forged_issued (a : State I K V T) (x : Issued I V T) :
    (a.issued x).forged = a.forged := rfl

/-- Recording an issued value leaves `eufForged` unchanged. -/
@[simp] theorem eufForged_issued [DecidableEq I] [DecidableEq V] (a : State I K V T)
    (x : Issued I V T) : (a.issued x).eufForged = a.eufForged := rfl

/-- Record a corruption. -/
def corrupt (a : State I K V T) (i : I) : State I K V T :=
  { a with corrupted := i :: a.corrupted }

/-- Recording a corruption leaves the keys unchanged. -/
@[simp] theorem keys_corrupt (a : State I K V T) (i : I) : (a.corrupt i).keys = a.keys := rfl

/-- Recording a corruption leaves the issuance log unchanged. -/
@[simp] theorem log_corrupt (a : State I K V T) (i : I) : (a.corrupt i).log = a.log := rfl

/-- Recording a corruption prepends the index to `corrupted`. -/
@[simp] theorem corrupted_corrupt (a : State I K V T) (i : I) :
    (a.corrupt i).corrupted = i :: a.corrupted := rfl

/-- Recording a corruption leaves the recorded forgeries unchanged. -/
@[simp] theorem forgeries_corrupt (a : State I K V T) (i : I) :
    (a.corrupt i).forgeries = a.forgeries := rfl

/-- Recording a corruption leaves `forged` unchanged. -/
@[simp] theorem forged_corrupt (a : State I K V T) (i : I) :
    (a.corrupt i).forged = a.forged := rfl

/-- Recording a corruption leaves `eufForged` unchanged. -/
@[simp] theorem eufForged_corrupt [DecidableEq I] [DecidableEq V] (a : State I K V T) (i : I) :
    (a.corrupt i).eufForged = a.eufForged := rfl

variable [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- Whether accepting the record `x` now would be a forgery: its key is not corrupted and the
record was not issued. -/
def Fresh (a : State I K V T) (x : Issued I V T) : Prop := x.key ∉ a.corrupted ∧ x ∉ a.log

instance (a : State I K V T) (x : Issued I V T) : Decidable (a.Fresh x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Record the verdict `ok` of verifying the record `x`: an accepted fresh record is a
forgery. -/
def verified (a : State I K V T) (x : Issued I V T) (ok : Bool) : State I K V T :=
  if ok = true ∧ a.Fresh x then { a with forgeries := a.forgeries ++ [⟨x, a.log⟩] } else a

/-- Recording a verification verdict leaves the keys unchanged. -/
@[simp] theorem keys_verified (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).keys = a.keys := by
  unfold verified; split_ifs <;> rfl

/-- Recording a verification verdict leaves the issuance log unchanged. -/
@[simp] theorem log_verified (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).log = a.log := by
  unfold verified; split_ifs <;> rfl

/-- Recording a verification verdict leaves the corrupted indices unchanged. -/
@[simp] theorem corrupted_verified (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).corrupted = a.corrupted := by
  unfold verified; split_ifs <;> rfl

/-- A rejected verification leaves the state unchanged. -/
@[simp] theorem verified_false (a : State I K V T) (x : Issued I V T) :
    a.verified x false = a := by
  simp [verified]

/-- Verifying a record that is not fresh records nothing. -/
theorem verified_of_not_fresh {a : State I K V T} {x : Issued I V T} (h : ¬a.Fresh x)
    (ok : Bool) : a.verified x ok = a := by
  simp [verified, h]

/-- Accepting a fresh record records a forgery. -/
theorem forgeries_verified_of_fresh {a : State I K V T} {x : Issued I V T} (h : a.Fresh x) :
    (a.verified x true).forgeries = a.forgeries ++ [⟨x, a.log⟩] := by
  simp [verified, h]

/-- A forgery, once accepted, stays. -/
theorem forged_verified_of_forged {a : State I K V T} (h : a.forged = true)
    (x : Issued I V T) (ok : Bool) : (a.verified x ok).forged = true := by
  unfold verified
  split_ifs
  · simp [forged]
  · exact h

/-- **Verification without forgery.** If no forgery has been accepted after a verification,
none had been before, and an accepted record under an uncorrupted key had been issued. -/
theorem of_forged_verified_eq_false {a : State I K V T} {x : Issued I V T} {ok : Bool}
    (h : (a.verified x ok).forged = false) :
    a.forged = false ∧ (ok = true → x.key ∉ a.corrupted → x ∈ a.log) := by
  unfold verified at h
  split_ifs at h with hc
  · simp [forged] at h
  · refine ⟨h, fun hok hkey => ?_⟩
    by_contra hx
    exact hc ⟨hok, hkey, hx⟩

/-- If no forgery has been accepted after a record was accepted under an uncorrupted key, the
record is among the issued ones. -/
theorem mem_log_of_forged_verified_eq_false {a : State I K V T} {x : Issued I V T}
    (h : (a.verified x true).forged = false) (hk : x.key ∉ (a.verified x true).corrupted) :
    x ∈ (a.verified x true).log := by
  rw [log_verified]
  rw [corrupted_verified] at hk
  exact (of_forged_verified_eq_false h).2 rfl hk

/-- **Verification without existential forgery.** If no existential forgery has been accepted
after a verification, none had been before, and an accepted record under an uncorrupted key has a
value that was previously issued under that key (possibly with a different tag). -/
theorem of_eufForged_verified_eq_false {a : State I K V T} {x : Issued I V T} {ok : Bool}
    (h : (a.verified x ok).eufForged = false) :
    a.eufForged = false ∧
      (ok = true → x.key ∉ a.corrupted → ∃ y ∈ a.log, y.key = x.key ∧ y.value = x.value) := by
  unfold verified at h
  split_ifs at h with hc
  · simp only [eufForged, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff] at h
    refine ⟨h.1, fun _ _ => ?_⟩
    have hnew := h.2
    simp only [Forgery.newValue, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hnew
    exact hnew
  · refine ⟨h, fun hok hkey => ?_⟩
    have hx : x ∈ a.log := by
      by_contra hnot
      exact hc ⟨hok, hkey, hnot⟩
    exact ⟨x, hx, rfl, rfl⟩

end State

/-! ### The game -/

section Game

variable [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- Answer an issue query: run the authenticator and record the value with its tag. -/
def issueOracle (S : AuthScheme I K P V T) (i : I) (v : V) :
    StateT (State I K V T) ProbComp T := fun a => do
  let t ← S.issue (a.keys i) a.log i v
  pure (t, a.issued ⟨i, v, t⟩)

/-- Answer a verify query: run the authenticator, and record a forgery if it accepts a fresh
record. -/
def verifyOracle (S : AuthScheme I K P V T) (i : I) (v : V) (t : T) :
    StateT (State I K V T) ProbComp Bool := fun a => do
  let ok ← S.verify (a.keys i) a.log i v t
  pure (ok, a.verified ⟨i, v, t⟩ ok)

/-- Answer a corrupt query: reveal the key and record the corruption. -/
def corruptOracle (i : I) : StateT (State I K V T) ProbComp K := fun a =>
  pure (a.keys i, a.corrupt i)

/-- The oracle procedures of the unforgeability game. -/
def oracle (S : AuthScheme I K P V T) :
    (q : Query I V T) → StateT (State I K V T) ProbComp (q.Resp K)
  | .issue i v => issueOracle S i v
  | .verify i v t => verifyOracle S i v t
  | .corrupt i => corruptOracle i

/-- The unforgeability game of the authenticator `S`, with the outcome decided by the predicate
`win` of the adversary's output and the final state. The adversary's input is the public
parameters. -/
def game (S : AuthScheme I K P V T) (win : β → State I K V T → Bool) :
    OracleGame (Spec I K V T) (State I K V T) P β where
  init := (fun pk => (pk.1, State.init pk.2)) <$> S.keyGen
  oracle := oracle S
  finish := win

/-- An adversary against an authenticator: a program that receives the public parameters and
queries the challenger. -/
abbrev Adversary (I K P V T β : Type) : Type := P → ProbOracleComp (Spec I K V T) β

/-- Run the adversary `A` against the game of `S` and decide the outcome by `win`. -/
def exp (S : AuthScheme I K P V T) (win : β → State I K V T → Bool)
    (A : Adversary I K P V T β) : Experiment :=
  (game S win).run A

/-- The joint law of the adversary's output and the challenger's final state. It does not depend
on how the outcome is decided. -/
noncomputable def law (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    PMF (β × State I K V T) :=
  (game S fun _ _ => false).law A

/-- The transition law of a query. -/
noncomputable def step (S : AuthScheme I K P V T) (q : Query I V T) :
    StateT (State I K V T) PMF (q.Resp K) :=
  fun a => ProbComp.eval (oracle S q a)

/-- Unfold `law` as sampling keys from `S.keyGen` and running `A` against `step S`. -/
theorem law_eq (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    law S A = (ProbComp.eval S.keyGen).bind fun pk =>
      ProbOracleComp.runWith (step S) (A pk.1) (State.init pk.2) := by
  simp only [law, OracleGame.law, game, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- A final state is reachable when some keys and some run of the adversary lead to it. -/
theorem mem_support_law {S : AuthScheme I K P V T} {A : Adversary I K P V T β}
    {z : β × State I K V T} :
    z ∈ (law S A).support ↔ ∃ pk ∈ (ProbComp.eval S.keyGen).support,
      z ∈ (ProbOracleComp.runWith (step S) (A pk.1) (State.init pk.2)).support := by
  rw [law_eq, PMF.mem_support_bind_iff]

/-! ### Outcomes and reachable states -/

/-- The probability of an outcome is the probability of the final states that produce it. -/
theorem pr_exp (S : AuthScheme I K P V T) (win : β → State I K V T → Bool)
    (A : Adversary I K P V T β) :
    Pr[exp S win A] = Pr[law S A, {z | win z.1 z.2 = true}] := by
  unfold exp
  rw [OracleGame.eval_run_true]
  rfl

/-- If on every reachable final state one outcome implies another, the first is at most as
likely as the second. -/
theorem pr_exp_mono {S : AuthScheme I K P V T} {win win' : β → State I K V T → Bool}
    {A : Adversary I K P V T β}
    (h : ∀ z ∈ (law S A).support, win z.1 z.2 = true → win' z.1 z.2 = true) :
    Pr[exp S win A] ≤ Pr[exp S win' A] := by
  rw [pr_exp, pr_exp]
  exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun z hz => h z hz.2 hz.1)

/-- If on every reachable final state an outcome implies one of two others, it is at most as
likely as the two together. -/
theorem pr_exp_le_add {S : AuthScheme I K P V T} {win win₁ win₂ : β → State I K V T → Bool}
    {A : Adversary I K P V T β}
    (h : ∀ z ∈ (law S A).support, win z.1 z.2 = true →
      win₁ z.1 z.2 = true ∨ win₂ z.1 z.2 = true) :
    Pr[exp S win A] ≤ Pr[exp S win₁ A] + Pr[exp S win₂ A] := by
  rw [pr_exp, pr_exp, pr_exp,
    ← ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
      (Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨Probability.PMF.toOuterMeasure_ne_top _ _, Probability.PMF.toOuterMeasure_ne_top _ _⟩) ?_
  refine le_trans (PMF.toOuterMeasure_mono _ (t := {z : β × State I K V T | win₁ z.1 z.2 = true} ∪
    {z | win₂ z.1 z.2 = true}) fun z hz => h z hz.2 hz.1) ?_
  exact MeasureTheory.measure_union_le _ _

/-- An outcome that no reachable final state produces has probability zero. -/
theorem pr_exp_eq_zero {S : AuthScheme I K P V T} {win : β → State I K V T → Bool}
    {A : Adversary I K P V T β}
    (h : ∀ z ∈ (law S A).support, win z.1 z.2 = false) : Pr[exp S win A] = 0 := by
  rw [pr_exp, (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  have hw' : win z.1 z.2 = true := hw
  rw [h z hz] at hw'
  exact Bool.false_ne_true hw'

/-- An outcome that every reachable final state produces has probability one. -/
theorem pr_exp_eq_one {S : AuthScheme I K P V T} {win : β → State I K V T → Bool}
    {A : Adversary I K P V T β}
    (h : ∀ z ∈ (law S A).support, win z.1 z.2 = true) : Pr[exp S win A] = 1 := by
  rw [pr_exp, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun z hz => h z hz,
    ENNReal.toReal_one]

/-! ### One query -/

/-- In the state `a`, issuing the value of the record `x` under its key can return its tag. -/
def Issues (S : AuthScheme I K P V T) (a : State I K V T) (x : Issued I V T) : Prop :=
  x.tag ∈ (ProbComp.eval (S.issue (a.keys x.key) a.log x.key x.value)).support

/-- In the state `a`, verifying the record `x` can return the verdict `ok`. -/
def Verdict (S : AuthScheme I K P V T) (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    Prop :=
  ok ∈ (ProbComp.eval (S.verify (a.keys x.key) a.log x.key x.value x.tag)).support

/-- The possible outcomes of an issue query. -/
theorem mem_support_step_issue {S : AuthScheme I K P V T} {i : I} {v : V}
    {a : State I K V T} {z : T × State I K V T} :
    z ∈ (step S (.issue i v) a).support ↔
      Issues S a ⟨i, v, z.1⟩ ∧ z.2 = a.issued ⟨i, v, z.1⟩ := by
  obtain ⟨t, a'⟩ := z
  simp only [step, oracle, issueOracle, Issues, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨fun ⟨t', ht', h₁, h₂⟩ => h₁ ▸ ⟨ht', h₂⟩, fun ⟨ht, h⟩ => ⟨t, ht, rfl, h⟩⟩

/-- The possible outcomes of a verify query. -/
theorem mem_support_step_verify {S : AuthScheme I K P V T} {i : I} {v : V} {t : T}
    {a : State I K V T} {z : Bool × State I K V T} :
    z ∈ (step S (.verify i v t) a).support ↔
      Verdict S a ⟨i, v, t⟩ z.1 ∧ z.2 = a.verified ⟨i, v, t⟩ z.1 := by
  obtain ⟨ok, a'⟩ := z
  simp only [step, oracle, verifyOracle, Verdict, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq]
  exact ⟨fun ⟨ok', hok', h₁, h₂⟩ => h₁ ▸ ⟨hok', h₂⟩, fun ⟨hok, h⟩ => ⟨ok, hok, rfl, h⟩⟩

/-- The outcome of a corrupt query. -/
theorem mem_support_step_corrupt {S : AuthScheme I K P V T} {i : I}
    {a : State I K V T} {z : K × State I K V T} :
    z ∈ (step S (.corrupt i) a).support ↔ z = (a.keys i, a.corrupt i) := by
  simp only [step, oracle, corruptOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff]

/-- **Invariants.** A property of the challenger's state that holds initially and that every
query preserves holds of every reachable final state. -/
theorem law_invariant {S : AuthScheme I K P V T} (inv : State I K V T → Prop)
    (hinit : ∀ keys, inv (State.init keys))
    (hstep : ∀ (q : Query I V T) a, inv a → ∀ z ∈ (step S q a).support, inv z.2)
    (A : Adversary I K P V T β) : ∀ z ∈ (law S A).support, inv z.2 := by
  intro z hz
  obtain ⟨pk, -, hrun⟩ := mem_support_law.mp hz
  exact ProbOracleComp.runWith_invariant (step S) inv
    (fun q a ha r a' h => hstep q a ha (r, a') h) (A pk.1) _ (hinit pk.2) z.1 z.2 hrun

/-- The forgeries only grow: a query keeps every forgery accepted so far. -/
theorem forged_step {S : AuthScheme I K P V T} {q : Query I V T} {a : State I K V T}
    (h : a.forged = true) : ∀ z ∈ (step S q a).support, z.2.forged = true := by
  intro z hz
  cases q with
  | issue i v => rw [(mem_support_step_issue.mp hz).2]; exact h
  | verify i v t =>
    rw [(mem_support_step_verify.mp hz).2]
    exact State.forged_verified_of_forged h _ _
  | corrupt i => rw [mem_support_step_corrupt.mp hz]; exact h

end Game

end Auth

/-! ### Advantages -/

namespace AuthScheme

open Auth

variable {I K P V T β : Type} [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- The unforgeability experiment: the adversary wins when the challenger accepts a forgery. -/
def ufExp (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : Experiment :=
  exp S (fun _ a => a.forged) A

/-- **Unforgeability (strong).** The probability that the challenger accepts, under a key that is
not corrupted, a value with a tag that it did not issue for that value under that key. -/
noncomputable def ufAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : ℝ :=
  Pr[S.ufExp A]

/-- The existential unforgeability experiment: the adversary wins when the challenger accepts,
under an uncorrupted key, a value that was never issued under that key with any tag. -/
def eufExp (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : Experiment :=
  exp S (fun _ a => a.eufForged) A

/-- **Existential unforgeability.** The probability that the challenger accepts, under a key that
is not corrupted, a value that was never issued under that key with any tag. A new tag on an
already-issued value does not count. -/
noncomputable def eufAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : ℝ :=
  Pr[S.eufExp A]

end AuthScheme

namespace Auth

variable {I V T : Type} [DecidableEq I] [DecidableEq T]

/-- Whether the tag of a forgery was issued before, under the same key, for a value that
stands in the relation `rel` to the forged value. -/
def Forgery.reuses (f : Forgery I V T) (rel : V → V → Bool) : Bool :=
  f.before.any fun y =>
    decide (y.key = f.record.key) && decide (y.tag = f.record.tag) && rel y.value f.record.value

/-- A forgery crosses roles when its tag was issued, under the same key, for a value of a
different role. -/
def Forgery.crossesRoles (role : V → AuthRole) (f : Forgery I V T) : Bool :=
  f.reuses fun v w => decide (role v ≠ role w)

/-- A forgery rebinds a tag when its tag was issued, under the same key, for another value of
the same role. -/
def Forgery.rebinds (role : V → AuthRole) (f : Forgery I V T) : Bool :=
  f.reuses fun v w => decide (role v = role w)

end Auth

namespace AuthScheme

open Auth

variable {I K P V T β : Type} [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- **Role separation.** The probability that the challenger accepts a forgery whose tag it had
issued, under the same key, for a value of a different role. -/
noncomputable def roleSepAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any (Forgery.crossesRoles role)) A]

/-- **Unforgeability excluding exact-tag cross-role replays.** The probability that the
challenger accepts a forgery whose exact tag it had not previously issued, under the same key,
for a value of a different role. The adversary `A` still queries `issue` and `verify` on *all*
roles under the same key; `ufRoleAdv` excludes only exact-tag replays from another role (so, for
example, mauling a tag issued for another role or exploiting a key leak from another role's
`issue` oracle still counts) and is therefore stronger than single-role-oracle unforgeability. -/
noncomputable def ufRoleAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any fun f => !Forgery.crossesRoles role f) A]

/-- **Binding.** The probability that the challenger accepts a forgery whose tag it had issued,
under the same key, for another value of the same role: the tag did not bind its value. -/
noncomputable def bindAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any (Forgery.rebinds role)) A]

/-- **Unforgeability splits by role.** A forgery either reuses a tag of a different role or
does not, so the unforgeability advantage is at most the advantage within a role plus the
role-separation advantage, of the same adversary in the same game. -/
theorem ufAdv_le_ufRoleAdv_add_roleSepAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.ufAdv A ≤ S.ufRoleAdv role A + S.roleSepAdv role A := by
  refine pr_exp_le_add fun z _ hz => ?_
  obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil
    (l := z.2.forgeries) (by simpa [State.forged] using hz)
  cases hf : Forgery.crossesRoles role f
  · exact Or.inl (by simp [hfs, hf])
  · exact Or.inr (by simp [hfs, hf])

/-- A forgery within a role is a forgery. -/
theorem ufRoleAdv_le_ufAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.ufRoleAdv role A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A forgery across roles is a forgery. -/
theorem roleSepAdv_le_ufAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.roleSepAdv role A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A forgery that rebinds a tag is a forgery. -/
theorem bindAdv_le_ufAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.bindAdv role A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- An existential forgery is a strong forgery. -/
theorem eufAdv_le_ufAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    S.eufAdv A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- An advantage is a probability. -/
theorem ufAdv_nonneg (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : 0 ≤ S.ufAdv A :=
  ENNReal.toReal_nonneg

end AuthScheme

/-! ### Tag collisions and the three-way forgery split -/

namespace Auth

section Collisions

variable {I K V T : Type} [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- Whether two recorded `issue` queries on distinct `(key, value)` pairs produced the same tag.
This inspects every record in `a.log`, including records issued under corrupted key indices after
`Query.corrupt` reveals the real secret key `K`, so collision freedom is a **known-key** property
(see `AuthScheme.collAdv`). -/
def State.collided (a : State I K V T) : Bool :=
  a.log.any fun x => a.log.any fun y =>
    decide (x.tag = y.tag ∧ (x.key ≠ y.key ∨ x.value ≠ y.value))

/-- No tag collision has occurred in the initial state. -/
@[simp] theorem State.collided_init (keys : I → K) :
    (State.init keys : State I K V T).collided = false := rfl

/-- Recording a corruption leaves `collided` unchanged. -/
@[simp] theorem State.collided_corrupt (a : State I K V T) (i : I) :
    (a.corrupt i).collided = a.collided := rfl

/-- Recording a verification verdict leaves `collided` unchanged. -/
@[simp] theorem State.collided_verified (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).collided = a.collided := by
  simp [State.collided]

/-- `collided` is `true` iff two issued records share a tag with distinct keys or values. -/
theorem State.collided_eq_true_iff {a : State I K V T} :
    a.collided = true ↔
      ∃ x ∈ a.log, ∃ y ∈ a.log, x.tag = y.tag ∧ (x.key ≠ y.key ∨ x.value ≠ y.value) := by
  simp [State.collided]

/-- `collided` is `false` iff equal tags in `a.log` come from equal `(key, value)` pairs. -/
theorem State.collided_eq_false_iff {a : State I K V T} :
    a.collided = false ↔
      ∀ x ∈ a.log, ∀ y ∈ a.log, x.tag = y.tag → x.key = y.key ∧ x.value = y.value := by
  rw [← Bool.not_eq_true, State.collided_eq_true_iff]
  push Not
  rfl

/-- When no collision has occurred, two issued records with the same tag share key and value. -/
theorem State.eq_of_collided_eq_false {a : State I K V T} (h : a.collided = false)
    {x y : Issued I V T} (hx : x ∈ a.log) (hy : y ∈ a.log) (ht : x.tag = y.tag) :
    x.key = y.key ∧ x.value = y.value :=
  State.collided_eq_false_iff.mp h x hx y hy ht

/-- Issuing a record whose tag does not appear in `a.log` preserves collision-freedom. -/
theorem State.collided_issued_eq_false {a : State I K V T} {x : Issued I V T}
    (h : a.collided = false) (hfresh : ∀ y ∈ a.log, y.tag ≠ x.tag) :
    (a.issued x).collided = false := by
  rw [State.collided_eq_false_iff] at h ⊢
  intro u hu v hv ht
  simp only [State.log_issued, List.mem_append, List.mem_singleton] at hu hv
  rcases hu with hu | rfl <;> rcases hv with hv | rfl
  · exact h u hu v hv ht
  · exact absurd ht (hfresh u hu)
  · exact absurd ht.symm (hfresh v hv)
  · exact ⟨rfl, rfl⟩

/-- Collision-freedom after issuing a record implies collision-freedom before it. -/
theorem State.collided_of_collided_issued_eq_false {a : State I K V T} {x : Issued I V T}
    (h : (a.issued x).collided = false) : a.collided = false := by
  rw [State.collided_eq_false_iff] at h ⊢
  intro u hu v hv ht
  exact h u (by simp [hu]) v (by simp [hv]) ht

end Collisions

section Split

variable {I V T : Type} [DecidableEq T]

/-- A forgery is globally fresh when its tag was never previously issued under any key index or
value. -/
def Forgery.isFresh (f : Forgery I V T) : Bool :=
  !f.before.any fun y => decide (y.tag = f.record.tag)

/-- A forgery is fresh for its key when its tag was never previously issued under `f.record.key`
(even if it was issued under a different key index). -/
def Forgery.isFreshForKey [DecidableEq I] (f : Forgery I V T) : Bool :=
  !f.before.any fun y => decide (y.key = f.record.key) && decide (y.tag = f.record.tag)

/-- Whether the tag of a forgery was previously issued, under *any* key index, for a value
standing in relation `rel` to the forged value. -/
def Forgery.reusesAny (f : Forgery I V T) (rel : V → V → Bool) : Bool :=
  f.before.any fun y => decide (y.tag = f.record.tag) && rel y.value f.record.value

/-- A forgery crosses roles (possibly across key indices) when its tag was previously issued, under
some key index, for a value of a different role. -/
def Forgery.crossesRolesAny {ρ : Type} [DecidableEq ρ] (role : V → ρ) (f : Forgery I V T) : Bool :=
  f.reusesAny fun v w => decide (role v ≠ role w)

/-- A forgery rebinds a tag (possibly across key indices) when its tag was previously issued, under
some key index, for a value of the same role. Because a recorded forgery satisfies
`f.record ∉ f.before`, the earlier record differs in its key index or in its value. -/
def Forgery.rebindsAny {ρ : Type} [DecidableEq ρ] (role : V → ρ) (f : Forgery I V T) : Bool :=
  f.reusesAny fun v w => decide (role v = role w)

/-- Every forgery either uses a never-issued tag, reuses a tag from a different role (under some
key index), or reuses a tag from the same role (under another value or another key index). -/
theorem Forgery.split_cases {ρ : Type} [DecidableEq ρ] (role : V → ρ) (f : Forgery I V T) :
    f.isFresh = true ∨ f.crossesRolesAny role = true ∨ f.rebindsAny role = true := by
  by_cases h : ∃ y ∈ f.before, y.tag = f.record.tag
  · obtain ⟨y, hy, ht⟩ := h
    by_cases hr : role y.value = role f.record.value
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨y, hy, by simp [ht, hr]⟩))
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨y, hy, by simp [ht, hr]⟩))
  · exact Or.inl (by simpa [Forgery.isFresh] using h)

/-- Same-key three-way classification of a forgery: never issued under `f.record.key`, reused from
another role under the same key, or reused from the same role under the same key. -/
theorem Forgery.split_cases_sameKey [DecidableEq I] (role : V → AuthRole) (f : Forgery I V T) :
    f.isFreshForKey = true ∨ f.crossesRoles role = true ∨ f.rebinds role = true := by
  by_cases h : ∃ y ∈ f.before, y.key = f.record.key ∧ y.tag = f.record.tag
  · obtain ⟨y, hy, hk, ht⟩ := h
    by_cases hr : role y.value = role f.record.value
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨y, hy, by simp [hk, ht, hr]⟩))
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨y, hy, by simp [hk, ht, hr]⟩))
  · exact Or.inl (by simpa [Forgery.isFreshForKey] using h)

/-- A `rebindsAny` forgery whose record is absent from `f.before` witnesses a prior record with the
same tag and role that differs in either key index or value. -/
theorem Forgery.exists_ne_of_rebindsAny {ρ : Type} [DecidableEq ρ] {role : V → ρ}
    {f : Forgery I V T} (hfresh : f.record ∉ f.before) (h : f.rebindsAny role = true) :
    ∃ y ∈ f.before, y.tag = f.record.tag ∧ role y.value = role f.record.value ∧
      (y.key ≠ f.record.key ∨ y.value ≠ f.record.value) := by
  obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hyt
  refine ⟨y, hy, hyt.1, hyt.2, ?_⟩
  by_contra hboth
  push Not at hboth
  have hyeq : y = f.record := by
    cases y; cases hf : f.record
    simp only [hf] at hboth hyt
    simp [hboth.1, hboth.2, hyt.1]
  exact hfresh (hyeq ▸ hy)

end Split

end Auth

namespace AuthScheme

open Auth

variable {I K P V T β : Type} [DecidableEq I] [DecidableEq V] [DecidableEq T]

/-- The tag-collision experiment: the adversary wins when two `issue` queries on distinct
`(key, value)` pairs return the same tag (including queries under corrupted key indices after
`Query.corrupt` returns the real key `K`; see `AuthScheme.collAdv`). -/
def collExp (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : Experiment :=
  exp S (fun _ a => a.collided) A

/-- **Tag-collision advantage (undischarged, known-key).** The probability that two `issue` queries
on distinct `(key, value)` pairs return the same tag, including queries under corrupted key indices
(such as `Moderation`'s `forge`) after `Query.corrupt` reveals the real secret key `K`.

**Scope caveat:** `collAdv` is an **undischarged, known-key** collision-resistance assumption; it
is **not** implied by PRF security or SUF-CMA. For any MAC lacking known-key collision resistance
(such as CBC-MAC, CMAC, GMAC, or polynomial MACs), corrupting a single (even unrelated) key lets an
adversary compute colliding inputs offline and achieve `collAdv = 1` via two `issue` (or `forge`)
queries. Even for HMAC-SHA-256 it assumes known-key collision resistance (and turns truncated-tag
collision search into offline work). -/
noncomputable def collAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : ℝ :=
  Pr[S.collExp A]

/-- Tag-collision advantage is non-negative. -/
theorem collAdv_nonneg (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    0 ≤ S.collAdv A :=
  ENNReal.toReal_nonneg

/-- **Fresh-tag unforgeability.** The probability that the challenger accepts a forgery whose tag
was never previously issued under any key index or value. -/
noncomputable def freshAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any Forgery.isFresh) A]

/-- **Same-key fresh-tag unforgeability.** The probability that the challenger accepts a forgery
whose tag was never previously issued under the same key index. -/
noncomputable def freshKeyAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any Forgery.isFreshForKey) A]

/-- **Cross-role reuse (across all key indices).** The probability that the challenger accepts a
forgery whose tag was previously issued, under some (possibly different) key index, for a value of
a different role. Polymorphic in the role type `ρ`. -/
noncomputable def crossRoleAdv {ρ : Type} [DecidableEq ρ] (S : AuthScheme I K P V T)
    (role : V → ρ) (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any (Forgery.crossesRolesAny role)) A]

/-- **Content-and-index binding (across all key indices).** The probability that the challenger
accepts a forgery whose tag was previously issued, under some key index, for a value of the same
role (hence differing in value or in key index). Polymorphic in the role type `ρ`. -/
noncomputable def rebindAdv {ρ : Type} [DecidableEq ρ] (S : AuthScheme I K P V T)
    (role : V → ρ) (A : Adversary I K P V T β) : ℝ :=
  Pr[exp S (fun _ a => a.forgeries.any (Forgery.rebindsAny role)) A]

/-- **Three-way split of strong unforgeability (cross-key aware).** Every forgery either produces
a never-issued tag (`freshAdv`), transplants a tag from another role (`crossRoleAdv`), or rebinds
a tag within the same role to another value or key index (`rebindAdv`). Note that `crossRoleAdv`
and `rebindAdv` inspect all earlier issuances of the tag (not merely the most recent), so they are
independent of log order and bound `roleSepAdv` and `bindAdv` unconditionally. -/
theorem ufAdv_le_split {ρ : Type} [DecidableEq ρ] (S : AuthScheme I K P V T) (role : V → ρ)
    (A : Adversary I K P V T β) :
    S.ufAdv A ≤ S.freshAdv A + S.crossRoleAdv role A + S.rebindAdv role A := by
  have h₁ : S.ufAdv A ≤
      Pr[exp S (fun _ a => a.forgeries.any Forgery.isFresh ||
        a.forgeries.any (Forgery.crossesRolesAny role)) A] + S.rebindAdv role A := by
    refine pr_exp_le_add fun z _ hz => ?_
    obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil
      (l := z.2.forgeries) (by simpa [State.forged] using hz)
    rcases Forgery.split_cases role f with hf | hf | hf
    · exact Or.inl (by simp [hfs, hf])
    · exact Or.inl (by simp [hfs, hf])
    · exact Or.inr (by simp [hfs, hf])
  have h₂ : Pr[exp S (fun _ a => a.forgeries.any Forgery.isFresh ||
        a.forgeries.any (Forgery.crossesRolesAny role)) A] ≤
      S.freshAdv A + S.crossRoleAdv role A :=
    pr_exp_le_add fun _ _ hz => by simpa using hz
  exact h₁.trans (add_le_add h₂ le_rfl)

/-- **Same-key three-way split of strong unforgeability.** Refines
`ufAdv_le_ufRoleAdv_add_roleSepAdv` by splitting `ufRoleAdv` into tags never issued under the
forged key (`freshKeyAdv`) and same-key same-role rebindings (`bindAdv`). -/
theorem ufAdv_le_split_sameKey (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) :
    S.ufAdv A ≤ S.freshKeyAdv A + S.roleSepAdv role A + S.bindAdv role A := by
  have h₁ : S.ufAdv A ≤
      Pr[exp S (fun _ a => a.forgeries.any Forgery.isFreshForKey ||
        a.forgeries.any (Forgery.crossesRoles role)) A] + S.bindAdv role A := by
    refine pr_exp_le_add fun z _ hz => ?_
    obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil
      (l := z.2.forgeries) (by simpa [State.forged] using hz)
    rcases Forgery.split_cases_sameKey role f with hf | hf | hf
    · exact Or.inl (by simp [hfs, hf])
    · exact Or.inl (by simp [hfs, hf])
    · exact Or.inr (by simp [hfs, hf])
  have h₂ : Pr[exp S (fun _ a => a.forgeries.any Forgery.isFreshForKey ||
        a.forgeries.any (Forgery.crossesRoles role)) A] ≤
      S.freshKeyAdv A + S.roleSepAdv role A :=
    pr_exp_le_add fun _ _ hz => by simpa using hz
  exact h₁.trans (add_le_add h₂ le_rfl)

/-- A fresh-tag forgery is a strong forgery. -/
theorem freshAdv_le_ufAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    S.freshAdv A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A same-key fresh-tag forgery is a strong forgery. -/
theorem freshKeyAdv_le_ufAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    S.freshKeyAdv A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A cross-role forgery (across any key index) is a strong forgery. -/
theorem crossRoleAdv_le_ufAdv {ρ : Type} [DecidableEq ρ] (S : AuthScheme I K P V T)
    (role : V → ρ) (A : Adversary I K P V T β) : S.crossRoleAdv role A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A rebinding forgery (across any key index) is a strong forgery. -/
theorem rebindAdv_le_ufAdv {ρ : Type} [DecidableEq ρ] (S : AuthScheme I K P V T)
    (role : V → ρ) (A : Adversary I K P V T β) : S.rebindAdv role A ≤ S.ufAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, -⟩ := List.any_eq_true.mp hz
  simp [State.forged, List.ne_nil_of_mem hf]

/-- A globally fresh tag is in particular fresh for the forged key index. -/
theorem freshAdv_le_freshKeyAdv (S : AuthScheme I K P V T) (A : Adversary I K P V T β) :
    S.freshAdv A ≤ S.freshKeyAdv A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, hfr⟩ := List.any_eq_true.mp hz
  refine List.any_eq_true.mpr ⟨f, hf, ?_⟩
  simp only [Forgery.isFresh, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hfr
  simp only [Forgery.isFreshForKey, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq, not_and]
  exact fun y hy _ => hfr y hy

/-- Same-key role-separation advantage is bounded by cross-key `crossRoleAdv`. -/
theorem roleSepAdv_le_crossRoleAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.roleSepAdv role A ≤ S.crossRoleAdv role A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, hcr⟩ := List.any_eq_true.mp hz
  obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hcr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hyt
  exact List.any_eq_true.mpr ⟨f, hf, List.any_eq_true.mpr ⟨y, hy, by simp [hyt.1.2, hyt.2]⟩⟩

/-- Same-key binding advantage is bounded by cross-key `rebindAdv`. -/
theorem bindAdv_le_rebindAdv (S : AuthScheme I K P V T) (role : V → AuthRole)
    (A : Adversary I K P V T β) : S.bindAdv role A ≤ S.rebindAdv role A := by
  refine pr_exp_mono fun z _ hz => ?_
  obtain ⟨f, hf, hrb⟩ := List.any_eq_true.mp hz
  obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hrb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hyt
  exact List.any_eq_true.mpr ⟨f, hf, List.any_eq_true.mpr ⟨y, hy, by simp [hyt.1.2, hyt.2]⟩⟩

end AuthScheme

end MoleSpec
