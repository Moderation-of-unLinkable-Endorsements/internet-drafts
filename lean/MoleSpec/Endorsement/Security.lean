module

public import MoleSpec.Endorsement.Invariant

/-!
# Zero-grant unforgeability and bounded multishow

Anchor Protocol `{#presentation-creation}`, `{#presentation-verification}`. The target is a fixed
Moderator `m` and a single policy `policy pks` (determined by the honest Anchor public keys before
issuance). The bound is per redemption context and per policy, not a global budget across
Moderators or a simultaneous union bound. Issuance queries are adaptive. Verification and replay
checking are public, so the reduction evaluates them locally without a signing query per
presentation.

## Scope boundaries

* `S1` is **zero-grant unforgeability** (`grants = 0 ∧ 0 < accepted`), a special case of `S2`, not
  per-presentation traceability when `grants ≥ 1` (compare
  `MoleSpec.SecurityGoal.endorsementOneToOne`).
* There is no adaptive Anchor-corruption oracle (all keys in `(policy pks).anchorSet` must lie
  among the `N` honest Anchors), and no adaptive choice of `m` or `policy` after issuance queries
  (even though `IHAT.omufExperiment` permits it).
* Only a single policy is tracked; a shared nullifier store spanning multiple policies with
  different Anchor Sets (Moderator Protocol, "Issuance") is outside this game.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent IHAT
open scoped NNReal

variable {C : IhatCarriers} {M R : Type} {N : ℕ} [DecidableEq C.PK] [DecidableEq C.Nullifier]
  (S : IhatScheme C) (H : Binding C M R) (m : M)
  (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
  (A : GrantAdversary C N R)

/-- Forward all grant queries and postprocess the public attempts to obtain evidence. -/
def oneMoreReduction : OmufAdversary (ihatTypes C) N := fun pks =>
  (fun rs => evidence S.scheme (policy pks) (H.red m) (candidates H m rs)) <$> A pks

/-- The same `q` grant queries, regardless of the number of attempted redemptions. -/
theorem oneMoreReduction_queries {q : ℕ} (h : ∀ pks, (A pks).IsQueryBounded q)
    (pks : Fin N → C.PK) : (oneMoreReduction S H m policy A pks).IsQueryBounded q :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (h pks)

variable [DecidableEq C.Context]

/-- The reduction's concrete advantage in the library's `IHAT-OMUF` experiment. -/
noncomputable def ihatOneMoreAdv (B : OmufAdversary (ihatTypes C) N) : ℝ≥0 :=
  Experiment.succProbability (omufExperiment S.scheme N B)

/-- The transcript common to the two rate games and their reduction. -/
structure GrantTrace (C : IhatCarriers) (N : ℕ) (R : Type) where
  /-- Public keys of the `N` honest Anchors sampled for the run. -/
  pks : Fin N → C.PK
  /-- Redemption attempts returned by the adversary, most recent first. -/
  attempts : Attempts C R
  /-- Issuance-oracle log recording every successful `(anchor, ctxIss)` grant. -/
  state : OmufState (ihatTypes C) N

/-- Sample the Anchor keys and run the adaptive issuance phase, logging successful grants. -/
def grantTrace : ProbComp (GrantTrace C N R) := do
  let keys ← OracleComp.replicateFin N S.scheme.keyGen
  let pks := fun k => (keys k).pk
  let z ← ((A pks).runState (omufOracle S.scheme keys)).run ⟨[]⟩
  return ⟨pks, z.1, z.2⟩

/-- `bad L grants accepts` tests the per-policy counters after replay checking. Only honest
Anchor Sets are eligible. A grant from a different issuance context contributes no credit. -/
noncomputable def rateEvent (bad : ℕ → ℕ → ℕ → Prop) (t : GrantTrace C N R) : Bool :=
  open Classical in
  let p := policy t.pks
  let out := evidence S.scheme p (H.red m) (candidates H m t.attempts)
  decide (p.WellFormed ∧ allHonestAnchors t.pks p.anchorSet = true ∧
    bad p.presentationLimit (t.state.budgetOn t.pks p.anchorSet p.issuanceContext)
      out.redemptions.length)

/-- The grant experiment, with the success predicate parameterized for S1 and S2. -/
noncomputable def rateGame (bad : ℕ → ℕ → ℕ → Prop) : Experiment :=
  rateEvent S H m policy bad <$> grantTrace S A

/-- Any counter violation implying overflow maps to a one-more success on the same coins. -/
theorem rateGame_le (bad : ℕ → ℕ → ℕ → Prop)
    (imp : ∀ l g a, bad l g a → l * g < a) :
    Experiment.succProbability (rateGame S H m policy A bad) ≤
      ihatOneMoreAdv S (oneMoreReduction S H m policy A) := by
  let win := fun t : GrantTrace C N R => omufAccept S.scheme t.pks t.state
    (evidence S.scheme (policy t.pks) (H.red m) (candidates H m t.attempts))
  have heq : omufExperiment S.scheme N (oneMoreReduction S H m policy A) =
      win <$> grantTrace S A := by
    simp only [omufExperiment, oneMoreReduction, grantTrace, ProbOracleComp.runState_map,
      StateT.run_map]
    simp only [← bind_pure_comp, bind_assoc, pure_bind, win]
  unfold ihatOneMoreAdv rateGame
  rw [heq]
  apply Game.succProbability_mono
  rw [ProbComp.eval_map, ProbComp.eval_map]
  refine PMF.map_true_mono _ fun t _ ht => ?_
  classical
  simp only [rateEvent, decide_eq_true_eq] at ht
  obtain ⟨hp, hh, hb⟩ := ht
  exact oneMore_of_overflow _ _ _ _ _ _ hp hh (imp _ _ _ hb)

/-- **S1 — zero-grant unforgeability.** Bounds the probability of accepting at least one
presentation when zero grants were issued for the target policy's Anchor Set and issuance context
(`g = 0 ∧ 0 < a`). This is a special case of `S2`, not per-presentation traceability when
`g ≥ 1`. It applies to a fixed Moderator `m` and a single `pks`-determined policy, with no
adaptive Anchor corruption and no shared nullifier store across multiple policies. -/
theorem S1 :
    Experiment.succProbability (rateGame S H m policy A (fun _ g a => g = 0 ∧ 0 < a)) ≤
      ihatOneMoreAdv S (oneMoreReduction S H m policy A) := by
  apply rateGame_le
  rintro l _ a ⟨rfl, ha⟩
  simpa using ha

/-- **S2 — bounded multishow.** At the fixed Moderator `m` and single `pks`-determined policy,
except with the displayed probability, `accepted ≤ presentation_limit * grants` for that policy's
Anchor Set and issuance context. This is a per-Moderator, single-policy bound (not a simultaneous
union bound), with no adaptive Anchor corruption, no post-issuance choice of `m` or `policy`, and
no shared nullifier store across multiple policies. -/
theorem S2 :
    Experiment.succProbability (rateGame S H m policy A (fun l g a => l * g < a)) ≤
      ihatOneMoreAdv S (oneMoreReduction S H m policy A) :=
  rateGame_le _ _ _ _ _ _ fun _ _ _ h => h

end MoleSpec.Endorsement
