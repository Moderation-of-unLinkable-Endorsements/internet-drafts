module

public import MoleSpec.Endorsement.Invariant

/-!
# Grant traceability and bounded multishow

Anchor Protocol `#presentation-creation`, `#presentation-verification`. The target is any
Moderator and one of its fixed policies. The bound is per redemption context, not a global
budget across Moderators. Issuance can be adaptive. Verification and replay checking are public,
so the reduction can evaluate them locally, without a signing query per presentation.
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
  pks : Fin N → C.PK
  attempts : Attempts C R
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

/-- **S1 — grant traceability.** Accepting even one presentation with no matching grant. -/
theorem S1 :
    Experiment.succProbability (rateGame S H m policy A (fun _ g a => g = 0 ∧ 0 < a)) ≤
      ihatOneMoreAdv S (oneMoreReduction S H m policy A) := by
  apply rateGame_le
  rintro l _ a ⟨rfl, ha⟩
  simpa using ha

/-- **S2 — bounded multishow.** At every Moderator, except with the displayed probability,
`accepted ≤ presentation_limit * grants` for the fixed policy and issuance context. -/
theorem S2 :
    Experiment.succProbability (rateGame S H m policy A (fun l g a => l * g < a)) ≤
      ihatOneMoreAdv S (oneMoreReduction S H m policy A) :=
  rateGame_le _ _ _ _ _ _ fun _ _ _ h => h

end MoleSpec.Endorsement
