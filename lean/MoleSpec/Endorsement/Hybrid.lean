module

public import MoleSpec.Endorsement.Schedule
public import MoleSpec.Endorsement.Hiding
public import MoleSpec.Endorsement.RandomFunction

/-!
# Simulating an Endorsement batch

Anchor Protocol `#privacy-considerations`, VOLE-IHAT `#security`. The only private data used
by the simulated proofs are their public statements. This makes the next two replacements
possible *in this order*: hide the committed keys, then replace their derived values. The
terminal test can inspect extra PRF answers for a reduction; the adversary sees only `View`.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} [DecidableEq C.PK] [Fintype C.NfKey] [Nonempty C.NfKey]
  {M R σ : Type} {u v w : ℕ} {H : Binding C M R} (S : IhatPrivScheme C)
  (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (b : Bool)

/-- One request to the proof oracle per presentation. The program retains the keys privately
so the challenger can check a key guess. Neither keys nor opening randomness occur in `View`. -/
noncomputable def viewProgram : ProbOracleComp (fun _ : ProofInput S.toIhatScheme => C.RedeemProof)
    ((Fin u → C.NfKey) × View C v σ) := do
  let k ← ProbOracleComp.sample (ProbComp.uniform (Fin u → C.NfKey))
  let r ← ProbOracleComp.sample (OracleComp.replicateFin u S.cfg.mint.com.openSample)
  let z ← ProbOracleComp.sample (A (P.blind k r))
  match z.2 with
  | none => return (k, z.1, none)
  | some s =>
    let pf ← OracleComp.pi fun i => ProbOracleComp.query
      (spec := fun _ : ProofInput S.toIhatScheme => C.RedeemProof) (P.proofInput b k r s i)
    return (k, z.1, some fun i => ⟨(P.proofInput b k r s i).val.1.nf, pf i⟩)

/-- The actual distribution of the private keys and public view in the batch game. -/
noncomputable def realView : ProbComp ((Fin u → C.NfKey) × View C v σ) :=
  (viewProgram S P A b).run fun q => S.cfg.redeemSys.prove q.val.1 q.val.2

/-- Honest clients make at most `v` proof calls, including the public abort case. -/
theorem viewProgram_queries : (viewProgram S P A b).IsQueryBounded v := by
  refine ProbOracleComp.isCostBounded_sample_bind fun k => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  cases z.2 with
  | none => exact .pure _ _
  | some s => exact (ProbOracleComp.isQueryBounded_pi_query _).bind_pure

/-- Simulate the proofs from public data, given commitments and the visible nullifier vector.
The signatures are checked at issuance, but do not enter the simulator. -/
def simView (cs : Fin u → C.Com) (ys : Fin v → C.Nullifier) : ProbComp (View C v σ) := do
  let z ← A cs
  match z.2 with
  | none => return (z.1, none)
  | some _ =>
    let pf ← OracleComp.pi fun i => S.cfg.redeemSys.simProve (P.stmt i (ys i))
    return (z.1, some fun i => ⟨ys i, pf i⟩)

variable (L : Layout P b w) (test : (Fin w → C.Nullifier) → View C v σ → Experiment)

/-- Game 0: real keys, blinded requests and proofs. -/
noncomputable def game0 : Experiment := do
  let z ← realView S P A b
  test (outputs (deriveAt S.toIhatScheme) L.query z.1) z.2

/-- One distinguisher for both proof oracles. -/
noncomputable def privacyZK : ProbOracleComp (fun _ : ProofInput S.toIhatScheme => C.RedeemProof)
    Bool := do
  let z ← viewProgram S P A b
  ProbOracleComp.sample (test (outputs (deriveAt S.toIhatScheme) L.query z.1) z.2)

/-- No extra proof queries are used by the terminal test. -/
theorem privacyZK_queries : (privacyZK S P A b L test).IsQueryBounded v :=
  (viewProgram_queries S P A b).bind_zero_right fun _ => ProbOracleComp.IsQueryBounded.sample _

/-- Terminal experiment after proof simulation. -/
def afterProofs (ys : Fin w → C.Nullifier) (cs : Fin u → C.Com) : Experiment :=
  simView S P A cs (ys ∘ L.visible) >>= test ys

/-- Game 1: simulated proofs, still using true commitments and true nullifiers. -/
noncomputable def game1 : Experiment :=
  blindGame S.cfg.mint.com (ProbComp.uniform (Fin u → C.NfKey)) P.message
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))

/-- Real and simulated oracle implementations coincide with Games 0 and 1 respectively. -/
theorem proof_hop : Experiment.advantage (game0 S P A b L test) (game1 S P A b L test) =
    zkAdv S.toIhatScheme (privacyZK S P A b L test) := by
  have hr : proofGame S.toIhatScheme (privacyZK S P A b L test) false = game0 S P A b L test := by
    simp [proofGame, privacyZK, game0, realView]
  have hs : proofGame S.toIhatScheme (privacyZK S P A b L test) true = game1 S P A b L test := by
    simp only [proofGame, privacyZK, viewProgram, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, game1, blindGame, afterProofs, simView, bind_assoc]
    congr 1
    funext k
    congr 1
    funext r
    congr 1
    funext z
    cases z.2 with
    | none => simp
    | some s =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ↓reduceIte, bind_assoc, pure_bind, Function.comp_def, outputs,
        L.agrees]
      rfl
  rw [zkAdv, hr, hs]

/-- The remaining randomized test once the commitments are dummy commitments. -/
def afterHiding (ys : Fin w → C.Nullifier) : Experiment := do
  let rs ← OracleComp.replicateFin u S.cfg.mint.com.openSample
  afterProofs S P A b L test ys fun i => S.cfg.mint.com.eval S.dummy (rs i)

/-- Game 2: the view depends on the keys only through evaluations of the nullifier PRF. -/
noncomputable def game2 : Experiment :=
  ProbComp.uniform (Fin u → C.NfKey) >>= fun k =>
    afterHiding S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k)

/-- Game 3: the selected coordinates of the random function are fresh uniform samples. -/
noncomputable def game3 [Fintype C.Nullifier] [Nonempty C.Nullifier] : Experiment :=
  ProbComp.uniform (Fin w → C.Nullifier) >>= afterHiding S P A b L test

/-- Distance to the ideal world on this fixed side of the schedule. -/
noncomputable def simGap [Fintype C.Nullifier] [Nonempty C.Nullifier] : ℝ≥0 :=
  Experiment.advantage (game0 S P A b L test) (game3 S P A b L test)

variable [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]

/-- The exact cost of hiding the issuance requests. -/
noncomputable def commitmentCost : ℝ≥0 :=
  hideCost S.cfg.mint.com (ProbComp.uniform (Fin u → C.NfKey)) P.message S.dummy
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))

/-- The commitment hybrid charges `u` times single-slot hiding. -/
theorem commitment_hop : Experiment.advantage (game1 S P A b L test) (game2 S P A b L test) =
    commitmentCost S P A b L test :=
  hiding_hop S.cfg.mint.com (ProbComp.uniform (Fin u → C.NfKey)) P.message S.dummy
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))

variable [Fintype C.Context] [DecidableEq C.Context] [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- The cost of all three primitive changes: `v` proof queries, `u` commitment slots, and
at most `w` PRF queries in each single-key hybrid. -/
noncomputable def primitiveCost : ℝ≥0 :=
  zkAdv S.toIhatScheme (privacyZK S P A b L test) + commitmentCost S P A b L test +
    rfCost (deriveAt S.toIhatScheme) L.query (afterHiding S P A b L test)

/-- **Simulation discharge.** Two applications of the triangle inequality and the three
explicit reductions. No independence of the real nullifiers is assumed. -/
theorem simGap_le : simGap S P A b L test ≤ primitiveCost S P A b L test := by
  unfold simGap primitiveCost
  refine (advantage_triangle _ (game2 S P A b L test) _).trans (add_le_add ?_ ?_)
  · rw [← proof_hop, ← commitment_hop]
    exact advantage_triangle _ _ _
  · exact rf_hop (deriveAt S.toIhatScheme) L.query (afterHiding S P A b L test)

end MoleSpec.Endorsement
