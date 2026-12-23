module

public import MoleSpec.Endorsement.Binding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Non-malleability of a target redemption

VOLE-IHAT `#redemption`, `#security`. First simulate the one honest proof. A change in the
binding fields then guarantees a *fresh statement*, even if the adversary copies proof bytes.
Simulation-extractability either fails or supplies a preimage of the target nullifier. Here
preimage resistance permits the candidate to choose a different key and input. Ordinary PRF
unpredictability at an unseen input under a hidden key is not this property.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK]
  (S : IhatScheme C) (H : Binding C M R) (T : Target S M R) (A : Binder S T σ)

/-- The simulation-extractability adversary. It does not receive the extractor. -/
def extractReduction : ProbOracleComp (fun _ : Statement C => C.RedeemProof)
    (Option (Statement C × C.RedeemProof)) := do
  let z ← ProbOracleComp.sample (prepare S H T A)
  let st := z.1.val.1
  let pf ← ProbOracleComp.query st
  let a ← ProbOracleComp.sample (A.finish z.2 st.nf pf)
  return some (submitted H (st.nf, a), a.proof)

/-- Only the target statement is sent to the simulator. -/
theorem extractReduction_queries : (extractReduction S H T A).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf => ?_
  exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure

/-- A candidate opening of the public nullifier, with no proof or signature requirement. -/
abbrev Preimage (C : IhatCarriers) := IhatDerivePreimage C.NfKey C.Context

/-- Output the key, context and index of the extracted witness, if available. -/
def candidate (ext : Extractor C) (t : BindTrace C M R) : Option (Preimage C) :=
  (ext (submitted H t) t.2.proof).map fun w => ⟨w.nfKey, (submitted H t).ctxRed, w.showIndex⟩

/-- The target-preimage reduction sees just a commitment and a nullifier. It answers the
network using the signature interface and the proof simulator, never the secret key. -/
def preimageReduction (ext : Extractor C) (c : C.Com) (nf : C.Nullifier) :
    ProbComp (Option (Preimage C)) := do
  let z ← A.issue c
  let pf ← S.cfg.redeemSys.simProve (Target.stmt S H T nf)
  let a ← A.finish z.2 nf pf
  return candidate H ext (nf, a)

variable [DecidableEq C.Nullifier]

/-- A target-preimage test, accepting any preimage, not necessarily the generating one. -/
def hits (nf : C.Nullifier) : Option (Preimage C) → Bool
  | none => false
  | some y => decide (S.cfg.deriveNf y.nfKey y.ctxRed y.showIndex = nf)

/-- Target preimage with a real commitment as auxiliary input. -/
def committedTarget (B : C.Com → C.Nullifier → ProbComp (Option (Preimage C))) : Experiment := do
  let k ← S.cfg.nfKeyGen
  let r ← S.cfg.mint.com.openSample
  let nf := Target.derive S H T k
  hits S nf <$> B (Target.commit S T k r) nf

/-- Exact simulation of the preimage test. -/
theorem committedTarget_eq (ext : Extractor C) :
    committedTarget S H T (preimageReduction S H T A ext) =
      (fun t => hits S t.1 (candidate H ext t)) <$> bindingTrace S H T A true := by
  simp only [committedTarget, preimageReduction, bindingTrace, prepare, Target.input,
    Target.stmt, IhatRedeemStmt.ofParams, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind]

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- Distinguisher for the real-to-simulated proof hop. -/
def bindingZK : ProbOracleComp (fun _ : ProofInput S => C.RedeemProof) Bool := do
  let z ← ProbOracleComp.sample (prepare S H T A)
  let pf ← ProbOracleComp.query z.1
  let a ← ProbOracleComp.sample (A.finish z.2 z.1.val.1.nf pf)
  return changed S H T (z.1.val.1.nf, a)

omit [DecidableEq C.Nullifier] in
/-- The zero-knowledge reduction also makes one proof query. -/
theorem bindingZK_queries : (bindingZK S H T A).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf => ?_
  exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure

omit [DecidableEq C.Nullifier] in
/-- Both endpoints of the first hop use exactly the same reduction. -/
theorem bindingZK_eq (b : Bool) : proofGame S (bindingZK S H T A) b =
    changed S H T <$> bindingTrace S H T A b := by
  cases b <;> simp [proofGame, bindingZK, bindingTrace, ← bind_pure_comp]

/-- The fresh-statement extraction test for the singleton simulation log. -/
noncomputable def extractionBad (ext : Extractor C) (t : BindTrace C M R) : Bool :=
  open Classical in
  !decide (submitted H t = Target.stmt S H T t.1) &&
    S.cfg.redeemSys.verify (submitted H t) t.2.proof &&
      match ext (submitted H t) t.2.proof with
      | none => true
      | some w => !decide (S.cfg.redeemSys.rel (submitted H t) w)

/-- The simulated binding transcript induces exactly the library's extraction failure game. -/
theorem extractionBad_eq (ext : Extractor C) :
    simExtractFailExperiment S.cfg.redeemSys ext (extractReduction S H T A) =
      extractionBad S H T ext <$> bindingTrace S H T A true := by
  simp only [simExtractFailExperiment, extractReduction, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure]
  simp only [StateT.run, bindingTrace, extractionBad, prepare, Target.input, Target.stmt,
    IhatRedeemStmt.ofParams, List.nil_append, List.map_cons, List.map_nil, List.mem_singleton,
    decide_not, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind]
  iterate 5 (congr 1; funext x)
  split <;> rename_i he <;> simp only [he] <;> congr!

/-- Transcript binding makes a changed statement fresh. Extraction then yields the exact
nullifier equation in the library relation. -/
theorem changed_cases (ext : Extractor C) (t : BindTrace C M R) (h : changed S H T t = true) :
    extractionBad S H T ext t = true ∨ hits S t.1 (candidate H ext t) = true := by
  classical
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  have hne : submitted H t ≠ Target.stmt S H T t.1 := by
    intro he
    exact of_decide_eq_true hc (congrArg (fun s : Statement C => (s.ctxRed, s.chal)) he.symm)
  have hv : S.cfg.redeemSys.verify (submitted H t) t.2.proof = true := by
    simp only [accepts, IhatScheme.scheme, commitProveIHAT] at ha
    split at ha
    · rename_i hguard
      exact (Bool.and_eq_true_iff.mp hguard).2
    · contradiction
  cases hw : ext (submitted H t) t.2.proof with
  | none => exact .inl (by simp [extractionBad, hne, hv, hw])
  | some w =>
    by_cases hr : S.cfg.redeemSys.rel (submitted H t) w
    · right
      simp only [candidate, hw, Option.map_some, hits, decide_eq_true_eq]
      exact ((S.cfg.redeemRel_iff _ _).mp hr).nf_eq
    · exact .inl (by simp [extractionBad, hne, hv, hw, hr])

/-- **S3 non-malleability.** One honest proof, one simulated statement and one preimage target.
No term here assumes that the hash of an origin or an issuance request is injective. -/
theorem ihatMalleateAdv_le (ext : Extractor C) :
    ihatMalleateAdv S H T A ≤
      Experiment.succProbability
        (simExtractFailExperiment S.cfg.redeemSys ext (extractReduction S H T A)) +
      Experiment.succProbability (committedTarget S H T (preimageReduction S H T A ext)) +
      zkAdv S (bindingZK S H T A) := by
  unfold ihatMalleateAdv zkAdv
  rw [bindingZK_eq, bindingZK_eq, extractionBad_eq, committedTarget_eq]
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (changed S H T <$> bindingTrace S H T A true).eval) le_rfl).trans ?_
  exact add_le_add (test_union _ (changed_cases S H T ext)) le_rfl

end MoleSpec.Endorsement
