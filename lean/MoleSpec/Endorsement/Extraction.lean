module

public import MoleSpec.Endorsement.Binding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Non-malleability of a target redemption

VOLE-IHAT `{#redemption}`, `{#security}`. First simulate the one honest proof. A change in the
binding fields then guarantees a *fresh statement*, even if the adversary copies proof bytes.
Simulation-extractability either fails or supplies a valid-index preimage of the target nullifier.
Here preimage resistance permits the candidate to choose a different key and input. Ordinary PRF
unpredictability at an unseen input under a hidden key is not this property.

## Extraction and random-oracle scope

`extractReduction` and `bindingZK` do not invoke `ext` or `simProve`, so there is no circularity;
`preimageReduction` invokes both `simProve` and `ext`. Because `Extractor` is a deterministic,
stateless, plain-model straight-line function and `proofGame` has no common reference string or
programmable random oracle, bridging these bounds to Fiat-Shamir VOLEitH requires a separate
random-oracle-observing (or rewinding) and programmable-random-oracle argument, and `ext` must be
efficient for the downstream preimage reduction to be computationally meaningful (no running-time
bound is enforced here).
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK]
  (S : IhatScheme C) (H : Binding C M R) (T : Target S M R) (A : Binder S T σ)

/-- The simulation-extractability adversary. It does not receive the extractor or `simProve`,
returns `none` when issuance aborts, and otherwise queries the simulator only on the valid target
statement. -/
def extractReduction : ProbOracleComp (fun _ : Statement C => C.RedeemProof)
    (Option (Statement C × C.RedeemProof)) := do
  let z ← ProbOracleComp.sample (prepare S H T A)
  match z.2 with
  | none => return none
  | some q =>
    let st := q.val.1
    let pf ← ProbOracleComp.query st
    let a ← ProbOracleComp.sample (A.finish z.1 st.nf pf)
    return some (submitted H (st.nf, a), a.proof)

/-- At most one statement is sent to the simulator (zero if issuance aborts). -/
theorem extractReduction_queries : (extractReduction S H T A).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  cases z.2 with
  | none => exact .pure _ _
  | some q =>
    refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf => ?_
    exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure

/-- A candidate opening of the public nullifier, with no proof or signature requirement. -/
abbrev Preimage (C : IhatCarriers) := IhatDerivePreimage C.NfKey C.Context

/-- Output the key, context and index of the extracted witness, if available. -/
def candidate (ext : Extractor C) (t : BindTrace C M R) : Option (Preimage C) :=
  (ext (submitted H t) t.2.proof).map fun w => ⟨w.nfKey, (submitted H t).ctxRed, w.showIndex⟩

/-- The target-preimage reduction sees just a commitment and a nullifier. It answers the network
using `A.issue` and `simProve` (never the secret key), propagates an issuance abort to `none`,
and applies `ext` to the candidate submission. -/
def preimageReduction (ext : Extractor C) (c : C.Com) (nf : C.Nullifier) :
    ProbComp (Option (Preimage C)) := do
  let z ← A.issue c
  match z.2 with
  | none => return none
  | some _ =>
    let pf ← S.cfg.redeemSys.simProve (Target.stmt S H T nf)
    let a ← A.finish z.1 nf pf
    return candidate H ext (nf, a)

variable [DecidableEq C.Nullifier]

/-- A target-preimage test, accepting any preimage with a valid wire show index (`< 65535` and
within `S.cfg.maxShowsCap`), not necessarily the generating key or input. -/
def hits (nf : C.Nullifier) : Option (Preimage C) → Bool
  | none => false
  | some y => decide (y.showIndex < 65535) &&
      withinCap S.cfg.maxShowsCap (y.showIndex + 1) &&
      decide (S.cfg.deriveNf y.nfKey y.ctxRed y.showIndex = nf)

/-- Target preimage with a real commitment as auxiliary input. -/
def committedTarget (B : C.Com → C.Nullifier → ProbComp (Option (Preimage C))) : Experiment := do
  let k ← S.cfg.nfKeyGen
  let r ← S.cfg.mint.com.openSample
  let nf := Target.derive S H T k
  hits S nf <$> B (Target.commit S T k r) nf

/-- Exact simulation of the preimage test, including the issuance-abort branch. -/
theorem committedTarget_eq (ext : Extractor C) :
    committedTarget S H T (preimageReduction S H T A ext) =
      (fun t? => t?.elim false fun t => hits S t.1 (candidate H ext t)) <$>
        bindingTrace S H T A true := by
  simp only [committedTarget, preimageReduction, bindingTrace, prepare, ← bind_pure_comp,
    bind_assoc, pure_bind]
  refine bind_congr fun k => bind_congr fun r => bind_congr fun ⟨st, resp?⟩ => ?_
  cases resp? with
  | none => simp [hits]
  | some s =>
    simp only [Option.map_some, ↓reduceIte, Target.input, Target.stmt, IhatRedeemStmt.ofParams,
      bind_assoc, pure_bind, Option.elim_some]

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- Distinguisher for the real-to-simulated proof hop. Returns `false` if issuance aborts, and
does not invoke `ext` or `simProve`. -/
def bindingZK : ProbOracleComp (fun _ : ProofInput S => C.RedeemProof) Bool := do
  let z ← ProbOracleComp.sample (prepare S H T A)
  match z.2 with
  | none => return false
  | some q =>
    let pf ← ProbOracleComp.query q
    let a ← ProbOracleComp.sample (A.finish z.1 q.val.1.nf pf)
    return changed S H T (some (q.val.1.nf, a))

omit [DecidableEq C.Nullifier] in
/-- The zero-knowledge reduction makes at most one proof query (zero if issuance aborts). -/
theorem bindingZK_queries : (bindingZK S H T A).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  cases z.2 with
  | none => exact .pure _ _
  | some q =>
    refine (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun pf => ?_
    exact (ProbOracleComp.IsQueryBounded.sample _).bind_pure

omit [DecidableEq C.Nullifier] in
/-- Both endpoints of the first hop use exactly the same reduction. -/
theorem bindingZK_eq (b : Bool) : proofGame S (bindingZK S H T A) b =
    changed S H T <$> bindingTrace S H T A b := by
  simp only [proofGame, bindingZK, bindingTrace, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ← bind_pure_comp, bind_assoc]
  refine bind_congr fun ⟨st, q?⟩ => ?_
  cases q? with
  | none => simp [changed]
  | some q => cases b <;> simp

/-- The fresh-statement extraction test for the singleton simulation log, returning `false` on an
issuance abort. -/
noncomputable def extractionBad (ext : Extractor C) : Option (BindTrace C M R) → Bool
  | none => false
  | some t =>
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
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bindingTrace, prepare, ← bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr fun k => bind_congr fun r => bind_congr fun ⟨st, resp?⟩ => ?_
  cases resp? with
  | none =>
    simp [ProbOracleComp.runState_pure, StateT.run_pure, extractionBad]
  | some s =>
    simp only [Option.map_some, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure]
    simp only [StateT.run, extractionBad, Target.input, Target.stmt, IhatRedeemStmt.ofParams,
      List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, decide_not, ↓reduceIte,
      bind_assoc, pure_bind]
    refine bind_congr fun pf => bind_congr fun a => ?_
    split <;> rename_i he <;> simp only [he] <;> congr!

/-- Transcript binding makes a changed statement fresh. Extraction then yields a valid-index
preimage satisfying the nullifier equation, `showIndex < 65535`, and `S.cfg.maxShowsCap`. -/
theorem changed_cases (ext : Extractor C) (t? : Option (BindTrace C M R))
    (h : changed S H T t? = true) :
    extractionBad S H T ext t? = true ∨
      t?.elim false (fun t => hits S t.1 (candidate H ext t)) = true := by
  classical
  cases t? with
  | none => contradiction
  | some t =>
    obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hwf, hvr⟩ := Bool.and_eq_true_iff.mp ha
    have hwf' : t.2.policy.WellFormed := of_decide_eq_true hwf
    have hne : submitted H t ≠ Target.stmt S H T t.1 := by
      intro he
      exact of_decide_eq_true hc (congrArg (fun s : Statement C => (s.ctxRed, s.chal)) he.symm)
    have hv : S.cfg.redeemSys.verify (submitted H t) t.2.proof = true := by
      simp only [IhatScheme.scheme, commitProveIHAT] at hvr
      split at hvr
      · rename_i hguard
        exact (Bool.and_eq_true_iff.mp hguard).2
      · contradiction
    cases hw : ext (submitted H t) t.2.proof with
    | none => exact .inl (by simp [extractionBad, hne, hv, hw])
    | some w =>
      by_cases hr : S.cfg.redeemSys.rel (submitted H t) w
      · right
        have hrel := (S.cfg.redeemRel_iff _ _).mp hr
        have hlt : w.showIndex < 65535 :=
          lt_of_lt_of_le hrel.showIndex_lt hwf'.presentationLimit_le
        have hcap : withinCap S.cfg.maxShowsCap (w.showIndex + 1) = true := by
          have hmc := hrel.maxShows_cap
          have hsl := hrel.showIndex_lt
          cases hc' : S.cfg.maxShowsCap with
          | none => rfl
          | some cap =>
            simp only [withinCap, hc', decide_eq_true_eq] at hmc ⊢
            omega
        simp only [Option.elim_some, candidate, hw, Option.map_some, hits, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hlt, hcap⟩, hrel.nf_eq⟩
      · exact .inl (by simp [extractionBad, hne, hv, hw, hr])

/-- **S3 non-malleability.** At most one honest proof query, at most one simulated valid
statement, and one valid-index preimage target. No term assumes that the hash of an origin or an
issuance request is injective. `extractReduction` and `bindingZK` do not call `ext`, while
`preimageReduction` calls both `simProve` and the plain-model stateless `ext` (no running-time
bound; Fiat-Shamir VOLEitH requires a separate random-oracle bridge). -/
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
