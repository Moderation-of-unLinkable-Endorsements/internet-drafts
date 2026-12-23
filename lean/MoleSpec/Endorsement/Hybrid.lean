module

public import MoleSpec.Endorsement.Schedule
public import MoleSpec.Endorsement.Hiding
public import MoleSpec.Endorsement.RandomFunction

/-!
# Simulating an Endorsement batch

Anchor Protocol `{#privacy-considerations}`, VOLE-IHAT `{#security}`. The simulated proofs depend
only on their public statements, not on the secret keys, openings, signatures, issuer indices or
show indices. This makes the next two replacements possible *in this order*: hide the committed
keys, then replace their derived values. The terminal test can inspect extra PRF answers for a
reduction; the adversary sees only `View`.

`realView` samples each token key via `OracleComp.replicateFin u S.cfg.nfKeyGen` and uses
`S.eval_replicateFin_nfKeyGen` in `commitment_hop` to transition to the uniform vector law of
`game2`. `realView_eval_eq_scheme` connects `realView` to `S.scheme.{issueReq, finalizeIssue,
redeemReq}` under `IhatScheme.UniqueVerifier` on every policy's Anchor Set (accounting for
`commitProveIHAT.redeemReq`'s `findLastMatchIdx?` scan).
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

/-- Collect a finite tuple of optional results, returning `none` if any entry is `none`. -/
def allSome {n : ℕ} {α : Type} (f : Fin n → Option α) : Option (Fin n → α) :=
  if h : ∀ i, (f i).isSome then some fun i => (f i).get (h i) else none

/-- One request to the proof oracle per presentation for an arbitrary `Plan`. Each slot's key is
sampled independently from `S.cfg.nfKeyGen`. The program retains the keys privately so the
challenger can check a key guess; neither keys nor opening randomness occur in `View`. -/
def Plan.viewProgram {C : IhatCarriers} [DecidableEq C.PK] {M R σ : Type} {u v : ℕ}
    {S : IhatScheme C} {H : Binding C M R} (P : Plan S H u v) (A : PlanIssuers P σ) (b : Bool) :
    ProbOracleComp (fun _ : ProofInput S => C.RedeemProof)
      ((Fin u → C.NfKey) × View C v σ) := do
  let k ← ProbOracleComp.sample (OracleComp.replicateFin u S.cfg.nfKeyGen)
  let r ← ProbOracleComp.sample (OracleComp.replicateFin u S.cfg.mint.com.openSample)
  let z ← ProbOracleComp.sample (A (P.blind k r))
  match z.2 with
  | none => return (k, z.1, none)
  | some s =>
    let pf ← OracleComp.pi fun i => ProbOracleComp.query
      (spec := fun _ : ProofInput S => C.RedeemProof) (P.proofInput b k r s i)
    return (k, z.1, some fun i => ⟨(P.proofInput b k r s i).val.1.nf, pf i⟩)

variable {C : IhatCarriers} [DecidableEq C.PK] [Fintype C.NfKey] [Nonempty C.NfKey]
  {M R σ : Type} {u v w : ℕ} {H : Binding C M R} (S : IhatPrivScheme C)
  (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (b : Bool)

/-- `Plan.viewProgram` specialized to an admissible `Schedule`. -/
def viewProgram : ProbOracleComp (fun _ : ProofInput S.toIhatScheme => C.RedeemProof)
    ((Fin u → C.NfKey) × View C v σ) :=
  P.toPlan.viewProgram A b

/-- The actual distribution of the private keys and public view in the batch game. -/
def realView : ProbComp ((Fin u → C.NfKey) × View C v σ) :=
  (viewProgram S P A b).run fun q => S.cfg.redeemSys.prove q.val.1 q.val.2

/-- The real batch transcript expressed directly through `S.scheme.issueReq`,
`S.scheme.finalizeIssue`, and `S.scheme.redeemReq`. Only each `req.c` is handed to `A`, since
issuance is proof-free and `req.proof` is ignored. -/
def schemeRealView : ProbComp ((Fin u → C.NfKey) × View C v σ) := do
  let issued ← OracleComp.pi fun j => S.scheme.issueReq (P.epoch j)
  let keys := fun j => (issued j).1.nfKey
  let (st, resp?) ← A (fun j => (issued j).2.c)
  let some s := resp? | return (keys, st, none)
  let some toks := allSome fun j =>
      S.scheme.finalizeIssue (issued j).1 (P.pk j) (P.epoch j) (s.val j)
    | return (keys, st, none)
  let rreqs? ← OracleComp.pi fun i =>
    S.scheme.redeemReq (toks (P.slot b i)) (H.params (P.policy i) (P.intent i)) (P.index b i).val
  return (keys, st, allSome rreqs?)

/-- Under `IhatScheme.UniqueVerifier` on every policy's Anchor Set, `realView` has the exact same
distribution as running `S.scheme.{issueReq, finalizeIssue, redeemReq}` directly. Without
`UniqueVerifier`, `S.scheme.redeemReq` selects the *last* verifying key via `findLastMatchIdx?`,
whereas `realView` passes the stored issuing index `P.issuer b i` (Anchor Protocol
`{#vole-ihat-finalization}`). -/
theorem realView_eval_eq_scheme (huniq : ∀ i, S.UniqueVerifier (P.policy i).anchorSet) :
    (realView S P A b).eval = (schemeRealView S P A b).eval := by
  have hmap : (ProbComp.eval (OracleComp.pi fun j => S.scheme.issueReq (P.epoch j))).map
      (fun issued j => ((issued j).1, (issued j).2.c)) =
      (ProbComp.eval (OracleComp.replicateFin u S.cfg.nfKeyGen)).bind fun k =>
        (ProbComp.eval (OracleComp.replicateFin u S.cfg.mint.com.openSample)).map fun r j =>
          (⟨k j, r j, P.blind k r j⟩, P.blind k r j) := by
    rw [← ProbComp.eval_pi_map (fun j => S.scheme.issueReq (P.epoch j))
      (fun _ x => (x.1, x.2.c))]
    have hstep : ∀ j, ProbComp.eval ((fun x : IhatPendingToken C.NfKey C.Com C.Opening ×
          IhatIssueRequest C.Com C.IssueProof => (x.1, x.2.c)) <$>
          S.scheme.issueReq (P.epoch j)) =
        ProbComp.eval (S.cfg.nfKeyGen >>= fun k =>
          (fun r => (IhatPendingToken.mk k r (S.cfg.mint.com.eval ⟨k, P.epoch j⟩ r),
            S.cfg.mint.com.eval ⟨k, P.epoch j⟩ r)) <$> S.cfg.mint.com.openSample) := by
      intro j
      simp only [IhatScheme.scheme, commitProveIHAT, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
      rfl
    rw [ProbComp.eval_pi_congr hstep, ProbComp.eval_pi_bind, OracleComp.replicateFin_eq_pi,
      OracleComp.replicateFin_eq_pi]
    exact congrArg _ (funext fun k => ProbComp.eval_pi_map _ _)
  let cont : (Fin u → IhatPendingToken C.NfKey C.Com C.Opening × C.Com) →
      PMF ((Fin u → C.NfKey) × View C v σ) := fun pr =>
    (do
      let keys := fun j => (pr j).1.nfKey
      let (st, resp?) ← A (fun j => (pr j).2)
      let some s := resp? | return (keys, st, none)
      let some toks := allSome fun j =>
          S.scheme.finalizeIssue (pr j).1 (P.pk j) (P.epoch j) (s.val j)
        | return (keys, st, none)
      let rreqs? ← OracleComp.pi fun i =>
        S.scheme.redeemReq (toks (P.slot b i)) (H.params (P.policy i) (P.intent i))
          (P.index b i).val
      return (keys, st, allSome rreqs?)).eval
  have hrhs : (schemeRealView S P A b).eval =
      ((ProbComp.eval (OracleComp.pi fun j => S.scheme.issueReq (P.epoch j))).map
        fun issued j => ((issued j).1, (issued j).2.c)).bind cont := by
    rw [PMF.bind_map, schemeRealView, ProbComp.eval_bind]
    refine congrArg _ (funext fun issued => congrArg ProbComp.eval
      (bind_congr fun ⟨st, resp?⟩ => ?_))
    cases resp? with
    | none => rfl
    | some s =>
      dsimp only
      cases allSome fun j =>
          S.scheme.finalizeIssue (issued j).1 (P.pk j) (P.epoch j) (s.val j) <;> rfl
  rw [hrhs, hmap]
  simp only [realView, viewProgram, Plan.viewProgram, cont, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
  refine congrArg _ (funext fun ⟨st, resp?⟩ => ?_)
  cases resp? with
  | none => simp [ProbOracleComp.run_pure]
  | some s =>
    have hfin : (fun j => S.scheme.finalizeIssue ⟨k j, r j, P.blind k r j⟩ (P.pk j) (P.epoch j)
        (s.val j)) = fun j => some ⟨k j, r j, s.val j⟩ := by
      funext j
      simp [IhatScheme.scheme, commitProveIHAT, s.property j]
    have hred : ∀ i, S.scheme.redeemReq ⟨k (P.slot b i), r (P.slot b i), s.val (P.slot b i)⟩
        (H.params (P.policy i) (P.intent i)) (P.index b i).val =
        (fun pf => some ⟨P.nullifier b k i, pf⟩) <$>
          S.cfg.redeemSys.prove (P.proofInput b k r s i).val.1
            (P.proofInput b k r s i).val.2 := by
      intro i
      have hcaps : S.cfg.withinCaps (H.params (P.policy i) (P.intent i)) = true := by
        simp [IhatConfig.withinCaps, Binding.params, P.showCap i, P.anchorCap i]
      have hsig : S.cfg.mint.sig.verify (P.policy i).anchorSet[P.issuer b i]
          (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k (P.slot b i), (P.policy i).issuanceContext⟩
            (r (P.slot b i))) (P.policy i).issuanceContext) (s.val (P.slot b i)) = true := by
        rw [P.member, P.sameEpoch]
        exact s.property (P.slot b i)
      exact S.redeemReq_eq _ (H.params (P.policy i) (P.intent i)) (P.issuer b i) (P.index b i).val
        (P.valid i).validAnchorSet hcaps (P.inRange b i) hsig (huniq i)
    dsimp only
    rw [hfin]
    simp only [allSome, Option.isSome_some, implies_true, ↓reduceDIte, Option.get_some,
      hred, ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pi_map, PMF.bind_map,
      Function.comp_def]
    rfl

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

/-- Game 0: real keys (sampled via `S.cfg.nfKeyGen`), blinded requests and proofs. -/
def game0 : Experiment := do
  let z ← realView S P A b
  test (outputs (deriveAt S.toIhatScheme) L.query z.1) z.2

/-- One distinguisher for both proof oracles. -/
def privacyZK : ProbOracleComp (fun _ : ProofInput S.toIhatScheme => C.RedeemProof) Bool := do
  let z ← viewProgram S P A b
  ProbOracleComp.sample (test (outputs (deriveAt S.toIhatScheme) L.query z.1) z.2)

/-- No extra proof queries are used by the terminal test. -/
theorem privacyZK_queries : (privacyZK S P A b L test).IsQueryBounded v :=
  (viewProgram_queries S P A b).bind_zero_right fun _ => ProbOracleComp.IsQueryBounded.sample _

/-- Terminal experiment after proof simulation. -/
def afterProofs (ys : Fin w → C.Nullifier) (cs : Fin u → C.Com) : Experiment :=
  simView S P A cs (ys ∘ L.visible) >>= test ys

/-- Game 1: simulated proofs, still using `S.cfg.nfKeyGen`, true commitments and true
nullifiers. -/
def game1 : Experiment :=
  blindGame S.cfg.mint.com (OracleComp.replicateFin u S.cfg.nfKeyGen) P.message
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))

/-- Real and simulated oracle implementations coincide with Games 0 and 1 respectively. -/
theorem proof_hop : Experiment.advantage (game0 S P A b L test) (game1 S P A b L test) =
    zkAdv S.toIhatScheme (privacyZK S P A b L test) := by
  have hr : proofGame S.toIhatScheme (privacyZK S P A b L test) false = game0 S P A b L test := by
    simp [proofGame, privacyZK, game0, realView]
  have hs : proofGame S.toIhatScheme (privacyZK S P A b L test) true = game1 S P A b L test := by
    simp only [proofGame, privacyZK, viewProgram, Plan.viewProgram, ProbOracleComp.run_bind,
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

/-- Game 2: the view depends on the uniform keys only through evaluations of the nullifier PRF. -/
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

/-- The exact cost of hiding the issuance requests, sampling keys via `S.cfg.nfKeyGen`. -/
noncomputable def commitmentCost : ℝ≥0 :=
  hideCost S.cfg.mint.com (OracleComp.replicateFin u S.cfg.nfKeyGen) P.message S.dummy
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))

/-- The commitment hybrid charges `u` times single-slot hiding, and rewrites the `u` independent
`S.cfg.nfKeyGen` draws to `ProbComp.uniform (Fin u → C.NfKey)` using `S.uniformKeys`. -/
theorem commitment_hop : Experiment.advantage (game1 S P A b L test) (game2 S P A b L test) =
    commitmentCost S P A b L test := by
  have h := hiding_hop S.cfg.mint.com (OracleComp.replicateFin u S.cfg.nfKeyGen) P.message S.dummy
    (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))
  have h2 : (blindGame S.cfg.mint.com (OracleComp.replicateFin u S.cfg.nfKeyGen)
      (fun _ _ => S.dummy)
      (fun k => afterProofs S P A b L test (outputs (deriveAt S.toIhatScheme) L.query k))).eval =
      (game2 S P A b L test).eval := by
    simp only [blindGame, game2, afterHiding, ProbComp.eval_bind, S.eval_replicateFin_nfKeyGen]
  unfold Experiment.advantage at h ⊢
  rw [h2] at h
  exact h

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
