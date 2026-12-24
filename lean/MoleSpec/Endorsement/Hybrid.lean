module

public import MoleSpec.Endorsement.Schedule
public import MoleSpec.Endorsement.Hiding
public import MoleSpec.Endorsement.RandomFunction
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

/-!
# Simulating an Endorsement batch

Anchor Protocol `{#privacy-considerations}`, VOLE-IHAT `{#security}`. The simulated proofs depend
only on their public statements, not on the secret keys, openings, signatures, issuer indices or
show indices. This makes the next two replacements possible *in this order*: hide the committed
keys, then replace their derived values. The terminal test can inspect extra PRF answers for a
reduction; the adversary sees only `View`.

`realView` samples each token key via `OracleComp.replicateFin u S.cfg.nfKeyGen`, follows the
draft's stored-`pk` rule (`{#vole-ihat-finalization}`) directly, and uses
`S.eval_replicateFin_nfKeyGen` in `commitment_hop` to transition to the uniform vector law of
`game2`. Against full-request `SchemeIssuers` receiving every `IhatIssueRequest` (reduced to
`Issuers` via `IhatScheme.emptyProof` and `IhatScheme.issueReq_eval`), `realView_eval_eq_scheme`
connects `realView` to `S.scheme.{issueReq, finalizeIssue, redeemReq}` whenever no later Anchor
verifies any supported returned signature, and `realView_scheme_advantage_le` unconditionally
bounds any observer's distinguishing advantage by `realViewLaterVerify`. Universal
`IhatScheme.UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys, so it is
kept only as the optional corollary `realView_eval_eq_scheme_of_unique`.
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

/-- Joint malicious-Anchor algorithm receiving the **full** `IhatIssueRequest` (including
`req.proof`) produced by `S.scheme.issueReq` for every slot, returning retained state and either
verified signatures for all `u` slots or `none` to abort the entire batch. -/
abbrev SchemeIssuers {C : IhatCarriers} [DecidableEq C.PK] {M R : Type} {u v : ℕ}
    {S : IhatScheme C} {H : Binding C M R} (P : Plan S H u v) (σ : Type) :=
  (reqs : Fin u → IhatIssueRequest C.Com C.IssueProof) →
    ProbComp (σ × Option (P.Responses fun j => (reqs j).c))

/-- The real batch transcript expressed directly through `S.scheme.issueReq`,
`S.scheme.finalizeIssue`, and `S.scheme.redeemReq`. The Anchors `B` receive the **full**
`IhatIssueRequest` (including `req.proof`) for every slot. -/
def schemeRealView (B : SchemeIssuers P.toPlan σ) (b : Bool) :
    ProbComp ((Fin u → C.NfKey) × View C v σ) := do
  let issued ← OracleComp.pi fun j => S.scheme.issueReq (P.epoch j)
  let keys := fun j => (issued j).1.nfKey
  let (st, resp?) ← B (fun j => (issued j).2)
  let some s := resp? | return (keys, st, none)
  let some toks := allSome fun j =>
      S.scheme.finalizeIssue (issued j).1 (P.pk j) (P.epoch j) (s.val j)
    | return (keys, st, none)
  let rreqs? ← OracleComp.pi fun i =>
    S.scheme.redeemReq (toks (P.slot b i)) (H.params (P.policy i) (P.intent i)) (P.index b i).val
  return (keys, st, allSome rreqs?)

/-- Experiment testing whether, on an honest batch of `S.scheme.issueReq` outputs, `B` returns
signatures such that for some presentation `i` an Anchor strictly after `P.issuer b i` in
`(P.policy i).anchorSet` also verifies the issued `(tag, sig)`. Returns `false` on abort. -/
def realViewLaterVerify (B : SchemeIssuers P.toPlan σ) (b : Bool) : Experiment := do
  let issued ← OracleComp.pi fun j => S.scheme.issueReq (P.epoch j)
  let (_, resp?) ← B (fun j => (issued j).2)
  match resp? with
  | none => return false
  | some s =>
    return decide (∃ i : Fin v,
      S.hasLaterVerifier (P.policy i).anchorSet (P.issuer b i)
        (S.cfg.mint.tag (issued (P.slot b i)).2.c (P.epoch (P.slot b i)))
        (s.val (P.slot b i)) = true)

private theorem eval_pi_issueReq (pf₀ : C.IssueProof) :
    ProbComp.eval (OracleComp.pi fun j => S.scheme.issueReq (P.epoch j)) =
      (ProbComp.eval (OracleComp.replicateFin u S.cfg.nfKeyGen)).bind fun k =>
        (ProbComp.eval (OracleComp.replicateFin u S.cfg.mint.com.openSample)).map fun r j =>
          (⟨k j, r j, P.blind k r j⟩, ⟨P.blind k r j, pf₀⟩) := by
  rw [ProbComp.eval_pi_congr fun j => S.issueReq_eval (P.epoch j) pf₀, ProbComp.eval_pi_bind,
    OracleComp.replicateFin_eq_pi, OracleComp.replicateFin_eq_pi]
  refine congrArg _ (funext fun k => ?_)
  simp only [bind_pure_comp]
  exact ProbComp.eval_pi_map _ _

private theorem realView_finalize_redeem (b : Bool) (k : Fin u → C.NfKey)
    (r : Fin u → C.Opening) (s : P.Responses (P.blind k r))
    (hlast : ∀ i : Fin v, S.NoLaterVerifier (P.policy i).anchorSet (P.issuer b i)
      (S.cfg.mint.tag (P.blind k r (P.slot b i)) (P.epoch (P.slot b i)))
      (s.val (P.slot b i))) :
    (fun j => S.scheme.finalizeIssue ⟨k j, r j, P.blind k r j⟩ (P.pk j) (P.epoch j)
        (s.val j)) = (fun j => some ⟨k j, r j, s.val j⟩) ∧
      ∀ i, S.scheme.redeemReq ⟨k (P.slot b i), r (P.slot b i), s.val (P.slot b i)⟩
          (H.params (P.policy i) (P.intent i)) (P.index b i).val =
        (fun pf => some ⟨P.nullifier b k i, pf⟩) <$>
          S.cfg.redeemSys.prove (P.proofInput b k r s i).val.1
            (P.proofInput b k r s i).val.2 := by
  refine ⟨funext fun j => by simp [IhatScheme.scheme, commitProveIHAT, s.property j], fun i => ?_⟩
  have hcaps : S.cfg.withinCaps (H.params (P.policy i) (P.intent i)) = true := by
    simp [IhatConfig.withinCaps, Binding.params, P.showCap i, P.anchorCap i]
  have hsig : S.cfg.mint.sig.verify (P.policy i).anchorSet[P.issuer b i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k (P.slot b i), (P.policy i).issuanceContext⟩
        (r (P.slot b i))) (P.policy i).issuanceContext) (s.val (P.slot b i)) = true := by
    rw [P.member, P.sameEpoch]
    exact s.property (P.slot b i)
  have hli : ∀ j : Fin (P.policy i).anchorSet.length, P.issuer b i < j →
      S.cfg.mint.sig.verify (P.policy i).anchorSet[j]
        (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨k (P.slot b i), (P.policy i).issuanceContext⟩
          (r (P.slot b i))) (P.policy i).issuanceContext) (s.val (P.slot b i)) = false := by
    intro j hij
    rw [P.sameEpoch]
    exact hlast i j hij
  exact S.redeemReq_eq _ (H.params (P.policy i) (P.intent i)) (P.issuer b i) (P.index b i).val
    (P.valid i).validAnchorSet hcaps (P.inRange b i) hsig hli

/-- Exact distributional bridge between `realView` (run with `fun cs => B fun j => ⟨cs j, pf₀⟩`)
and `schemeRealView` (passing the full `IhatIssueRequest` vector to `B`), assuming no Anchor
strictly after `P.issuer b i` verifies any signature in the support of `B` on honest requests.
`S.issueReq_eval` eliminates every `req.proof` using `S.emptyProof` (when `0 < u`,
`S.issueProof_nonempty (P.epoch 0)` guarantees `pf₀` exists). `realView` follows the draft's
stored-`pk` rule (`{#vole-ihat-finalization}`) directly, whereas `S.scheme.redeemReq` uses
`findLastMatchIdx?`; see `realView_scheme_advantage_le` for the unconditional bound when
later-Anchor collisions remain in the support (as in `uov-Ip` for `|anchors| ≥ 2`, where universal
`UniqueVerifier` fails even on honest keys). -/
theorem realView_eval_eq_scheme (B : SchemeIssuers P.toPlan σ) (b : Bool) (pf₀ : C.IssueProof)
    (hlast : ∀ k ∈ (ProbComp.eval (OracleComp.replicateFin u S.cfg.nfKeyGen)).support,
      ∀ r ∈ (ProbComp.eval (OracleComp.replicateFin u S.cfg.mint.com.openSample)).support,
      ∀ st s, (st, some s) ∈ (B fun j => ⟨P.blind k r j, pf₀⟩).eval.support →
      ∀ i : Fin v, S.NoLaterVerifier (P.policy i).anchorSet (P.issuer b i)
        (S.cfg.mint.tag (P.blind k r (P.slot b i)) (P.epoch (P.slot b i)))
        (s.val (P.slot b i))) :
    (realView S P (fun cs => B fun j => ⟨cs j, pf₀⟩) b).eval =
      (schemeRealView S P B b).eval := by
  simp only [realView, viewProgram, Plan.viewProgram, schemeRealView, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, eval_pi_issueReq S P pf₀, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st, resp?⟩ hz => ?_
  cases resp? with
  | none => simp [ProbOracleComp.run_pure]
  | some s =>
    obtain ⟨hfin, hred⟩ := realView_finalize_redeem S P b k r s (hlast k hk r hr st s hz)
    dsimp only
    rw [hfin]
    simp only [allSome, Option.isSome_some, implies_true, ↓reduceDIte, Option.get_some,
      hred, ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pi_map, PMF.bind_map,
      Function.comp_def]
    rfl

/-- Unconditional distinguishing bound between `realView` (following the draft's stored-`pk` rule,
run with `fun cs => B fun j => ⟨cs j, pf₀⟩`) and the full-request `schemeRealView` (using
`S.scheme.redeemReq`'s `findLastMatchIdx?`). For every observer `D` (covering both `unlinkGame`
and `keyGame`), the advantage is at most the probability that some presentation's issued
signature also verifies under an Anchor strictly after `P.issuer b i` (`realViewLaterVerify`).
Unlike universal `UniqueVerifier` (which fails for `uov-Ip` at `|anchors| ≥ 2` even on honest
keys), this bound is unconditional and non-vacuous; when `0 < u`, `pf₀` exists by
`S.issueProof_nonempty (P.epoch 0)`. -/
theorem realView_scheme_advantage_le (B : SchemeIssuers P.toPlan σ) (b : Bool)
    (pf₀ : C.IssueProof) (D : (Fin u → C.NfKey) × View C v σ → Experiment) :
    Experiment.advantage (realView S P (fun cs => B fun j => ⟨cs j, pf₀⟩) b >>= D)
      (schemeRealView S P B b >>= D) ≤
      Experiment.succProbability (realViewLaterVerify S P B b) := by
  simp only [Experiment.advantage, Experiment.succProbability, realView, viewProgram,
    Plan.viewProgram, schemeRealView, realViewLaterVerify, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, eval_pi_issueReq S P pf₀, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun k _ => ?_
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun r _ => ?_
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun ⟨st, resp?⟩ _ => ?_
  cases resp? with
  | none =>
    simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind, Game.advantage_self]
    exact zero_le
  | some s =>
    dsimp only
    by_cases hbad : ∃ i : Fin v,
        S.hasLaterVerifier (P.policy i).anchorSet (P.issuer b i)
          (S.cfg.mint.tag (P.blind k r (P.slot b i)) (P.epoch (P.slot b i)))
          (s.val (P.slot b i)) = true
    · simpa only [decide_eq_true hbad, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply,
        ↓reduceIte, ENNReal.toNNReal_one] using Game.advantage_le_one _ _
    · have hnl : ∀ i : Fin v, S.NoLaterVerifier (P.policy i).anchorSet (P.issuer b i)
          (S.cfg.mint.tag (P.blind k r (P.slot b i)) (P.epoch (P.slot b i)))
          (s.val (P.slot b i)) := fun i =>
        (S.hasLaterVerifier_eq_false_iff _ _ _ _).mp
          (Bool.eq_false_iff.mpr fun ht => hbad ⟨i, ht⟩)
      obtain ⟨hfin, hred⟩ := realView_finalize_redeem S P b k r s hnl
      rw [hfin]
      simp only [allSome, Option.isSome_some, implies_true, ↓reduceDIte, Option.get_some,
        hred, ProbOracleComp.run_bind, ProbOracleComp.run_pi, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pi_map, PMF.bind_map,
        Function.comp_def]
      exact (Game.advantage_self _).le.trans zero_le

/-- Optional corollary of `realView_eval_eq_scheme` under universal `IhatScheme.UniqueVerifier`
(for example, singleton Anchor Sets or schemes whose signatures embed the public key). Note that
`UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys; prefer
`realView_scheme_advantage_le` or `realView_eval_eq_scheme` in general. -/
theorem realView_eval_eq_scheme_of_unique (B : SchemeIssuers P.toPlan σ) (b : Bool)
    (pf₀ : C.IssueProof) (huniq : ∀ i, S.UniqueVerifier (P.policy i).anchorSet) :
    (realView S P (fun cs => B fun j => ⟨cs j, pf₀⟩) b).eval =
      (schemeRealView S P B b).eval := by
  refine realView_eval_eq_scheme S P B b pf₀ fun k _ r _ _ s _ i => ?_
  refine (huniq i).noLaterVerifier ?_
  rw [P.member]
  exact s.property (P.slot b i)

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
