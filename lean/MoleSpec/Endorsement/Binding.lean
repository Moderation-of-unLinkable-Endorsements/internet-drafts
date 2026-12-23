module

public import MoleSpec.Endorsement.GameHelpers

/-!
# Binding to the exact issuance request and Moderator

Anchor Protocol `{#security-considerations}`, Moderator Protocol "Issuance", VOLE-IHAT
`{#redemption}`. Focus on a single honest Client presentation. The network sees the issuance
commitment (not the opening) and, when issuance completes, the entire presentation. It submits a
well-formed policy, origin, request bytes and proof with **that same nullifier**. The issuing
Anchor may carry arbitrary auxiliary state and may abort on any commitment, so non-surjective or
selectively aborting malicious Anchor keys are included without vacuity.

## Scope boundaries

* **Fixed target:** `Target.policy` holds fixed Anchor public keys, and `Target` is chosen before
  sampling the Client's per-Endorsement `nfKey` and opening. The bound is per target, not a
  simultaneous union bound across presentations.
* **Single show:** the adversary sees no sibling presentations of the same multishow key `nfKey`.
* **Same nullifier only:** the game does not cover an attacker turning `(nf₁, pf₁)` into
  `(nf₂, pf₂)` with `nf₂ ≠ nf₁` on an honest Client's grant.
* **Stored issuer index:** `Target.input` passes `T.issuer.val` directly, matching Anchor Protocol
  `{#vole-ihat-finalization}`. `bindingTrace_eval_eq_scheme` shows exact distributional agreement
  with `S.scheme.{issueReq, finalizeIssue, redeemReq}` under `IhatScheme.UniqueVerifier`; without
  it, `commitProveIHAT.redeemReq`'s `findLastMatchIdx?` scan may pick a later verifying key.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK]

/-- An honest presentation to be protected. Its selected issuer and show index are private. -/
structure Target (S : IhatScheme C) (M R : Type) where
  /-- Intended canonical Moderator origin and exact `IssuanceRequest` bytes. -/
  intent : M × R
  /-- Moderator Endorsement policy under which the honest Client redeems. -/
  policy : EndorsementPolicy C.PK C.Context
  /-- Position of the issuing Anchor in `policy.anchorSet`. -/
  issuer : Fin policy.anchorSet.length
  /-- Private multishow index strictly below `policy.presentationLimit`. -/
  index : Fin policy.presentationLimit
  /-- The target policy satisfies the Moderator Protocol's well-formedness rules. -/
  valid : policy.WellFormed
  /-- The policy's presentation limit obeys the scheme's optional wire cap. -/
  showCap : withinCap S.cfg.maxShowsCap policy.presentationLimit = true
  /-- The policy's Anchor Set size obeys the scheme's optional wire cap. -/
  anchorCap : withinCap S.cfg.maxAnchorsCap policy.anchorSet.length = true

/-- The candidate proof with its purported destination and original unparsed request bytes. -/
structure Submission (C : IhatCarriers) (M R : Type) where
  /-- Purported canonical Moderator origin and unparsed `IssuanceRequest` bytes. -/
  intent : M × R
  /-- Endorsement policy claimed for verifying the candidate presentation. -/
  policy : EndorsementPolicy C.PK C.Context
  /-- Candidate redemption proof paired with the target's nullifier. -/
  proof : C.RedeemProof

variable (S : IhatScheme C) (H : Binding C M R) (T : Target S M R)

/-- An abortable Anchor response and network continuation. `finish` may include any locally run
issuance oracles. Only a successfully finalized target is presented; if `issue` returns `none`,
the Client aborts and no presentation is emitted. No honest opening goes to `finish`. -/
structure Binder (S : IhatScheme C) (T : Target S M R) (σ : Type) where
  /-- Respond to the blinded commitment with retained state and either a verified signature or
  `none` to abort issuance. -/
  issue : (c : C.Com) → ProbComp (σ × Option {s : C.Sig // S.cfg.mint.sig.verify
    (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
  /-- Produce a candidate submission from the retained state and the honest presentation. -/
  finish : σ → C.Nullifier → C.RedeemProof → ProbComp (Submission C M R)

namespace Target

/-- Recompute the honest public statement. -/
def stmt (nf : C.Nullifier) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params T.policy T.intent) nf

/-- The single `Domain C` coordinate `(ctx_red, show_index)` of the target presentation. Since
`T.policy` is well formed, `T.index.val < 65535 < 65536`. -/
def coord : Domain C :=
  (H.red T.intent.1, ⟨T.index.val,
    lt_of_lt_of_le T.index.isLt (T.valid.presentationLimit_le.trans (by decide))⟩)

/-- Honest nullifier derivation depends on neither the chosen Anchor Set nor the request bytes. -/
def derive (k : C.NfKey) : C.Nullifier := deriveAt S k (coord S H T)

/-- The blind request has no redemption context. -/
def commit (k : C.NfKey) (r : C.Opening) : C.Com :=
  S.cfg.mint.com.eval ⟨k, T.policy.issuanceContext⟩ r

/-- The signature check at finalization and the selected policy yield a valid NIZK query, passing
the stored issuing Anchor index `T.issuer.val` directly (Anchor Protocol
`{#vole-ihat-finalization}`; compare `IhatScheme.redeemReq_eq` for `findLastMatchIdx?`). -/
def input (k : C.NfKey) (r : C.Opening) (s : C.Sig)
    (hs : S.cfg.mint.sig.verify T.policy.anchorSet[T.issuer]
      (S.cfg.mint.tag (commit S T k r) T.policy.issuanceContext) s = true) : ProofInput S :=
  ⟨(stmt S H T (derive S H T k), ⟨T.issuer.val, k, r, T.index.val, s⟩),
    (S.cfg.redeemRel_iff _ _).mpr
      ⟨T.valid.validAnchorSet, T.showCap, T.anchorCap, T.issuer.isLt, T.index.isLt, rfl, hs⟩⟩

end Target

variable (A : Binder S T σ)

/-- Sample the target key and opening and run the abortable issuance phase with the Anchor. -/
def prepare : ProbComp (σ × Option (ProofInput S)) := do
  let k ← S.cfg.nfKeyGen
  let r ← S.cfg.mint.com.openSample
  let z ← A.issue (Target.commit S T k r)
  return (z.1, z.2.map fun s => Target.input S H T k r s.val s.property)

/-- The terminal public evidence for a completed binding run, without the honest key or witness. -/
abbrev BindTrace (C : IhatCarriers) (M R : Type) := C.Nullifier × Submission C M R

/-- Real (`sim = false`) and simulated (`sim = true`) binding transcripts, returning `none` when
the Anchor aborts issuance. -/
def bindingTrace (sim : Bool) : ProbComp (Option (BindTrace C M R)) := do
  let z ← prepare S H T A
  match z.2 with
  | none => return none
  | some q =>
    let p := q.val
    let pf ← if sim then S.cfg.redeemSys.simProve p.1 else S.cfg.redeemSys.prove p.1 p.2
    return some (p.1.nf, ← A.finish z.1 p.1.nf pf)

/-- The real binding transcript expressed directly through `S.scheme.issueReq`,
`S.scheme.finalizeIssue`, and `S.scheme.redeemReq`. Only `req.c` is handed to `A.issue`, since
issuance is proof-free and `req.proof` is ignored. -/
def schemeBindingTrace : ProbComp (Option (BindTrace C M R)) := do
  let (pend, req) ← S.scheme.issueReq T.policy.issuanceContext
  let (st, resp?) ← A.issue req.c
  let some s := resp? | return none
  let some tok := S.scheme.finalizeIssue pend T.policy.anchorSet[T.issuer]
    T.policy.issuanceContext s.val | return none
  let some rreq ← S.scheme.redeemReq tok (H.params T.policy T.intent) T.index.val | return none
  return some (rreq.nf, ← A.finish st rreq.nf rreq.proof)

/-- Under `IhatScheme.UniqueVerifier` on `T.policy.anchorSet`, `bindingTrace ... false` has the
exact same distribution as running `S.scheme.{issueReq, finalizeIssue, redeemReq}` directly.
Without `UniqueVerifier`, `S.scheme.redeemReq` chooses the *last* verifying key via
`findLastMatchIdx?`, whereas `bindingTrace` uses the stored index `T.issuer`. -/
theorem bindingTrace_eval_eq_scheme (huniq : S.UniqueVerifier T.policy.anchorSet) :
    (bindingTrace S H T A false).eval = (schemeBindingTrace S H T A).eval := by
  have hiss : (S.scheme.issueReq T.policy.issuanceContext).eval.map (fun x => (x.1, x.2.c)) =
      S.cfg.nfKeyGen.eval.bind fun k =>
        S.cfg.mint.com.openSample.eval.map fun r =>
          (⟨k, r, Target.commit S T k r⟩, Target.commit S T k r) := by
    simp only [IhatScheme.scheme, commitProveIHAT, Target.commit, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rfl
  let cont : IhatPendingToken C.NfKey C.Com C.Opening × C.Com →
      PMF (Option (BindTrace C M R)) := fun pr =>
    (do
      let (st, resp?) ← A.issue pr.2
      let some s := resp? | return none
      let some tok := S.scheme.finalizeIssue pr.1 T.policy.anchorSet[T.issuer]
        T.policy.issuanceContext s.val | return none
      let some rreq ← S.scheme.redeemReq tok (H.params T.policy T.intent) T.index.val | return none
      return some (rreq.nf, ← A.finish st rreq.nf rreq.proof)).eval
  have hrhs : (schemeBindingTrace S H T A).eval =
      ((S.scheme.issueReq T.policy.issuanceContext).eval.map fun x => (x.1, x.2.c)).bind cont := by
    rw [PMF.bind_map, schemeBindingTrace, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨pend, req⟩ => congrArg ProbComp.eval
      (bind_congr fun ⟨st, resp?⟩ => ?_))
    cases resp? with
    | none => rfl
    | some s =>
      dsimp only
      cases S.scheme.finalizeIssue pend T.policy.anchorSet[T.issuer]
          T.policy.issuanceContext s.val with
      | none => rfl
      | some tok => exact bind_congr fun rreq? => by cases rreq? <;> rfl
  rw [hrhs, hiss]
  simp only [bindingTrace, prepare, cont, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.bind_map, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
  refine congrArg _ (funext fun ⟨st, resp?⟩ => ?_)
  cases resp? with
  | none => simp [ProbComp.eval_pure]
  | some s =>
    have hfin : S.scheme.finalizeIssue ⟨k, r, Target.commit S T k r⟩ T.policy.anchorSet[T.issuer]
        T.policy.issuanceContext s.val = some ⟨k, r, s.val⟩ := by
      simp only [IhatScheme.scheme, commitProveIHAT, s.property, ↓reduceIte]
    have hcaps : S.cfg.withinCaps (H.params T.policy T.intent) = true := by
      simp [IhatConfig.withinCaps, Binding.params, T.showCap, T.anchorCap]
    have hred := S.redeemReq_eq ⟨k, r, s.val⟩ (H.params T.policy T.intent) T.issuer T.index.val
      T.valid.validAnchorSet hcaps T.index.isLt s.property huniq
    simp only [Option.map_some, hfin, hred, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
    rfl

/-- The receiving Moderator recomputes both hashes before verifying the candidate proof. -/
def submitted (t : BindTrace C M R) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params t.2.policy t.2.intent) t.1

/-- Accepting the candidate with the target nullifier under a well-formed policy. -/
def accepts (t : BindTrace C M R) : Bool :=
  decide t.2.policy.WellFormed &&
    (S.scheme.verifyRedeem (H.params t.2.policy t.2.intent) ⟨t.1, t.2.proof⟩).isSome

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- Non-malleability event: issuance completed, the public binding fields changed, and
verification still succeeded under a well-formed policy. An issuance abort evaluates to `false`. -/
def changed : Option (BindTrace C M R) → Bool
  | none => false
  | some t => accepts S H t && decide (H.bind T.intent ≠ H.bind t.2.intent)

/-- Probability of a successful change to the bound transcript. -/
noncomputable def ihatMalleateAdv : ℝ≥0 :=
  Experiment.succProbability (changed S H T <$> bindingTrace S H T A false)

variable [DecidableEq M] [DecidableEq R]

/-- The concrete collision finder returns the two unparsed inputs, not just the digest (returning
the trivial non-colliding pair `(T.intent, T.intent)` if issuance aborts). A collision of `bind`
is either a collision of the truncated origin hash, or (at the same origin) a collision of the
challenge digest on different request bytes. -/
def collisionFinder : ProbComp ((M × R) × (M × R)) :=
  (fun t? => match t? with
    | none => (T.intent, T.intent)
    | some t => (T.intent, t.2.intent)) <$> bindingTrace S H T A false

/-- Collision-resistance game on the fixed, unkeyed two-stage binding function `H`. This is a
concrete reduction target for an explicit finder `B`, not an asymptotic keyed collision-resistant
hash-family game. -/
noncomputable def crAdv (B : ProbComp ((M × R) × (M × R))) : ℝ≥0 :=
  Experiment.succProbability ((fun x => decide (x.1 ≠ x.2 ∧ H.bind x.1 = H.bind x.2)) <$> B)

omit [DecidableEq C.PK] in
/-- Split the concrete hash term into the truncated origin hash and the full challenge hash at the
same origin. The same run supplies both pairs; there are no extra calls to the Client. -/
theorem crAdv_le (B : ProbComp ((M × R) × (M × R))) : crAdv H B ≤
    Experiment.succProbability ((fun x => decide (x.1.1 ≠ x.2.1 ∧ H.red x.1.1 = H.red x.2.1))
      <$> B) +
    Experiment.succProbability ((fun x => decide (x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2 ∧
      H.digest (H.red x.1.1) x.1.2 = H.digest (H.red x.2.1) x.2.2)) <$> B) := by
  apply test_union
  rintro ⟨⟨m, r⟩, ⟨m', r'⟩⟩ h
  simp only [Binding.bind, decide_eq_true_eq, Prod.mk.injEq, ne_eq] at h ⊢
  by_cases he : m = m'
  · exact .inr ⟨he, fun hr => h.1 ⟨he, hr⟩, h.2.2⟩
  · exact .inl ⟨he, h.2.1⟩

/-- Request binding (`field = Prod.snd`) or Moderator binding (`field = Prod.fst`). Issuance
aborts evaluate to `false`. -/
def bindingGame {X : Type} [DecidableEq X] (field : M × R → X) : Experiment :=
  (fun t? => match t? with
    | none => false
    | some t => accepts S H t && decide (field T.intent ≠ field t.2.intent)) <$>
    bindingTrace S H T A false

/-- A field mismatch gives either a verified transcript change or two distinct hash inputs. -/
theorem bindingGame_le {X : Type} [DecidableEq X] (field : M × R → X) :
    Experiment.succProbability (bindingGame S H T A field) ≤
      ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) := by
  unfold bindingGame ihatMalleateAdv crAdv collisionFinder
  rw [Functor.map_map]
  apply test_union
  rintro (_ | t) ht
  · contradiction
  · simp only [changed, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    by_cases he : H.bind T.intent = H.bind t.2.intent
    · exact .inr ⟨fun e => ht.2 (congrArg _ e), he⟩
    · exact .inl ⟨ht.1, he⟩

omit [DecidableEq M] [DecidableEq R] in
/-- Idealized binding for an injective transcript encoding. -/
theorem bindingGame_ideal {X : Type} [DecidableEq X] (field : M × R → X)
    (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A field) ≤ ihatMalleateAdv S H T A := by
  apply test_mono
  rintro (_ | t) ht
  · contradiction
  · simp only [changed, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, fun e => ht.2 (congrArg _ (hinj e))⟩

/-- **S3a**, concrete: the exact Credential `IssuanceRequest` bytes match. Fixed-target,
single-show (no sibling presentations of the same key), and same-nullifier only; covers aborting
and non-surjective Anchor keys. -/
theorem S3a : Experiment.succProbability (bindingGame S H T A Prod.snd) ≤
    ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) :=
  bindingGame_le S H T A _

/-- **S3b**, concrete: the intended Moderator origin matches. Fixed-target, single-show (no
sibling presentations of the same key), and same-nullifier only; covers aborting and
non-surjective Anchor keys. -/
theorem S3b : Experiment.succProbability (bindingGame S H T A Prod.fst) ≤
    ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) :=
  bindingGame_le S H T A _

omit [DecidableEq M] in
/-- **S3a** for an ideal injective binding function (same fixed-target, single-show,
same-nullifier scope as `S3a`). -/
theorem S3a_ideal (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A Prod.snd) ≤ ihatMalleateAdv S H T A :=
  bindingGame_ideal S H T A _ hinj

omit [DecidableEq R] in
/-- **S3b** for an ideal injective binding function (same fixed-target, single-show,
same-nullifier scope as `S3b`). -/
theorem S3b_ideal (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A Prod.fst) ≤ ihatMalleateAdv S H T A :=
  bindingGame_ideal S H T A _ hinj

end MoleSpec.Endorsement
