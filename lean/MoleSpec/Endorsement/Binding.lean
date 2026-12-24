module

public import MoleSpec.Endorsement.GameHelpers
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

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
* **Stored issuer index:** `Target.input` and `bindingTrace` pass `T.issuer.val` directly,
  following the draft's stored-`pk` rule (Anchor Protocol `{#vole-ihat-finalization}`). Against a
  full-request `SchemeBinder` receiving the entire `IhatIssueRequest` (reduced to `Binder` via
  `IhatScheme.emptyProof` and `IhatScheme.issueReq_eval`), `bindingTrace_eval_eq_scheme` shows
  exact distributional agreement with `S.scheme.{issueReq, finalizeIssue, redeemReq}` whenever no
  later Anchor in `T.policy.anchorSet` verifies a supported returned signature, and
  `bindingTrace_scheme_advantage_le` unconditionally bounds any observer's distinguishing
  advantage by the probability of such a later-Anchor verification (`bindingLaterVerify`).
  Universal `IhatScheme.UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys,
  so it is kept only as the optional corollary `bindingTrace_eval_eq_scheme_of_unique`.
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

/-- A full-request variant of `Binder` whose (possibly malicious) Anchor receives the entire
`IhatIssueRequest` (including `req.proof`) produced by `S.scheme.issueReq`, not merely `req.c`. -/
structure SchemeBinder (S : IhatScheme C) (T : Target S M R) (σ : Type) where
  /-- Respond to the full wire issuance request with retained state and either a verified
  signature on `tag req.c ctx_iss` or `none` to abort issuance. -/
  issue : (req : IhatIssueRequest C.Com C.IssueProof) →
    ProbComp (σ × Option {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag req.c T.policy.issuanceContext) s = true})
  /-- Produce a candidate submission from the retained state and the honest presentation. -/
  finish : σ → C.Nullifier → C.RedeemProof → ProbComp (Submission C M R)

/-- Restrict a full-request `SchemeBinder` to a commitment-only `Binder` by supplying the fixed
issuance proof `pf₀` (unique by `IhatScheme.emptyProof`; nonempty by
`IhatScheme.issueProof_nonempty`). -/
def SchemeBinder.toBinder {S : IhatScheme C} {T : Target S M R}
    (B : SchemeBinder S T σ) (pf₀ : C.IssueProof) : Binder S T σ :=
  ⟨fun c => B.issue ⟨c, pf₀⟩, B.finish⟩

/-- The real binding transcript expressed directly through `S.scheme.issueReq`,
`S.scheme.finalizeIssue`, and `S.scheme.redeemReq`. The Anchor `B.issue` receives the **full**
`IhatIssueRequest` `req` (including `req.proof`). -/
def schemeBindingTrace (B : SchemeBinder S T σ) : ProbComp (Option (BindTrace C M R)) := do
  let (pend, req) ← S.scheme.issueReq T.policy.issuanceContext
  let (st, resp?) ← B.issue req
  let some s := resp? | return none
  let some tok := S.scheme.finalizeIssue pend T.policy.anchorSet[T.issuer]
    T.policy.issuanceContext s.val | return none
  let some rreq ← S.scheme.redeemReq tok (H.params T.policy T.intent) T.index.val | return none
  return some (rreq.nf, ← B.finish st rreq.nf rreq.proof)

/-- Experiment testing whether the signature returned by `B.issue` on an honest
`S.scheme.issueReq` output also verifies under some Anchor strictly after `T.issuer` in
`T.policy.anchorSet`. Returns `false` when issuance aborts. -/
def bindingLaterVerify (B : SchemeBinder S T σ) : Experiment := do
  let (_, req) ← S.scheme.issueReq T.policy.issuanceContext
  let (_, resp?) ← B.issue req
  match resp? with
  | none => return false
  | some s =>
    return S.hasLaterVerifier T.policy.anchorSet T.issuer
      (S.cfg.mint.tag req.c T.policy.issuanceContext) s.val

private theorem binding_finalize_redeem (k : C.NfKey) (r : C.Opening)
    (s : {s : C.Sig // S.cfg.mint.sig.verify T.policy.anchorSet[T.issuer]
      (S.cfg.mint.tag (Target.commit S T k r) T.policy.issuanceContext) s = true})
    (hlast : S.NoLaterVerifier T.policy.anchorSet T.issuer
      (S.cfg.mint.tag (Target.commit S T k r) T.policy.issuanceContext) s.val) :
    S.scheme.finalizeIssue ⟨k, r, S.cfg.mint.com.eval ⟨k, T.policy.issuanceContext⟩ r⟩
        T.policy.anchorSet[T.issuer] T.policy.issuanceContext s.val = some ⟨k, r, s.val⟩ ∧
      S.scheme.redeemReq ⟨k, r, s.val⟩ (H.params T.policy T.intent) T.index.val =
        (fun pf => some ⟨Target.derive S H T k, pf⟩) <$>
          S.cfg.redeemSys.prove (Target.stmt S H T (Target.derive S H T k))
            ⟨T.issuer.val, k, r, T.index.val, s.val⟩ := by
  refine ⟨by
    change (if S.cfg.mint.sig.verify T.policy.anchorSet[T.issuer]
      (S.cfg.mint.tag (Target.commit S T k r) T.policy.issuanceContext) s.val = true
      then some (IhatToken.mk k r s.val) else none) = some (IhatToken.mk k r s.val)
    exact ite_eq_left s.property, ?_⟩
  have hcaps : S.cfg.withinCaps (H.params T.policy T.intent) = true := by
    simp [IhatConfig.withinCaps, Binding.params, T.showCap, T.anchorCap]
  exact S.redeemReq_eq ⟨k, r, s.val⟩ (H.params T.policy T.intent) T.issuer T.index.val
    T.valid.validAnchorSet hcaps T.index.isLt s.property hlast

/-- Exact distributional bridge between `bindingTrace` (run with `B.toBinder pf₀`, i.e.
`fun c => B.issue ⟨c, pf₀⟩`) and `schemeBindingTrace` (passing the full `IhatIssueRequest` to
`B.issue`), assuming no Anchor strictly after `T.issuer` verifies any signature in the support of
`B.issue` on honest requests. `S.issueReq_eval` eliminates `req.proof` using `S.emptyProof` (and
`S.issueProof_nonempty T.policy.issuanceContext` guarantees `pf₀` exists). Because `bindingTrace`
follows the draft's stored-`pk` rule (`{#vole-ihat-finalization}`) while `S.scheme.redeemReq` uses
`findLastMatchIdx?`, see `bindingTrace_scheme_advantage_le` for the unconditional bound when
rare later-Anchor collisions remain in the support (as in `uov-Ip` for `|anchors| ≥ 2`, where
universal `UniqueVerifier` fails even on honest keys). -/
theorem bindingTrace_eval_eq_scheme (B : SchemeBinder S T σ) (pf₀ : C.IssueProof)
    (hlast : ∀ k ∈ S.cfg.nfKeyGen.eval.support,
      ∀ r ∈ S.cfg.mint.com.openSample.eval.support,
      ∀ st s, (st, some s) ∈ (B.issue ⟨Target.commit S T k r, pf₀⟩).eval.support →
        S.NoLaterVerifier T.policy.anchorSet T.issuer
          (S.cfg.mint.tag (Target.commit S T k r) T.policy.issuanceContext) s.val) :
    (bindingTrace S H T (B.toBinder pf₀) false).eval = (schemeBindingTrace S H T B).eval := by
  simp only [bindingTrace, prepare, SchemeBinder.toBinder, schemeBindingTrace,
    ProbComp.eval_bind, S.issueReq_eval T.policy.issuanceContext pf₀, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨st, resp?⟩ hz => ?_
  cases resp? with
  | none => rfl
  | some s =>
    obtain ⟨hfin, hred⟩ := binding_finalize_redeem S H T k r s (hlast k hk r hr st s hz)
    simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, hfin, hred, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rfl

/-- Unconditional distinguishing bound between `bindingTrace` (following the draft's stored-`pk`
rule, run with `B.toBinder pf₀`) and the full-request `schemeBindingTrace` (using
`S.scheme.redeemReq`'s `findLastMatchIdx?`). For every observer `D`, the advantage is at most the
probability that `B.issue` returns a signature also verified by some Anchor strictly after
`T.issuer` (`bindingLaterVerify`). Unlike universal `UniqueVerifier` (which fails for `uov-Ip` at
`|anchors| ≥ 2` even on honest keys), this bound is unconditional and non-vacuous; `pf₀` always
exists by `S.issueProof_nonempty T.policy.issuanceContext`. -/
theorem bindingTrace_scheme_advantage_le (B : SchemeBinder S T σ) (pf₀ : C.IssueProof)
    (D : Option (BindTrace C M R) → Experiment) :
    Experiment.advantage (bindingTrace S H T (B.toBinder pf₀) false >>= D)
      (schemeBindingTrace S H T B >>= D) ≤
      Experiment.succProbability (bindingLaterVerify S T B) := by
  simp only [Experiment.advantage, Experiment.succProbability, bindingTrace, prepare,
    SchemeBinder.toBinder, schemeBindingTrace, bindingLaterVerify, ProbComp.eval_bind,
    S.issueReq_eval T.policy.issuanceContext pf₀, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun k _ => ?_
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun r _ => ?_
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun ⟨st, resp?⟩ _ => ?_
  cases resp? with
  | none =>
    simp only [Option.map_none, ProbComp.eval_pure, PMF.pure_bind, Game.advantage_self]
    exact zero_le
  | some s =>
    dsimp only [Option.map_some]
    cases hbad : S.hasLaterVerifier T.policy.anchorSet T.issuer
        (S.cfg.mint.tag (Target.commit S T k r) T.policy.issuanceContext) s.val with
    | true =>
      unfold Target.commit at hbad
      simpa only [hbad, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply,
        ↓reduceIte, ENNReal.toNNReal_one] using Game.advantage_le_one _ _
    | false =>
      obtain ⟨hfin, hred⟩ := binding_finalize_redeem S H T k r s
        ((S.hasLaterVerifier_eq_false_iff _ _ _ _).mp hbad)
      simp only [Bool.false_eq_true, ↓reduceIte, hfin, hred, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      exact (Game.advantage_self _).le.trans zero_le

/-- Optional corollary of `bindingTrace_eval_eq_scheme` under universal `IhatScheme.UniqueVerifier`
(for example, singleton Anchor Sets or schemes whose signatures embed the public key). Note that
`UniqueVerifier` fails for `|anchors| ≥ 2` in `uov-Ip` even on honest keys; prefer
`bindingTrace_scheme_advantage_le` or `bindingTrace_eval_eq_scheme` in general. -/
theorem bindingTrace_eval_eq_scheme_of_unique (B : SchemeBinder S T σ) (pf₀ : C.IssueProof)
    (huniq : S.UniqueVerifier T.policy.anchorSet) :
    (bindingTrace S H T (B.toBinder pf₀) false).eval = (schemeBindingTrace S H T B).eval :=
  bindingTrace_eval_eq_scheme S H T B pf₀ fun _ _ _ _ _ s _ =>
    huniq.noLaterVerifier s.property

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
