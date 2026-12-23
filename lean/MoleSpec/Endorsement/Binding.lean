module

public import MoleSpec.Endorsement.GameHelpers

/-!
# Binding to the exact issuance request and Moderator

Anchor Protocol `#security-considerations`, Moderator Protocol `#issuance`, VOLE-IHAT
`#redemption`. Focus on an arbitrary honest Client presentation. The network sees the issuance
commitment and the entire presentation. It submits a policy, origin, request bytes and proof
with **that same nullifier**. Other
nullifiers are outside this event. A signature response may carry arbitrary auxiliary state.
The target is fixed before key generation; the bound is per target, not a simultaneous union.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent
open scoped NNReal

variable {C : IhatCarriers} {M R σ : Type} [DecidableEq C.PK]

/-- An honest presentation to be protected. Its selected issuer and show index are private. -/
structure Target (S : IhatScheme C) (M R : Type) where
  intent : M × R
  policy : EndorsementPolicy C.PK C.Context
  issuer : Fin policy.anchorSet.length
  index : Fin policy.presentationLimit
  valid : IHAT.validAnchorSet policy.anchorSet = true
  showCap : withinCap S.cfg.maxShowsCap policy.presentationLimit = true
  anchorCap : withinCap S.cfg.maxAnchorsCap policy.anchorSet.length = true

/-- The candidate proof with its purported destination and original unparsed request bytes. -/
structure Submission (C : IhatCarriers) (M R : Type) where
  intent : M × R
  policy : EndorsementPolicy C.PK C.Context
  proof : C.RedeemProof

variable (S : IhatScheme C) (H : Binding C M R) (T : Target S M R)

/-- An Anchor response and network continuation. `finish` may include any locally run issuance
oracles. Only a successfully finalized target is presented; no honest opening goes to `finish`.
The signer returns a verified response and arbitrary state in one call. -/
structure Binder (S : IhatScheme C) (T : Target S M R) (σ : Type) where
  issue : (c : C.Com) → ProbComp ({s : C.Sig // S.cfg.mint.sig.verify
    (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true} × σ)
  finish : σ → C.Nullifier → C.RedeemProof → ProbComp (Submission C M R)

namespace Target

/-- Recompute the honest public statement. -/
def stmt (nf : C.Nullifier) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params T.policy T.intent) nf

/-- Honest key derivation depends on neither the chosen Anchor Set nor the request bytes. -/
def derive (k : C.NfKey) : C.Nullifier := S.cfg.deriveNf k (H.red T.intent.1) T.index.val

/-- The blind request has no redemption context. -/
def commit (k : C.NfKey) (r : C.Opening) : C.Com :=
  S.cfg.mint.com.eval ⟨k, T.policy.issuanceContext⟩ r

/-- The signature check at finalization and the selected policy yield a valid NIZK query. -/
def input (k : C.NfKey) (r : C.Opening) (s : C.Sig)
    (hs : S.cfg.mint.sig.verify T.policy.anchorSet[T.issuer]
      (S.cfg.mint.tag (commit S T k r) T.policy.issuanceContext) s = true) : ProofInput S :=
  ⟨(stmt S H T (derive S H T k), ⟨T.issuer.val, k, r, T.index.val, s⟩),
    (S.cfg.redeemRel_iff _ _).mpr
      ⟨T.valid, T.showCap, T.anchorCap, T.issuer.isLt, T.index.isLt, rfl, hs⟩⟩

end Target

variable (A : Binder S T σ)

/-- Sample the target and deliver the issuance transcript to the network. -/
def prepare : ProbComp (ProofInput S × σ) := do
  let k ← S.cfg.nfKeyGen
  let r ← S.cfg.mint.com.openSample
  let z ← A.issue (Target.commit S T k r)
  return (Target.input S H T k r z.1.val z.1.property, z.2)

/-- The terminal public evidence for binding, without the honest key or proof witness. -/
abbrev BindTrace (C : IhatCarriers) (M R : Type) := C.Nullifier × Submission C M R

/-- Real and simulated binding transcripts. -/
def bindingTrace (sim : Bool) : ProbComp (BindTrace C M R) := do
  let z ← prepare S H T A
  let p := z.1.val
  let pf ← if sim then S.cfg.redeemSys.simProve p.1 else S.cfg.redeemSys.prove p.1 p.2
  return (p.1.nf, ← A.finish z.2 p.1.nf pf)

/-- The receiving Moderator recomputes both hashes before verifying the candidate proof. -/
def submitted (t : BindTrace C M R) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params t.2.policy t.2.intent) t.1

/-- Accepting the candidate with the target nullifier. -/
def accepts (t : BindTrace C M R) : Bool :=
  (S.scheme.verifyRedeem (H.params t.2.policy t.2.intent) ⟨t.1, t.2.proof⟩).isSome

variable [DecidableEq C.Context] [DecidableEq C.Challenge]

/-- Non-malleability event: the public binding fields changed and verification still succeeded. -/
def changed (t : BindTrace C M R) : Bool :=
  accepts S H t && decide (H.bind T.intent ≠ H.bind t.2.intent)

/-- Probability of a successful change to the bound transcript. -/
noncomputable def ihatMalleateAdv : ℝ≥0 :=
  Experiment.succProbability (changed S H T <$> bindingTrace S H T A false)

variable [DecidableEq M] [DecidableEq R]

/-- The concrete collision finder returns the two unparsed inputs, not just the digest.
A collision of `bind` is either a collision of the truncated origin hash, or (at the same
origin) a collision of the challenge digest on different request bytes. -/
def collisionFinder : ProbComp ((M × R) × (M × R)) :=
  (fun t => (T.intent, t.2.intent)) <$> bindingTrace S H T A false

/-- Collision-resistance game on the actual two-stage binding function. -/
noncomputable def crAdv (B : ProbComp ((M × R) × (M × R))) : ℝ≥0 :=
  Experiment.succProbability ((fun x => decide (x.1 ≠ x.2 ∧ H.bind x.1 = H.bind x.2)) <$> B)

omit [DecidableEq C.PK] in
/-- Split the concrete hash term into the truncated origin hash and the full challenge hash.
The same run supplies both pairs; there are no extra calls to the Client. -/
theorem crAdv_le (B : ProbComp ((M × R) × (M × R))) : crAdv H B ≤
    Experiment.succProbability ((fun x => decide (x.1.1 ≠ x.2.1 ∧ H.red x.1.1 = H.red x.2.1))
      <$> B) +
    Experiment.succProbability ((fun x => decide (x.1.2 ≠ x.2.2 ∧
      H.digest (H.red x.1.1) x.1.2 = H.digest (H.red x.2.1) x.2.2)) <$> B) := by
  apply test_union
  rintro ⟨⟨m, r⟩, ⟨m', r'⟩⟩ h
  simp only [Binding.bind, decide_eq_true_eq, Prod.mk.injEq, ne_eq] at h ⊢
  by_cases he : m = m'
  · exact .inr ⟨fun hr => h.1 ⟨he, hr⟩, h.2.2⟩
  · exact .inl ⟨he, h.2.1⟩

/-- Request binding (`field = Prod.snd`) or Moderator binding (`field = Prod.fst`). -/
def bindingGame {X : Type} [DecidableEq X] (field : M × R → X) : Experiment :=
  (fun t => accepts S H t && decide (field T.intent ≠ field t.2.intent)) <$>
    bindingTrace S H T A false

/-- A field mismatch gives either a verified transcript change or two distinct hash inputs. -/
theorem bindingGame_le {X : Type} [DecidableEq X] (field : M × R → X) :
    Experiment.succProbability (bindingGame S H T A field) ≤
      ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) := by
  unfold bindingGame ihatMalleateAdv crAdv collisionFinder
  rw [Functor.map_map]
  apply test_union
  intro t ht
  simp only [changed, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  by_cases he : H.bind T.intent = H.bind t.2.intent
  · exact .inr ⟨fun e => ht.2 (congrArg _ e), he⟩
  · exact .inl ⟨ht.1, he⟩

omit [DecidableEq M] [DecidableEq R] in
/-- Idealized binding for an injective transcript encoding. -/
theorem bindingGame_ideal {X : Type} [DecidableEq X] (field : M × R → X)
    (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A field) ≤ ihatMalleateAdv S H T A := by
  apply test_mono
  intro t ht
  simp only [changed, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, fun e => ht.2 (congrArg _ (hinj e))⟩

/-- **S3a**, concrete: the exact Credential IssuanceRequest bytes match. -/
theorem S3a : Experiment.succProbability (bindingGame S H T A Prod.snd) ≤
    ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) :=
  bindingGame_le S H T A _

/-- **S3b**, concrete: the intended Moderator origin matches. -/
theorem S3b : Experiment.succProbability (bindingGame S H T A Prod.fst) ≤
    ihatMalleateAdv S H T A + crAdv H (collisionFinder S H T A) :=
  bindingGame_le S H T A _

omit [DecidableEq M] in
/-- **S3a** for an ideal injective binding function. -/
theorem S3a_ideal (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A Prod.snd) ≤ ihatMalleateAdv S H T A :=
  bindingGame_ideal S H T A _ hinj

omit [DecidableEq R] in
/-- **S3b** for an ideal injective binding function. -/
theorem S3b_ideal (hinj : Function.Injective H.bind) :
    Experiment.succProbability (bindingGame S H T A Prod.fst) ≤ ihatMalleateAdv S H T A :=
  bindingGame_ideal S H T A _ hinj

end MoleSpec.Endorsement
