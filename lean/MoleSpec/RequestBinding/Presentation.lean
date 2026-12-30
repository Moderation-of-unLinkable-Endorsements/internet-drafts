module

public import MoleSpec.Deploy.Encoding
public import MoleSpec.Credential.Prims
public import MoleSpec.RequestBinding.MoleOnly.Rfc9421
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Presentation binding: application profiles, collision composition, and Moderator privacy

This module formalizes the application-profile contract for the proposed 32-octet opaque
`presentation_binding` (proposed sections `presentation-binding` and `binding-profiles`, shared by
Mode 1 `MoleSpec.RequestBinding.MoleOnly.PresentationBind` and Mode 2
`MoleSpec.RequestBinding.Sender`).

Every MOLE presentation carries a 32-octet `PresentationBinding` (`Octets 32`). To MOLE the value
is opaque; each application profile defines a NUL-free profile-specific label, a fresh
Client-chosen random blinding value of at least 128 bits (`blindLen ≥ 16` octets) sent to the
Relying Party and withheld from the Moderator, and an injective encoding of the covered
application input, hashed with a collision-resistant 32-octet hash function (such as SHA-256):

```text
presentation_binding = hash(label || 0x00 || blind || encodeInput(x))
```

## Main definitions and results

* `AppProfile`: profile-specific NUL-free label, `blindLen ≥ 16` (`blindBits_ge`, `card_blind`,
  `card_blind_ge`), injective `encodeInput`, `encode` (`encode_inj`, `encode_injective`),
  cross-profile and cross-label domain separation (`encode_ne_labeled`, `encode_ne_of_label_ne`,
  `crossProfile_eq_implies_coll`), `eval`, and `toHashCommitment` (`binding_le_digestCollAdv`,
  `binding_le_keyedColl`).
* **Collision-resistance composition:** `digestCollAdv_comp_le` (two-stage union bound for
  distinct outer/inner hashes), `digestCollAdv_twoStage_sameHash_le` (tight `1×` bound when both
  stages share the same `hash`, e.g. SHA-256), `digestCollAdv_derivePresentationDigest_eq`,
  `digestCollAdv_deriveEndorsementPresentationDigest_eq`, and `digestCollAdv_appProfile_eq`.
* **Concrete application profiles (illustrative, non-normative labels):**
  * `PlatformBindingInput`, `encodePlatformInput`, `encodePlatformInput_injective`,
    `platformInput_unprefixed_collision`, `platformSigProfile` (covering a platform's
    `Signature-Agent` alongside the non-receipt request parts, for Mode 2).
  * `bitsToOctets`, `encodeSignatureBaseOctets`, `encodeSignatureBaseOctets_injective`,
    `rfc9421Profile` (wrapping `MoleOnly.SignatureBase.encodeBits` for Mode 1),
    `ValidRfc9421Base`, `encodeValidRfc9421Base_injective`, `rfc9421TextProfile` (hashing raw RFC
    9421 Section 2.5 UTF-8 text `utf8Octets ∘ SignatureBase.formatRfc9421 ∘ Subtype.val` on
    `SignatureBase.ValidRfc9421`), `rfc9421Profile_ne_platformSigProfile`, and
    `rfc9421TextProfile_ne_platformSigProfile`.
* **Moderator privacy:**
  * Standard-model multi-challenge hiding (`presBindHidingGame`, `presBindHidingAdv`,
    `presBind_hiding_eq`, `presBind_hiding`, `AppProfile.hiding_le`) reducing to `q` times
    `Commitment.Scheme.hidingExperiment` via `Credential.hideAdv_eq_mul_hidingExperiment`.
  * Random-oracle-model single-challenge hiding (`presBindRomGame`, `presBindRomAdv`,
    `presBind_rom_hiding_le`, `presBind_rom_hiding_le_128`, `rfc9421Profile_rom_hiding_le_128`,
    `rfc9421TextProfile_rom_hiding_le_128`):
    against a Moderator making at most `qH` adaptive post-challenge random-oracle queries,
    `Adv ≤ 2 * qH / 256 ^ P.blindLen ≤ 2 * qH / 2 ^ 128`.
* **Necessity of fresh, secret blinding (with explicit `IsQueryBounded` proofs):**
  * `unblinded_presBind_guess_eq_one` (and keyed `unblinded_presBind_guess_eq`): omitting the
    blinding value enables 1-query offline guessing (`Adv = 1`, or `1 - Pr[collision]`).
  * `reused_blind_presBind_link_eq_one` (and `reused_blind_presBind_link_eq`): reusing a single
    secret blinding value across two presentations lets the Moderator link repeated requests in
    2 queries (`Adv = 1`, or `1 - Pr[collision]`).
  * `colluding_rp_presBind_guess_eq_one` (and `colluding_rp_presBind_guess_eq`): if the Relying
    Party shares the blinding value with the Moderator (or is the same party), 1 query gives
    `Adv = 1` (or `1 - Pr[collision]`).
  * `unblinded_presBind_guess_witness`: concrete non-vacuous `Adv = 1` witness.

## Scope boundaries

* **Illustrative labels and canonical `SignatureBase` encoding:** `rfc9421ProfileLabel` and
  `platformSigProfileLabel` are non-normative examples; the proposed `presentation-binding` text
  leaves concrete labels to each application profile. `rfc9421Profile` (kept for backward
  compatibility) uses the globally injective `SignatureBase.encodeBits`, while `rfc9421TextProfile`
  hashes raw RFC 9421 Section 2.5 UTF-8 text (`utf8Octets ∘ SignatureBase.formatRfc9421`) restricted
  to `ValidRfc9421Base` (`SignatureBase.ValidRfc9421`, using
  `MoleOnly.utf8Octets_formatRfc9421_inj_on_valid`). Both share the illustrative
  `rfc9421ProfileLabel`; a deployment should select one encoding per label (not mix both under the
  same label).
* **NUL-delimited label and fixed `blindLen`:** `AppProfile` enforces a NUL-free `label` followed
  by `0x00` and a fixed-length `blind : Octets P.blindLen` so that `encode` is unconditionally
  injective and disjoint across distinct labels; the draft allows any other injective encoding
  starting with a profile-specific label (e.g. a length-prefixed variable-length blind of at least
  128 bits).
* **ROM hiding scope:** `presBindRomGame` models a single challenge pair `(x₀, x₁)` fixed before
  the fresh uniform blind `r` is sampled, followed by `qH` adaptive post-challenge random-oracle
  queries, with no pre-challenge random-oracle phase and no `q`-challenge multi-presentation
  hybrid. It assumes an honest Client choosing `r` uniformly and not leaking `r` to the Moderator,
  and a Relying Party that does not collude with the Moderator (see
  `colluding_rp_presBind_guess_eq_one`).
* **Unkeyed hashes:** As in `MoleOnly.Rfc9421`, `digestCollAdv` for a fixed compressing function
  such as SHA-256 is meaningful only against the explicit collision-finding reduction; an
  unbounded finder can hardcode a collision.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Presentation

open Cslib Cslib.Crypto Cslib.Probability MoleSpec.Deploy MoleSpec.RequestBinding.MoleOnly
open scoped NNReal ENNReal

/-! ### Application profiles -/

/-- An application profile specifying how a Client and Relying Party compute the 32-octet
`presentation_binding` from an application-level `Input` and a fresh Client-chosen random blinding
value of at least 128 bits (`16` octets). -/
structure AppProfile (Input : Type) where
  /-- Profile-specific domain-separation label (ASCII/octets without `0x00`). -/
  label : OctetString
  /-- The label contains no `0x00` delimiter octet. -/
  label_no_nul : (0 : Octet) ∉ label
  /-- Byte length of the fresh per-presentation blinding value. -/
  blindLen : ℕ
  /-- The blinding value is at least 16 octets (128 bits). -/
  blindLen_ge : 16 ≤ blindLen
  /-- Canonical encoding of the covered application input (excluding the presentation, the receipt,
  and the blinding value). -/
  encodeInput : Input → OctetString
  /-- Distinct application inputs have distinct encodings. -/
  encodeInput_injective : Function.Injective encodeInput

namespace AppProfile

variable {Input : Type} (P : AppProfile Input)

/-- The blinding value has at least 128 bits (`8 * blindLen ≥ 128`). -/
theorem blindBits_ge : 128 ≤ 8 * P.blindLen := by
  have h := P.blindLen_ge
  omega

/-- The blinding-value space `Octets P.blindLen` has cardinality `256 ^ P.blindLen`. -/
theorem card_blind : Fintype.card (Octets P.blindLen) = 256 ^ P.blindLen := by
  simp [Octets, FixedBytes, Byte]

/-- The blinding-value space has at least `2 ^ 128` elements. -/
theorem card_blind_ge : 2 ^ 128 ≤ Fintype.card (Octets P.blindLen) := by
  rw [P.card_blind, show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) P.blindBits_ge

/-- Encode a blinding value and application input as
`label || 0x00 || blind || encodeInput x`. -/
def encode (blind : Octets P.blindLen) (x : Input) : OctetString :=
  P.label ++ (0 :: (blind.toList ++ P.encodeInput x))

/-- `P.encode` uniquely determines both the blinding value and the application input. -/
theorem encode_inj {r₁ r₂ : Octets P.blindLen} {x₁ x₂ : Input}
    (h : P.encode r₁ x₁ = P.encode r₂ x₂) : r₁ = r₂ ∧ x₁ = x₂ := by
  simp only [encode, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hr, hx⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective hr, P.encodeInput_injective hx⟩

/-- **`P.encode` is injective** on `Octets P.blindLen × Input`. -/
theorem encode_injective :
    Function.Injective fun p : Octets P.blindLen × Input => P.encode p.1 p.2 := by
  rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ h
  obtain ⟨rfl, rfl⟩ := P.encode_inj h
  rfl

/-- `P.encode` is disjoint from any NUL-delimited input whose NUL-free label `l` differs from
`P.label` (for example, any of the nine `MOLE-*-v1` protocol labels). -/
theorem encode_ne_labeled {l : OctetString} (hl : (0 : Octet) ∉ l) (hne : P.label ≠ l)
    (r : Octets P.blindLen) (x : Input) (rest : OctetString) :
    P.encode r x ≠ l ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ P.label_no_nul hl hne

/-- **Cross-profile domain separation.** Two application profiles with distinct labels never produce
the same encoded hash input, regardless of their blinding-value lengths or input types. -/
theorem encode_ne_of_label_ne {Input' : Type} (P' : AppProfile Input') (hne : P.label ≠ P'.label)
    (r : Octets P.blindLen) (x : Input) (r' : Octets P'.blindLen) (x' : Input') :
    P.encode r x ≠ P'.encode r' x' :=
  P.encode_ne_labeled P'.label_no_nul hne r x _

/-- Compute the 32-octet `presentation_binding` by hashing `P.encode blind x`. -/
def eval (hash : OctetString → PresentationBinding) (blind : Octets P.blindLen) (x : Input) :
    PresentationBinding :=
  hash (P.encode blind x)

/-- If two profiles with distinct labels evaluate to the same `presentation_binding` under `hash`,
their encoded inputs form a genuine collision of `hash`. -/
theorem crossProfile_eq_implies_coll {Input' : Type} (P' : AppProfile Input')
    (hne : P.label ≠ P'.label) (hash : OctetString → PresentationBinding)
    (r : Octets P.blindLen) (x : Input) (r' : Octets P'.blindLen) (x' : Input')
    (heq : P.eval hash r x = P'.eval hash r' x') :
    P.encode r x ≠ P'.encode r' x' ∧ hash (P.encode r x) = hash (P'.encode r' x') :=
  ⟨P.encode_ne_of_label_ne P' hne r x r' x', heq⟩

/-- View an `AppProfile` paired with a (possibly keyed) 32-octet hash and blinding-value sampler as
a `Credential.HashCommitment` (the blinding value is the opening). -/
def toHashCommitment {CK : Type} (keyGen : ProbComp CK)
    (hash : CK → OctetString → PresentationBinding)
    (openGen : ProbComp (Octets P.blindLen)) :
    Credential.HashCommitment CK Input PresentationBinding (Octets P.blindLen) where
  keyGen := keyGen
  com ck x r := hash ck (P.encode r x)
  openGen := openGen

/-- Keyed collision experiment over `OctetString` for a 32-octet hash family. -/
def keyedCollExp {CK : Type} (keyGen : ProbComp CK)
    (hash : CK → OctetString → PresentationBinding)
    (B : CK → ProbComp (OctetString × OctetString)) : Experiment := do
  let ck ← keyGen
  let (x, y) ← B ck
  pure (decide (x ≠ y ∧ hash ck x = hash ck y))

/-- **Binding of an application profile (keyed hash).** Any binding collision against
`P.toHashCommitment` yields a collision of `hash` with at least the same probability. -/
theorem binding_le_keyedColl {CK : Type} [DecidableEq Input]
    (hIn : ∃ x₀ x₁ : Input, x₀ ≠ x₁) (keyGen : ProbComp CK)
    (hash : CK → OctetString → PresentationBinding)
    (openGen : ProbComp (Octets P.blindLen))
    (B : CK → ProbComp (Commitment.BindingCollision Input PresentationBinding
      (Octets P.blindLen))) :
    Pr[((P.toHashCommitment keyGen hash openGen).toScheme hIn).bindingExperiment B] ≤
      Pr[keyedCollExp keyGen hash fun ck =>
        (fun w => (P.encode w.opening₀ w.msg₀, P.encode w.opening₁ w.msg₁)) <$> B ck] := by
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, keyedCollExp, toHashCommitment,
    Credential.HashCommitment.toScheme, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun w _ => ?_
  simp only [Commitment.Scheme.isBindingCollision, ProbComp.eval_pure]
  by_cases hwin : w.msg₀ ≠ w.msg₁ ∧
      hash ck (P.encode w.opening₀ w.msg₀) = w.commitment ∧
      hash ck (P.encode w.opening₁ w.msg₁) = w.commitment
  · obtain ⟨hne, h₀, h₁⟩ := hwin
    have hxne : P.encode w.opening₀ w.msg₀ ≠ P.encode w.opening₁ w.msg₁ :=
      fun heq => hne (P.encode_inj heq).2
    simp [hne, h₀, h₁, hxne]
  · rw [PMF.pure_apply, ite_eq_right]
    · exact zero_le
    · intro h
      have h' := h.symm
      simp only [Bool.and_eq_true] at h'
      exact hwin ⟨of_decide_eq_true h'.1.1, of_decide_eq_true h'.1.2, of_decide_eq_true h'.2⟩

/-- **Binding of an application profile (fixed hash, `digestCollAdv`).** Specialization of
`binding_le_keyedColl` to `CK = Unit` and `MoleOnly.digestCollAdv`. -/
theorem binding_le_digestCollAdv [DecidableEq Input]
    (hIn : ∃ x₀ x₁ : Input, x₀ ≠ x₁) (hash : OctetString → PresentationBinding)
    (openGen : ProbComp (Octets P.blindLen))
    (B : Unit → ProbComp (Commitment.BindingCollision Input PresentationBinding
      (Octets P.blindLen))) :
    Pr[((P.toHashCommitment (pure ()) (fun _ => hash) openGen).toScheme hIn).bindingExperiment B] ≤
      (digestCollAdv hash
        ((fun w => (P.encode w.opening₀ w.msg₀, P.encode w.opening₁ w.msg₁)) <$> B ()) : ℝ) := by
  refine (P.binding_le_keyedColl hIn (pure ()) (fun _ => hash) openGen B).trans_eq ?_
  rw [coe_digestCollAdv]
  simp only [keyedCollExp, collExperiment, pure_bind, ← bind_pure_comp]

end AppProfile

/-! ### Collision-resistance composition helpers -/

/-- **Two-stage collision-advantage composition.** A collision of `(a, d) ↦ outer (a, inner d)` is
either a collision of `outer` (on `(a, inner d)`) or a collision of `inner` (on `d`). -/
theorem digestCollAdv_comp_le {α β γ δ : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (outer : α × β → γ) (inner : δ → β) (B : ProbComp ((α × δ) × (α × δ))) :
    digestCollAdv (fun p : α × δ => outer (p.1, inner p.2)) B ≤
      digestCollAdv outer (Prod.map (Prod.map id inner) (Prod.map id inner) <$> B) +
        digestCollAdv inner (Prod.map Prod.snd Prod.snd <$> B) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_digestCollAdv, coe_digestCollAdv,
    coe_digestCollAdv]
  have hle :
      (ProbComp.eval (collExperiment (fun p : α × δ => outer (p.1, inner p.2)) B)) true ≤
        (ProbComp.eval (collExperiment outer
          (Prod.map (Prod.map id inner) (Prod.map id inner) <$> B))) true +
        (ProbComp.eval (collExperiment inner (Prod.map Prod.snd Prod.snd <$> B))) true := by
    simp only [collExperiment, Functor.map_map, ProbComp.eval_map, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ => ?_
    by_cases hwin : (a₁, d₁) ≠ (a₂, d₂) ∧ outer (a₁, inner d₁) = outer (a₂, inner d₂)
    · by_cases hin : inner d₁ = inner d₂
      · by_cases hd : d₁ = d₂
        · have ha : a₁ ≠ a₂ := fun ha => hwin.1 (Prod.ext ha hd)
          have ho : (a₁, inner d₁) ≠ (a₂, inner d₂) := fun h => ha (Prod.mk.inj h).1
          simp [hwin, ho]
        · have h2 : outer (a₁, inner d₂) = outer (a₂, inner d₂) := hin ▸ hwin.2
          simp [hd, hin, h2]
      · have ho : (a₁, inner d₁) ≠ (a₂, inner d₂) := fun h => hin (Prod.mk.inj h).2
        simp [hwin, ho]
    · have hf : ¬(true = decide ((a₁, d₁) ≠ (a₂, d₂) ∧
          outer (a₁, inner d₁) = outer (a₂, inner d₂))) :=
        fun h => hwin (of_decide_eq_true h.symm)
      rw [ite_eq_right hf]
      exact zero_le
  have hne₁ : (ProbComp.eval (collExperiment outer
      (Prod.map (Prod.map id inner) (Prod.map id inner) <$> B))) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have hne₂ : (ProbComp.eval (collExperiment inner
      (Prod.map Prod.snd Prod.snd <$> B))) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩) hle
  rwa [ENNReal.toReal_add hne₁ hne₂] at htr

/-- Explicit collision finder for a two-stage hash `hash (outerEnc (a, hash (innerEnc d)))` sharing
a single `hash`: emits the inner pair when it collides, and the outer pair otherwise. -/
def twoStageCollFinder {α δ Digest : Type} [DecidableEq δ] [DecidableEq Digest]
    (hash : OctetString → Digest) (outerEnc : α × Digest → OctetString)
    (innerEnc : δ → OctetString) (B : ProbComp ((α × δ) × (α × δ))) :
    ProbComp (OctetString × OctetString) :=
  (fun x =>
    let y₁ := hash (innerEnc x.1.2)
    let y₂ := hash (innerEnc x.2.2)
    if x.1.2 ≠ x.2.2 ∧ y₁ = y₂ then (innerEnc x.1.2, innerEnc x.2.2)
    else (outerEnc (x.1.1, y₁), outerEnc (x.2.1, y₂))) <$> B

/-- **Tight (`1×`) two-stage collision reduction for a shared hash.** When both the outer
`challenge_digest` (e.g. `DerivePresentationDigest`) and the inner `AppProfile` use the same hash
function `hash` (such as SHA-256) with injective encodings `outerEnc` and `innerEnc`, a collision
of the composed digest reduces to a *single* `digestCollAdv hash` term (no factor of `2`). -/
theorem digestCollAdv_twoStage_sameHash_le {α δ Digest : Type}
    [DecidableEq α] [DecidableEq δ] [DecidableEq Digest]
    (hash : OctetString → Digest) {outerEnc : α × Digest → OctetString}
    {innerEnc : δ → OctetString} (houter : Function.Injective outerEnc)
    (hinner : Function.Injective innerEnc) (B : ProbComp ((α × δ) × (α × δ))) :
    digestCollAdv (fun p : α × δ => hash (outerEnc (p.1, hash (innerEnc p.2)))) B ≤
      digestCollAdv hash (twoStageCollFinder hash outerEnc innerEnc B) := by
  apply Game.succProbability_mono
  simp only [collExperiment, twoStageCollFinder, Functor.map_map, ProbComp.eval_map]
  refine PMF.map_true_mono _ fun ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩⟩ _ hcol => ?_
  obtain ⟨hne, heq⟩ := of_decide_eq_true hcol
  dsimp only
  split_ifs with hin
  · exact decide_eq_true ⟨fun h => hin.1 (hinner h), hin.2⟩
  · refine decide_eq_true ⟨fun h => ?_, heq⟩
    obtain ⟨ha, hy⟩ := Prod.mk.inj (houter h)
    have hd : d₁ = d₂ := by
      by_contra hdne
      exact hin ⟨hdne, hy⟩
    exact hne (Prod.ext ha hd)

/-- `digestCollAdv` of `Deploy.derivePresentationDigest hash` equals `digestCollAdv hash` on the
`credPresentationInput`-encoded pairs. -/
theorem digestCollAdv_derivePresentationDigest_eq (hash : OctetString → ChallengeDigest)
    (B : ProbComp ((Field × PresentationBinding) × (Field × PresentationBinding))) :
    digestCollAdv (fun p : Field × PresentationBinding => derivePresentationDigest hash p.1 p.2) B =
      digestCollAdv hash (Prod.map (fun p => credPresentationInput p.1 p.2)
        (fun p => credPresentationInput p.1 p.2) <$> B) :=
  digestCollAdv_comp_eq hash credPresentationInput_injective B

/-- `digestCollAdv` of `Deploy.deriveEndorsementPresentationDigest hash` equals
`digestCollAdv hash` on the `endorsePresentationInput`-encoded pairs. -/
theorem digestCollAdv_deriveEndorsementPresentationDigest_eq
    (hash : OctetString → ChallengeDigest)
    (B : ProbComp ((OctetString × PresentationBinding) × (OctetString × PresentationBinding))) :
    digestCollAdv (fun p : OctetString × PresentationBinding =>
        deriveEndorsementPresentationDigest hash p.1 p.2) B =
      digestCollAdv hash (Prod.map (fun p => endorsePresentationInput p.1 p.2)
        (fun p => endorsePresentationInput p.1 p.2) <$> B) :=
  digestCollAdv_comp_eq hash endorsePresentationInput_injective B

/-- `digestCollAdv` of `P.eval hash` (uncurried over `Octets P.blindLen × Input`) equals
`digestCollAdv hash` on the `P.encode`-encoded pairs. -/
theorem digestCollAdv_appProfile_eq {Input : Type} [DecidableEq Input]
    (P : AppProfile Input) (hash : OctetString → PresentationBinding)
    (B : ProbComp ((Octets P.blindLen × Input) × (Octets P.blindLen × Input))) :
    digestCollAdv (fun p : Octets P.blindLen × Input => P.eval hash p.1 p.2) B =
      digestCollAdv hash (Prod.map (fun p => P.encode p.1 p.2)
        (fun p => P.encode p.1 p.2) <$> B) :=
  digestCollAdv_comp_eq hash P.encode_injective B

/-! ### Concrete application profiles (illustrative, non-normative labels) -/

/-- Application input for a platform-signed Mode 2 request: the platform's `Signature-Agent`
identifier together with the remaining non-receipt request parts covered by the presentation
binding. -/
@[ext] structure PlatformBindingInput (Agent ReqParts : Type) where
  /-- The platform's `Signature-Agent` field value (e.g. directory URL / agent identifier). -/
  signatureAgent : Agent
  /-- The other covered non-receipt parts of the request (method, target URI, selected headers,
  etc.; excluding the MOLE Receipt and any digest covering it). -/
  requestParts : ReqParts
  deriving DecidableEq, Repr

/-- Length-prefixed encoding of `PlatformBindingInput`:
`I2OSP(len(encAgent signatureAgent), 2) || encAgent signatureAgent || encReq requestParts`. -/
def encodePlatformInput {Agent ReqParts : Type} (encAgent : Agent → Field)
    (encReq : ReqParts → OctetString) (x : PlatformBindingInput Agent ReqParts) : OctetString :=
  lp (encAgent x.signatureAgent) ++ encReq x.requestParts

/-- `encodePlatformInput` is injective whenever `encAgent` and `encReq` are injective. -/
theorem encodePlatformInput_injective {Agent ReqParts : Type} {encAgent : Agent → Field}
    {encReq : ReqParts → OctetString} (hA : Function.Injective encAgent)
    (hR : Function.Injective encReq) :
    Function.Injective (encodePlatformInput encAgent encReq) := by
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h
  obtain ⟨ha, hr⟩ := lp_append_inj h
  exact PlatformBindingInput.ext (hA ha) (hR hr)

/-- **Necessity of delimiting `Signature-Agent`.** Concatenating `Signature-Agent` and
`requestParts` without a length prefix lets an octet slide between the two fields. -/
theorem platformInput_unprefixed_collision :
    (([1] : OctetString), ([] : OctetString)) ≠ ([], [1]) ∧
      ([1] : OctetString) ++ [] = [] ++ [1] :=
  ⟨by decide, by decide⟩

/-- Illustrative (non-normative) application-profile label for platform-signed Mode 2 requests
covering `Signature-Agent`. -/
def platformSigProfileLabel : OctetString := asciiOctets "MOLE-Platform-Request-v1"

/-- `platformSigProfileLabel` contains no zero octet. -/
theorem zero_not_mem_platformSigProfileLabel : (0 : Octet) ∉ platformSigProfileLabel := by decide

/-- Illustrative `AppProfile` for platform-signed Mode 2 requests covering `Signature-Agent` and
`requestParts`, with a `blindLen`-octet (`≥ 16`) fresh blinding value. -/
def platformSigProfile {Agent ReqParts : Type} (blindLen : ℕ) (hblind : 16 ≤ blindLen)
    (encAgent : Agent → Field) (hA : Function.Injective encAgent)
    (encReq : ReqParts → OctetString) (hR : Function.Injective encReq) :
    AppProfile (PlatformBindingInput Agent ReqParts) where
  label := platformSigProfileLabel
  label_no_nul := zero_not_mem_platformSigProfileLabel
  blindLen := blindLen
  blindLen_ge := hblind
  encodeInput := encodePlatformInput encAgent encReq
  encodeInput_injective := encodePlatformInput_injective hA hR

/-- Illustrative (non-normative) application-profile label for Mode 1 HTTP requests bound via an
RFC 9421 signature base. -/
def rfc9421ProfileLabel : OctetString := asciiOctets "MOLE-HTTP-RFC9421-v1"

/-- `rfc9421ProfileLabel` contains no zero octet. -/
theorem zero_not_mem_rfc9421ProfileLabel : (0 : Octet) ∉ rfc9421ProfileLabel := by decide

/-- Injectively embed a bit list into `OctetString` (one octet `0` or `1` per bit). -/
def bitsToOctets (bs : List Bool) : OctetString :=
  bs.map fun b => if b then 1 else 0

/-- `bitsToOctets` is injective. -/
theorem bitsToOctets_injective : Function.Injective bitsToOctets := by
  refine List.map_injective_iff.mpr fun a b h => ?_
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Globally injective canonical octet-string encoding of `MoleOnly.SignatureBase Origin D` via
`SignatureBase.encodeBits`. For deployments hashing raw RFC 9421 Section 2.5 UTF-8 text
`SignatureBase.formatRfc9421` on valid signature bases, see `ValidRfc9421Base` and
`rfc9421TextProfile` (and `MoleOnly.digestCollAdv_formatRfc9421_le_collisionExperiment_on`). -/
def encodeSignatureBaseOctets {Origin D : Type} (encO : Origin → List Bool)
    (encD : D → List Bool) (sb : SignatureBase Origin D) : OctetString :=
  bitsToOctets (SignatureBase.encodeBits encO encD sb)

/-- `encodeSignatureBaseOctets` is injective whenever `encO` and `encD` are injective. -/
theorem encodeSignatureBaseOctets_injective {Origin D : Type} {encO : Origin → List Bool}
    {encD : D → List Bool} (hO : Function.Injective encO) (hD : Function.Injective encD) :
    Function.Injective (encodeSignatureBaseOctets encO encD) :=
  bitsToOctets_injective.comp (SignatureBase.encodeBits_injective hO hD)

/-- Illustrative `AppProfile` instantiating `presentation_binding` with a blinded RFC 9421
`SignatureBase` (using `encodeSignatureBaseOctets` and a `blindLen ≥ 16`-octet blinding value). -/
def rfc9421Profile {Origin D : Type} (blindLen : ℕ) (hblind : 16 ≤ blindLen)
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD) :
    AppProfile (SignatureBase Origin D) where
  label := rfc9421ProfileLabel
  label_no_nul := zero_not_mem_rfc9421ProfileLabel
  blindLen := blindLen
  blindLen_ge := hblind
  encodeInput := encodeSignatureBaseOctets encO encD
  encodeInput_injective := encodeSignatureBaseOctets_injective hO hD

/-- `rfc9421ProfileLabel` and `platformSigProfileLabel` are distinct. -/
theorem rfc9421ProfileLabel_ne_platformSigProfileLabel :
    rfc9421ProfileLabel ≠ platformSigProfileLabel := by decide

/-- Encoded inputs of `rfc9421Profile` and `platformSigProfile` never collide. -/
theorem rfc9421Profile_ne_platformSigProfile {Origin D Agent ReqParts : Type}
    (b₁ b₂ : ℕ) (hb₁ : 16 ≤ b₁) (hb₂ : 16 ≤ b₂)
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD)
    (encA : Agent → Field) (hA : Function.Injective encA)
    (encR : ReqParts → OctetString) (hR : Function.Injective encR)
    (r₁ : Octets b₁) (sb : SignatureBase Origin D)
    (r₂ : Octets b₂) (px : PlatformBindingInput Agent ReqParts) :
    (rfc9421Profile b₁ hb₁ encO hO encD hD).encode r₁ sb ≠
      (platformSigProfile b₂ hb₂ encA hA encR hR).encode r₂ px :=
  AppProfile.encode_ne_of_label_ne (rfc9421Profile b₁ hb₁ encO hO encD hD)
    (platformSigProfile b₂ hb₂ encA hA encR hR)
    rfc9421ProfileLabel_ne_platformSigProfileLabel r₁ sb r₂ px

/-- A `SignatureBase String String` satisfying `SignatureBase.ValidRfc9421`, the domain on which
RFC 9421 Section 2.5 text formatting (`SignatureBase.formatRfc9421`) is injective. -/
abbrev ValidRfc9421Base : Type := { sb : SignatureBase String String // sb.ValidRfc9421 }

/-- Default empty valid RFC 9421 signature base (for use as a fallback in reductions). -/
instance instInhabitedValidRfc9421Base : Inhabited ValidRfc9421Base :=
  ⟨⟨default, by decide⟩⟩

/-- `ValidRfc9421Base` contains at least two distinct elements (e.g. `GET` vs. `POST`). -/
theorem validRfc9421Base_nontrivial : ∃ x₀ x₁ : ValidRfc9421Base, x₀ ≠ x₁ :=
  ⟨⟨⟨[(.method, .text "GET")], default⟩, by decide⟩,
    ⟨⟨[(.method, .text "POST")], default⟩, by decide⟩, by decide⟩

/-- Encoding a `ValidRfc9421Base` as the UTF-8 octets of `SignatureBase.formatRfc9421` is
injective. -/
theorem encodeValidRfc9421Base_injective :
    Function.Injective
      (utf8Octets ∘ SignatureBase.formatRfc9421 ∘ (Subtype.val : ValidRfc9421Base → _)) :=
  fun sb₀ sb₁ h => Subtype.ext (utf8Octets_formatRfc9421_inj_on_valid sb₀.property sb₁.property h)

/-- Illustrative text-form `AppProfile` hashing the raw RFC 9421 Section 2.5 UTF-8 signature base
(`utf8Octets ∘ SignatureBase.formatRfc9421 ∘ Subtype.val`) over `ValidRfc9421Base` with a
`blindLen ≥ 16`-octet blinding value. Kept alongside `rfc9421Profile` (which encodes via
`SignatureBase.encodeBits`); both use the illustrative `rfc9421ProfileLabel`, so a deployment
running both simultaneously must assign them distinct labels. -/
def rfc9421TextProfile (blindLen : ℕ) (hblind : 16 ≤ blindLen) :
    AppProfile ValidRfc9421Base where
  label := rfc9421ProfileLabel
  label_no_nul := zero_not_mem_rfc9421ProfileLabel
  blindLen := blindLen
  blindLen_ge := hblind
  encodeInput := utf8Octets ∘ SignatureBase.formatRfc9421 ∘ Subtype.val
  encodeInput_injective := encodeValidRfc9421Base_injective

/-- Encoded inputs of `rfc9421TextProfile` and `platformSigProfile` never collide. -/
theorem rfc9421TextProfile_ne_platformSigProfile {Agent ReqParts : Type}
    (b₁ b₂ : ℕ) (hb₁ : 16 ≤ b₁) (hb₂ : 16 ≤ b₂)
    (encA : Agent → Field) (hA : Function.Injective encA)
    (encR : ReqParts → OctetString) (hR : Function.Injective encR)
    (r₁ : Octets b₁) (sb : ValidRfc9421Base)
    (r₂ : Octets b₂) (px : PlatformBindingInput Agent ReqParts) :
    (rfc9421TextProfile b₁ hb₁).encode r₁ sb ≠
      (platformSigProfile b₂ hb₂ encA hA encR hR).encode r₂ px :=
  AppProfile.encode_ne_of_label_ne (rfc9421TextProfile b₁ hb₁)
    (platformSigProfile b₂ hb₂ encA hA encR hR)
    rfc9421ProfileLabel_ne_platformSigProfileLabel r₁ sb r₂ px

/-! ### Moderator privacy: standard-model multi-challenge hiding -/

/-- Multi-challenge adaptive Moderator hiding game for `presentation_binding`: on each query
`(x₀, x₁)`, the Client draws a fresh blinding value from `H.openGen` (withheld from the Moderator)
and returns `H.com ck (if b then x₁ else x₀) r`. Directly aliases `Credential.hideGame`. -/
abbrev presBindHidingGame {CK Input PB Blind : Type}
    (H : Credential.HashCommitment CK Input PB Blind) (b : Bool) :
    OracleGame (fun _ : Input × Input => PB) CK CK Bool :=
  Credential.hideGame H b

/-- The Moderator's distinguishing advantage in `presBindHidingGame`. -/
noncomputable abbrev presBindHidingAdv {CK Input PB Blind : Type}
    (H : Credential.HashCommitment CK Input PB Blind)
    (A : CK → ProbOracleComp (fun _ : Input × Input => PB) Bool) : ℝ≥0 :=
  Credential.hideAdv H A

/-- **Multi-challenge presentation-binding hiding (exact hybrid identity).** Against any `q`-query
Moderator, `presBindHidingAdv` equals `q` times the single-commitment hiding advantage in
`Commitment.Scheme.hidingExperiment`. -/
theorem presBind_hiding_eq {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind)
    (hIn : ∃ x₀ x₁ : Input, x₀ ≠ x₁) (defaultIn : Input) {q : ℕ}
    (A : CK → ProbOracleComp (fun _ : Input × Input => PB) Bool)
    (hA : ∀ ck, (A ck).IsQueryBounded q) :
    presBindHidingAdv H A =
      (q : ℝ≥0) * Adv[
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) false,
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) true] :=
  Credential.hideAdv_eq_mul_hidingExperiment H hIn defaultIn A fun ck _ => hA ck

/-- Inequality form of `presBind_hiding_eq`. -/
theorem presBind_hiding {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind)
    (hIn : ∃ x₀ x₁ : Input, x₀ ≠ x₁) (defaultIn : Input) {q : ℕ}
    (A : CK → ProbOracleComp (fun _ : Input × Input => PB) Bool)
    (hA : ∀ ck, (A ck).IsQueryBounded q) :
    presBindHidingAdv H A ≤
      (q : ℝ≥0) * Adv[
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) false,
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) true] :=
  (presBind_hiding_eq H hIn defaultIn A hA).le

/-- Specialization of `presBind_hiding` to `P.toHashCommitment`. -/
theorem AppProfile.hiding_le {CK Input : Type} (P : AppProfile Input)
    (hIn : ∃ x₀ x₁ : Input, x₀ ≠ x₁) (defaultIn : Input)
    (keyGen : ProbComp CK) (hash : CK → OctetString → PresentationBinding)
    (openGen : ProbComp (Octets P.blindLen)) {q : ℕ}
    (A : CK → ProbOracleComp (fun _ : Input × Input => PresentationBinding) Bool)
    (hA : ∀ ck, (A ck).IsQueryBounded q) :
    let H := P.toHashCommitment keyGen hash openGen
    presBindHidingAdv H A ≤
      (q : ℝ≥0) * Adv[
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) false,
        (H.toScheme hIn).hidingExperiment
          (Credential.hideOneReduction H hIn defaultIn q A) true] :=
  presBind_hiding _ hIn defaultIn A hA

/-! ### Moderator privacy: random-oracle-model single-challenge hiding -/

/-- Random-oracle interface for a 32-octet hash function `OctetString → PresentationBinding`. -/
abbrev RomSpec : OctetString → Type := fun _ => PresentationBinding

/-- Single-challenge random-oracle-model hiding game for an `AppProfile P` and challenge pair
`(x₀, x₁)`: the challenger samples a fresh uniform blinding value `r : Octets P.blindLen`,
evaluates the lazy random oracle `RO` at `P.encode r (if b then x₁ else x₀)` (giving `pb`), hands
`pb` to the Moderator, and answers adaptive post-challenge `RO` queries via `memoize`. -/
noncomputable def presBindRomGame {Input : Type} (P : AppProfile Input)
    (x₀ x₁ : Input) (b : Bool) :
    OracleGame RomSpec (List (OctetString × PresentationBinding)) PresentationBinding Bool where
  init := do
    let r ← ProbComp.uniform (Octets P.blindLen)
    let pb ← ProbComp.uniform PresentationBinding
    pure (pb, [(P.encode r (if b then x₁ else x₀), pb)])
  oracle := memoize fun _ => ProbComp.uniform PresentationBinding
  finish b' _ := b'

/-- The Moderator's distinguishing advantage in `presBindRomGame`. -/
noncomputable def presBindRomAdv {Input : Type} (P : AppProfile Input) (x₀ x₁ : Input)
    (A : PresentationBinding → ProbOracleComp RomSpec Bool) : ℝ≥0 :=
  Adv[(presBindRomGame P x₀ x₁ false).run A, (presBindRomGame P x₀ x₁ true).run A]

private structure RomBadState (blindLen : ℕ) where
  blind : Octets blindLen
  pb : PresentationBinding
  cache : List (OctetString × PresentationBinding)
  bad : Bool

private noncomputable def romRealGame {Input : Type} (P : AppProfile Input) (x : Input) :
    OracleGame RomSpec (RomBadState P.blindLen) PresentationBinding Bool where
  init := do
    let r ← ProbComp.uniform (Octets P.blindLen)
    let pb ← ProbComp.uniform PresentationBinding
    pure (pb, ⟨r, pb, [], false⟩)
  oracle q := fun st =>
    if q = P.encode st.blind x then
      pure (st.pb, { st with bad := true })
    else do
      let (y, c') ← memoize (fun _ => ProbComp.uniform PresentationBinding) q st.cache
      pure (y, { st with cache := c' })
  finish b' _ := b'

private noncomputable def romIdealGame {Input : Type} (P : AppProfile Input) (x : Input) :
    OracleGame RomSpec (RomBadState P.blindLen) PresentationBinding Bool where
  init := do
    let r ← ProbComp.uniform (Octets P.blindLen)
    let pb ← ProbComp.uniform PresentationBinding
    pure (pb, ⟨r, pb, [], false⟩)
  oracle q := fun st => do
    let (y, c') ← memoize (fun _ => ProbComp.uniform PresentationBinding) q st.cache
    pure (y, { st with cache := c', bad := st.bad || decide (q = P.encode st.blind x) })
  finish b' _ := b'

private noncomputable def romPlainGame :
    OracleGame RomSpec (PresentationBinding × List (OctetString × PresentationBinding))
      PresentationBinding Bool where
  init := do
    let pb ← ProbComp.uniform PresentationBinding
    pure (pb, (pb, []))
  oracle q := fun st => do
    let (y, c') ← memoize (fun _ => ProbComp.uniform PresentationBinding) q st.2
    pure (y, (st.1, c'))
  finish b' _ := b'

private theorem lookup_append_singleton_of_ne {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) {k k' : α} (v : β) (hne : k ≠ k') :
    (l ++ [(k', v)]).lookup k = l.lookup k := by
  induction l with
  | nil => simp [List.lookup, beq_false_of_ne hne]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · simp [List.lookup, hka]
    · simp [List.lookup, beq_false_of_ne hka, ih]

private theorem lookup_append_singleton_eq {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) {k : α} (v : β) (hnot : ∀ p ∈ l, p.1 ≠ k) :
    (l ++ [(k, v)]).lookup k = some v := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have hne : k ≠ a := (hnot (a, b) List.mem_cons_self).symm
    simp only [List.cons_append, List.lookup, beq_false_of_ne hne]
    exact ih fun q hq => hnot q (List.mem_cons_of_mem _ hq)

private theorem mem_fst_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : k ∈ l.map Prod.fst := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · subst hka; simp
    · simp only [List.lookup, beq_false_of_ne hka] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem eval_romReal_eq_presBindRom {Input : Type} (P : AppProfile Input)
    (x₀ x₁ : Input) (b : Bool)
    (A : PresentationBinding → ProbOracleComp RomSpec Bool) :
    ProbComp.eval ((romRealGame P (if b then x₁ else x₀)).run A) =
      ProbComp.eval ((presBindRomGame P x₀ x₁ b).run A) := by
  set x := if b then x₁ else x₀
  let rep : RomBadState P.blindLen → List (OctetString × PresentationBinding) :=
    fun st => st.cache ++ [(P.encode st.blind x, st.pb)]
  let I : RomBadState P.blindLen → Prop :=
    fun st => ∀ p ∈ st.cache, p.1 ≠ P.encode st.blind x
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (romRealGame P x) (presBindRomGame P x₀ x₁ b) rep I
    (by
      simp only [romRealGame, presBindRomGame, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, rep, List.nil_append, x])
    (fun ps hps => by
      simp only [romRealGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, rfl⟩ := hps
      simp [I])
    (fun q st hI => by
      by_cases hq : q = P.encode st.blind x
      · refine ⟨?_, ?_⟩
        · subst hq
          have hlk := lookup_append_singleton_eq st.cache st.pb hI
          simp only [OracleGame.oracleLaw, romRealGame, presBindRomGame, memoize, ↓reduceIte,
            rep, hlk, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        · intro z hz
          simp only [OracleGame.oracleLaw, romRealGame, hq, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact hI
      · have hlk := lookup_append_singleton_of_ne st.cache st.pb hq
        refine ⟨?_, ?_⟩
        · simp only [OracleGame.oracleLaw, romRealGame, presBindRomGame, memoize, hq, ↓reduceIte,
            rep, hlk]
          cases st.cache.lookup q with
          | some y => simp [ProbComp.eval_pure, PMF.pure_map]
          | none =>
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
              PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, List.cons_append]
        · intro z hz
          simp only [OracleGame.oracleLaw, romRealGame, memoize, hq, ↓reduceIte] at hz
          cases hc : st.cache.lookup q with
          | some y =>
            simp only [hc, pure_bind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz; exact hI
          | none =>
            simp only [hc, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
            obtain ⟨y, -, rfl⟩ := hz
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hq
            · exact hI p hp) A
  rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  rfl

private theorem rom_iub {Input : Type} (P : AppProfile Input) (x : Input) :
    ProbOracleComp.IdenticalUntilBad (romIdealGame P x).oracleLaw (romRealGame P x).oracleLaw
      (fun st => st.bad = true) where
  agree q st hgood a st' hgood' := by
    cases q with
    | inl _ => rfl
    | inr q =>
      dsimp only [OracleComp.sumHandler]
      have hb : st.bad = false := Bool.eq_false_iff.mpr hgood
      by_cases hq : q = P.encode st.blind x
      · have hl : (romIdealGame P x).oracleLaw q st (a, st') = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hm
          simp only [OracleGame.oracleLaw, romIdealGame, hq, decide_true, Bool.or_true,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hm
          obtain ⟨⟨_, _⟩, -, heq⟩ := hm
          exact hgood' (by rw [(Prod.mk.inj heq).2])
        have hr : (romRealGame P x).oracleLaw q st (a, st') = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hm
          simp only [OracleGame.oracleLaw, romRealGame, hq, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hm
          exact hgood' (by rw [(Prod.mk.inj hm).2])
        exact hl.trans hr.symm
      · simp only [OracleGame.oracleLaw, romIdealGame, romRealGame, hq, ↓reduceIte, decide_false,
          Bool.or_false, hb]
  absorb_first q st hbad z hz := by
    cases q with
    | inl _ =>
      simp only [OracleComp.sumHandler, StateT.lift, bind, pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact hbad
    | inr q =>
      simp only [OracleComp.sumHandler, OracleGame.oracleLaw, romIdealGame, hbad, Bool.true_or,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
      rfl
  absorb_second q st hbad z hz := by
    cases q with
    | inl _ =>
      simp only [OracleComp.sumHandler, StateT.lift, bind, pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact hbad
    | inr q =>
      by_cases hq : q = P.encode st.blind x
      · simp only [OracleComp.sumHandler, OracleGame.oracleLaw, romRealGame, hq, ↓reduceIte,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz; rfl
      · simp only [OracleComp.sumHandler, OracleGame.oracleLaw, romRealGame, hq, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        obtain ⟨⟨_, _⟩, -, rfl⟩ := hz
        exact hbad

private theorem romIdeal_law_eq_kernel {Input : Type} (P : AppProfile Input) (x : Input)
    (A : PresentationBinding → ProbOracleComp RomSpec Bool) :
    (romIdealGame P x).law A =
      (romPlainGame.law A).bind fun z =>
        (PMF.uniformOfFintype (Octets P.blindLen)).map fun r =>
          (z.1, ⟨r, z.2.1, z.2.2, decide (P.encode r x ∈ z.2.2.map Prod.fst)⟩) := by
  let fill : PresentationBinding × List (OctetString × PresentationBinding) →
      PMF (RomBadState P.blindLen) := fun t =>
    (PMF.uniformOfFintype (Octets P.blindLen)).map fun r =>
      ⟨r, t.1, t.2, decide (P.encode r x ∈ t.2.map Prod.fst)⟩
  have h := OracleGame.law_eq_bind_of_kernel (romIdealGame P x) romPlainGame fill
    (by
      simp only [romIdealGame, romPlainGame, fill, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def,
        List.map_nil, List.not_mem_nil, decide_false]
      rw [PMF.bind_comm]
      rfl)
    (fun q ⟨pb, cache⟩ => by
      simp only [OracleGame.oracleLaw, romIdealGame, romPlainGame, fill, memoize,
        PMF.bind_map, Function.comp_def]
      cases hc : cache.lookup q with
      | some y =>
        have hqm : q ∈ cache.map Prod.fst := mem_fst_of_lookup_some hc
        simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_comp, Function.comp_def]
        change (PMF.uniformOfFintype (Octets P.blindLen)).bind _ =
          (PMF.uniformOfFintype (Octets P.blindLen)).bind _
        refine congrArg _ (funext fun r => congrArg PMF.pure ?_)
        have hb : (decide (P.encode r x ∈ cache.map Prod.fst) || decide (q = P.encode r x)) =
            decide (P.encode r x ∈ cache.map Prod.fst) := by
          by_cases hq : q = P.encode r x
          · simp [← hq, hqm]
          · simp [hq]
        simp only [hb]
      | none =>
        simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun y => ?_)
        change (PMF.uniformOfFintype (Octets P.blindLen)).bind _ =
          (PMF.uniformOfFintype (Octets P.blindLen)).bind _
        refine congrArg _ (funext fun r => congrArg PMF.pure ?_)
        have hb : (decide (P.encode r x ∈ cache.map Prod.fst) || decide (q = P.encode r x)) =
            decide (P.encode r x ∈ ((q, y) :: cache).map Prod.fst) := by
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_cons, List.mem_cons]
          exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
            fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩
        simp only [hb]) A
  simpa only [fill, PMF.map_comp, Function.comp_def] using h

private theorem eval_romIdeal_eq_romPlain {Input : Type} (P : AppProfile Input) (x : Input)
    (A : PresentationBinding → ProbOracleComp RomSpec Bool) :
    ProbComp.eval ((romIdealGame P x).run A) = ProbComp.eval (romPlainGame.run A) := by
  rw [OracleGame.eval_run, OracleGame.eval_run, romIdeal_law_eq_kernel, PMF.map_bind]
  change (romPlainGame.law A).bind _ = (romPlainGame.law A).bind fun z => PMF.pure z.1
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.map_comp]
  exact PMF.map_const _ z.1

private theorem uniform_hit_list_le {Input : Type} (P : AppProfile Input) (x : Input)
    (qs : List OctetString) :
    (PMF.uniformOfFintype (Octets P.blindLen)).toOuterMeasure
        {r | P.encode r x ∈ qs} ≤ (qs.length : ℝ≥0∞) / (256 ^ P.blindLen : ℕ) := by
  have hcard : (Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs).card ≤
      qs.length := by
    have hinj : Set.InjOn (fun r : Octets P.blindLen => P.encode r x)
        (Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs) :=
      fun _ _ _ _ h => (P.encode_inj h).1
    have hsub : (Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs).image
        (fun r => P.encode r x) ⊆ qs.toFinset := by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hr).2
    calc (Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs).card
        = ((Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs).image
            (fun r => P.encode r x)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ qs.toFinset.card := Finset.card_le_card hsub
      _ ≤ qs.length := List.toFinset_card_le qs
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ r : Octets P.blindLen,
      ({r | P.encode r x ∈ qs} : Set (Octets P.blindLen)).indicator
        (PMF.uniformOfFintype (Octets P.blindLen)) r) =
      ((Finset.univ.filter fun r : Octets P.blindLen => P.encode r x ∈ qs).card : ℝ≥0∞) *
        ((Fintype.card (Octets P.blindLen) : ℝ≥0∞)⁻¹) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
      PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, P.card_blind, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le

private theorem romIdeal_bad_le {Input : Type} (P : AppProfile Input) (x : Input)
    {A : PresentationBinding → ProbOracleComp RomSpec Bool} {qH : ℕ}
    (hA : ∀ pb, (A pb).IsQueryBounded qH) :
    ((romIdealGame P x).law A).toOuterMeasure {z | z.2.bad = true} ≤
      (qH : ℝ≥0∞) / (256 ^ P.blindLen : ℕ) := by
  have hlen : ∀ z ∈ (romPlainGame.law A).support, z.2.2.length ≤ qH := by
    intro z hz
    simpa only [Nat.zero_add] using OracleGame.measure_le_of_queryBounded romPlainGame
      (fun st => st.2.length) 0
      (fun ps hps => by
        simp only [romPlainGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hps
        obtain ⟨_, -, rfl⟩ := hps; simp)
      (fun q st z' hz' => by
        simp only [OracleGame.oracleLaw, romPlainGame, memoize] at hz'
        cases hc : st.2.lookup q with
        | some y =>
          simp only [hc, pure_bind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
          subst hz'; exact Nat.le_succ _
        | none =>
          simp only [hc, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz'
          obtain ⟨_, -, rfl⟩ := hz'; simp) hA z hz
  rw [romIdeal_law_eq_kernel, PMF.toOuterMeasure_bind_apply]
  calc ∑' z, romPlainGame.law A z *
        ((PMF.uniformOfFintype (Octets P.blindLen)).map fun r =>
          (z.1, (⟨r, z.2.1, z.2.2, decide (P.encode r x ∈ z.2.2.map Prod.fst)⟩ :
            RomBadState P.blindLen))).toOuterMeasure {w | w.2.bad = true}
      ≤ ∑' z, romPlainGame.law A z * ((qH : ℝ≥0∞) / (256 ^ P.blindLen : ℕ)) := by
        refine tsum_le_tsum fun z => ?_
        by_cases hz : z ∈ (romPlainGame.law A).support
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : (fun r : Octets P.blindLen =>
              (z.1, (⟨r, z.2.1, z.2.2, decide (P.encode r x ∈ z.2.2.map Prod.fst)⟩ :
                RomBadState P.blindLen))) ⁻¹' {w | w.2.bad = true} =
              {r | P.encode r x ∈ z.2.2.map Prod.fst} := by
            ext r; simp
          rw [hpre]
          refine (uniform_hit_list_le P x (z.2.2.map Prod.fst)).trans ?_
          rw [List.length_map, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen z hz) zero_le
        · rw [(PMF.apply_eq_zero_iff _ z).mpr hz, zero_mul, zero_mul]
    _ = (qH : ℝ≥0∞) / (256 ^ P.blindLen : ℕ) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Random-oracle-model single-challenge hiding of `AppProfile`.** When the 32-octet hash is
modeled as a lazy random oracle and the Client samples a fresh uniform `P.blindLen`-octet blinding
value withheld from the Moderator, any Moderator making at most `qH` adaptive post-challenge
random-oracle queries distinguishes `x₀` from `x₁` with advantage at most
`2 * qH / 256 ^ P.blindLen`. -/
theorem presBind_rom_hiding_le {Input : Type} (P : AppProfile Input) (x₀ x₁ : Input)
    {A : PresentationBinding → ProbOracleComp RomSpec Bool} {qH : ℕ}
    (hA : ∀ pb, (A pb).IsQueryBounded qH) :
    (presBindRomAdv P x₀ x₁ A : ℝ) ≤ 2 * (qH : ℝ) / (256 : ℝ) ^ P.blindLen := by
  have hhop : ∀ x : Input,
      ((Adv[(romIdealGame P x).run A, (romRealGame P x).run A] : ℝ≥0) : ℝ) ≤
        (qH : ℝ) / (256 : ℝ) ^ P.blindLen := by
    intro x
    have h1 := OracleGame.advantage_le_of_identicalUntilBad
      (romIdealGame P x) (romRealGame P x) (fun st => st.bad = true) rfl rfl (rom_iub P x) A
    have h2 := h1.trans (romIdeal_bad_le P x hA)
    have hpos : ((256 ^ P.blindLen : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast pow_ne_zero P.blindLen (by decide : (256 : ℕ) ≠ 0)
    have hne : (qH : ℝ≥0∞) / ((256 ^ P.blindLen : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top qH) hpos
    have htr := ENNReal.toReal_mono hne h2
    rw [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at htr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using htr
  have h0 : Adv[(presBindRomGame P x₀ x₁ false).run A, romPlainGame.run A] =
      Adv[(romIdealGame P x₀).run A, (romRealGame P x₀).run A] := by
    rw [Game.advantage_comm, ← eval_romReal_eq_presBindRom P x₀ x₁ false A,
      ← eval_romIdeal_eq_romPlain P x₀ A]
    rfl
  have h1 : Adv[romPlainGame.run A, (presBindRomGame P x₀ x₁ true).run A] =
      Adv[(romIdealGame P x₁).run A, (romRealGame P x₁).run A] := by
    rw [← eval_romReal_eq_presBindRom P x₀ x₁ true A, ← eval_romIdeal_eq_romPlain P x₁ A]
    rfl
  have htri : presBindRomAdv P x₀ x₁ A ≤
      Adv[(romIdealGame P x₀).run A, (romRealGame P x₀).run A] +
        Adv[(romIdealGame P x₁).run A, (romRealGame P x₁).run A] := by
    rw [← h0, ← h1]
    exact advantage_triangle _ _ _
  have htriR : (presBindRomAdv P x₀ x₁ A : ℝ) ≤
      ((Adv[(romIdealGame P x₀).run A, (romRealGame P x₀).run A] : ℝ≥0) : ℝ) +
        ((Adv[(romIdealGame P x₁).run A, (romRealGame P x₁).run A] : ℝ≥0) : ℝ) := by
    exact_mod_cast htri
  rw [two_mul, add_div]
  linarith [hhop x₀, hhop x₁]

/-- **128-bit ROM hiding corollary.** Because every `AppProfile` requires `blindLen ≥ 16` octets
(at least 128 bits), `presBindRomAdv` is at most `2 * qH / 2 ^ 128`. -/
theorem presBind_rom_hiding_le_128 {Input : Type} (P : AppProfile Input) (x₀ x₁ : Input)
    {A : PresentationBinding → ProbOracleComp RomSpec Bool} {qH : ℕ}
    (hA : ∀ pb, (A pb).IsQueryBounded qH) :
    (presBindRomAdv P x₀ x₁ A : ℝ) ≤ 2 * (qH : ℝ) / (2 : ℝ) ^ 128 := by
  refine (presBind_rom_hiding_le P x₀ x₁ hA).trans ?_
  have hpow : (2 : ℝ) ^ 128 ≤ (256 : ℝ) ^ P.blindLen := by
    have hn : (2 : ℕ) ^ 128 ≤ 256 ^ P.blindLen := by
      simpa only [P.card_blind] using P.card_blind_ge
    exact_mod_cast hn
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- Concrete instantiation of `presBind_rom_hiding_le_128` for `rfc9421Profile` with a 16-octet
(128-bit) blinding value. -/
theorem rfc9421Profile_rom_hiding_le_128 {Origin D : Type}
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD)
    (sb₀ sb₁ : SignatureBase Origin D)
    {A : PresentationBinding → ProbOracleComp RomSpec Bool} {qH : ℕ}
    (hA : ∀ pb, (A pb).IsQueryBounded qH) :
    (presBindRomAdv (rfc9421Profile 16 le_rfl encO hO encD hD) sb₀ sb₁ A : ℝ) ≤
      2 * (qH : ℝ) / (2 : ℝ) ^ 128 :=
  presBind_rom_hiding_le_128 _ sb₀ sb₁ hA

/-- Concrete instantiation of `presBind_rom_hiding_le_128` for the text-form `rfc9421TextProfile`
with a 16-octet (128-bit) blinding value. -/
theorem rfc9421TextProfile_rom_hiding_le_128 (sb₀ sb₁ : ValidRfc9421Base)
    {A : PresentationBinding → ProbOracleComp RomSpec Bool} {qH : ℕ}
    (hA : ∀ pb, (A pb).IsQueryBounded qH) :
    (presBindRomAdv (rfc9421TextProfile 16 le_rfl) sb₀ sb₁ A : ℝ) ≤
      2 * (qH : ℝ) / (2 : ℝ) ^ 128 :=
  presBind_rom_hiding_le_128 _ sb₀ sb₁ hA

/-! ### Necessity of fresh, secret blinding -/

/-- One-query offline-guessing Moderator against an unblinded `presentation_binding` function
`h ck x`: queries `(x₀, x₁)` and tests whether the returned binding equals `h ck x₁`. -/
def unblindedGuessAttacker {CK Input PB : Type} [DecidableEq PB]
    (h : CK → Input → PB) (x₀ x₁ : Input) :
    CK → ProbOracleComp (fun _ : Input × Input => PB) Bool := fun ck => do
  let pb ← ProbOracleComp.query (spec := fun _ : Input × Input => PB) (x₀, x₁)
  pure (decide (pb = h ck x₁))

/-- `unblindedGuessAttacker` makes at most `1` query. -/
theorem isQueryBounded_unblindedGuessAttacker {CK Input PB : Type} [DecidableEq PB]
    (h : CK → Input → PB) (x₀ x₁ : Input) (ck : CK) :
    (unblindedGuessAttacker h x₀ x₁ ck).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Collision experiment for an unblinded hash on a fixed pair `(x₀, x₁)`. -/
def pairCollExp {CK Input PB : Type} [DecidableEq PB] (keyGen : ProbComp CK)
    (h : CK → Input → PB) (x₀ x₁ : Input) : Experiment := do
  let ck ← keyGen
  pure (decide (h ck x₀ = h ck x₁))

/-- **Necessity of blinding (exact form for compressing hashes).** When `H.com` ignores its blinding
value (`H.com ck x r = h ck x`), `unblindedGuessAttacker` achieves distinguishing advantage
`1 - Pr[pairCollExp H.keyGen h x₀ x₁]` in `1` query. -/
theorem unblinded_presBind_guess_eq {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (h : CK → Input → PB)
    (hunblind : ∀ ck x r, H.com ck x r = h ck x) (x₀ x₁ : Input) :
    (presBindHidingAdv H (unblindedGuessAttacker h x₀ x₁) : ℝ) =
      1 - Pr[pairCollExp H.keyGen h x₀ x₁] := by
  have he0 : ProbComp.eval ((presBindHidingGame H false).run
      (unblindedGuessAttacker h x₀ x₁)) = ProbComp.eval (pairCollExp H.keyGen h x₀ x₁) := by
    simp only [OracleGame.run, presBindHidingGame, Credential.hideGame, unblindedGuessAttacker,
      pairCollExp, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, Bool.false_eq_true, ↓reduceIte, hunblind, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hp1 : Pr[(presBindHidingGame H true).run (unblindedGuessAttacker h x₀ x₁)] = 1 := by
    refine pr_eq_one_of_forall_mem_support fun g hg => ?_
    simp only [OracleGame.run, presBindHidingGame, Credential.hideGame, unblindedGuessAttacker,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure] at hg
    simp only [StateT.run, ↓reduceIte, hunblind, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hg
    obtain ⟨_, -, _, -, rfl⟩ := hg
    simp
  have hle : Pr[pairCollExp H.keyGen h x₀ x₁] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
  rw [presBindHidingAdv, Credential.hideAdv, coe_advantage, he0, hp1,
    abs_of_nonpos (by linarith)]
  ring

/-- **Necessity of blinding (`Adv = 1`).** If `H.com` omits/ignores the blinding value and
`h ck x₀ ≠ h ck x₁` on `H.keyGen`'s support, the Moderator distinguishes `x₀` from `x₁` with
advantage `1` in `1` query (offline dictionary/guessing attack). -/
theorem unblinded_presBind_guess_eq_one {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (h : CK → Input → PB)
    (hunblind : ∀ ck x r, H.com ck x r = h ck x) (x₀ x₁ : Input)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support, h ck x₀ ≠ h ck x₁) :
    presBindHidingAdv H (unblindedGuessAttacker h x₀ x₁) = 1 := by
  apply NNReal.eq
  rw [unblinded_presBind_guess_eq H h hunblind x₀ x₁]
  have hz : Pr[pairCollExp H.keyGen h x₀ x₁] = 0 := by
    refine pr_eq_zero_of_forall_mem_support fun g hg => ?_
    simp only [pairCollExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hg
    obtain ⟨ck, hck, rfl⟩ := hg
    exact decide_eq_false (hne ck hck)
  rw [hz, sub_zero, NNReal.coe_one]

/-- Broken hiding game where the Client samples a *single* secret blinding value `r` once and reuses
it across every presentation (instead of choosing a fresh blind per presentation). -/
def reusedBlindHidingGame {CK Input PB Blind : Type}
    (H : Credential.HashCommitment CK Input PB Blind) (b : Bool) :
    OracleGame (fun _ : Input × Input => PB) (CK × Blind) CK Bool where
  init := do
    let ck ← H.keyGen
    let r ← H.openGen
    pure (ck, (ck, r))
  oracle mm := fun ⟨ck, r⟩ => pure (H.com ck (if b then mm.2 else mm.1) r, (ck, r))
  finish b' _ := b'

/-- Two-query linking Moderator against a reused (or omitted) blinding value: queries `(x₀, x₀)`
and `(x₀, x₁)` and outputs `true` iff the two returned `presentation_binding` values differ. -/
def reusedBlindLinkAttacker {CK Input PB : Type} [DecidableEq PB] (x₀ x₁ : Input) :
    CK → ProbOracleComp (fun _ : Input × Input => PB) Bool := fun _ => do
  let pb₁ ← ProbOracleComp.query (spec := fun _ : Input × Input => PB) (x₀, x₀)
  let pb₂ ← ProbOracleComp.query (spec := fun _ : Input × Input => PB) (x₀, x₁)
  pure (decide (pb₁ ≠ pb₂))

/-- `reusedBlindLinkAttacker` makes at most `2` queries. -/
theorem isQueryBounded_reusedBlindLinkAttacker {CK Input PB : Type} [DecidableEq PB]
    (x₀ x₁ : Input) (ck : CK) :
    (reusedBlindLinkAttacker (PB := PB) x₀ x₁ ck).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Same-blind collision experiment on a fixed pair `(x₀, x₁)` for a random `(ck, r)`. -/
def sameBlindPairCollExp {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input) : Experiment := do
  let ck ← H.keyGen
  let r ← H.openGen
  pure (decide (H.com ck x₀ r = H.com ck x₁ r))

/-- **Necessity of per-presentation freshness (exact form for compressing hashes).** Reusing a
single secret blinding value across two presentations lets `reusedBlindLinkAttacker` distinguish a
repeated request `(x₀, x₀)` from `(x₀, x₁)` with advantage `1 - Pr[sameBlindPairCollExp H x₀ x₁]`.
-/
theorem reused_blind_presBind_link_eq {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input) :
    (Adv[(reusedBlindHidingGame H false).run (reusedBlindLinkAttacker x₀ x₁),
      (reusedBlindHidingGame H true).run (reusedBlindLinkAttacker x₀ x₁)] : ℝ) =
      1 - Pr[sameBlindPairCollExp H x₀ x₁] := by
  have hp0 : Pr[(reusedBlindHidingGame H false).run (reusedBlindLinkAttacker x₀ x₁)] = 0 := by
    refine pr_eq_zero_of_forall_mem_support fun g hg => ?_
    simp only [OracleGame.run, reusedBlindHidingGame, reusedBlindLinkAttacker,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure] at hg
    simp only [StateT.run, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hg
    obtain ⟨_, -, _, -, rfl⟩ := hg
    simp
  have he1 : ProbComp.eval ((reusedBlindHidingGame H true).run (reusedBlindLinkAttacker x₀ x₁)) =
      (ProbComp.eval (sameBlindPairCollExp H x₀ x₁)).map Bool.not := by
    simp only [OracleGame.run, reusedBlindHidingGame, reusedBlindLinkAttacker,
      sameBlindPairCollExp, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, decide_not]
  have hp1 : Pr[(reusedBlindHidingGame H true).run (reusedBlindLinkAttacker x₀ x₁)] =
      1 - Pr[sameBlindPairCollExp H x₀ x₁] := by
    rw [he1]
    set p := ProbComp.eval (sameBlindPairCollExp H x₀ x₁)
    have htf : (p.map Bool.not) true = p false := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp
    have hsum : p true + p false = 1 := by
      have := p.tsum_coe
      rwa [tsum_fintype, Fintype.sum_bool] at this
    have hsumR : (p true).toReal + (p false).toReal = 1 := by
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hsum,
        ENNReal.toReal_one]
    rw [htf]; linarith
  have hle : Pr[sameBlindPairCollExp H x₀ x₁] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
  rw [coe_advantage, hp0, hp1, zero_sub, abs_neg, abs_of_nonneg (by linarith)]

/-- **Necessity of per-presentation freshness (`Adv = 1`).** Under support-wide non-collision on
`(x₀, x₁)`, reusing a single secret blinding value gives linking advantage `1` in `2` queries. -/
theorem reused_blind_presBind_link_eq_one {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ r ∈ (ProbComp.eval H.openGen).support, H.com ck x₀ r ≠ H.com ck x₁ r) :
    Adv[(reusedBlindHidingGame H false).run (reusedBlindLinkAttacker x₀ x₁),
      (reusedBlindHidingGame H true).run (reusedBlindLinkAttacker x₀ x₁)] = 1 := by
  apply NNReal.eq
  rw [reused_blind_presBind_link_eq H x₀ x₁]
  have hz : Pr[sameBlindPairCollExp H x₀ x₁] = 0 := by
    refine pr_eq_zero_of_forall_mem_support fun g hg => ?_
    simp only [sameBlindPairCollExp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hg
    obtain ⟨ck, hck, r, hr, rfl⟩ := hg
    exact decide_eq_false (hne ck hck r hr)
  rw [hz, sub_zero, NNReal.coe_one]

/-- Hiding game when the Relying Party and Moderator collude (or are the same party), so the
Moderator also learns the Client's fresh blinding value `r` alongside `pb`. -/
def colludingRpHidingGame {CK Input PB Blind : Type}
    (H : Credential.HashCommitment CK Input PB Blind) (b : Bool) :
    OracleGame (fun _ : Input × Input => PB × Blind) CK CK Bool where
  init := H.keyGen >>= fun ck => pure (ck, ck)
  oracle mm := fun ck => do
    let r ← H.openGen
    pure ((H.com ck (if b then mm.2 else mm.1) r, r), ck)
  finish b' _ := b'

/-- One-query Moderator receiving the blinding value `r` from a colluding Relying Party: queries
`(x₀, x₁)` and tests whether `pb = H.com ck x₁ r`. -/
def colludingRpAttacker {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input) :
    CK → ProbOracleComp (fun _ : Input × Input => PB × Blind) Bool := fun ck => do
  let (pb, r) ← ProbOracleComp.query (spec := fun _ : Input × Input => PB × Blind) (x₀, x₁)
  pure (decide (pb = H.com ck x₁ r))

/-- `colludingRpAttacker` makes at most `1` query. -/
theorem isQueryBounded_colludingRpAttacker {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input) (ck : CK) :
    (colludingRpAttacker H x₀ x₁ ck).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun ⟨_, _⟩ => .pure _ 0

/-- **Colluding Relying Party defeats blinding (exact form).** If the Relying Party shares the
fresh blinding value with the Moderator, `colludingRpAttacker` distinguishes `x₀` from `x₁` with
advantage `1 - Pr[sameBlindPairCollExp H x₀ x₁]` in `1` query. -/
theorem colluding_rp_presBind_guess_eq {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input) :
    (Adv[(colludingRpHidingGame H false).run (colludingRpAttacker H x₀ x₁),
      (colludingRpHidingGame H true).run (colludingRpAttacker H x₀ x₁)] : ℝ) =
      1 - Pr[sameBlindPairCollExp H x₀ x₁] := by
  have he0 : ProbComp.eval ((colludingRpHidingGame H false).run (colludingRpAttacker H x₀ x₁)) =
      ProbComp.eval (sameBlindPairCollExp H x₀ x₁) := by
    simp only [OracleGame.run, colludingRpHidingGame, colludingRpAttacker, sameBlindPairCollExp,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  have hp1 : Pr[(colludingRpHidingGame H true).run (colludingRpAttacker H x₀ x₁)] = 1 := by
    refine pr_eq_one_of_forall_mem_support fun g hg => ?_
    simp only [OracleGame.run, colludingRpHidingGame, colludingRpAttacker,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure] at hg
    simp only [StateT.run, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hg
    obtain ⟨_, -, _, -, rfl⟩ := hg
    simp
  have hle : Pr[sameBlindPairCollExp H x₀ x₁] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
  rw [coe_advantage, he0, hp1, abs_of_nonpos (by linarith)]
  ring

/-- **Colluding Relying Party defeats blinding (`Adv = 1`).** Under support-wide non-collision on
`(x₀, x₁)`, leaking the blinding value to the Moderator gives advantage `1` in `1` query. -/
theorem colluding_rp_presBind_guess_eq_one {CK Input PB Blind : Type} [DecidableEq PB]
    (H : Credential.HashCommitment CK Input PB Blind) (x₀ x₁ : Input)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ r ∈ (ProbComp.eval H.openGen).support, H.com ck x₀ r ≠ H.com ck x₁ r) :
    Adv[(colludingRpHidingGame H false).run (colludingRpAttacker H x₀ x₁),
      (colludingRpHidingGame H true).run (colludingRpAttacker H x₀ x₁)] = 1 := by
  apply NNReal.eq
  rw [colluding_rp_presBind_guess_eq H x₀ x₁]
  have hz : Pr[sameBlindPairCollExp H x₀ x₁] = 0 := by
    refine pr_eq_zero_of_forall_mem_support fun g hg => ?_
    simp only [sameBlindPairCollExp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hg
    obtain ⟨ck, hck, r, hr, rfl⟩ := hg
    exact decide_eq_false (hne ck hck r hr)
  rw [hz, sub_zero, NNReal.coe_one]

/-- Concrete non-vacuous witness for `unblinded_presBind_guess_eq_one` on `Bool` inputs and
32-octet `PresentationBinding` outputs (ignoring a 16-octet uniform blinding value). -/
theorem unblinded_presBind_guess_witness :
    let h : Unit → Bool → PresentationBinding := fun _ b _ => if b then 1 else 0
    let H : Credential.HashCommitment Unit Bool PresentationBinding (Octets 16) :=
      ⟨pure (), fun ck x _ => h ck x, ProbComp.uniform (Octets 16)⟩
    presBindHidingAdv H (unblindedGuessAttacker h false true) = 1 := by
  intro h H
  refine unblinded_presBind_guess_eq_one H h (fun _ _ _ => rfl) false true fun _ _ heq => ?_
  have h0 := congrFun heq 0
  exact absurd h0 (by decide)

end MoleSpec.RequestBinding.Presentation
