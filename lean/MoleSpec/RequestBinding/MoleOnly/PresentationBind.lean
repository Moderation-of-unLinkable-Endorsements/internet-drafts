module

public import MoleSpec.RequestBinding.Presentation
public import MoleSpec.RequestBinding.MoleOnly.EndorsementBind
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind

/-!
# Mode 1 opaque 32-octet `presentation_binding` for Credentials and Endorsements

This module generalizes Mode 1 (`MoleSpec.RequestBinding.MoleOnly`) to the proposed
`presentation-binding` and `endorsement-binding` interface, where both Credential spends and
non-issuance Endorsement presentations hash an opaque 32-octet `PresentationBinding` instead of an
RFC 9421 `SignatureBase` directly, and a blinded RFC 9421 `SignatureBase` hash
(`Presentation.rfc9421Profile` or text-form `Presentation.rfc9421TextProfile`) is one
`Presentation.AppProfile` instantiating it. It layers
directly over `CredentialSpendBind` and `MoleSpec.Endorsement` without modifying or duplicating
their proofs.

## Main definitions and results

* **Credential spends (`SpendPresBinding`):**
  * `SpendPresBinding.spendDigest : SCtx → PresentationBinding → Chal`, with canonical
    `SpendPresBinding.draft hash := ⟨Deploy.derivePresentationDigest hash⟩`
    (`SHA-256("MOLE-Credential-Presentation-v1" || 0x00 || I2OSP(len(spend_context), 2) ||
    spend_context || presentation_binding)`).
  * `toOpaqueReqBinding` embeds `(sctx, pb)` in `spendSignGame`'s `SCtx` slot (ignoring the dummy
    `SignatureBase`), giving `moleOnly_act_presBind` (via `spendPresCollFinder`, avoiding trivial
    collisions on the ignored `SignatureBase`), `moleOnly_act_presBind_draft`,
    `moleOnly_act_presBind_draft_voleAct`, and lifted `moleOnly_act_pres_{S4,S5,S6,H2}`.
  * `toBlindedReqBinding` pairs each `sctx` with a per-presentation blinding value
    `Octets P.blindLen` and sets `challenge_digest = B.spendDigest sctx (P.eval pbHash blind sb)`,
    giving `moleOnly_act_reqBind_profile`, `moleOnly_act_reqBind_draft_sameHash` (tight `1×`
    `digestCollAdv hash` when `DerivePresentationDigest` and `P` share `hash`, plus `bodyHash`),
    `moleOnly_act_reqBind_rfc9421_draft`, and `moleOnly_act_reqBind_draft_voleAct`.
  * `credPresentationInput_empty_ne_nonempty`: an empty `spend_context` never collides with a
    non-empty one.
* **Endorsements (`IhatPresBinding`):**
  * `IhatPresBinding` stores `red : Origin → C.Context` and
    `endorseDigest : C.Context → PresentationBinding → C.Challenge`, passing `ctx_red` directly into
    `Endorsement.Binding.digest` (unlike `IhatReqBinding.toEndorsementBinding`, which dropped
    `ctx_red`). Canonical `IhatPresBinding.draft` and `draft16` use
    `Deploy.deriveEndorsementPresentationDigest`
    (`SHA-256("MOLE-Endorsement-Presentation-v1" || 0x00 || redemption_context ||
    presentation_binding)`).
  * `toReqBindingAt` bridges to `IhatReqBinding` at a fixed origin `orig` (so `fastPath_equiv`,
    `moleOnly_ihat_S1`, and `moleOnly_ihat_S2` apply directly).
  * `moleOnly_ihat_presBind`, `moleOnly_ihat_presBind_draft`, `moleOnly_ihat_presBind_draft16`,
    `moleOnly_ihat_presBind_discharge` (via `Endorsement.malleability_discharge`),
    `moleOnly_ihat_profile_bind`, `moleOnly_ihat_profile_bind_draft_sameHash` (tight `1×`
    `digestCollAdv hash`), `moleOnly_ihat_rfc9421_bind`, `moleOnly_ihat_rfc9421Text_bind` (using raw
    RFC 9421 Section 2.5 UTF-8 text on `ValidRfc9421Base`), and `ihat_rfc9421_req_eq_or_body_coll`.
  * **Cross-purpose separation:** `endorsePres_ne_issuance_or_coll`, `endorsePurposeBinding`, and
    `moleOnly_ihat_cross_purpose_bind` (a non-issuance Endorsement presentation Token cannot be
    accepted as a Credential-issuance Token or vice versa, with **no** `digestCollAdv red` term
    because the labels `"MOLE-Endorsement-Presentation-v1"` and `"MOLE-Redemption-Issuance-v1"` are
    distinct for all `redemption_context` values).
  * **`redemption_context` non-contamination:** `ihatPres_coord_indep_pb` and
    `ihatPres_nullifier_indep_pb` (positive: `presentation_binding` does not affect the nullifier),
    and `pb_in_redemptionContext_distinct_coords`, `pb_in_redemptionContext_bypasses_limit`, and
    `pb_in_redemptionContext_valid_witness` (necessity: mixing `presentation_binding` into
    `redemption_context` yields arbitrarily many valid `showIndex = 0` presentations with distinct
    nullifiers from a single Endorsement under `presentation_limit = 1`).

## Scope boundaries

* **Inherited `CredentialSpendBind` and `Endorsement` scope:** `spendSignGame` still co-locates
  proof verification with `Ledger` (no separate RP-to-Moderator forwarding), leaves `sctx`
  unauthenticated (and `credPresentationInput Field.empty pb` does not bind `max_top_up` or
  `origin`), does not bind `com'` or `π`, and discharges VOLE-ACT binding only in
  `SpendSignMode.honest` under joint-CRS `seSetup` (external ROM/Fiat–Shamir gap). `IhatPresBinding`
  inherits `Endorsement.bindingGame`'s fixed-target, single-show, same-nullifier, stored-`pk`, and
  plain-model `Extractor` scope.
* **Blinding-value secrecy:** in `toBlindedReqBinding` and `withProfile`, the blinding value is
  explicitly visible in the binding game (giving the adversary the *stronger* capability of choosing
  or seeing `blind`, as when checking binding against a Relying Party). Moderator privacy of
  `presentation_binding` (when the Client withholds `blind` from the Moderator) is proved separately
  in `MoleSpec.RequestBinding.Presentation` (`presBind_hiding`, `presBind_rom_hiding_le_128`,
  `rfc9421Profile_rom_hiding_le_128`, and the unblinded/reused-blind/colluding-RP attacks).
* **Length checks and RFC 9421 encoding:** `SpendPresBinding.draft` takes `Deploy.Field`
  (`length < 65536`); raw wire rejection of `length > 65535` and missing/wrong-length
  `presentation_binding` is `Deploy.credPresentationInput?` and `Deploy.parsePresentationBinding`.
  `rfc9421Profile` uses the illustrative label `"MOLE-HTTP-RFC9421-v1"` and globally injective
  `encodeSignatureBaseOctets`; `rfc9421TextProfile` uses raw UTF-8 `SignatureBase.formatRfc9421` on
  `ValidRfc9421Base` and directly instantiates `IhatPresBinding.withProfile`
  (`moleOnly_ihat_rfc9421Text_bind`). Because `SpendPresBinding.toBlindedReqBinding` wraps
  `spendSignGame` over unrestricted `SignatureBase Origin D` (and `VerifyPolicy.checkReq` does not
  check LF-freeness), text-form Credential spends compose `moleOnly_act_presBind_draft` with
  `rfc9421TextProfile` on `ValidRfc9421Base` (via `digestCollAdv_appProfile_eq` or
  `digestCollAdv_twoStage_sameHash_le`).
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols AnonymousToken MintPresent
open MoleSpec.Credential MoleSpec.Deploy MoleSpec.RequestBinding.Presentation
open scoped NNReal ENNReal
open scoped MoleSpec.Endorsement

/-- Default empty `Deploy.Field` (scoped to `MoleOnly`, used as the fallback in collision
finders). -/
scoped instance instInhabitedDeployField : Inhabited Field := ⟨Field.empty⟩

/-! ### Credential spends with opaque 32-octet `PresentationBinding` -/

/-- Challenge-digest derivation for a Credential spend taking a spend context and an opaque
32-octet `PresentationBinding` (generalizing `SpendReqBinding.spendDigest`). -/
structure SpendPresBinding (SCtx Chal : Type) where
  /-- Compute `challenge_digest` from `spend_context` and `presentation_binding`. -/
  spendDigest : SCtx → PresentationBinding → Chal

namespace SpendPresBinding

/-- Uncurried `spendDigest` over `SCtx × PresentationBinding`. -/
def pairDigest {SCtx Chal : Type} (B : SpendPresBinding SCtx Chal) :
    SCtx × PresentationBinding → Chal :=
  fun p => B.spendDigest p.1 p.2

/-- Canonical `SpendPresBinding` for the proposed `DerivePresentationDigest`:
`hash ("MOLE-Credential-Presentation-v1" || 0x00 || I2OSP(len(sc), 2) || sc || pb)`. -/
def draft (hash : OctetString → ChallengeDigest) : SpendPresBinding Field ChallengeDigest where
  spendDigest := derivePresentationDigest hash

/-- `SpendPresBinding.draft` evaluates `Deploy.derivePresentationDigest`. -/
@[simp] theorem draft_spendDigest (hash : OctetString → ChallengeDigest)
    (sc : Field) (pb : PresentationBinding) :
    (draft hash).spendDigest sc pb = derivePresentationDigest hash sc pb := rfl

/-- Embed an opaque `SpendPresBinding` into `SpendReqBinding` by placing `(sctx, pb)` in the
`SCtx` slot and ignoring the `SignatureBase` argument. -/
def toOpaqueReqBinding {SCtx Chal : Type} (B : SpendPresBinding SCtx Chal)
    (Origin D : Type) (bodyHash : OctetString → D) :
    SpendReqBinding (SCtx × PresentationBinding) Origin D Chal where
  spendDigest p _ := B.spendDigest p.1 p.2
  bodyHash := bodyHash

/-- Instantiate a `SpendPresBinding` with an unblinded `SignatureBase → PresentationBinding` map
(e.g. when the blinding value is fixed or folded into `SCtx`). -/
def toReqBinding {SCtx Origin D Chal : Type} (B : SpendPresBinding SCtx Chal)
    (computePb : SignatureBase Origin D → PresentationBinding) (bodyHash : OctetString → D) :
    SpendReqBinding SCtx Origin D Chal where
  spendDigest sctx sb := B.spendDigest sctx (computePb sb)
  bodyHash := bodyHash

/-- Instantiate a `SpendPresBinding` with a blinded `Presentation.AppProfile` over
`SignatureBase Origin D`: each spend carries `(sctx, blind)` in the `SCtx` slot and hashes
`B.spendDigest sctx (P.eval pbHash blind sb)`. -/
def toBlindedReqBinding {SCtx Origin D Chal : Type} (B : SpendPresBinding SCtx Chal)
    (P : AppProfile (SignatureBase Origin D)) (pbHash : OctetString → PresentationBinding)
    (bodyHash : OctetString → D) :
    SpendReqBinding (SCtx × Octets P.blindLen) Origin D Chal where
  spendDigest p sb := B.spendDigest p.1 (P.eval pbHash p.2 sb)
  bodyHash := bodyHash

end SpendPresBinding

/-- An empty `spend_context` never shares a `credPresentationInput` with any non-empty
`spend_context` (even for different `presentation_binding` values). -/
theorem credPresentationInput_empty_ne_nonempty {sc : Field} (hne : sc.val ≠ [])
    (pb₁ pb₂ : PresentationBinding) :
    credPresentationInput Field.empty pb₁ ≠ credPresentationInput sc pb₂ := by
  intro h
  have hsc := (credPresentationInput_inj h).1
  exact hne (congrArg Subtype.val hsc.symm)

/-- Reassociate `((sctx, blind), sb)` into `(sctx, (blind, sb))`. -/
def reassocBlinded {α β γ : Type} (x : (α × β) × γ) : α × (β × γ) :=
  (x.1.1, (x.1.2, x.2))

/-- `reassocBlinded` is injective. -/
theorem reassocBlinded_injective {α β γ : Type} :
    Function.Injective (reassocBlinded (α := α) (β := β) (γ := γ)) := by
  rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
  simp only [reassocBlinded, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

section OpaqueAct

variable {w : ℕ} {T : ActTypes} {SCtx Origin D : Type}
  [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D]

/-- Scan a `SpendSignState` over `SCtx × PresentationBinding` for the first `(signed, accepted)`
pair colliding under `B.pairDigest` (ignoring the dummy `SignatureBase`). -/
def findSpendPresColl [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    (B : SpendPresBinding SCtx T.Chal)
    (st : SpendSignState T (SCtx × PresentationBinding) Origin D) :
    (SCtx × PresentationBinding) × (SCtx × PresentationBinding) :=
  match (st.signed.product st.accepted).find? fun ea =>
      decide (ea.1.sctx ≠ ea.2.sctx ∧ B.pairDigest ea.1.sctx = B.pairDigest ea.2.sctx) with
  | some (e, a) => (e.sctx, a.sctx)
  | none => ((default, PresentationBinding.zero), (default, PresentationBinding.zero))

/-- Explicit `B.pairDigest` collision finder built from one execution of `spendSignGame` under
`B.toOpaqueReqBinding`. -/
def spendPresCollFinder [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx] {Out : Type}
    (S : ActScheme w T) (B : SpendPresBinding SCtx T.Chal) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D Out) :
    ProbComp ((SCtx × PresentationBinding) × (SCtx × PresentationBinding)) :=
  S.setup >>= fun pp =>
    (spendSignGame S (B.toOpaqueReqBinding Origin D bodyHash) pol mode pp
      fun _ _ => false).exec (A pp) >>= fun z =>
      pure (findSpendPresColl B z.2)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D] in
private theorem findSpendPresColl_wins [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    (B : SpendPresBinding SCtx T.Chal)
    {st : SpendSignState T (SCtx × PresentationBinding) Origin D}
    {e : SignedSpend T (SCtx × PresentationBinding) Origin D}
    {a : AcceptedSpend T (SCtx × PresentationBinding) Origin D}
    (he : e ∈ st.signed) (ha : a ∈ st.accepted)
    (hne : e.sctx ≠ a.sctx) (heq : B.pairDigest e.sctx = B.pairDigest a.sctx) :
    let p := findSpendPresColl B st
    p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2 := by
  dsimp only [findSpendPresColl]
  cases hf : (st.signed.product st.accepted).find? fun ea =>
      decide (ea.1.sctx ≠ ea.2.sctx ∧ B.pairDigest ea.1.sctx = B.pairDigest ea.2.sctx) with
  | none =>
    have h := List.find?_eq_none.mp hf (e, a) (List.mem_product.mpr ⟨he, ha⟩)
    simp [hne, heq] at h
  | some ea =>
    rcases ea with ⟨_, _⟩
    have h := List.find?_some hf
    exact of_decide_eq_true h

/-- **Opaque `(spend_context, presentation_binding, amount)` binding for Credential spends.**
Under `B.toOpaqueReqBinding`, getting an unrevealed honest `(ctx, nf)` accepted with a different
`spend_context`, `presentation_binding`, or spend amount `s` is bounded by `actBindAdv` plus
`digestCollAdv B.pairDigest` (with no spurious collision on the ignored `SignatureBase`). -/
theorem moleOnly_act_presBind [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    {Out : Type} (S : ActScheme w T) (B : SpendPresBinding SCtx T.Chal)
    (bodyHash : OctetString → D) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D Out) :
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    Pr[spendSignExperiment S B' pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.sctx.1 ≠ a.sctx.1 ∨ e.sctx.2 ≠ a.sctx.2 ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B' pol mode A +
        (digestCollAdv B.pairDigest (spendPresCollFinder S B bodyHash pol mode A) : ℝ) := by
  intro B'
  let G (pp : T.PP) := spendSignGame S B' pol mode pp (fun (_ : Out) _ => false)
  let gW : Out → SpendSignState T (SCtx × PresentationBinding) Origin D → Bool := fun _ st =>
    decide (FieldTransplanted st fun e a =>
      decide (e.sctx.1 ≠ a.sctx.1 ∨ e.sctx.2 ≠ a.sctx.2 ∨ e.s ≠ a.s))
  let g₀ : Out → SpendSignState T (SCtx × PresentationBinding) Origin D → Bool := fun _ st =>
    decide (SpendChanged B' st)
  let g₁ : Out → SpendSignState T (SCtx × PresentationBinding) Origin D → Bool := fun _ st =>
    let p := findSpendPresColl B st
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  have hmass :
      ProbComp.eval (S.setup >>= fun pp => ((G pp).withFinish gW).run (A pp)) true ≤
        ProbComp.eval (S.setup >>= fun pp => ((G pp).withFinish g₀).run (A pp)) true +
        ProbComp.eval (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) true := by
    simp only [ProbComp.eval_bind, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun pp => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hsum := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin 2)) (G pp) gW
      (fun i : Fin 2 => match i with | 0 => g₀ | 1 => g₁) (A pp) fun z _ hw => by
        obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
        by_cases hch : SpendChangedAt B' z.2 a
        · exact ⟨0, Finset.mem_univ _, decide_eq_true ⟨a, ha, hch⟩⟩
        · simp only [SpendChangedAt, hu, true_and, not_forall, not_or, not_not] at hch
          obtain ⟨e, he, hctx, hnf, hdeq, hseq⟩ := hch
          have hd := of_decide_eq_true (hall e he hctx hnf)
          have hpne : e.sctx ≠ a.sctx := by
            intro hp
            rcases hd with h1 | h2 | h3
            · exact h1 (congrArg Prod.fst hp)
            · exact h2 (congrArg Prod.snd hp)
            · exact h3 hseq
          exact ⟨1, Finset.mem_univ _,
            decide_eq_true (findSpendPresColl_wins B he ha hpne hdeq)⟩
    simpa only [Fin.sum_univ_two] using hsum
  have hcoll : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (spendPresCollFinder S B bodyHash pol mode A) := by
    simp only [collExperiment, spendPresCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  rw [hcoll] at hmass
  have hne₀ := PMF.apply_ne_top
    (ProbComp.eval (S.setup >>= fun pp => ((G pp).withFinish g₀).run (A pp))) true
  have hne₁ := PMF.apply_ne_top
    (ProbComp.eval (collExperiment B.pairDigest (spendPresCollFinder S B bodyHash pol mode A))) true
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne₀, hne₁⟩) hmass
  rwa [ENNReal.toReal_add hne₀ hne₁] at htr

/-- **Opaque Credential spend binding with `DerivePresentationDigest` (`SpendPresBinding.draft`).**
Reduces the digest-collision term directly to `digestCollAdv hash` on `credPresentationInput`. -/
theorem moleOnly_act_presBind_draft {T₀ : ActTypes} {Out : Type}
    [DecidableEq T₀.Ctx] [DecidableEq T₀.Nf]
    (S : ActScheme w { T₀ with Chal := ChallengeDigest })
    (hash : OctetString → ChallengeDigest) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w { T₀ with Chal := ChallengeDigest }
      (Field × PresentationBinding) Origin D Out) :
    let B := SpendPresBinding.draft hash
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    Pr[spendSignExperiment S B' pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.sctx.1 ≠ a.sctx.1 ∨ e.sctx.2 ≠ a.sctx.2 ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B' pol mode A +
        (digestCollAdv hash (Prod.map (fun p => credPresentationInput p.1 p.2)
          (fun p => credPresentationInput p.1 p.2) <$>
          spendPresCollFinder S B bodyHash pol mode A) : ℝ) := by
  dsimp only
  have h := moleOnly_act_presBind S (SpendPresBinding.draft hash) bodyHash pol mode A
  dsimp only at h
  rwa [show (SpendPresBinding.draft hash).pairDigest =
      fun p : Field × PresentationBinding => derivePresentationDigest hash p.1 p.2 from rfl,
    digestCollAdv_derivePresentationDigest_eq] at h

/-- **Single-use (`S5`) under opaque `SpendPresBinding`.** -/
theorem moleOnly_act_pres_S5 {Out : Type} (S : ActScheme w T)
    (B : SpendPresBinding SCtx T.Chal) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D Out) :
    Pr[spendSignExperiment S (B.toOpaqueReqBinding Origin D bodyHash) pol mode (fun _ st =>
      decide (¬st.ledger.seen.Nodup ∨ ¬(st.accepted.map fun a => (a.ctx, a.nf)).Nodup)) A] = 0 :=
  moleOnly_act_S5 S _ pol mode A

/-- **Quota conservation (`S4`) under opaque `SpendPresBinding`.** -/
theorem moleOnly_act_pres_S4 (S : ActScheme w T)
    (B : SpendPresBinding SCtx T.Chal) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D T.Ctx) :
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    Pr[spendSignExperiment S B' pol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      actConservationAdv S (spendConsAdv S B' pol mode A) :=
  moleOnly_act_S4 S _ pol mode A

/-- **Unissued-context unforgeability (`H2`) under opaque `SpendPresBinding`.** -/
theorem moleOnly_act_pres_H2 (S : ActScheme w T)
    (B : SpendPresBinding SCtx T.Chal) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D T.Ctx) :
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    Pr[spendSignExperiment S B' pol mode (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A] ≤
      actForgeAdv S (spendConsAdv S B' pol mode A) :=
  moleOnly_act_H2 S _ pol mode A

/-- **Revocation (`S6`, `mode = .honest`) under opaque `SpendPresBinding`.** -/
theorem moleOnly_act_pres_S6 {Out : Type} (S : ActScheme w T) (pub : PublicNullifier S)
    (B : SpendPresBinding SCtx T.Chal) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T (SCtx × PresentationBinding) Origin D Out) :
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    Pr[spendSignExperiment S B' pol .honest (spendS6Finish true) A] ≤
      actHonestZeroForgeAdv S (spendHonestAdv S pub B' pol A) :=
  moleOnly_act_S6 S pub _ pol A

/-! ### Blinded `AppProfile` and RFC 9421 Credential spend binding -/

/-- **Two-stage Credential spend request binding for any `AppProfile` over `SignatureBase`.**
Bounds transplant of `req`, `(sctx, blind)`, `sb`, or `s` by `actBindAdv` plus `B.pairDigest`,
`P.eval pbHash`, and `bodyHash` collision advantages. -/
theorem moleOnly_act_reqBind_profile [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    {Out : Type} (S : ActScheme w T) (B : SpendPresBinding SCtx T.Chal)
    (P : AppProfile (SignatureBase Origin D)) (pbHash : OctetString → PresentationBinding)
    (bodyHash : OctetString → D) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w T (SCtx × Octets P.blindLen) Origin D Out) :
    let B' := B.toBlindedReqBinding P pbHash bodyHash
    let inner : Octets P.blindLen × SignatureBase Origin D → PresentationBinding :=
      fun p => P.eval pbHash p.1 p.2
    let F := Prod.map reassocBlinded reassocBlinded <$> spendDigestCollFinder S B' pol mode A
    Pr[spendSignExperiment S B' pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B' pol mode A +
        (digestCollAdv B.pairDigest (Prod.map (Prod.map id inner) (Prod.map id inner) <$> F) : ℝ) +
        (digestCollAdv inner (Prod.map Prod.snd Prod.snd <$> F) : ℝ) +
        (digestCollAdv bodyHash (spendBodyCollFinder S B' pol mode A) : ℝ) := by
  intro B' inner F
  have hbase := moleOnly_act_reqBind S B' pol hfc mode A
  have hre : digestCollAdv B'.pairDigest (spendDigestCollFinder S B' pol mode A) =
      digestCollAdv (fun p : SCtx × (Octets P.blindLen × SignatureBase Origin D) =>
        B.pairDigest (p.1, inner p.2)) F :=
    digestCollAdv_comp_eq
      (fun p : SCtx × (Octets P.blindLen × SignatureBase Origin D) =>
        B.pairDigest (p.1, inner p.2))
      reassocBlinded_injective _
  have hcomp := digestCollAdv_comp_le B.pairDigest inner F
  have hcompR : (digestCollAdv B'.pairDigest (spendDigestCollFinder S B' pol mode A) : ℝ) ≤
      (digestCollAdv B.pairDigest (Prod.map (Prod.map id inner) (Prod.map id inner) <$> F) : ℝ) +
        (digestCollAdv inner (Prod.map Prod.snd Prod.snd <$> F) : ℝ) := by
    rw [hre]; exact_mod_cast hcomp
  change _ ≤ actBindAdv S B' pol mode A + _ + _ +
    (digestCollAdv B'.bodyHash (spendBodyCollFinder S B' pol mode A) : ℝ)
  linarith

/-- **Tight (`1×`) Credential spend request binding when `DerivePresentationDigest` and the
`AppProfile` share `hash` (e.g. SHA-256).** -/
theorem moleOnly_act_reqBind_draft_sameHash {T₀ : ActTypes} {Out : Type}
    [DecidableEq T₀.Ctx] [DecidableEq T₀.Nf]
    (S : ActScheme w { T₀ with Chal := ChallengeDigest })
    (hash : OctetString → ChallengeDigest)
    (P : AppProfile (SignatureBase Origin D)) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w { T₀ with Chal := ChallengeDigest }
      (Field × Octets P.blindLen) Origin D Out) :
    let B' := (SpendPresBinding.draft hash).toBlindedReqBinding P hash bodyHash
    let F := Prod.map reassocBlinded reassocBlinded <$> spendDigestCollFinder S B' pol mode A
    Pr[spendSignExperiment S B' pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B' pol mode A +
        (digestCollAdv hash (twoStageCollFinder hash
          (fun p : Field × PresentationBinding => credPresentationInput p.1 p.2)
          (fun p : Octets P.blindLen × SignatureBase Origin D => P.encode p.1 p.2) F) : ℝ) +
        (digestCollAdv bodyHash (spendBodyCollFinder S B' pol mode A) : ℝ) := by
  intro B' F
  have hbase := moleOnly_act_reqBind S B' pol hfc mode A
  have hre : digestCollAdv B'.pairDigest (spendDigestCollFinder S B' pol mode A) =
      digestCollAdv (fun p : Field × (Octets P.blindLen × SignatureBase Origin D) =>
        hash (credPresentationInput p.1 (hash (P.encode p.2.1 p.2.2)))) F :=
    digestCollAdv_comp_eq
      (fun p : Field × (Octets P.blindLen × SignatureBase Origin D) =>
        hash (credPresentationInput p.1 (hash (P.encode p.2.1 p.2.2))))
      reassocBlinded_injective _
  have htwo := digestCollAdv_twoStage_sameHash_le hash
    credPresentationInput_injective P.encode_injective F
  have htwoR : (digestCollAdv B'.pairDigest (spendDigestCollFinder S B' pol mode A) : ℝ) ≤
      (digestCollAdv hash (twoStageCollFinder hash
        (fun p : Field × PresentationBinding => credPresentationInput p.1 p.2)
        (fun p : Octets P.blindLen × SignatureBase Origin D => P.encode p.1 p.2) F) : ℝ) := by
    rw [hre]; exact_mod_cast htwo
  change _ ≤ actBindAdv S B' pol mode A + _ +
    (digestCollAdv B'.bodyHash (spendBodyCollFinder S B' pol mode A) : ℝ)
  linarith

/-- **RFC 9421 application-profile instantiation** of `moleOnly_act_reqBind_draft_sameHash` (with a
`blindLen ≥ 16`-octet blinding value and illustrative label `"MOLE-HTTP-RFC9421-v1"`). -/
theorem moleOnly_act_reqBind_rfc9421_draft {T₀ : ActTypes} {Out : Type}
    [DecidableEq T₀.Ctx] [DecidableEq T₀.Nf]
    (S : ActScheme w { T₀ with Chal := ChallengeDigest })
    (hash : OctetString → ChallengeDigest) (blindLen : ℕ) (hblind : 16 ≤ blindLen)
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD)
    (bodyHash : OctetString → D) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (mode : SpendSignMode)
    (A : SpendSignAdversary w { T₀ with Chal := ChallengeDigest }
      (Field × Octets blindLen) Origin D Out) :
    let P := rfc9421Profile blindLen hblind encO hO encD hD
    let B' := (SpendPresBinding.draft hash).toBlindedReqBinding P hash bodyHash
    let F := Prod.map reassocBlinded reassocBlinded <$> spendDigestCollFinder S B' pol mode A
    Pr[spendSignExperiment S B' pol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S B' pol mode A +
        (digestCollAdv hash (twoStageCollFinder hash
          (fun p : Field × PresentationBinding => credPresentationInput p.1 p.2)
          (fun p : Octets P.blindLen × SignatureBase Origin D => P.encode p.1 p.2) F) : ℝ) +
        (digestCollAdv bodyHash (spendBodyCollFinder S B' pol mode A) : ℝ) :=
  moleOnly_act_reqBind_draft_sameHash S hash
    (rfc9421Profile blindLen hblind encO hO encD hD) bodyHash pol hfc mode A

end OpaqueAct

section VoleActPres

variable {V₀ : VoleActTypes} {Origin D ExtTrap : Type}
  [Inhabited V₀.Ctx] [DecidableEq V₀.Com] [Fintype V₀.Nf] [Inhabited V₀.Nf]
  [Fintype V₀.Salt] [Nonempty V₀.Salt] [Inhabited V₀.Opn] [Inhabited V₀.Sg]
  [DecidableEq V₀.CK] [DecidableEq V₀.SPK] [DecidableEq V₀.Ctx] [DecidableEq V₀.Nf]
  [DecidableEq V₀.Salt] [DecidableEq Origin] [DecidableEq D]

/-- **End-to-end VOLE-ACT opaque presentation binding (`mode = .honest`).** Chains
`moleOnly_act_presBind_draft` with `actBindAdv_voleAct_le_hiding` for
`V = { V₀ with Chal := ChallengeDigest }`. Same scope and caveats as
`moleOnly_act_reqBind_voleAct`. -/
theorem moleOnly_act_presBind_draft_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w { V₀ with Chal := ChallengeDigest }) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V₀.CRS × V₀.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V₀.CRS ExtTrap (SpendStmt { V₀ with Chal := ChallengeDigest })
      (SpendWit { V₀ with Chal := ChallengeDigest }) V₀.Pi)
    (hash : OctetString → ChallengeDigest) (bodyHash : OctetString → D)
    (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes { V₀ with Chal := ChallengeDigest })
      (Field × PresentationBinding) Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let V := { V₀ with Chal := ChallengeDigest }
    let B := SpendPresBinding.draft hash
    let B' := B.toOpaqueReqBinding Origin D bodyHash
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B' pol q A)
    Pr[spendSignExperiment S B' pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.sctx.1 ≠ a.sctx.1 ∨ e.sctx.2 ≠ a.sctx.2 ∨ e.s ≠ a.s))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B' pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B' pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B' pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B' pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B' pol q A)])) +
      (digestCollAdv hash (Prod.map (fun p => credPresentationInput p.1 p.2)
        (fun p => credPresentationInput p.1 p.2) <$>
        spendPresCollFinder S B bodyHash pol .honest A) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_presBind_draft
    (T₀ := voleActTypes { V₀ with Chal := ChallengeDigest })
    (voleAct w .full P).toActScheme hash bodyHash pol .honest A
  have hact := actBindAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    ((SpendPresBinding.draft hash).toOpaqueReqBinding Origin D bodyHash) pol hA
  dsimp only at hbase
  linarith

/-- **End-to-end VOLE-ACT blinded-profile request binding (`mode = .honest`, tight `1×` shared
`hash`).** Chains `moleOnly_act_reqBind_draft_sameHash` with `actBindAdv_voleAct_le_hiding`. -/
theorem moleOnly_act_reqBind_draft_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w { V₀ with Chal := ChallengeDigest }) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V₀.CRS × V₀.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V₀.CRS ExtTrap (SpendStmt { V₀ with Chal := ChallengeDigest })
      (SpendWit { V₀ with Chal := ChallengeDigest }) V₀.Pi)
    (hash : OctetString → ChallengeDigest) (prof : AppProfile (SignatureBase Origin D))
    (bodyHash : OctetString → D) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true)
    {A : SpendSignAdversary w (voleActTypes { V₀ with Chal := ChallengeDigest })
      (Field × Octets prof.blindLen) Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let V := { V₀ with Chal := ChallengeDigest }
    let B' := (SpendPresBinding.draft hash).toBlindedReqBinding prof hash bodyHash
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B' pol q A)
    let F := Prod.map reassocBlinded reassocBlinded <$> spendDigestCollFinder S B' pol .honest A
    Pr[spendSignExperiment S B' pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B' pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B' pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B' pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B' pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B' pol q A)])) +
      (digestCollAdv hash (twoStageCollFinder hash
        (fun p : Field × PresentationBinding => credPresentationInput p.1 p.2)
        (fun p : Octets prof.blindLen × SignatureBase Origin D => prof.encode p.1 p.2) F) : ℝ) +
      (digestCollAdv bodyHash (spendBodyCollFinder S B' pol .honest A) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_reqBind_draft_sameHash
    (T₀ := voleActTypes { V₀ with Chal := ChallengeDigest })
    (voleAct w .full P).toActScheme hash prof bodyHash pol hfc .honest A
  have hact := actBindAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    ((SpendPresBinding.draft hash).toBlindedReqBinding prof hash bodyHash) pol hA
  dsimp only at hbase
  linarith

end VoleActPres

/-! ### Non-issuance Endorsement presentations with opaque 32-octet `PresentationBinding` -/

/-- Binding configuration for non-issuance Endorsement presentations: `red` maps the canonical
origin to `redemption_context` (without `presentation_binding`), and `endorseDigest` hashes both
`redemption_context` and the opaque 32-octet `presentation_binding` into `challenge_digest`. -/
structure IhatPresBinding (C : IhatCarriers) (Origin : Type) where
  /-- Redemption-context derivation `origin ↦ ctx_red` (independent of `presentation_binding`). -/
  red : Origin → C.Context
  /-- Challenge-digest derivation `(ctx_red, presentation_binding) ↦ challenge_digest`. -/
  endorseDigest : C.Context → PresentationBinding → C.Challenge

namespace IhatPresBinding

/-- View an `IhatPresBinding` directly as an `Endorsement.Binding` over
`(Origin, PresentationBinding)`, passing `ctx_red` into `endorseDigest`. -/
def toEndorsementBinding {C : IhatCarriers} {Origin : Type} (B : IhatPresBinding C Origin) :
    Endorsement.Binding C Origin PresentationBinding :=
  ⟨B.red, B.endorseDigest⟩

/-- Uncurried `endorseDigest` over `C.Context × PresentationBinding`. -/
def pairDigest {C : IhatCarriers} {Origin : Type} (B : IhatPresBinding C Origin) :
    C.Context × PresentationBinding → C.Challenge :=
  fun p => B.endorseDigest p.1 p.2

/-- Canonical `IhatPresBinding` using `Deploy.deriveEndorsementPresentationDigest`
(`"MOLE-Endorsement-Presentation-v1" || 0x00 || encCtx rc || pb`). -/
def draft {C : IhatCarriers} {Origin : Type} (red : Origin → C.Context)
    (encCtx : C.Context → OctetString) (hash : OctetString → ChallengeDigest) :
    IhatPresBinding { C with Challenge := ChallengeDigest } Origin where
  red := red
  endorseDigest rc pb := deriveEndorsementPresentationDigest hash (encCtx rc) pb

/-- Canonical `IhatPresBinding` specialized to 16-octet `RedemptionContext` values. -/
def draft16 {C : IhatCarriers} {Origin : Type} (red : Origin → RedemptionContext)
    (hash : OctetString → ChallengeDigest) :
    IhatPresBinding { C with Context := RedemptionContext, Challenge := ChallengeDigest } Origin :=
  draft (C := { C with Context := RedemptionContext }) red FixedBytes.toList hash

/-- Compose an `IhatPresBinding` with a blinded `Presentation.AppProfile` over `Input`. -/
def withProfile {C : IhatCarriers} {Origin Input : Type} (B : IhatPresBinding C Origin)
    (P : AppProfile Input) (pbHash : OctetString → PresentationBinding) :
    Endorsement.Binding C Origin (Octets P.blindLen × Input) where
  red := B.red
  digest rc p := B.endorseDigest rc (P.eval pbHash p.1 p.2)

/-- Restrict an `IhatPresBinding` to a fixed origin `orig` as an `IhatReqBinding`, so single-origin
theorems of `EndorsementBind` (`fastPath_equiv`, `moleOnly_ihat_S1`, `moleOnly_ihat_S2`) apply
directly. -/
def toReqBindingAt {C : IhatCarriers} {Origin D : Type} (B : IhatPresBinding C Origin)
    (orig : Origin) (computePb : SignatureBase Origin D → PresentationBinding)
    (bodyHash : OctetString → D) : IhatReqBinding C Origin D where
  red := B.red
  challengeDigest sb := B.endorseDigest (B.red orig) (computePb sb)
  bodyHash := bodyHash

/-- At `orig`, `toReqBindingAt` computes the exact same `(ctx_red, challenge_digest)` as
`toEndorsementBinding`. -/
@[simp] theorem toReqBindingAt_bind_eq {C : IhatCarriers} {Origin D : Type}
    (B : IhatPresBinding C Origin) (orig : Origin)
    (computePb : SignatureBase Origin D → PresentationBinding) (bodyHash : OctetString → D)
    (sb : SignatureBase Origin D) :
    (B.toReqBindingAt orig computePb bodyHash).toEndorsementBinding.bind (orig, sb) =
      B.toEndorsementBinding.bind (orig, computePb sb) := rfl

end IhatPresBinding

/-- Split `Endorsement.crAdv H F` into `digestCollAdv H.red` plus `digestCollAdv` of the uncurried
`H.digest` on `(H.red orig, r)`. -/
theorem ihat_crAdv_le_digestCollAdv {C : IhatCarriers} {Origin R : Type}
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq Origin] [DecidableEq R]
    (H : Endorsement.Binding C Origin R) (F : ProbComp ((Origin × R) × (Origin × R))) :
    Endorsement.crAdv H F ≤
      digestCollAdv H.red (Prod.map Prod.fst Prod.fst <$> F) +
        digestCollAdv (fun p : C.Context × R => H.digest p.1 p.2)
          (Prod.map (fun x : Origin × R => (H.red x.1, x.2))
            (fun x : Origin × R => (H.red x.1, x.2)) <$> F) := by
  refine (Endorsement.crAdv_le H F).trans (add_le_add ?_ ?_)
  · unfold digestCollAdv collExperiment
    rw [Functor.map_map]
    exact Endorsement.test_mono F fun _ h => h
  · unfold digestCollAdv collExperiment
    rw [Functor.map_map]
    refine Endorsement.test_mono F fun x h => ?_
    obtain ⟨_, hrne, hdeq⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨fun hp => hrne (Prod.mk.inj hp).2, hdeq⟩

section IhatPresBounds

variable {C : IhatCarriers} {Origin σ : Type}
  [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq Origin]

/-- **Opaque Endorsement presentation binding.** For any projection `field` of
`(orig, presentation_binding)` (such as `id`, `Prod.fst`, or `Prod.snd`),
`Endorsement.bindingGame` is bounded by `ihatMalleateAdv + digestCollAdv B.red +
digestCollAdv B.pairDigest`. -/
theorem moleOnly_ihat_presBind [DecidableEq C.Challenge] {X : Type} [DecidableEq X]
    (S : Endorsement.IhatScheme C) (B : IhatPresBinding C Origin)
    (T : Endorsement.Target S Origin PresentationBinding)
    (A : Endorsement.Binder S T σ) (field : Origin × PresentationBinding → X) :
    let H := B.toEndorsementBinding
    let F := Endorsement.collisionFinder S H T A
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv B.red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv B.pairDigest
            (Prod.map (fun x => (B.red x.1, x.2)) (fun x => (B.red x.1, x.2)) <$> F)) :=
  (Endorsement.bindingGame_le S B.toEndorsementBinding T A field).trans
    (add_le_add le_rfl (ihat_crAdv_le_digestCollAdv B.toEndorsementBinding _))

/-- **Primitive discharge of `moleOnly_ihat_presBind`** via `Endorsement.malleability_discharge`. -/
theorem moleOnly_ihat_presBind_discharge [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.NfKey] [Nonempty C.NfKey] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    [Fintype C.Context] [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]
    {X : Type} [DecidableEq X]
    (S : Endorsement.IhatPrivScheme C) (B : IhatPresBinding C Origin)
    (T : Endorsement.Target S.toIhatScheme Origin PresentationBinding)
    (A : Endorsement.Binder S.toIhatScheme T σ) (ext : Endorsement.Extractor C)
    (field : Origin × PresentationBinding → X) :
    let H := B.toEndorsementBinding
    let F := Endorsement.collisionFinder S.toIhatScheme H T A
    let I := Endorsement.preimageReduction S.toIhatScheme H T A ext
    Experiment.succProbability (Endorsement.bindingGame S.toIhatScheme H T A field) ≤
      (Experiment.succProbability (simExtractFailExperiment S.cfg.redeemSys ext
          (Endorsement.extractReduction S.toIhatScheme H T A)) +
        (Experiment.succProbability
            (Endorsement.uniformTarget S (Endorsement.uniformReduction S I)) +
          (Endorsement.targetHideCost S H T I +
            PRF.advantage (Endorsement.deriveAt S.toIhatScheme)
              (Endorsement.targetPRF S H T I))) +
        Endorsement.zkAdv S.toIhatScheme (Endorsement.bindingZK S.toIhatScheme H T A)) +
      (digestCollAdv B.red (Prod.map Prod.fst Prod.fst <$> F) +
        digestCollAdv B.pairDigest
          (Prod.map (fun x => (B.red x.1, x.2)) (fun x => (B.red x.1, x.2)) <$> F)) :=
  (moleOnly_ihat_presBind S.toIhatScheme B T A field).trans
    (add_le_add (Endorsement.malleability_discharge S B.toEndorsementBinding T A ext) le_rfl)

/-- **Opaque Endorsement presentation binding with `IhatPresBinding.draft`** (for any injective
`encCtx : C.Context → OctetString`), reducing the challenge-digest term directly to
`digestCollAdv hash`. -/
theorem moleOnly_ihat_presBind_draft {X : Type} [DecidableEq X]
    (S : Endorsement.IhatScheme { C with Challenge := ChallengeDigest })
    (red : Origin → C.Context) {encCtx : C.Context → OctetString}
    (henc : Function.Injective encCtx) (hash : OctetString → ChallengeDigest)
    (T : Endorsement.Target S Origin PresentationBinding)
    (A : Endorsement.Binder S T σ) (field : Origin × PresentationBinding → X) :
    let B := IhatPresBinding.draft (C := C) red encCtx hash
    let H := B.toEndorsementBinding
    let F := Endorsement.collisionFinder S H T A
    let enc : C.Context × PresentationBinding → OctetString :=
      fun p => endorsePresentationInput (encCtx p.1) p.2
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv hash
            (Prod.map enc enc <$>
              (Prod.map (fun x => (red x.1, x.2)) (fun x => (red x.1, x.2)) <$> F))) := by
  dsimp only
  have hinj : Function.Injective
      (fun p : C.Context × PresentationBinding => endorsePresentationInput (encCtx p.1) p.2) := by
    rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ h
    obtain ⟨hc, hp⟩ := endorsePresentationInput_inj h
    exact Prod.ext (henc hc) hp
  refine (moleOnly_ihat_presBind S (IhatPresBinding.draft (C := C) red encCtx hash) T A field).trans
    (add_le_add le_rfl (add_le_add le_rfl ?_))
  exact (digestCollAdv_comp_eq hash hinj _).le

omit [DecidableEq C.Context] in
/-- **16-octet `RedemptionContext` specialization** of `moleOnly_ihat_presBind_draft`. -/
theorem moleOnly_ihat_presBind_draft16 {X : Type} [DecidableEq X]
    (S : Endorsement.IhatScheme
      { C with Context := RedemptionContext, Challenge := ChallengeDigest })
    (red : Origin → RedemptionContext) (hash : OctetString → ChallengeDigest)
    (T : Endorsement.Target S Origin PresentationBinding)
    (A : Endorsement.Binder S T σ) (field : Origin × PresentationBinding → X) :
    let B := IhatPresBinding.draft16 (C := C) red hash
    let H := B.toEndorsementBinding
    let F := Endorsement.collisionFinder S H T A
    let enc : RedemptionContext × PresentationBinding → OctetString :=
      fun p => endorsePresentationInput p.1.toList p.2
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv hash
            (Prod.map enc enc <$>
              (Prod.map (fun x => (red x.1, x.2)) (fun x => (red x.1, x.2)) <$> F))) :=
  moleOnly_ihat_presBind_draft (C := { C with Context := RedemptionContext })
    S red (fun _ _ h => List.ofFn_injective h) hash T A field

/-- **Two-stage Endorsement binding for any `AppProfile`.** -/
theorem moleOnly_ihat_profile_bind [DecidableEq C.Challenge] {Input X : Type}
    [DecidableEq Input] [DecidableEq X]
    (S : Endorsement.IhatScheme C) (B : IhatPresBinding C Origin)
    (P : AppProfile Input) (pbHash : OctetString → PresentationBinding)
    (T : Endorsement.Target S Origin (Octets P.blindLen × Input))
    (A : Endorsement.Binder S T σ) (field : Origin × (Octets P.blindLen × Input) → X) :
    let H := B.withProfile P pbHash
    let F := Endorsement.collisionFinder S H T A
    let G := Prod.map (fun x : Origin × (Octets P.blindLen × Input) => (B.red x.1, x.2))
      (fun x => (B.red x.1, x.2)) <$> F
    let inner : Octets P.blindLen × Input → PresentationBinding := fun p => P.eval pbHash p.1 p.2
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv B.red (Prod.map Prod.fst Prod.fst <$> F) +
          (digestCollAdv B.pairDigest (Prod.map (Prod.map id inner) (Prod.map id inner) <$> G) +
            digestCollAdv inner (Prod.map Prod.snd Prod.snd <$> G))) := by
  intro H F G inner
  have h1 := Endorsement.bindingGame_le S H T A field
  have h2 := ihat_crAdv_le_digestCollAdv H F
  have h3 := digestCollAdv_comp_le B.pairDigest inner G
  exact h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl h3)))

/-- **Tight (`1×`) Endorsement binding when `IhatPresBinding.draft` and `P` share `hash` (e.g.
SHA-256).** -/
theorem moleOnly_ihat_profile_bind_draft_sameHash {Input X : Type}
    [DecidableEq Input] [DecidableEq X]
    (S : Endorsement.IhatScheme { C with Challenge := ChallengeDigest })
    (red : Origin → C.Context) {encCtx : C.Context → OctetString}
    (henc : Function.Injective encCtx) (hash : OctetString → ChallengeDigest)
    (P : AppProfile Input)
    (T : Endorsement.Target S Origin (Octets P.blindLen × Input))
    (A : Endorsement.Binder S T σ) (field : Origin × (Octets P.blindLen × Input) → X) :
    let H := (IhatPresBinding.draft (C := C) red encCtx hash).withProfile P hash
    let F := Endorsement.collisionFinder S H T A
    let G := Prod.map (fun x : Origin × (Octets P.blindLen × Input) => (red x.1, x.2))
      (fun x => (red x.1, x.2)) <$> F
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv hash (twoStageCollFinder hash
            (fun p : C.Context × PresentationBinding => endorsePresentationInput (encCtx p.1) p.2)
            (fun p : Octets P.blindLen × Input => P.encode p.1 p.2) G)) := by
  dsimp only
  have houter : Function.Injective
      (fun p : C.Context × PresentationBinding => endorsePresentationInput (encCtx p.1) p.2) := by
    rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ h
    obtain ⟨hc, hp⟩ := endorsePresentationInput_inj h
    exact Prod.ext (henc hc) hp
  refine (Endorsement.bindingGame_le S _ T A field).trans
    (add_le_add le_rfl ((ihat_crAdv_le_digestCollAdv _ _).trans
      (add_le_add le_rfl (digestCollAdv_twoStage_sameHash_le hash houter P.encode_injective _))))

/-- **RFC 9421 application-profile instantiation** of `moleOnly_ihat_profile_bind_draft_sameHash`
(binding `(orig, blind, sigBase)` with a `blindLen ≥ 16`-octet blinding value). -/
theorem moleOnly_ihat_rfc9421_bind {D X : Type} [DecidableEq D] [DecidableEq X]
    (S : Endorsement.IhatScheme { C with Challenge := ChallengeDigest })
    (red : Origin → C.Context) {encCtx : C.Context → OctetString}
    (henc : Function.Injective encCtx) (hash : OctetString → ChallengeDigest)
    (blindLen : ℕ) (hblind : 16 ≤ blindLen)
    (encO : Origin → List Bool) (hO : Function.Injective encO)
    (encD : D → List Bool) (hD : Function.Injective encD)
    (T : Endorsement.Target S Origin (Octets blindLen × SignatureBase Origin D))
    (A : Endorsement.Binder S T σ)
    (field : Origin × (Octets blindLen × SignatureBase Origin D) → X) :
    let P := rfc9421Profile blindLen hblind encO hO encD hD
    let H := (IhatPresBinding.draft (C := C) red encCtx hash).withProfile P hash
    let F := Endorsement.collisionFinder S H T A
    let G := Prod.map
      (fun x : Origin × (Octets P.blindLen × SignatureBase Origin D) => (red x.1, x.2))
      (fun x => (red x.1, x.2)) <$> F
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv hash (twoStageCollFinder hash
            (fun p : C.Context × PresentationBinding => endorsePresentationInput (encCtx p.1) p.2)
            (fun p : Octets P.blindLen × SignatureBase Origin D => P.encode p.1 p.2) G)) :=
  moleOnly_ihat_profile_bind_draft_sameHash S red henc hash
    (rfc9421Profile blindLen hblind encO hO encD hD) T A field

/-- **Text-form RFC 9421 application-profile instantiation** of
`moleOnly_ihat_profile_bind_draft_sameHash` using `rfc9421TextProfile` (hashing raw UTF-8
`SignatureBase.formatRfc9421` over `ValidRfc9421Base` with a `blindLen ≥ 16`-octet blinding
value). -/
theorem moleOnly_ihat_rfc9421Text_bind {X : Type} [DecidableEq X]
    (S : Endorsement.IhatScheme { C with Challenge := ChallengeDigest })
    (red : Origin → C.Context) {encCtx : C.Context → OctetString}
    (henc : Function.Injective encCtx) (hash : OctetString → ChallengeDigest)
    (blindLen : ℕ) (hblind : 16 ≤ blindLen)
    (T : Endorsement.Target S Origin (Octets blindLen × ValidRfc9421Base))
    (A : Endorsement.Binder S T σ)
    (field : Origin × (Octets blindLen × ValidRfc9421Base) → X) :
    let P := rfc9421TextProfile blindLen hblind
    let H := (IhatPresBinding.draft (C := C) red encCtx hash).withProfile P hash
    let F := Endorsement.collisionFinder S H T A
    let G := Prod.map
      (fun x : Origin × (Octets P.blindLen × ValidRfc9421Base) => (red x.1, x.2))
      (fun x => (red x.1, x.2)) <$> F
    Experiment.succProbability (Endorsement.bindingGame S H T A field) ≤
      Endorsement.ihatMalleateAdv S H T A +
        (digestCollAdv red (Prod.map Prod.fst Prod.fst <$> F) +
          digestCollAdv hash (twoStageCollFinder hash
            (fun p : C.Context × PresentationBinding => endorsePresentationInput (encCtx p.1) p.2)
            (fun p : Octets P.blindLen × ValidRfc9421Base => P.encode p.1 p.2) G)) :=
  moleOnly_ihat_profile_bind_draft_sameHash S red henc hash
    (rfc9421TextProfile blindLen hblind) T A field

end IhatPresBounds

/-- Under `pol.requireFullCoverage = true`, two requests accepted by `pol.checkReq` that share the
same `SignatureBase` are either equal or collide under `bodyHash` (lifting
`moleOnly_ihat_rfc9421_bind` from `SignatureBase` to full `HttpRequest`). -/
theorem ihat_rfc9421_req_eq_or_body_coll {Origin D : Type} [DecidableEq Origin] [DecidableEq D]
    {pol : VerifyPolicy Origin} (hfc : pol.requireFullCoverage = true)
    {bodyHash : OctetString → D} {req₀ req₁ : HttpRequest Origin D}
    {p₀ p₁ : SignatureParams} {sb : SignatureBase Origin D}
    (h₀ : pol.checkReq bodyHash req₀ p₀ = some sb)
    (h₁ : pol.checkReq bodyHash req₁ p₁ = some sb) :
    req₀ = req₁ ∨ (req₀.body ≠ req₁.body ∧ bodyHash req₀.body = bodyHash req₁.body) :=
  eq_or_body_coll_of_sigBase_eq
    (VerifyPolicy.checkReq_eq_some_iff.mp h₀).2
    (VerifyPolicy.checkReq_eq_some_iff.mp h₁).2
    (VerifyPolicy.fullyCovered_of_checkReq hfc h₀)
    (VerifyPolicy.fullyCovered_of_checkReq hfc h₁)

/-! ### Cross-purpose separation: Endorsement presentation vs. Credential issuance -/

/-- If a non-issuance Endorsement presentation digest equals a Credential-issuance
`DeriveChallengeDigest` output, their inputs form a genuine collision of `hash`. -/
theorem endorsePres_ne_issuance_or_coll (hash : OctetString → ChallengeDigest)
    (rc₁ rc₂ req : OctetString) (pb : PresentationBinding)
    (heq : deriveEndorsementPresentationDigest hash rc₁ pb =
      hash (redemptionIssuanceInput rc₂ req)) :
    endorsePresentationInput rc₁ pb ≠ redemptionIssuanceInput rc₂ req ∧
      hash (endorsePresentationInput rc₁ pb) = hash (redemptionIssuanceInput rc₂ req) :=
  ⟨endorsePresentationInput_ne_redemptionIssuanceInput rc₁ rc₂ req pb, heq⟩

/-- Hash input for either a non-issuance Endorsement presentation (`.inl pb`) or a
Credential-issuance redemption (`.inr issuanceRequest`). -/
def endorsePurposeInput (rc : OctetString) : PresentationBinding ⊕ OctetString → OctetString
  | .inl pb => endorsePresentationInput rc pb
  | .inr req => redemptionIssuanceInput rc req

/-- Two `endorsePurposeInput` values of opposite purposes never collide, regardless of `rc₁`,
`rc₂`. -/
theorem endorsePurposeInput_ne_of_isLeft_ne (rc₁ rc₂ : OctetString)
    {u₁ u₂ : PresentationBinding ⊕ OctetString} (hne : u₁.isLeft ≠ u₂.isLeft) :
    endorsePurposeInput rc₁ u₁ ≠ endorsePurposeInput rc₂ u₂ := by
  cases u₁ with
  | inl pb =>
    cases u₂ with
    | inl _ => exact absurd rfl hne
    | inr req => exact endorsePresentationInput_ne_redemptionIssuanceInput rc₁ rc₂ req pb
  | inr req =>
    cases u₂ with
    | inl pb => exact (endorsePresentationInput_ne_redemptionIssuanceInput rc₂ rc₁ req pb).symm
    | inr _ => exact absurd rfl hne

/-- Combined `Endorsement.Binding` covering both non-issuance presentations (`.inl pb`) and
Credential-issuance redemptions (`.inr issuanceRequest`). -/
def endorsePurposeBinding {C : IhatCarriers} {Origin : Type}
    (red : Origin → C.Context) (encCtx : C.Context → OctetString)
    (hash : OctetString → ChallengeDigest) :
    Endorsement.Binding { C with Challenge := ChallengeDigest } Origin
      (PresentationBinding ⊕ OctetString) where
  red := red
  digest rc u := hash (endorsePurposeInput (encCtx rc) u)

/-- **Cross-purpose Endorsement binding (no `red`-collision term).** A Token created for a
non-issuance Endorsement presentation (`.inl pb`) cannot be accepted for Credential issuance
(`.inr req`), or vice versa, under the same nullifier — even across distinct origins — except with
probability at most `ihatMalleateAdv + digestCollAdv hash`. -/
theorem moleOnly_ihat_cross_purpose_bind {C : IhatCarriers} {Origin σ : Type}
    [DecidableEq C.PK] [DecidableEq C.Context]
    (S : Endorsement.IhatScheme { C with Challenge := ChallengeDigest })
    (red : Origin → C.Context) (encCtx : C.Context → OctetString)
    (hash : OctetString → ChallengeDigest)
    (T : Endorsement.Target S Origin (PresentationBinding ⊕ OctetString))
    (A : Endorsement.Binder S T σ) :
    let H := endorsePurposeBinding (C := C) red encCtx hash
    let enc : Origin × (PresentationBinding ⊕ OctetString) → OctetString :=
      fun x => endorsePurposeInput (encCtx (red x.1)) x.2
    Experiment.succProbability
        (Endorsement.bindingGame S H T A (fun x => x.2.isLeft)) ≤
      Endorsement.ihatMalleateAdv S H T A +
        digestCollAdv hash (Prod.map enc enc <$> Endorsement.collisionFinder S H T A) := by
  intro H enc
  unfold Endorsement.bindingGame Endorsement.ihatMalleateAdv digestCollAdv collExperiment
    Endorsement.collisionFinder
  rw [Functor.map_map, Functor.map_map]
  refine Endorsement.test_union _ fun t? ht => ?_
  cases t? with
  | none => cases ht
  | some t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    by_cases hch : H.bind T.intent = H.bind t.2.intent
    · right
      have hd : hash (enc T.intent) = hash (enc t.2.intent) := (Prod.mk.inj hch).2
      exact decide_eq_true ⟨endorsePurposeInput_ne_of_isLeft_ne _ _ ht.2, hd⟩
    · left
      simp [Endorsement.changed, ht.1, hch]

/-! ### `redemption_context` MUST NOT depend on `presentation_binding` -/

/-- **Positive (`coord`):** under `IhatPresBinding`, the nullifier PRF coordinate `(ctx_red, index)`
is independent of `presentation_binding`. -/
theorem ihatPres_coord_indep_pb {C : IhatCarriers} {Origin : Type} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) (B : IhatPresBinding C Origin)
    {T₁ T₂ : Endorsement.Target S Origin PresentationBinding}
    (horig : T₁.intent.1 = T₂.intent.1) (hidx : T₁.index.val = T₂.index.val) :
    Endorsement.Target.coord S B.toEndorsementBinding T₁ =
      Endorsement.Target.coord S B.toEndorsementBinding T₂ := by
  apply Prod.ext
  · simp [Endorsement.Target.coord, IhatPresBinding.toEndorsementBinding, horig]
  · exact Fin.ext hidx

/-- **Positive (nullifier):** under `IhatPresBinding`, two presentations to the same origin with the
same show index and arbitrary distinct `presentation_binding` values derive the exact same
nullifier, so `presentation_limit` applies across all requests to that origin. -/
theorem ihatPres_nullifier_indep_pb {C : IhatCarriers} {Origin : Type} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) (B : IhatPresBinding C Origin)
    {T₁ T₂ : Endorsement.Target S Origin PresentationBinding}
    (horig : T₁.intent.1 = T₂.intent.1) (hidx : T₁.index.val = T₂.index.val) (k : C.NfKey) :
    Endorsement.Target.derive S B.toEndorsementBinding T₁ k =
      Endorsement.Target.derive S B.toEndorsementBinding T₂ k := by
  simp only [Endorsement.Target.derive, ihatPres_coord_indep_pb S B horig hidx]

/-- **Necessity (distinct PRF coordinates):** if a broken `badRed` folds `presentation_binding`
injectively into `redemption_context` at `orig`, then any duplicate-free list `pbs` of
`presentation_binding` values yields `pbs.length` distinct `Domain C` coordinates all at
`showIndex = 0`. -/
theorem pb_in_redemptionContext_distinct_coords {C : IhatCarriers} {Origin : Type}
    (badRed : Origin → PresentationBinding → C.Context) (orig : Origin)
    (hinj : Function.Injective (badRed orig))
    {pbs : List PresentationBinding} (hnd : pbs.Nodup) :
    let coords : List (Endorsement.Domain C) := pbs.map fun pb => (badRed orig pb, 0)
    coords.Nodup ∧ coords.length = pbs.length := by
  refine ⟨hnd.map fun _ _ h => hinj (Prod.mk.inj h).1, List.length_map _⟩

/-- **Necessity (`presentation_limit` bypass):** if `badRed orig` is injective in
`presentation_binding` and `Endorsement.deriveAt S nfKey` is injective on the resulting
`showIndex = 0` coordinates, then a **single** Endorsement key `nfKey` produces strictly more than
`limit` pairwise-distinct nullifiers at `showIndex = 0` for any duplicate-free `pbs` with
`limit < pbs.length` (e.g. `limit = 1`, `pbs.length = 2`). -/
theorem pb_in_redemptionContext_bypasses_limit {C : IhatCarriers} {Origin : Type}
    [DecidableEq C.PK] (S : Endorsement.IhatScheme C)
    (badRed : Origin → PresentationBinding → C.Context) (orig : Origin)
    (hinj : Function.Injective (badRed orig)) (nfKey : C.NfKey)
    {pbs : List PresentationBinding} (hnd : pbs.Nodup)
    (hprf : ∀ pb₁ ∈ pbs, ∀ pb₂ ∈ pbs,
      Endorsement.deriveAt S nfKey (badRed orig pb₁, 0) =
        Endorsement.deriveAt S nfKey (badRed orig pb₂, 0) →
      badRed orig pb₁ = badRed orig pb₂)
    {limit : ℕ} (hlt : limit < pbs.length) :
    let nfs := pbs.map fun pb => Endorsement.deriveAt S nfKey (badRed orig pb, 0)
    nfs.Nodup ∧ limit < nfs.length := by
  refine ⟨hnd.map_on fun pb₁ h₁ pb₂ h₂ heq => hinj (hprf pb₁ h₁ pb₂ h₂ heq), ?_⟩
  simpa only [List.length_map] using hlt

/-- **Necessity (every `showIndex = 0` presentation is a valid witness):** under a broken binding
`badH` keyed by `Origin × PresentationBinding` (so `badH.red (orig, pb)` depends on `pb`), a single
signed Endorsement `(nfKey, r, s)` satisfies `S.cfg.redeemSys.rel` at `showIndex = 0` for **every**
`pb : PresentationBinding`, even when `policy.presentationLimit = 1`. -/
theorem pb_in_redemptionContext_valid_witness {C : IhatCarriers} {Origin : Type}
    [DecidableEq C.PK] (S : Endorsement.IhatScheme C)
    (badH : Endorsement.Binding C (Origin × PresentationBinding) Unit)
    (policy : EndorsementPolicy C.PK C.Context) (hvalid : policy.WellFormed)
    (hshow : withinCap S.cfg.maxShowsCap policy.presentationLimit = true)
    (hanc : withinCap S.cfg.maxAnchorsCap policy.anchorSet.length = true)
    (issuer : Fin policy.anchorSet.length)
    (nfKey : C.NfKey) (r : C.Opening) (s : C.Sig)
    (hs : S.cfg.mint.sig.verify policy.anchorSet[issuer]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨nfKey, policy.issuanceContext⟩ r)
        policy.issuanceContext) s = true)
    (orig : Origin) (pb : PresentationBinding) :
    let idx0 : Fin policy.presentationLimit := ⟨0, hvalid.one_le_presentationLimit⟩
    let T : Endorsement.Target S (Origin × PresentationBinding) Unit :=
      ⟨((orig, pb), ()), policy, issuer, idx0, hvalid, hshow, hanc⟩
    S.cfg.redeemSys.rel
      (Endorsement.Target.stmt S badH T (Endorsement.deriveAt S nfKey (badH.red (orig, pb), 0)))
      ⟨issuer.val, nfKey, r, 0, s⟩ :=
  (Endorsement.Target.input S badH
    ⟨((orig, pb), ()), policy, issuer, ⟨0, hvalid.one_le_presentationLimit⟩, hvalid, hshow, hanc⟩
    nfKey r s hs).property

end MoleSpec.RequestBinding.MoleOnly
