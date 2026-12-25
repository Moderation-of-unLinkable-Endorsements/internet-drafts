module

public import MoleSpec.Moderation.Bridge

/-!
# Presentation binding in the multi-Relying-Party moderation protocol

Additive extension of `MoleSpec.Moderation` for the proposed `presentation-binding` update
(leaving `Moderation.Msg`, `Deploy.WireMsg`, and `MoleSpec.Composed` unchanged until the
Internet-Drafts merge it):

1. **Wire-message bridge (`WireCodec.toPresWire`):** instantiates `Moderation.Msg` at
   `Nf' = Nf × PresentationBinding` (`PresMsg`) and maps it injectively into `Deploy.PresWireMsg`,
   where `.receipt` encodes `Deploy.receiptFields`
   (`I2OSP(len(spend_context), 2) || spend_context || I2OSP(len(nullifier), 2) || nullifier ||
   presentation_binding`) and `Deploy.presAsciiTaggedEnc` yields `Deploy.receiptMacInput`
   (`"MOLE-Receipt-v1" || 0x00 || fields`). Refunds pack the receipt via `Deploy.receiptWire`
   (`fields || tag`, at most `60084 < 65536` octets under `WireCodec`'s `12000`-octet caps).
   `WireCodec.macPresAsciiTaggedAuth` lifts `S7`, `S7_payload`, `S9`, and `S10` directly and
   reduces to `Deploy.Mac.sufAdv` and single-key `vqForgeExperiment` (loss `N`).
2. **Protocol wrapper (`PresQuery`, `presHandler`, `presToModAdv`, `presExp`):** because setting
   `Nf' = Nf × PresentationBinding` in `Moderation.State.Used` alone would deduplicate `(nf, pb)`
   pairs rather than raw nullifiers `nf`, `presHandler` wraps `Moderation.Query` to:
   * parse `rawPb : Option OctetString` with `Deploy.parsePresentationBinding`, rejecting missing
     values and lengths other than 32 octets (`pres_rejects_missing_pb`, `pres_rejects_bad_pb_len`);
   * enforce per-Moderator uniqueness of the raw nullifier `nf` across all `presentation_binding`
     values (`pres_nf_single_use_eq_zero`);
   * accept `deliver r x expectedPb` (where `expectedPb` is the 32-octet binding recomputed by
     Relying Party `r` from the received request) only when `x.spent.nf.2 = expectedPb` whenever
     `checkPb = true`.
3. **Security, completeness, and necessity:**
   * `pres_deliver_bound_le` and `pres_deliver_bound_exact_le` (bounded by `auth.eufAdv`), plus
     `pres_deliver_bound_macPresAsciiTagged_le` and
     `pres_deliver_bound_macPresAsciiTagged_vqForge_le`.
   * `pres_honest_accept_eq_one` (3-query honest trace, `Pr = 1`).
   * `pres_unchecked_pb_transplant_eq_one` (`checkPb = false`, `Pr = 1`) and
     `pres_unauth_pb_transplant_eq_one` (receipt authenticator drops `pb`, `Pr = 1`), with explicit
     `IsQueryBounded` proofs.

## Scope boundaries

* Inherits `Moderation.Defs` and `Moderation.Bridge` scope: all Moderators are honest, `encSpendCtx`
  packs plaintext `SpendParams` alongside `ctx` (unlike `{#receipts}`, where `spend_context` omits
  plaintext `params`; see `WireCodec.toOpaqueWire`), and corrupting a Relying Party reveals its
  shared key index `D.keyOf r`.
* `expectedPb` is passed abstractly as the value recomputed by the Relying Party for the
  session-opening exchange (excluding the receipt and any digest containing it); it does not bind
  subsequent messages in an already-opened session. Application-profile encoding, `Signature-Agent`
  coverage, and Moderator-privacy blinding are in `MoleSpec.RequestBinding.Presentation` and
  `MoleSpec.RequestBinding.Sender`.
* `presHandler` stores `seenNf` only for *accepted* presentations, so rejected presentations never
  pollute the nullifier set.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability Deploy

/-! ### Abbreviations and `PresWireMsg` bridge -/

/-- `Spent` payload carrying both a raw nullifier `nf` and a 32-octet `PresentationBinding`. -/
abbrev PresSpent (M R Nf T : Type) : Type := Spent M R (Nf × PresentationBinding) T

/-- `Receipt` carrying both a raw nullifier `nf` and a 32-octet `PresentationBinding`. -/
abbrev PresReceipt (M R Nf T : Type) : Type := Receipt M R (Nf × PresentationBinding) T

/-- `Msg` whose receipts and refunds carry a 32-octet `PresentationBinding`. -/
abbrev PresMsg (M R Nf T : Type) : Type := Msg M R (Nf × PresentationBinding) T

/-- `Deploy.Mac.auth` over `Deploy.PresWireMsg` using `Deploy.presAsciiTaggedEnc` (so `.receipt`
authenticates `Deploy.receiptMacInput sc nf pb = "MOLE-Receipt-v1" || 0x00 || fields`). -/
def macPresAsciiTagged {I K T : Type} (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit PresWireMsg T :=
  (mac.auth keyGen).comap presAsciiTaggedEnc

/-- Strong unforgeability of `macPresAsciiTagged` equals `mac.sufAdv` on `presAsciiTaggedEnc`. -/
theorem macPresAsciiTagged_ufAdv {I K T β : Type} [DecidableEq I] [DecidableEq T]
    (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit PresWireMsg T β) :
    (macPresAsciiTagged mac keyGen).ufAdv B = mac.sufAdv keyGen (B.comap presAsciiTaggedEnc) :=
  (mac.auth keyGen).ufAdv_comap presAsciiTaggedEnc_injective B

/-- Existential unforgeability of `macPresAsciiTagged` equals `(mac.auth keyGen).eufAdv` on
`presAsciiTaggedEnc`. -/
theorem macPresAsciiTagged_eufAdv {I K T β : Type} [DecidableEq I] [DecidableEq T]
    (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit PresWireMsg T β) :
    (macPresAsciiTagged mac keyGen).eufAdv B =
      (mac.auth keyGen).eufAdv (B.comap presAsciiTaggedEnc) :=
  (mac.auth keyGen).eufAdv_comap presAsciiTaggedEnc_injective B

namespace WireCodec

section PresEncoding

variable {M R Nf T : Type} (c : WireCodec M R Nf T)

/-- Pack a `PresReceipt` into a `Deploy.Field` using `Deploy.receiptWire` (`fields || tag`). Its
length is at most `36 + 36048 + 12000 + 12000 = 60084 < 65536`. -/
def encPresReceipt (x : PresReceipt M R Nf T) : Field :=
  ⟨receiptWire (c.encSpendCtx x.spent.params x.spent.ctx) (c.encNf x.spent.nf.1)
      x.spent.nf.2 (c.encTag x.tag).val, by
    have hsc := c.length_encSpendCtx_le x.spent.params x.spent.ctx
    have hnf := c.encNf_len x.spent.nf.1
    have ht := c.encTag_len x.tag
    simp only [receiptWire, List.length_append, length_receiptFields]
    omega⟩

/-- `encPresReceipt` is injective (even for variable-length tags, via `Deploy.receiptWire_inj`). -/
theorem encPresReceipt_injective : Function.Injective c.encPresReceipt := by
  rintro ⟨⟨p, ctx, nf, pb⟩, tag⟩ ⟨⟨p', ctx', nf', pb'⟩, tag'⟩ h
  have hv := congrArg Subtype.val h
  dsimp only [encPresReceipt] at hv
  obtain ⟨hsc, hnf, hpb, ht⟩ := receiptWire_inj hv
  obtain ⟨rfl, rfl⟩ := c.encSpendCtx_inj hsc
  rw [c.encNf_injective hnf, hpb, c.encTag_injective (Subtype.ext ht)]

/-- Map a `PresMsg M R Nf T` to a byte-level `Deploy.PresWireMsg`. -/
def toPresWire : PresMsg M R Nf T → PresWireMsg
  | .spend p => .spend (u16ToU32 p.spend) (u16ToU32 p.maxTopUp)
      (c.encMod p.moderator) (c.encOptOrigin p.origin) (encodeOptNonce p.nonce)
  | .receipt x => .receipt (c.encSpendCtx x.params x.ctx) (c.encNf x.nf.1) x.nf.2
  | .refund amount x => .refund (u16ToU32 amount) (c.encPresReceipt x)

/-- `toPresWire` preserves the authenticator role of every message. -/
@[simp] theorem toPresWire_role (v : PresMsg M R Nf T) : (c.toPresWire v).role = v.role := by
  cases v <;> rfl

/-- **`toPresWire` is injective** across all three roles. -/
theorem toPresWire_injective : Function.Injective c.toPresWire := by
  intro u v h
  cases u with
  | spend p =>
    cases v with
    | spend p' =>
      simp only [toPresWire, PresWireMsg.spend.injEq] at h
      obtain ⟨hs, ht, hm, ho, hn⟩ := h
      cases p; cases p'
      exact congrArg Msg.spend (by
        simp only [SpendParams.mk.injEq]
        exact ⟨c.encMod_injective hm, u16ToU32_injective hs, u16ToU32_injective ht,
          c.encOptOrigin_injective ho, encodeOptNonce_injective hn⟩)
    | receipt | refund => cases h
  | receipt x =>
    cases v with
    | receipt x' =>
      simp only [toPresWire, PresWireMsg.receipt.injEq] at h
      obtain ⟨hsc, hnf, hpb⟩ := h
      rcases x with ⟨p, ctx, nf, pb⟩
      rcases x' with ⟨p', ctx', nf', pb'⟩
      dsimp only at hsc hnf hpb
      obtain ⟨rfl, rfl⟩ := c.encSpendCtx_inj hsc
      rw [c.encNf_injective hnf, hpb]
    | spend | refund => cases h
  | refund a x =>
    cases v with
    | refund a' x' =>
      simp only [toPresWire, PresWireMsg.refund.injEq] at h
      rw [u16ToU32_injective h.1, c.encPresReceipt_injective h.2]
    | spend | receipt => cases h

/-- Every message produced by `toPresWire` has 16-bit amounts and (for receipts) a non-empty
`spendContext`. -/
theorem toPresWire_isU16Nonempty (v : PresMsg M R Nf T) : (c.toPresWire v).IsU16Nonempty := by
  cases v with
  | spend p => exact ⟨p.spend.isLt, p.maxTopUp.isLt⟩
  | receipt x => exact c.length_encSpendCtx_pos x.params x.ctx
  | refund a _ => exact a.isLt

/-- `Deploy.presAsciiTaggedEnc ∘ c.toPresWire` is unconditionally injective. -/
theorem presAsciiTaggedEnc_comp_toPresWire_injective :
    Function.Injective (presAsciiTaggedEnc ∘ c.toPresWire) :=
  presAsciiTaggedEnc_injective.comp c.toPresWire_injective

/-- `Deploy.presTaggedEnc ∘ c.toPresWire` is unconditionally injective. -/
theorem presTaggedEnc_comp_toPresWire_injective :
    Function.Injective (presTaggedEnc ∘ c.toPresWire) :=
  presTaggedEnc_injective.comp c.toPresWire_injective

/-- `Deploy.presDraftEnc ∘ c.toPresWire` is injective (fragile: relies on `U16` amounts and
non-empty `encSpendCtx`; see `Deploy.presDraftEnc_empty_ctx_collision`). -/
theorem presDraftEnc_comp_toPresWire_injective :
    Function.Injective (presDraftEnc ∘ c.toPresWire) :=
  fun u v h => c.toPresWire_injective
    (presDraftEnc_injective_of_u16 (c.toPresWire_isU16Nonempty u)
      (c.toPresWire_isU16Nonempty v) h)

end PresEncoding

section PresInstantiations

variable {I K M R Nf T β : Type} (c : WireCodec M R Nf T)

/-- `macPresAsciiTagged` pulled back to `PresMsg M R Nf T` via `c.toPresWire`. -/
def macPresAsciiTaggedAuth (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit (PresMsg M R Nf T) T :=
  (macPresAsciiTagged mac keyGen).comap c.toPresWire

variable [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Strong unforgeability of `macPresAsciiTaggedAuth` equals `mac.sufAdv`. -/
theorem macPresAsciiTaggedAuth_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit (PresMsg M R Nf T) T β) :
    (c.macPresAsciiTaggedAuth mac keyGen).ufAdv B =
      mac.sufAdv keyGen ((B.comap c.toPresWire).comap presAsciiTaggedEnc) := by
  rw [macPresAsciiTaggedAuth, AuthScheme.ufAdv_comap _ c.toPresWire_injective,
    macPresAsciiTagged_ufAdv]

/-- Existential unforgeability of `macPresAsciiTaggedAuth` equals `(mac.auth keyGen).eufAdv`. -/
theorem macPresAsciiTaggedAuth_eufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit (PresMsg M R Nf T) T β) :
    (c.macPresAsciiTaggedAuth mac keyGen).eufAdv B =
      (mac.auth keyGen).eufAdv ((B.comap c.toPresWire).comap presAsciiTaggedEnc) := by
  rw [macPresAsciiTaggedAuth, AuthScheme.eufAdv_comap _ c.toPresWire_injective,
    macPresAsciiTagged_eufAdv]

/-- Tag-exact `S7` over `macPresAsciiTaggedAuth`. -/
theorem S7_macPresAsciiTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K))
    (A : Adversary K Unit M R (Nf × PresentationBinding) T β) :
    Pr[S7_game D (c.macPresAsciiTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toPresWire).comap presAsciiTaggedEnc) :=
  (S7_game_le D _ A).trans_eq (c.macPresAsciiTaggedAuth_ufAdv mac keyGen _)

/-- Payload-level `S7` over `macPresAsciiTaggedAuth`. -/
theorem S7_payload_macPresAsciiTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K))
    (A : Adversary K Unit M R (Nf × PresentationBinding) T β) :
    Pr[S7_payload_game D (c.macPresAsciiTaggedAuth mac keyGen) A] ≤
      (mac.auth keyGen).eufAdv (((D.reduction A).comap c.toPresWire).comap presAsciiTaggedEnc) :=
  (S7_payload_game_le D _ A).trans_eq (c.macPresAsciiTaggedAuth_eufAdv mac keyGen _)

/-- `S9` over `macPresAsciiTaggedAuth`. -/
theorem S9_macPresAsciiTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K))
    (A : Adversary K Unit M R (Nf × PresentationBinding) T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.macPresAsciiTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toPresWire).comap presAsciiTaggedEnc) :=
  (S9_game_le D _ A hfix).trans_eq (c.macPresAsciiTaggedAuth_ufAdv mac keyGen _)

/-- `S10` over `macPresAsciiTaggedAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_macPresAsciiTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K))
    (A : Adversary K Unit M R (Nf × PresentationBinding) T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.macPresAsciiTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toPresWire).comap presAsciiTaggedEnc) :=
  (S10_game_le D _ A hz ho).trans_eq (c.macPresAsciiTaggedAuth_ufAdv mac keyGen _)

end PresInstantiations

/-- `macPresAsciiTaggedAuth` with `N` i.i.d. keys reduces to single-key `vqForgeExperiment`
(loss `N`). -/
theorem ufAdv_macPresAsciiTaggedAuth_le_vqForge {K M R Nf T β : Type}
    [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] [Inhabited T]
    (c : WireCodec M R Nf T) (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (B : Auth.Adversary (Fin N) K Unit (PresMsg M R Nf T) T β) :
    (c.macPresAsciiTaggedAuth mac (OracleComp.replicateFin N keyGen)).ufAdv B ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify)
        (mac.toVqForger keyGen N ((B.comap c.toPresWire).comap presAsciiTaggedEnc))] := by
  rw [c.macPresAsciiTaggedAuth_ufAdv]
  exact mac.sufAdv_le_vqForge keyGen N ((B.comap c.toPresWire).comap presAsciiTaggedEnc)

end WireCodec

/-! ### Multi-RP protocol wrapper with `presentation_binding` -/

/-- Protocol queries extending `Moderation.Query` with a raw (possibly missing or wrong-length)
`presentation_binding` on `present` and the Relying Party's recomputed `expectedPb` on `deliver`. -/
inductive PresQuery (M R Nf T : Type) where
  /-- Ask Relying Party `r` for a spend challenge. -/
  | challenge (r : R) (spend maxTopUp : U16)
  /-- Present `nf` with raw optional `presentation_binding` octets `rawPb` (must be `some bs` with
  `bs.length = 32`). -/
  | present (origin : R) (p : SpendParams M R) (ctx : T) (nf : Nf)
      (rawPb : Option OctetString) (immediate : Bool)
  /-- Deliver receipt `x` to Relying Party `r`, which recomputes `expectedPb` from the received
  request. -/
  | deliver (r : R) (x : PresReceipt M R Nf T) (expectedPb : PresentationBinding)
  /-- Have Relying Party `r` authorize a refund `amount` for `x`. -/
  | authorize (r : R) (x : PresReceipt M R Nf T) (amount : U16)
  /-- Ask the Moderator to finalize/update the presentation for `x`. -/
  | finalize (x : PresReceipt M R Nf T) (refund : Option (U16 × T))
  /-- Corrupt Relying Party `r`, learning its key. -/
  | corrupt (r : R)
  /-- Have corrupted Relying Party `r` authenticate any `PresMsg`. -/
  | forge (r : R) (v : PresMsg M R Nf T)

/-- Response type of each `PresQuery`. -/
@[reducible] def PresQuery.Resp {M R Nf T : Type} (K : Type) : PresQuery M R Nf T → Type
  | .challenge .. => SpendParams M R × T
  | .present .. => Option T
  | .deliver .. => Bool
  | .authorize .. => Option T
  | .finalize .. => Option U16
  | .corrupt _ => K
  | .forge .. => Option T

/-- Oracle interface of the presentation-binding moderation wrapper. -/
abbrev PresSpec (K M R Nf T : Type) : PresQuery M R Nf T → Type := PresQuery.Resp K

/-- Adversary against the presentation-binding moderation wrapper. -/
abbrev PresAdversary (K P M R Nf T β : Type) : Type :=
  P → ProbOracleComp (PresSpec K M R Nf T) β

/-- A session opened via `PresQuery.deliver`, recording the Relying Party's recomputed
`expectedPb`. -/
structure PresSession (M R Nf T : Type) where
  /-- The accepting Relying Party. -/
  rp : R
  /-- The accepted receipt (carrying `(nf, pb)`). -/
  receipt : PresReceipt M R Nf T
  /-- The 32-octet `presentation_binding` recomputed by `rp` from the received request. -/
  expectedPb : PresentationBinding
  deriving DecidableEq

/-- Auxiliary bookkeeping maintained by `presHandler`: accepted raw `(moderator, nf)` pairs and
accepted `PresSession` records. -/
structure PresMeta (M R Nf T : Type) where
  /-- Raw `(moderator, nf)` pairs of accepted presentations, newest first. -/
  seenNf : List (M × Nf) := []
  /-- Sessions opened by `deliver` together with each RP's recomputed `expectedPb`, newest first. -/
  delivered : List (PresSession M R Nf T) := []

section Wrapper

variable {I K P M R Nf T β : Type}

/-- Wrapper translating each `PresQuery` into at most one `Moderation.Query` over
`Nf × PresentationBinding`: validates `rawPb` is present and 32 octets, deduplicates raw
`(moderator, nf)` across distinct `presentation_binding` values, and (when `checkPb = true`)
rejects `deliver` unless `x.spent.nf.2 = expectedPb`. -/
def presHandler [DecidableEq M] [DecidableEq Nf] (checkPb : Bool) :
    (q : PresQuery M R Nf T) →
      StateT (PresMeta M R Nf T)
        (ProbOracleComp (Spec K M R (Nf × PresentationBinding) T)) (q.Resp K)
  | .challenge r sp mt => fun m => do
    let res ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
      (.challenge r sp mt)
    pure (res, m)
  | .present o p ctx nf rawPb imm => fun m =>
    match rawPb.bind parsePresentationBinding with
    | none => pure (none, m)
    | some pb =>
      if (p.moderator, nf) ∈ m.seenNf then pure (none, m)
      else do
        let rt? ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
          (.present o p ctx (nf, pb) imm)
        match rt? with
        | none => pure (none, m)
        | some rt => pure (some rt, { m with seenNf := (p.moderator, nf) :: m.seenNf })
  | .deliver r x expectedPb => fun m =>
    if checkPb && decide (x.spent.nf.2 ≠ expectedPb) then pure (false, m)
    else do
      let ok ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
        (.deliver r x)
      if ok then pure (true, { m with delivered := ⟨r, x, expectedPb⟩ :: m.delivered })
      else pure (false, m)
  | .authorize r x amt => fun m => do
    let res ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
      (.authorize r x amt)
    pure (res, m)
  | .finalize x ref => fun m => do
    let res ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
      (.finalize x ref)
    pure (res, m)
  | .corrupt r => fun m => do
    let res ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
      (.corrupt r)
    pure (res, m)
  | .forge r v => fun m => do
    let res ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
      (.forge r v)
    pure (res, m)

/-- **Missing `presentation_binding` is rejected** without querying the authenticator or changing
state. -/
@[simp] theorem pres_rejects_missing_pb [DecidableEq M] [DecidableEq Nf] (checkPb : Bool)
    (o : R) (p : SpendParams M R) (ctx : T) (nf : Nf) (imm : Bool) (m : PresMeta M R Nf T) :
    presHandler (K := K) checkPb (.present o p ctx nf none imm) m = pure (none, m) := rfl

/-- **Wrong-length `presentation_binding` (`length ≠ 32`) is rejected** without querying the
authenticator or changing state. -/
theorem pres_rejects_bad_pb_len [DecidableEq M] [DecidableEq Nf] (checkPb : Bool)
    (o : R) (p : SpendParams M R) (ctx : T) (nf : Nf) {bs : OctetString} (hlen : bs.length ≠ 32)
    (imm : Bool) (m : PresMeta M R Nf T) :
    presHandler (K := K) checkPb (.present o p ctx nf (some bs) imm) m = pure (none, m) := by
  simp [presHandler, parsePresentationBinding_eq_none_iff.mpr hlen]

/-- **Mismatched `presentation_binding` on `deliver` is rejected** when `checkPb = true`, without
querying the authenticator or changing state. -/
theorem pres_rejects_pb_mismatch [DecidableEq M] [DecidableEq Nf]
    (r : R) (x : PresReceipt M R Nf T) (expectedPb : PresentationBinding)
    (hne : x.spent.nf.2 ≠ expectedPb) (m : PresMeta M R Nf T) :
    presHandler (K := K) true (.deliver r x expectedPb) m = pure (false, m) := by
  simp [presHandler, hne]

/-- Each `presHandler` call makes at most `1` underlying `Moderation.Query`. -/
theorem presHandler_isQueryBounded [DecidableEq M] [DecidableEq Nf] (checkPb : Bool)
    (q : PresQuery M R Nf T) (m : PresMeta M R Nf T) :
    (presHandler (K := K) checkPb q m).IsQueryBounded 1 := by
  cases q with
  | challenge | authorize | finalize | corrupt | forge =>
    exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | present o p ctx nf rawPb imm =>
    simp only [presHandler]
    cases rawPb.bind parsePresentationBinding with
    | none => exact .pure _ 1
    | some _ =>
      dsimp only
      split_ifs
      · exact .pure _ 1
      · refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun rt? => ?_
        cases rt? <;> exact .pure _ 0
  | deliver r x expectedPb =>
    simp only [presHandler]
    split_ifs
    · exact .pure _ 1
    · refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun ok => ?_
      cases ok <;> exact .pure _ 0

/-- Translate a `PresAdversary` into a `Moderation.Adversary` over `Nf × PresentationBinding`. -/
def presToModAdv [DecidableEq M] [DecidableEq Nf] (checkPb : Bool)
    (A : PresAdversary K P M R Nf T β) :
    Adversary K P M R (Nf × PresentationBinding) T (β × PresMeta M R Nf T) :=
  fun pub => (ProbOracleComp.simulateState (presHandler checkPb) (A pub)).run {}

/-- `presToModAdv` preserves any query bound `n`. -/
theorem isQueryBounded_presToModAdv [DecidableEq M] [DecidableEq Nf] (checkPb : Bool)
    {A : PresAdversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (presToModAdv checkPb A pub).IsQueryBounded n := by
  simpa only [presToModAdv, Nat.one_mul] using
    ProbOracleComp.simulateState_isQueryBounded (presHandler checkPb)
      (presHandler_isQueryBounded checkPb) (hA pub) {}

/-- Composing `D.reduction` with `presToModAdv` makes at most `2 * n` authenticator queries. -/
theorem isQueryBounded_presReduction [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
    [DecidableEq T] (D : Deployment I M R) (checkPb : Bool)
    {A : PresAdversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (D.reduction (presToModAdv checkPb A) pub).IsQueryBounded (2 * n) :=
  D.isQueryBounded_reduction (isQueryBounded_presToModAdv checkPb hA) pub

variable [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Security experiment for the presentation-binding moderation wrapper. -/
def presExp (D : Deployment I M R) (auth : AuthScheme I K P (PresMsg M R Nf T) T)
    (checkPb : Bool)
    (bad : PresMeta M R Nf T → State M R (Nf × PresentationBinding) T →
      AState I K M R (Nf × PresentationBinding) T → Bool)
    (A : PresAdversary K P M R Nf T β) : Experiment :=
  Auth.exp auth (fun out a => bad out.1.2 out.2 a) (D.reduction (presToModAdv checkPb A))

/-- Invariant linking `PresMeta` to the underlying `Moderation.State`. -/
structure PresInv (checkPb : Bool) (m : PresMeta M R Nf T)
    (s : State M R (Nf × PresentationBinding) T) : Prop where
  /-- `seenNf` holds precisely the raw `(moderator, nf)` pairs of accepted presentations. -/
  seen_eq : ∀ mn, mn ∈ m.seenNf ↔
    ∃ pr ∈ s.presented, (pr.receipt.spent.params.moderator, pr.receipt.spent.nf.1) = mn
  /-- No Moderator ever accepts the same raw nullifier twice, even with distinct `pb`s. -/
  nf_nodup : (s.presented.map fun pr =>
    (pr.receipt.spent.params.moderator, pr.receipt.spent.nf.1)).Nodup
  /-- Every recorded `PresSession` is a session of the underlying `Moderation.State`. -/
  delivered_mem : ∀ d ∈ m.delivered,
    (⟨d.rp, d.receipt⟩ : Session M R (Nf × PresentationBinding) T) ∈ s.sessions
  /-- When `checkPb = true`, every accepted delivery matches the RP's recomputed `expectedPb`. -/
  delivered_pb : checkPb = true → ∀ d ∈ m.delivered, d.receipt.spent.nf.2 = d.expectedPb

/-- `PresInv` holds of every reachable final state of `presExp`. -/
theorem presInv_of_mem_support (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (checkPb : Bool)
    (A : PresAdversary K P M R Nf T β) :
    ∀ z ∈ (Auth.law auth (D.reduction (presToModAdv checkPb A))).support,
      PresInv checkPb z.1.1.2 z.1.2 := by
  intro z hz
  obtain ⟨pk, -, hrun⟩ := mem_support_law hz
  unfold presToModAdv at hrun
  rw [ProbOracleComp.runWith_simulateState] at hrun
  obtain ⟨⟨out, m', s', a'⟩, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨h1, hs, -⟩
  rw [← congrArg Prod.snd h1, ← hs]
  refine ProbOracleComp.runWith_invariant _ (fun st => PresInv checkPb st.1 st.2.1)
    (fun q ⟨m, s, a⟩ hI resp ⟨m₁, s₁, a₁⟩ hst => ?_) (A pk.1) ({}, State.init, Auth.State.init pk.2)
    ⟨by simp [State.init], by simp [State.init], by simp, fun _ _ h => by simp at h⟩
    out (m', s', a') hy
  simp only [StateT.run, PMF.mem_support_map_iff] at hst
  obtain ⟨⟨⟨r₀, m₀⟩, s₀, a₀⟩, hq, hEq⟩ := hst
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
  have hkeep : ∀ {q' : Query M R (Nf × PresentationBinding) T} {r' : q'.Resp K},
      Step D auth q' s a r' s₀ a₀ →
      (∀ o p ctx nf imm, q' ≠ .present o p ctx nf imm) →
      (∀ r x, q' ≠ .deliver r x) →
      PresInv checkPb m s₀ := by
    intro q' r' hs' hnp hnd
    have hp := hs'.presented_eq hnp
    have hse := hs'.sessions_eq hnd
    exact ⟨by rw [hp]; exact hI.seen_eq, by rw [hp]; exact hI.nf_nodup,
      by rw [hse]; exact hI.delivered_mem, hI.delivered_pb⟩
  cases q with
  | challenge r sp mt | authorize r _ _ | finalize _ _ | corrupt r | forge r _ =>
    simp only [presHandler, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hq
    obtain ⟨⟨r', s₂, a₂⟩, hs', ⟨-, rfl⟩, rfl, rfl⟩ := hq
    exact hkeep hs' (by intros; simp) (by intros; simp)
  | present o p ctx nf rawPb imm =>
    simp only [presHandler] at hq
    cases hpb : rawPb.bind parsePresentationBinding with
    | none =>
      simp only [hpb, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
      obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hq
      exact hI
    | some pb =>
      simp only [hpb] at hq
      by_cases hseen : (p.moderator, nf) ∈ m.seenNf
      · simp only [hseen, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hq
        obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hq
        exact hI
      · simp only [hseen, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.mem_support_bind_iff] at hq
        obtain ⟨⟨rt?, s₂, a₂⟩, hs', hcont⟩ := hq
        rcases step_present hs' with ⟨rfl, rfl, rfl, -⟩ | ⟨-, -, rt, -, rfl, rfl, rfl⟩
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
          obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hcont
          exact hI
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
          obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hcont
          refine ⟨fun mn => ?_, ?_, hI.delivered_mem, hI.delivered_pb⟩
          · simp only [List.mem_cons, Deployment.present, List.mem_append, List.not_mem_nil,
              or_false, hI.seen_eq]
            constructor
            · rintro (rfl | ⟨pr, hpr, hmn⟩)
              · exact ⟨_, Or.inr rfl, rfl⟩
              · exact ⟨pr, Or.inl hpr, hmn⟩
            · rintro ⟨pr, hpr | rfl, hmn⟩
              · exact Or.inr ⟨pr, hpr, hmn⟩
              · exact Or.inl hmn.symm
          · simp only [Deployment.present, List.map_append, List.map_singleton]
            refine List.Nodup.append hI.nf_nodup (List.nodup_singleton _) ?_
            intro b hb hb'
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hb
            rw [List.mem_singleton] at hb'
            exact hseen ((hI.seen_eq _).mpr ⟨pr, hpr, hb'⟩)
  | deliver r x expectedPb =>
    simp only [presHandler] at hq
    by_cases hrej : (checkPb && decide (x.spent.nf.2 ≠ expectedPb)) = true
    · simp only [hrej, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hq
      obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hq
      exact hI
    · simp only [hrej, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hq
      obtain ⟨⟨ok, s₂, a₂⟩, hs', hcont⟩ := hq
      rcases step_deliver hs' with ⟨rfl, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
        obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hcont
        exact hI
      · simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hcont
        obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hcont
        refine ⟨hI.seen_eq, hI.nf_nodup, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hI.delivered_mem d hd)
        · intro hchk d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · simp only [hchk, Bool.true_and, decide_eq_true_eq, ne_eq, not_not] at hrej
            exact hrej
          · exact hI.delivered_pb hchk d hd

/-- Raw-nullifier reuse across accepted presentations (ignoring `presentation_binding`). -/
def PresNullifierReuse (s : State M R (Nf × PresentationBinding) T) : Prop :=
  ¬(s.presented.map fun pr => (pr.receipt.spent.params.moderator, pr.receipt.spent.nf.1)).Nodup

instance (s : State M R (Nf × PresentationBinding) T) : Decidable (PresNullifierReuse s) :=
  inferInstanceAs (Decidable (¬ _))

/-- **Raw-nullifier single use (`Pr = 0`).** Even across distinct `presentation_binding` values, no
Moderator accepts the same raw nullifier twice. -/
theorem pres_nf_single_use_eq_zero (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (checkPb : Bool)
    (A : PresAdversary K P M R Nf T β) :
    Pr[presExp D auth checkPb (fun _ s _ => decide (PresNullifierReuse s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz =>
    decide_eq_false fun hbad => hbad (presInv_of_mem_support D auth checkPb A z hz).nf_nodup

/-- **Presentation-binding authenticity (shared-key form).** Every session opened by a Relying Party
with an uncorrupted key carries `pb = expectedPb` and matches the exact `spent` payload (including
`expectedPb`) of a presentation accepted under a Relying Party sharing `d.rp`'s key. -/
def PresDeliverBound (D : Deployment I M R) (m : PresMeta M R Nf T)
    (s : State M R (Nf × PresentationBinding) T)
    (a : AState I K M R (Nf × PresentationBinding) T) : Prop :=
  ∀ d ∈ m.delivered, D.keyOf d.rp ∉ a.corrupted →
    d.receipt.spent.nf.2 = d.expectedPb ∧
      ∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf d.rp ∧
        pr.receipt.spent = ⟨d.receipt.spent.params, d.receipt.spent.ctx,
          (d.receipt.spent.nf.1, d.expectedPb)⟩

instance (D : Deployment I M R) (m : PresMeta M R Nf T)
    (s : State M R (Nf × PresentationBinding) T)
    (a : AState I K M R (Nf × PresentationBinding) T) :
    Decidable (PresDeliverBound D m s a) :=
  inferInstanceAs (Decidable (∀ d ∈ m.delivered, _))

/-- **Presentation-binding authenticity (exact-origin form).** Same as `PresDeliverBound`, requiring
`pr.origin = d.rp`. -/
def PresDeliverBoundExact (D : Deployment I M R) (m : PresMeta M R Nf T)
    (s : State M R (Nf × PresentationBinding) T)
    (a : AState I K M R (Nf × PresentationBinding) T) : Prop :=
  ∀ d ∈ m.delivered, D.keyOf d.rp ∉ a.corrupted →
    d.receipt.spent.nf.2 = d.expectedPb ∧
      ∃ pr ∈ s.presented, pr.origin = d.rp ∧
        pr.receipt.spent = ⟨d.receipt.spent.params, d.receipt.spent.ctx,
          (d.receipt.spent.nf.1, d.expectedPb)⟩

instance (D : Deployment I M R) (m : PresMeta M R Nf T)
    (s : State M R (Nf × PresentationBinding) T)
    (a : AState I K M R (Nf × PresentationBinding) T) :
    Decidable (PresDeliverBoundExact D m s a) :=
  inferInstanceAs (Decidable (∀ d ∈ m.delivered, _))

/-- Experiment measuring violation of `PresDeliverBound`. -/
def presDeliverBoundExp (D : Deployment I M R) (auth : AuthScheme I K P (PresMsg M R Nf T) T)
    (checkPb : Bool) (A : PresAdversary K P M R Nf T β) : Experiment :=
  presExp D auth checkPb (fun m s a => decide (¬PresDeliverBound D m s a)) A

/-- Experiment measuring violation of `PresDeliverBoundExact`. -/
def presDeliverBoundExactExp (D : Deployment I M R) (auth : AuthScheme I K P (PresMsg M R Nf T) T)
    (checkPb : Bool) (A : PresAdversary K P M R Nf T β) : Experiment :=
  presExp D auth checkPb (fun m s a => decide (¬PresDeliverBoundExact D m s a)) A

/-- **Multi-RP presentation-binding security (`≤ eufAdv`).** When `checkPb = true`, violating
`PresDeliverBound` requires an existential forgery against `auth`. -/
theorem pres_deliver_bound_le (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (A : PresAdversary K P M R Nf T β) :
    Pr[presDeliverBoundExp D auth true A] ≤
      auth.eufAdv (D.reduction (presToModAdv true A)) := by
  refine Auth.pr_exp_mono fun z hz hw => ?_
  by_contra hnf
  have he : z.2.eufForged = false := Bool.eq_false_iff.mpr hnf
  have hI := inv_of_mem_support hz
  have hP := presInv_of_mem_support D auth true A z hz
  refine of_decide_eq_true hw fun d hd hk => ?_
  have hpb := hP.delivered_pb rfl d hd
  obtain ⟨pr, hpr, hkey, hsp⟩ :=
    hI.session_payload_auth (Auth.State.eufForged_eq_false_iff.mp he) _ (hP.delivered_mem d hd) hk
  refine ⟨hpb, pr, hpr, hkey, ?_⟩
  rcases d with ⟨rp, ⟨⟨p, ctx, nf, pb⟩, tag⟩, epb⟩
  dsimp only at hpb hsp ⊢
  rw [hsp, hpb]

/-- **Multi-RP exact-origin presentation-binding security (`≤ eufAdv`).** Under `FIX_ORIGIN` or
injective `D.keyOf`, `PresDeliverBoundExact` holds except with probability at most `auth.eufAdv`. -/
theorem pres_deliver_bound_exact_le (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (A : PresAdversary K P M R Nf T β) :
    Pr[presDeliverBoundExactExp D auth true A] ≤
      auth.eufAdv (D.reduction (presToModAdv true A)) := by
  refine Auth.pr_exp_mono fun z hz hw => ?_
  by_contra hnf
  have he : z.2.eufForged = false := Bool.eq_false_iff.mpr hnf
  have hI := inv_of_mem_support hz
  have hP := presInv_of_mem_support D auth true A z hz
  refine of_decide_eq_true hw fun d hd hk => ?_
  have hpb := hP.delivered_pb rfl d hd
  have hsm := hP.delivered_mem d hd
  obtain ⟨pr, hpr, hkey, hsp⟩ :=
    hI.session_payload_auth (Auth.State.eufForged_eq_false_iff.mp he) _ hsm hk
  have horig : pr.origin = d.rp := by
    rcases hfix with ho | hinj
    · have h₁ := hI.presented_origin ho pr hpr
      have h₂ := hI.session_origin ho _ hsm
      rw [hsp] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    · exact hinj hkey
  refine ⟨hpb, pr, hpr, horig, ?_⟩
  rcases d with ⟨rp, ⟨⟨p, ctx, nf, pb⟩, tag⟩, epb⟩
  dsimp only at hpb hsp ⊢
  rw [hsp, hpb]

/-- **Presentation-binding security over `WireCodec.macPresAsciiTaggedAuth`** (discharged to
`mac.sufAdv` on `Deploy.presAsciiTaggedEnc`, matching `Deploy.receiptMacInput` on receipts). -/
theorem pres_deliver_bound_macPresAsciiTagged_le (c : WireCodec M R Nf T)
    (D : Deployment I M R) (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (A : PresAdversary K Unit M R Nf T β) :
    Pr[presDeliverBoundExp D (c.macPresAsciiTaggedAuth mac keyGen) true A] ≤
      mac.sufAdv keyGen
        (((D.reduction (presToModAdv true A)).comap c.toPresWire).comap presAsciiTaggedEnc) :=
  (pres_deliver_bound_le D _ A).trans
    ((AuthScheme.eufAdv_le_ufAdv _ _).trans_eq (c.macPresAsciiTaggedAuth_ufAdv mac keyGen _))

/-- **Presentation-binding security over `macPresAsciiTaggedAuth` with `N` i.i.d. keys**, discharged
to single-key `vqForgeExperiment` (loss `N`). -/
theorem pres_deliver_bound_macPresAsciiTagged_vqForge_le [Inhabited T]
    (c : WireCodec M R Nf T) {N : ℕ} (D : Deployment (Fin N) M R)
    (mac : Mac K OctetString T) (keyGen : ProbComp K)
    (A : PresAdversary K Unit M R Nf T β) :
    Pr[presDeliverBoundExp D
        (c.macPresAsciiTaggedAuth mac (OracleComp.replicateFin N keyGen)) true A] ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify)
        (mac.toVqForger keyGen N
          (((D.reduction (presToModAdv true A)).comap c.toPresWire).comap presAsciiTaggedEnc))] :=
  (pres_deliver_bound_le D _ A).trans
    ((AuthScheme.eufAdv_le_ufAdv _ _).trans
      (c.ufAdv_macPresAsciiTaggedAuth_le_vqForge mac keyGen N _))

/-! ### Honest trace and necessity counterexamples -/

/-- Three-query trace: challenge `r`, present `nf` with `pbPres`, and deliver the receipt claiming
`pbWire` to `r` when `r` expects `pbExp`. -/
def presTraceAdv (r : R) (spend maxTopUp : U16) (nf : Nf)
    (pbPres pbWire pbExp : PresentationBinding) : PresAdversary K P M R Nf T Unit := fun _ => do
  let (p, ctx) ← ProbOracleComp.query (spec := PresSpec K M R Nf T) (.challenge r spend maxTopUp)
  let rt? ← ProbOracleComp.query (spec := PresSpec K M R Nf T)
    (.present r p ctx nf (some pbPres.toList) false)
  match rt? with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := PresSpec K M R Nf T)
      (.deliver r ⟨⟨p, ctx, (nf, pbWire)⟩, rt⟩ pbExp)
    pure ()

omit [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `presTraceAdv` makes at most `3` queries. -/
theorem isQueryBounded_presTraceAdv (r : R) (spend maxTopUp : U16) (nf : Nf)
    (pbPres pbWire pbExp : PresentationBinding) (pub : P) :
    (presTraceAdv (K := K) (P := P) (M := M) (T := T)
      r spend maxTopUp nf pbPres pbWire pbExp pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rt? => ?_
  cases rt? with
  | none => exact .pure () 1
  | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem presTrace_accepts (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (hcomp : auth.Complete)
    (checkPb : Bool) (r : R) (spend maxTopUp : U16) (nf : Nf)
    (pbPres pbWire pbExp : PresentationBinding)
    (hchk : checkPb = true → pbWire = pbExp)
    (hverRc : ∀ pk ∈ (ProbComp.eval auth.keyGen).support,
      ∀ (p : SpendParams M R) (ctx rt : T)
        (log log' : List (Issued I (PresMsg M R Nf T) T)),
      rt ∈ (ProbComp.eval (auth.issue (pk.2 (D.keyOf r)) log (D.keyOf r)
        (.receipt ⟨p, ctx, (nf, pbPres)⟩))).support →
      ⟨D.keyOf r, .receipt ⟨p, ctx, (nf, pbPres)⟩, rt⟩ ∈ log' →
      ∀ ok ∈ (ProbComp.eval (auth.verify (pk.2 (D.keyOf r)) log' (D.keyOf r)
        (.receipt ⟨p, ctx, (nf, pbWire)⟩) rt)).support, ok = true) :
    ∀ z ∈ (Auth.law auth (D.reduction
        (presToModAdv checkPb (presTraceAdv r spend maxTopUp nf pbPres pbWire pbExp)))).support,
      ∃ p ctx rt,
        z.1.1.2.delivered = [⟨r, ⟨⟨p, ctx, (nf, pbWire)⟩, rt⟩, pbExp⟩] ∧
        z.1.2.presented = [⟨r, ⟨⟨p, ctx, (nf, pbPres)⟩, rt⟩⟩] ∧
        z.2.corrupted = [] := by
  intro z hz
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  simp only [presToModAdv, presTraceAdv, ProbOracleComp.simulateState_bind,
    ProbOracleComp.simulateState_query, StateT.run_bind] at hrun
  simp only [StateT.run, presHandler, bind_assoc, pure_bind, Option.bind_some,
    parsePresentationBinding_toList, List.not_mem_nil, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at hrun
  obtain ⟨⟨⟨p, ctx⟩, s₁, a₁⟩, hq₁, ⟨rt?, s₂, a₂⟩, hq₂, hrest⟩ := hrun
  obtain ⟨t, hIssSc, hresp₁, rfl, rfl⟩ := step_challenge hq₁
  simp only [Prod.mk.injEq] at hresp₁
  obtain ⟨rfl, hctx⟩ := hresp₁
  subst ctx
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc
  let s₀ : State M R (Nf × PresentationBinding) T := State.init
  set p₀ := D.nextParams s₀ r spend maxTopUp
  have hpOk : D.PresentOk (s₀.addChallenge ⟨r, p₀, t⟩) r p₀ (nf, pbPres) := by
    refine ⟨rfl, fun ho => by simp [p₀, Deployment.nextParams, ho], ?_⟩
    simp [State.Used, State.addChallenge, s₀, State.init]
  dsimp only at hq₂
  rcases step_present hq₂ with ⟨-, -, -, hbad | hverF⟩ | ⟨-, -, rt, hIssRc, rfl, rfl, rfl⟩
  · exact absurd hpOk hbad
  · simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_init] at hverF
    let a₁ : AState I K M R (Nf × PresentationBinding) T :=
      (Auth.State.init pk.2).issued ⟨D.keyOf r, .spend p₀, t⟩
    have := hcomp.verify_of_issue pk hpk [] (D.keyOf r) (.spend p₀) t hIssSc a₁.log
      (by simp [a₁]) false hverF
    cases this
  have hrej : (checkPb && decide (pbWire ≠ pbExp)) = false := by
    cases hcb : checkPb with
    | false => rfl
    | true => simp [hchk hcb]
  have hdel : ∀ (m : PresMeta M R Nf T),
      (ProbOracleComp.simulateState (presHandler (K := K) checkPb)
        (do let _ ← ProbOracleComp.query (spec := PresSpec K M R Nf T)
              (.deliver r ⟨⟨p₀, t, (nf, pbWire)⟩, rt⟩ pbExp)
            pure ())) m =
      (do let ok ← ProbOracleComp.query (spec := Spec K M R (Nf × PresentationBinding) T)
            (.deliver r ⟨⟨p₀, t, (nf, pbWire)⟩, rt⟩)
          if ok then pure ((), { m with delivered :=
              ⟨r, ⟨⟨p₀, t, (nf, pbWire)⟩, rt⟩, pbExp⟩ :: m.delivered })
          else pure ((), m)) := fun m => by
    change StateT.run (ProbOracleComp.simulateState (presHandler (K := K) checkPb)
      (do let _ ← ProbOracleComp.query (spec := PresSpec K M R Nf T)
            (.deliver r ⟨⟨p₀, t, (nf, pbWire)⟩, rt⟩ pbExp)
          pure ())) m = _
    simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
      ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, presHandler, hrej, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    exact bind_congr fun ok => by cases ok <;> simp
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrest
  obtain ⟨_, rfl, hrest⟩ := hrest
  dsimp only at hrest
  rw [hdel] at hrest
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at hrest
  obtain ⟨⟨ok, s₃, a₃⟩, hq₃, hrest⟩ := hrest
  have hdOk : D.DeliverOk
      (D.present (State.init.addChallenge ⟨r, p₀, t⟩) ⟨r, ⟨⟨p₀, t, (nf, pbPres)⟩, rt⟩⟩ false)
      r ⟨⟨p₀, t, (nf, pbWire)⟩, rt⟩ := by
    refine ⟨fun ho => by simp [p₀, Deployment.nextParams, ho], fun _ => ?_⟩
    exact ⟨⟨⟨r, p₀, t⟩, by simp [Deployment.present, State.addChallenge, State.init],
        rfl, rfl, rfl⟩,
      by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩
  rcases step_deliver hq₃ with ⟨-, -, -, hbad | hverF⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · exact absurd hdOk hbad
  · simp only [Auth.Issues, Auth.State.keys_verified, Auth.State.keys_issued,
      Auth.State.keys_init] at hIssRc
    simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
      Auth.State.keys_init] at hverF
    let a₂ : AState I K M R (Nf × PresentationBinding) T :=
      (((Auth.State.init pk.2).issued ⟨D.keyOf r, .spend p₀, t⟩).verified
        ⟨D.keyOf r, .spend p₀, t⟩ true).issued ⟨D.keyOf r, .receipt ⟨p₀, t, (nf, pbPres)⟩, rt⟩
    have hokT := hverRc pk hpk p₀ t rt _ a₂.log hIssRc (by simp [a₂]) false hverF
    cases hokT
  simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hrest
  obtain ⟨h1, hs, ha⟩ := hrest
  refine ⟨p₀, t, rt, congrArg (fun x => x.2.delivered) h1, ?_, ?_⟩
  · rw [hs]; simp [State.addSession, Deployment.present, State.addChallenge, State.init]
  · rw [ha]; simp

/-- **Honest presentation-bound trace (`Pr = 1`).** For any complete `auth`, presenting and
delivering with the same `pb` opens a session and satisfies `PresDeliverBound`. -/
theorem pres_honest_accept_eq_one (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (hcomp : auth.Complete)
    (r : R) (spend maxTopUp : U16) (nf : Nf) (pb : PresentationBinding) :
    Pr[presExp D auth true
        (fun m s a => decide (m.delivered.length = 1 ∧ PresDeliverBound D m s a))
        (presTraceAdv r spend maxTopUp nf pb pb pb)] = 1 :=
  Auth.pr_exp_eq_one fun z hz => by
    obtain ⟨p, ctx, rt, hd, hp, _⟩ := presTrace_accepts D auth hcomp true r spend maxTopUp nf
      pb pb pb (fun _ => rfl)
      (fun pk hpk _ _ rt log log' hi hm ok hv =>
        hcomp.verify_of_issue pk hpk log (D.keyOf r) _ rt hi log' hm ok hv) z hz
    refine decide_eq_true ⟨by simp [hd], fun d hdm _ => ?_⟩
    simp only [hd, List.mem_singleton] at hdm
    subst hdm
    exact ⟨rfl, ⟨r, ⟨⟨p, ctx, (nf, pb)⟩, rt⟩⟩, by simp [hp], rfl, rfl⟩

/-- **Necessity of checking `presentation_binding` at the Relying Party (`Pr = 1`).** When
`checkPb = false`, a receipt presented for `pb₀ ≠ pb₁` is accepted when `r` expects `pb₁`. -/
theorem pres_unchecked_pb_transplant_eq_one (D : Deployment I M R)
    (auth : AuthScheme I K P (PresMsg M R Nf T) T) (hcomp : auth.Complete)
    (r : R) (spend maxTopUp : U16) (nf : Nf) (pb₀ pb₁ : PresentationBinding) (hne : pb₀ ≠ pb₁) :
    Pr[presDeliverBoundExp D auth false (presTraceAdv r spend maxTopUp nf pb₀ pb₀ pb₁)] = 1 :=
  Auth.pr_exp_eq_one fun z hz => decide_eq_true fun hb => by
    obtain ⟨p, ctx, rt, hd, _, hc⟩ := presTrace_accepts D auth hcomp false r spend maxTopUp nf
      pb₀ pb₀ pb₁ (fun h => by cases h)
      (fun pk hpk _ _ rt log log' hi hm ok hv =>
        hcomp.verify_of_issue pk hpk log (D.keyOf r) _ rt hi log' hm ok hv) z hz
    exact hne (hb ⟨r, ⟨⟨p, ctx, (nf, pb₀)⟩, rt⟩, pb₁⟩ (by simp [hd]) (by simp [hc])).1

/-- Drop `presentation_binding` from a `PresMsg.receipt` (modeling a legacy receipt MAC that covers
only `(spend_context, nullifier)`). -/
def dropPresMsgPb : PresMsg M R Nf T → PresMsg M R Nf T
  | .spend p => .spend p
  | .receipt x => .receipt ⟨x.params, x.ctx, (x.nf.1, PresentationBinding.zero)⟩
  | .refund a x => .refund a x

/-- **Necessity of authenticating `presentation_binding` in the receipt (`Pr = 1`).** Even when
`checkPb = true`, if the authenticator ignores `pb` on `.receipt` (`base.comap dropPresMsgPb`),
rewriting `pb₀` to `pb₁` in transit breaks `PresDeliverBound` with probability `1`. -/
theorem pres_unauth_pb_transplant_eq_one (D : Deployment I M R)
    (base : AuthScheme I K P (PresMsg M R Nf T) T) (hbase : base.Complete)
    (r : R) (spend maxTopUp : U16) (nf : Nf) (pb₀ pb₁ : PresentationBinding) (hne : pb₀ ≠ pb₁) :
    Pr[presDeliverBoundExp D (base.comap dropPresMsgPb) true
        (presTraceAdv r spend maxTopUp nf pb₀ pb₁ pb₁)] = 1 := by
  have hcomp : (base.comap dropPresMsgPb).Complete :=
    ⟨fun pk hpk log i v t ht log' hm ok hok =>
      hbase.verify_of_issue pk hpk (log.map (Issued.map dropPresMsgPb)) i
        (dropPresMsgPb v) t ht (log'.map (Issued.map dropPresMsgPb))
        (List.mem_map_of_mem hm) ok hok⟩
  refine Auth.pr_exp_eq_one fun z hz => decide_eq_true fun hb => ?_
  obtain ⟨p, ctx, rt, hd, hp, hc⟩ := presTrace_accepts D (base.comap dropPresMsgPb) hcomp true
    r spend maxTopUp nf pb₀ pb₁ pb₁ (fun _ => rfl)
    (fun pk hpk p ctx rt log log' hi hm ok hv =>
      hbase.verify_of_issue pk hpk (log.map (Issued.map dropPresMsgPb)) (D.keyOf r)
        (.receipt ⟨p, ctx, (nf, PresentationBinding.zero)⟩) rt hi
        (log'.map (Issued.map dropPresMsgPb)) (List.mem_map_of_mem hm) ok hv) z hz
  obtain ⟨-, pr, hpr, -, hsp⟩ :=
    hb ⟨r, ⟨⟨p, ctx, (nf, pb₁)⟩, rt⟩, pb₁⟩ (by simp [hd]) (by simp [hc])
  simp only [hp, List.mem_singleton] at hpr
  subst hpr
  simp only [Spent.mk.injEq, Prod.mk.injEq] at hsp
  exact hne hsp.2.2.2

end Wrapper

end MoleSpec.Moderation
