module

public import MoleSpec.Moderation.Necessity
public import MoleSpec.Deploy.MultiKey

/-!
# Bridging `Moderation.Msg` to `Deploy.WireMsg`

This module connects the abstract moderation protocol (`MoleSpec.Moderation`) to the byte-level
authenticator deployments (`MoleSpec.Deploy.Instances`) and their Turing-machine-free single-key
reductions (`MoleSpec.Deploy.MultiKey`).

Given bounded, injective octet-string encodings of Moderator URLs `M`, non-empty Relying Party
origins `R`, nullifiers `Nf`, and authenticator tags `T` (`WireCodec`), `WireCodec.toWire` maps
`Msg M R Nf T` injectively into `Deploy.WireMsg` (`WireCodec.toWire_injective`), preserving roles
(`WireCodec.toWire_role`) and landing in `WireMsg.IsU16Nonempty` (`WireCodec.toWire_isU16Nonempty`).
Bounding `SpendParams.nonce` to the 32-octet `Nonce = Fin (2 ^ 256)` makes `encodeOptNonce`
injective into `Deploy.Field` (`none ↦ []`, `some n ↦ I2OSP(n, 32)`).

## Gap between `Msg.receipt` and `{#receipts}`

In `Moderation.Defs`, `Msg.receipt` authenticates the full `Spent` triple `(params, ctx, nf)`. In
`Deploy.WireMsg.receipt` and the Moderator Protocol (`{#spend-context}`, `{#receipts}`), the
receipt MAC covers only `(spend_context, nullifier)` where `spend_context = nonce || HMAC(k, input)`
omits plaintext `params`; the Relying Party recovers `params` from its stored challenge via
`nonce`. `WireCodec.encSpendCtx` packs the serialized `params` together with `ctx` into the
`spendContext` field of `WireMsg.receipt` (and `WireCodec.encReceipt` packs `encSpendCtx`, `nf`,
and `tag` into `WireMsg.refund`'s `receipt` field) so that `toWire` is unconditionally injective.
Deployments that omit plaintext `params` from `spend_context` rely on the Relying Party's
challenge-table lookup (`State.Issued`) and `HMAC` binding of `ctx` to `params`, rather than on
`WireCodec.toWire` alone. `WireCodec.toOpaqueWire` models that omission directly (receipts cover
only `(ctx, nf)`, refunds cover `(amount, ctx, nf, tag)` with a length-prefixed trailing `tag`) and
`WireCodec.opaque_ufAdv_le` proves that under `FIX_SPEND_NONCE`, for protocol reductions
`D.reduction A` (not arbitrary `Auth.Adversary`, which can win via `rebindAdv_comap_eq_one`
whenever `SpendParams` has at least two elements), strong unforgeability reduces to
`base.ufAdv + base.collAdv`, where `base.collAdv` is an undischarged known-key collision-resistance
assumption (see `AuthScheme.collAdv`).

## Main definitions

* `MoleSpec.Moderation.encodeOptNonce`: injective encoding of `Option Nonce` into `Deploy.Field`.
* `MoleSpec.Moderation.WireCodec`: bounded injective encodings of `M`, `R`, `Nf`, `T`, with
  `toWire`, `toOpaqueWire`, `encOpaqueReceipt`, `macTaggedAuth`, `macAsciiTaggedAuth`,
  `macPerRoleAuth`, `sigTaggedAuth`, `sigAsciiTaggedAuth`, `sigPerRoleAuth`, `sigAsymAuth`, and
  `lookupGenAuth`.
* `MoleSpec.Moderation.exampleCodec`, `MoleSpec.Moderation.freshOctets32Gen`: concrete realistic
  `WireCodec Unit Bool (Octets 24) (Octets 32)` using the draft's `https://` Moderator URL and two
  distinct `https://` origins, plus a deduplicating 32-octet handle generator witnessing
  non-vacuity of the query-bounded `lookupGenAuth` collision theorems up to `2 ^ 256` handles.

## Main results

* `MoleSpec.Moderation.WireCodec.toWire_injective`, `toWire_isU16Nonempty`,
  `draftEnc_comp_toWire_injective`, `toOpaqueWire_spend_inj`, `encOpaqueReceipt_inj`.
* `MoleSpec.Moderation.WireCodec.macTaggedAuth_ufAdv`, `macAsciiTaggedAuth_ufAdv`,
  `macPerRoleAuth_ufAdv`, `sigTaggedAuth_ufAdv`, `sigTaggedAuth_eufAdv`, `sigAsciiTaggedAuth_ufAdv`,
  `sigPerRoleAuth_ufAdv`, `sigAsymAuth_ufAdv`, `lookupGenAuth_ufAdv`, `lookupGenAuth_collAdv`
  (query-bounded), and the instantiated `S7`/`S7_payload`/`S8_global_ctx`/`S9`/`S10`/`S10b` bounds
  (plus `freshOctets32Gen_fresh`, `exampleCodec_lookupGen_collAdv`, and
  `exampleCodec_S8_global_ctx_lookupGen_eq_zero`).
* `MoleSpec.Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge` (loss `N`),
  `ufAdv_macAsciiTaggedAuth_le_vqForge` (loss `N`), `ufAdv_macPerRoleAuth_le_vqForge`
  (loss `3 * N`), `ufAdv_sigTaggedAuth_le_sufCma` (loss `N`), `ufAdv_sigAsciiTaggedAuth_le_sufCma`
  (loss `N`), `ufAdv_sigAsymAuth_le_sufCma` (loss `2 * N`), `ufAdv_sigPerRoleAuth_le_sufCma`
  (loss `3 * N`), with end-to-end `S7`/`S10` corollaries and `IsQueryBounded` lemmas for the
  composed reductions.
* `MoleSpec.Moderation.WireCodec.opaque_ufAdv_le`, the lifted `*_opaque_le` bounds, and
  `S10_opaque_macAsciiTagged_le` (for `D.reduction A` under `FIX_SPEND_NONCE`), plus generic
  `*_deployed` bounds for any `base` and injective `enc : Msg → W`.
* `MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one`: `crossRP_game_eq_one` instantiated over
  any deterministic MAC `Deploy.Mac.ofDet tag` (such as HMAC), including with `spendNonce = true`.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability Deploy

/-! ### Encoding optional 32-octet nonces -/

/-- Encode an optional 32-octet nonce as a `Deploy.Field`: `none` is empty (0 octets) and `some n`
is `I2OSP(n, 32)` (32 octets). -/
def encodeOptNonce : Option Nonce → Field
  | none => Field.empty
  | some n => ⟨Deploy.i2osp 32 n.val, by simp⟩

/-- `encodeOptNonce` produces at most 32 octets. -/
theorem length_encodeOptNonce_le (n : Option Nonce) : (encodeOptNonce n).val.length ≤ 32 := by
  cases n <;> simp [encodeOptNonce, Field.empty]

/-- `encodeOptNonce` is injective because `none` has length `0`, `some _` has length `32`, and
`2 ^ 256 = 256 ^ 32`. -/
theorem encodeOptNonce_injective : Function.Injective encodeOptNonce := by
  have hpow : (2 : ℕ) ^ 256 = 256 ^ 32 := by
    change (2 : ℕ) ^ (8 * 32) = (2 ^ 8) ^ 32
    rw [pow_mul]
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ =>
      have hl := congrArg (fun f : Field => f.val.length) h
      simp [encodeOptNonce, Field.empty] at hl
  | some a =>
    cases b with
    | none =>
      have hl := congrArg (fun f : Field => f.val.length) h
      simp [encodeOptNonce, Field.empty] at hl
    | some b =>
      have hv : Deploy.i2osp 32 a.val = Deploy.i2osp 32 b.val := congrArg Subtype.val h
      exact congrArg some (Fin.ext (i2osp_inj (a.isLt.trans_eq hpow) (b.isLt.trans_eq hpow) hv))

/-! ### Bounded injective codec from `Msg` to `WireMsg` -/

/-- Bounded, injective octet-string encodings of the carrier types of `Moderation.Msg`. Each
component is capped at `12000` octets so that both `encSpendCtx` (at most `36048` octets) and
`encReceipt` (at most `60054` octets) fit strictly below the two-octet `Field` limit `65536`. -/
structure WireCodec (M R Nf T : Type) where
  /-- Encode a Moderator identifier (e.g. `moderator_url`) as a `Field`. -/
  encMod : M → Field
  /-- Encode a Relying Party origin as a non-empty `Field`. -/
  encOrigin : R → Field
  /-- Encode a presentation nullifier as a `Field`. -/
  encNf : Nf → Field
  /-- Encode an authenticator tag as a `Field`. -/
  encTag : T → Field
  /-- `encMod` is injective. -/
  encMod_injective : Function.Injective encMod
  /-- `encOrigin` is injective. -/
  encOrigin_injective : Function.Injective encOrigin
  /-- `encNf` is injective. -/
  encNf_injective : Function.Injective encNf
  /-- `encTag` is injective. -/
  encTag_injective : Function.Injective encTag
  /-- Every encoded origin is non-empty, separating `some r` from `none` (`Field.empty`). -/
  encOrigin_nonempty : ∀ r, 0 < (encOrigin r).val.length
  /-- Encoded Moderator identifiers are at most `12000` octets. -/
  encMod_len : ∀ m, (encMod m).val.length ≤ 12000
  /-- Encoded origins are at most `12000` octets. -/
  encOrigin_len : ∀ r, (encOrigin r).val.length ≤ 12000
  /-- Encoded nullifiers are at most `12000` octets. -/
  encNf_len : ∀ nf, (encNf nf).val.length ≤ 12000
  /-- Encoded tags are at most `12000` octets. -/
  encTag_len : ∀ t, (encTag t).val.length ≤ 12000

namespace WireCodec

section Encoding

variable {M R Nf T : Type} (c : WireCodec M R Nf T)

/-- Encode an optional origin: `none` maps to `Field.empty`, `some r` maps to `c.encOrigin r`. -/
def encOptOrigin : Option R → Field
  | none => Field.empty
  | some r => c.encOrigin r

/-- `encOptOrigin` produces at most `12000` octets. -/
theorem length_encOptOrigin_le (o : Option R) : (c.encOptOrigin o).val.length ≤ 12000 := by
  cases o with
  | none => simp [encOptOrigin, Field.empty]
  | some r => exact c.encOrigin_len r

/-- `encOptOrigin` is injective because every encoded origin is non-empty. -/
theorem encOptOrigin_injective : Function.Injective c.encOptOrigin := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some r =>
      have hl := congrArg (fun f : Field => f.val.length) h
      have hpos := c.encOrigin_nonempty r
      simp only [encOptOrigin, Field.empty, List.length_nil] at hl
      omega
  | some r =>
    cases b with
    | none =>
      have hl := congrArg (fun f : Field => f.val.length) h
      have hpos := c.encOrigin_nonempty r
      simp only [encOptOrigin, Field.empty, List.length_nil] at hl
      omega
    | some r' => exact congrArg some (c.encOrigin_injective h)

/-- Pack serialized `SpendParams` together with the spend-context tag `ctx` into a single `Field`
for `WireMsg.receipt.spendContext`. (See the module docstring for the gap relative to `{#receipts}`,
where `spend_context` omits plaintext `params` and the Relying Party recovers them via `nonce`.) -/
def encSpendCtx (p : SpendParams M R) (ctx : T) : Field :=
  ⟨Deploy.i2osp 4 (u16ToU32 p.spend).val ++
    (Deploy.i2osp 4 (u16ToU32 p.maxTopUp).val ++
      (lp (c.encMod p.moderator) ++
        (lp (c.encOptOrigin p.origin) ++
          (lp (encodeOptNonce p.nonce) ++ lp (c.encTag ctx))))), by
    have hm := c.encMod_len p.moderator
    have ho := c.length_encOptOrigin_le p.origin
    have hn := length_encodeOptNonce_le p.nonce
    have ht := c.encTag_len ctx
    simp only [List.length_append, length_i2osp, length_lp]
    omega⟩

/-- `encSpendCtx` is always non-empty (at least 16 octets). -/
theorem length_encSpendCtx_pos (p : SpendParams M R) (ctx : T) :
    0 < (c.encSpendCtx p ctx).val.length := by
  simp only [encSpendCtx, List.length_append, length_i2osp, length_lp]
  omega

/-- `encSpendCtx` is at most `36048` octets. -/
theorem length_encSpendCtx_le (p : SpendParams M R) (ctx : T) :
    (c.encSpendCtx p ctx).val.length ≤ 36048 := by
  have hm := c.encMod_len p.moderator
  have ho := c.length_encOptOrigin_le p.origin
  have hn := length_encodeOptNonce_le p.nonce
  have ht := c.encTag_len ctx
  simp only [encSpendCtx, List.length_append, length_i2osp, length_lp]
  omega

/-- `encSpendCtx` uniquely determines both `p` and `ctx`. -/
theorem encSpendCtx_inj {p p' : SpendParams M R} {ctx ctx' : T}
    (h : c.encSpendCtx p ctx = c.encSpendCtx p' ctx') : p = p' ∧ ctx = ctx' := by
  have hv := congrArg Subtype.val h
  dsimp only [encSpendCtx] at hv
  obtain ⟨hs, h₁⟩ := amount_append_inj hv
  obtain ⟨ht, h₂⟩ := amount_append_inj h₁
  obtain ⟨hm, h₃⟩ := lp_append_inj h₂
  obtain ⟨ho, h₄⟩ := lp_append_inj h₃
  obtain ⟨hn, h₅⟩ := lp_append_inj h₄
  have hctx := c.encTag_injective (lp_inj h₅)
  cases p; cases p'
  simp only [SpendParams.mk.injEq]
  exact ⟨⟨c.encMod_injective hm, u16ToU32_injective hs, u16ToU32_injective ht,
    c.encOptOrigin_injective ho, encodeOptNonce_injective hn⟩, hctx⟩

/-- Pack a `Receipt` into a single `Field` for `WireMsg.refund.receipt`. -/
def encReceipt (x : Receipt M R Nf T) : Field :=
  ⟨lp (c.encSpendCtx x.spent.params x.spent.ctx) ++
    (lp (c.encNf x.spent.nf) ++ lp (c.encTag x.tag)), by
    have hsc := c.length_encSpendCtx_le x.spent.params x.spent.ctx
    have hnf := c.encNf_len x.spent.nf
    have ht := c.encTag_len x.tag
    simp only [List.length_append, length_lp]
    omega⟩

/-- `encReceipt` is injective. -/
theorem encReceipt_injective : Function.Injective c.encReceipt := by
  rintro ⟨⟨p, ctx, nf⟩, tag⟩ ⟨⟨p', ctx', nf'⟩, tag'⟩ h
  have hv := congrArg Subtype.val h
  dsimp only [encReceipt] at hv
  obtain ⟨hsc, h₁⟩ := lp_append_inj hv
  obtain ⟨hnf, h₂⟩ := lp_append_inj h₁
  obtain ⟨rfl, rfl⟩ := c.encSpendCtx_inj hsc
  rw [c.encNf_injective hnf, c.encTag_injective (lp_inj h₂)]

/-- Map an abstract protocol message `Msg M R Nf T` to a byte-level `Deploy.WireMsg`. -/
def toWire : Msg M R Nf T → WireMsg
  | .spend p => .spend (u16ToU32 p.spend) (u16ToU32 p.maxTopUp)
      (c.encMod p.moderator) (c.encOptOrigin p.origin) (encodeOptNonce p.nonce)
  | .receipt x => .receipt (c.encSpendCtx x.params x.ctx) (c.encNf x.nf)
  | .refund amount x => .refund (u16ToU32 amount) (c.encReceipt x)

/-- `toWire` preserves the authenticator role of every message. -/
@[simp] theorem toWire_role (v : Msg M R Nf T) : (c.toWire v).role = v.role := by
  cases v <;> rfl

/-- **`toWire` is injective** across all three roles. -/
theorem toWire_injective : Function.Injective c.toWire := by
  intro u v h
  cases u with
  | spend p =>
    cases v with
    | spend p' =>
      simp only [toWire, WireMsg.spend.injEq] at h
      obtain ⟨hs, ht, hm, ho, hn⟩ := h
      cases p; cases p'
      exact congrArg Msg.spend (by
        simp only [SpendParams.mk.injEq]
        exact ⟨c.encMod_injective hm, u16ToU32_injective hs, u16ToU32_injective ht,
          c.encOptOrigin_injective ho, encodeOptNonce_injective hn⟩)
    | receipt _ => cases h
    | refund _ _ => cases h
  | receipt x =>
    cases v with
    | spend _ => cases h
    | receipt x' =>
      simp only [toWire, WireMsg.receipt.injEq] at h
      obtain ⟨hsc, hnf⟩ := h
      rcases x with ⟨p, ctx, nf⟩
      rcases x' with ⟨p', ctx', nf'⟩
      dsimp only at hsc hnf
      obtain ⟨rfl, rfl⟩ := c.encSpendCtx_inj hsc
      rw [c.encNf_injective hnf]
    | refund _ _ => cases h
  | refund a x =>
    cases v with
    | spend _ => cases h
    | receipt _ => cases h
    | refund a' x' =>
      simp only [toWire, WireMsg.refund.injEq] at h
      rw [u16ToU32_injective h.1, c.encReceipt_injective h.2]

/-- Every message produced by `toWire` has 16-bit amounts and (for receipts) a non-empty
`spendContext`. -/
theorem toWire_isU16Nonempty (v : Msg M R Nf T) : (c.toWire v).IsU16Nonempty := by
  cases v with
  | spend p => exact ⟨p.spend.isLt, p.maxTopUp.isLt⟩
  | receipt x => exact c.length_encSpendCtx_pos x.params x.ctx
  | refund a _ => exact a.isLt

/-- Composing `Deploy.draftEnc` with `toWire` is injective. **Fragility warning:** this holds only
because `Moderation` restricts amounts to `U16`, `encSpendCtx` is non-empty, and `draftEnc` uses
two-octet length prefixes (`Deploy.draftEnc_injective_of_u16`). It breaks as soon as amounts reach
`2 ^ 16` (`Deploy.draftEnc_realistic_collision`) or `len(...)` is four octets
(`Deploy.draftEnc4_u16_collision`); prefer `Deploy.taggedEnc` or per-role keys. -/
theorem draftEnc_comp_toWire_injective : Function.Injective (draftEnc ∘ c.toWire) :=
  fun u v h => c.toWire_injective
    (draftEnc_injective_of_u16 (c.toWire_isU16Nonempty u) (c.toWire_isU16Nonempty v) h)

end Encoding

/-! ### Instantiating `Moderation` over `Deploy` authenticators -/

section Instantiations

variable {I K SK VK M R Nf T β : Type} (c : WireCodec M R Nf T)

/-- `Deploy.macTagged` pulled back to `Msg M R Nf T` via `c.toWire`. -/
def macTaggedAuth (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit (Msg M R Nf T) T :=
  (macTagged mac keyGen).comap c.toWire

/-- `Deploy.macPerRole` pulled back to `Msg M R Nf T` via `c.toWire`. -/
def macPerRoleAuth (mac : Mac K OctetString T) (keyGen : ProbComp (I → AuthRole → K)) :
    AuthScheme I (AuthRole → K) Unit (Msg M R Nf T) T :=
  (macPerRole mac keyGen).comap c.toWire

/-- `Deploy.sigTagged` (shared key pair per index) pulled back to `Msg M R Nf T` via `c.toWire`. -/
def sigTaggedAuth (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK)) :
    AuthScheme I (SK × VK) (I → VK) (Msg M R Nf T) T :=
  (sigTagged sig keyGen).comap c.toWire

/-- `Deploy.sigAsym` (separate Relying Party and Moderator key pairs per index) pulled back to
`Msg M R Nf T` via `c.toWire`. -/
def sigAsymAuth (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → AuthIssuer → SK × VK)) :
    AuthScheme I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (Msg M R Nf T) T :=
  (sigAsym sig keyGen).comap c.toWire

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Composing `D.reduction A` with `c.toWire` preserves the `2 * n` query bound. -/
theorem isQueryBounded_wireReduction {P : Type} (D : Deployment I M R)
    {A : Adversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    ((D.reduction A).comap c.toWire pub).IsQueryBounded (2 * n) :=
  Auth.Adversary.isQueryBounded_comap c.toWire (D.isQueryBounded_reduction hA) pub

/-- Composing `D.reduction A` with `c.toWire` and `taggedEnc` preserves the `2 * n` query bound. -/
theorem isQueryBounded_taggedReduction {P : Type} (D : Deployment I M R)
    {A : Adversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (((D.reduction A).comap c.toWire).comap taggedEnc pub).IsQueryBounded (2 * n) :=
  Auth.Adversary.isQueryBounded_comap taggedEnc (c.isQueryBounded_wireReduction D hA) pub

variable [DecidableEq I]

/-- Strong unforgeability of `macTaggedAuth` equals `Mac.sufAdv` on encoded queries. -/
theorem macTaggedAuth_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit (Msg M R Nf T) T β) :
    (c.macTaggedAuth mac keyGen).ufAdv B =
      mac.sufAdv keyGen ((B.comap c.toWire).comap taggedEnc) := by
  rw [macTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, macTagged_ufAdv]

/-- Strong unforgeability of `macPerRoleAuth` equals `Mac.sufAdv` over `I × AuthRole`. -/
theorem macPerRoleAuth_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → AuthRole → K))
    (B : Auth.Adversary I (AuthRole → K) Unit (Msg M R Nf T) T β) :
    (c.macPerRoleAuth mac keyGen).ufAdv B =
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary ((B.comap c.toWire).comap fun x => (x.role, draftEnc x))) := by
  rw [macPerRoleAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, macPerRole_ufAdv_eq_sufAdv]

/-- Strong unforgeability of `sigTaggedAuth` equals `Sig.sufAdv` on encoded queries. -/
theorem sigTaggedAuth_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (B : Auth.Adversary I (SK × VK) (I → VK) (Msg M R Nf T) T β) :
    (c.sigTaggedAuth sig keyGen).ufAdv B =
      sig.sufAdv keyGen ((B.comap c.toWire).comap taggedEnc) := by
  rw [sigTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, sig_suf_ufAdv]

/-- Existential unforgeability of `sigTaggedAuth` equals `Sig.eufAdv` on encoded queries. -/
theorem sigTaggedAuth_eufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (B : Auth.Adversary I (SK × VK) (I → VK) (Msg M R Nf T) T β) :
    (c.sigTaggedAuth sig keyGen).eufAdv B =
      sig.eufAdv keyGen ((B.comap c.toWire).comap taggedEnc) := by
  rw [sigTaggedAuth, AuthScheme.eufAdv_comap _ c.toWire_injective, sig_euf_eufAdv]

/-- Strong unforgeability of `sigAsymAuth` equals `Sig.sufAdv` over `I × AuthIssuer`. -/
theorem sigAsymAuth_ufAdv (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (B : Auth.Adversary I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (Msg M R Nf T) T β) :
    (c.sigAsymAuth sig keyGen).ufAdv B =
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          ((B.comap c.toWire).comap fun x => (AuthIssuer.ofRole x.role, taggedEnc x))) := by
  rw [sigAsymAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, sigAsym_ufAdv_eq_sufAdv]

/-- Tag-exact `S7` over `macTaggedAuth`. -/
theorem S7_macTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K)) (A : Adversary K Unit M R Nf T β) :
    Pr[S7_game D (c.macTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S7_game_le D _ A).trans_eq (c.macTaggedAuth_ufAdv mac keyGen _)

/-- `S9` over `macTaggedAuth`. -/
theorem S9_macTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K)) (A : Adversary K Unit M R Nf T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.macTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S9_game_le D _ A hfix).trans_eq (c.macTaggedAuth_ufAdv mac keyGen _)

/-- `S10` over `macTaggedAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_macTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K)) (A : Adversary K Unit M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.macTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S10_game_le D _ A hz ho).trans_eq (c.macTaggedAuth_ufAdv mac keyGen _)

/-- `S10b` over `macTaggedAuth`. -/
theorem S10b_macTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K)) (A : Adversary K Unit M R Nf T β) :
    Pr[S10b_game D (c.macTaggedAuth mac keyGen) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S10b_game_le D _ A).trans_eq (c.macTaggedAuth_ufAdv mac keyGen _)

/-- Tag-exact `S7` over `macPerRoleAuth`. -/
theorem S7_macPerRole_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → AuthRole → K)) (A : Adversary (AuthRole → K) Unit M R Nf T β) :
    Pr[S7_game D (c.macPerRoleAuth mac keyGen) A] ≤
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S7_game_le D _ A).trans_eq (c.macPerRoleAuth_ufAdv mac keyGen _)

/-- `S9` over `macPerRoleAuth`. -/
theorem S9_macPerRole_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → AuthRole → K)) (A : Adversary (AuthRole → K) Unit M R Nf T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.macPerRoleAuth mac keyGen) A] ≤
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S9_game_le D _ A hfix).trans_eq (c.macPerRoleAuth_ufAdv mac keyGen _)

/-- `S10` over `macPerRoleAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_macPerRole_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → AuthRole → K)) (A : Adversary (AuthRole → K) Unit M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.macPerRoleAuth mac keyGen) A] ≤
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S10_game_le D _ A hz ho).trans_eq (c.macPerRoleAuth_ufAdv mac keyGen _)

/-- `S10b` over `macPerRoleAuth`. -/
theorem S10b_macPerRole_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → AuthRole → K)) (A : Adversary (AuthRole → K) Unit M R Nf T β) :
    Pr[S10b_game D (c.macPerRoleAuth mac keyGen) A] ≤
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S10b_game_le D _ A).trans_eq (c.macPerRoleAuth_ufAdv mac keyGen _)

/-- Tag-exact `S7` over `sigTaggedAuth` (bounded by `Sig.sufAdv`). -/
theorem S7_sigTagged_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → SK × VK)) (A : Adversary (SK × VK) (I → VK) M R Nf T β) :
    Pr[S7_game D (c.sigTaggedAuth sig keyGen) A] ≤
      sig.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S7_game_le D _ A).trans_eq (c.sigTaggedAuth_ufAdv sig keyGen _)

/-- **Payload-level `S7` over `sigTaggedAuth` needs only EUF-CMA (`Sig.eufAdv`).** Contrast with
`malleable_sig_game_eq_one`, which breaks only tag-exact `S7_game`. -/
theorem S7_payload_sigTagged_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → SK × VK)) (A : Adversary (SK × VK) (I → VK) M R Nf T β) :
    Pr[S7_payload_game D (c.sigTaggedAuth sig keyGen) A] ≤
      sig.eufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S7_payload_game_le D _ A).trans_eq (c.sigTaggedAuth_eufAdv sig keyGen _)

/-- `S9` over `sigTaggedAuth`. -/
theorem S9_sigTagged_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → SK × VK)) (A : Adversary (SK × VK) (I → VK) M R Nf T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.sigTaggedAuth sig keyGen) A] ≤
      sig.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S9_game_le D _ A hfix).trans_eq (c.sigTaggedAuth_ufAdv sig keyGen _)

/-- `S10` over `sigTaggedAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_sigTagged_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → SK × VK)) (A : Adversary (SK × VK) (I → VK) M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.sigTaggedAuth sig keyGen) A] ≤
      sig.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S10_game_le D _ A hz ho).trans_eq (c.sigTaggedAuth_ufAdv sig keyGen _)

/-- `S10b` over `sigTaggedAuth`. -/
theorem S10b_sigTagged_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → SK × VK)) (A : Adversary (SK × VK) (I → VK) M R Nf T β) :
    Pr[S10b_game D (c.sigTaggedAuth sig keyGen) A] ≤
      sig.sufAdv keyGen (((D.reduction A).comap c.toWire).comap taggedEnc) :=
  (S10b_game_le D _ A).trans_eq (c.sigTaggedAuth_ufAdv sig keyGen _)

/-- Tag-exact `S7` over `sigAsymAuth`. -/
theorem S7_sigAsym_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary (AuthIssuer → SK × VK) (I → AuthIssuer → VK) M R Nf T β) :
    Pr[S7_game D (c.sigAsymAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          (((D.reduction A).comap c.toWire).comap fun x =>
            (AuthIssuer.ofRole x.role, taggedEnc x))) :=
  (S7_game_le D _ A).trans_eq (c.sigAsymAuth_ufAdv sig keyGen _)

/-- `S9` over `sigAsymAuth`. -/
theorem S9_sigAsym_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary (AuthIssuer → SK × VK) (I → AuthIssuer → VK) M R Nf T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.sigAsymAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          (((D.reduction A).comap c.toWire).comap fun x =>
            (AuthIssuer.ofRole x.role, taggedEnc x))) :=
  (S9_game_le D _ A hfix).trans_eq (c.sigAsymAuth_ufAdv sig keyGen _)

/-- `S10` over `sigAsymAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_sigAsym_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary (AuthIssuer → SK × VK) (I → AuthIssuer → VK) M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.sigAsymAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          (((D.reduction A).comap c.toWire).comap fun x =>
            (AuthIssuer.ofRole x.role, taggedEnc x))) :=
  (S10_game_le D _ A hz ho).trans_eq (c.sigAsymAuth_ufAdv sig keyGen _)

/-- `S10b` over `sigAsymAuth`. -/
theorem S10b_sigAsym_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary (AuthIssuer → SK × VK) (I → AuthIssuer → VK) M R Nf T β) :
    Pr[S10b_game D (c.sigAsymAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          (((D.reduction A).comap c.toWire).comap fun x =>
            (AuthIssuer.ofRole x.role, taggedEnc x))) :=
  (S10b_game_le D _ A).trans_eq (c.sigAsymAuth_ufAdv sig keyGen _)

/-- **Cross-RP replay over any deterministic MAC (such as HMAC).** Because `Mac.ofDet tag` is both
complete and deterministic, `crossRP_game_eq_one` holds over `c.macTaggedAuth (Mac.ofDet tag)`
whenever `FIX_ORIGIN` is off and two distinct Relying Parties share a key, for any setting of
`FIX_SPEND_NONCE` (including `true`, using `Deployment.nextParams`'s per-RP counter nonces; under
`nonce = random(32)` two Relying Parties collide with probability `2 ^ (-256)`). -/
theorem crossRP_macTagged_eq_one (D : Deployment I M R) (tag : K → OctetString → T)
    (keyGen : ProbComp (I → K)) (ho : D.fixes.origin = false) {r₁ r₂ : R}
    (hne : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (nf : Nf) :
    Pr[crossRP_game D (c.macTaggedAuth (Mac.ofDet tag) keyGen) r₁ r₂ spend maxTopUp nf] = 1 :=
  crossRP_game_eq_one
    ((((Mac.complete_ofDet tag).auth keyGen).comap taggedEnc).comap c.toWire)
    ho (fun _ => ((Mac.deterministic_ofDet tag keyGen).comap taggedEnc).comap c.toWire)
    hne hkey spend maxTopUp nf

end Instantiations

/-! ### Single-key `cslib-frontier` reductions over `Fin N` -/

section SingleKey

variable {K SK VK M R Nf T β : Type} [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T] [Inhabited T] (c : WireCodec M R Nf T)

/-- `macTaggedAuth` with `N` i.i.d. keys reduces to single-key `vqForgeExperiment` (loss `N`). -/
theorem ufAdv_macTaggedAuth_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (B : Auth.Adversary (Fin N) K Unit (Msg M R Nf T) T β) :
    (c.macTaggedAuth mac (OracleComp.replicateFin N keyGen)).ufAdv B ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify)
        (mac.toVqForger keyGen N ((B.comap c.toWire).comap taggedEnc))] := by
  rw [macTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact macTagged_ufAdv_le_vqForge mac keyGen N (B.comap c.toWire)

/-- `macPerRoleAuth` with `3 * N` i.i.d. keys reduces to single-key `vqForgeExperiment`
(loss `3 * N`). -/
theorem ufAdv_macPerRoleAuth_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K) (N : ℕ)
    (B : Auth.Adversary (Fin N) (AuthRole → K) Unit (Msg M R Nf T) T β) :
    (c.macPerRoleAuth mac (iidPerRoleKeyGen N keyGen)).ufAdv B ≤
      ((3 * N : ℕ) : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify) (macPerRoleVqForger mac keyGen N (B.comap c.toWire))] := by
  rw [macPerRoleAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact macPerRole_ufAdv_le_vqForge mac keyGen N (B.comap c.toWire)

/-- `sigTaggedAuth` with `N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `N`). -/
theorem ufAdv_sigTaggedAuth_le_sufCma (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (B : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) (Msg M R Nf T) T β) :
    (c.sigTaggedAuth sig (OracleComp.replicateFin N keyGen)).ufAdv B ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sig.toSufForger keyGen N ((B.comap c.toWire).comap taggedEnc))] := by
  rw [sigTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact sigTagged_ufAdv_le_sufCma sig keyGen N (B.comap c.toWire)

/-- `sigAsymAuth` with `2 * N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `2 * N`). -/
theorem ufAdv_sigAsymAuth_le_sufCma (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (B : Auth.Adversary (Fin N) (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK)
      (Msg M R Nf T) T β) :
    (c.sigAsymAuth sig (iidPerIssuerKeyGen N keyGen)).ufAdv B ≤
      ((2 * N : ℕ) : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sigAsymSufForger sig keyGen N (B.comap c.toWire))] := by
  rw [sigAsymAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact sigAsym_ufAdv_le_sufCma sig keyGen N (B.comap c.toWire)

/-- Query bound (`2 * n`) for the single-key `macTaggedAuth` reduction of a protocol adversary. -/
theorem isQueryBounded_macTaggedVqForger (mac : Mac K OctetString T) (keyGen : ProbComp K)
    {N : ℕ} (D : Deployment (Fin N) M R) {A : Adversary K Unit M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pk : Unit) :
    (mac.toVqForger keyGen N (((D.reduction A).comap c.toWire).comap taggedEnc)
      pk).IsQueryBounded (2 * n) :=
  mac.isQueryBounded_toVqForger keyGen N (c.isQueryBounded_taggedReduction D hA) pk

/-- Query bound (`3 * (2 * n)`) for the single-key `macPerRoleAuth` reduction of a protocol
adversary. -/
theorem isQueryBounded_macPerRoleVqForger (mac : Mac K OctetString T) (keyGen : ProbComp K)
    {N : ℕ} (D : Deployment (Fin N) M R) {A : Adversary (AuthRole → K) Unit M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pk : Unit) :
    (macPerRoleVqForger mac keyGen N ((D.reduction A).comap c.toWire)
      pk).IsQueryBounded (3 * (2 * n)) :=
  Deploy.isQueryBounded_macPerRoleVqForger mac keyGen N (c.isQueryBounded_wireReduction D hA) pk

/-- Query bound (`2 * n`) for the single-key `sigTaggedAuth` reduction of a protocol adversary. -/
theorem isQueryBounded_sigTaggedSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) {N : ℕ} (D : Deployment (Fin N) M R)
    {A : Adversary (SK × VK) (Fin N → VK) M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (vk : VK) :
    (sig.toSufForger keyGen N (((D.reduction A).comap c.toWire).comap taggedEnc)
      vk).IsQueryBounded (2 * n) :=
  sig.isQueryBounded_toSufForger keyGen N (c.isQueryBounded_taggedReduction D hA) vk

/-- Query bound (`2 * (2 * n)`) for the single-key `sigAsymAuth` reduction of a protocol
adversary. -/
theorem isQueryBounded_sigAsymSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) {N : ℕ} (D : Deployment (Fin N) M R)
    {A : Adversary (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK) M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (vk : VK) :
    (sigAsymSufForger sig keyGen N ((D.reduction A).comap c.toWire)
      vk).IsQueryBounded (2 * (2 * n)) :=
  Deploy.isQueryBounded_sigAsymSufForger sig keyGen N (c.isQueryBounded_wireReduction D hA) vk

/-- End-to-end `S10` bound over `macTaggedAuth` with `N` i.i.d. keys (loss `N` to single-key
`vqForgeExperiment`). -/
theorem S10_macTagged_le_vqForge {N : ℕ} (D : Deployment (Fin N) M R)
    (mac : Mac K OctetString T) (keyGen : ProbComp K) (A : Adversary K Unit M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.macTaggedAuth mac (OracleComp.replicateFin N keyGen)) A] ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify)
        (mac.toVqForger keyGen N (((D.reduction A).comap c.toWire).comap taggedEnc))] :=
  (S10_game_le D _ A hz ho).trans (c.ufAdv_macTaggedAuth_le_vqForge mac keyGen N _)

/-- End-to-end `S10` bound over `sigAsymAuth` with `2 * N` i.i.d. key pairs (loss `2 * N` to
single-key `Signature.Scheme.sufCmaExperiment`). -/
theorem S10_sigAsym_le_sufCma {N : ℕ} (D : Deployment (Fin N) M R)
    (sig : Sig SK VK OctetString T) (keyGen : ProbComp (SK × VK))
    (A : Adversary (AuthIssuer → SK × VK) (Fin N → AuthIssuer → VK) M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.sigAsymAuth sig (iidPerIssuerKeyGen N keyGen)) A] ≤
      ((2 * N : ℕ) : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sigAsymSufForger sig keyGen N ((D.reduction A).comap c.toWire))] :=
  (S10_game_le D _ A hz ho).trans (c.ufAdv_sigAsymAuth_le_sufCma sig keyGen N _)

end SingleKey

/-! ### Additional `Deploy` instantiations (`asciiTagged`, `sigPerRole`, `lookupGen`) -/

section ExtraInstantiations

variable {I K SK VK M R Nf T β : Type} (c : WireCodec M R Nf T)

/-- `Deploy.macAsciiTagged` (ASCII-labeled `draftEnc`) pulled back to `Msg` via `c.toWire`. -/
def macAsciiTaggedAuth (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit (Msg M R Nf T) T :=
  (macAsciiTagged mac keyGen).comap c.toWire

/-- `Deploy.sigAsciiTagged` (ASCII-labeled `draftEnc`) pulled back to `Msg` via `c.toWire`. -/
def sigAsciiTaggedAuth (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK)) :
    AuthScheme I (SK × VK) (I → VK) (Msg M R Nf T) T :=
  (sigAsciiTagged sig keyGen).comap c.toWire

/-- `Deploy.sigPerRole` (one key pair per `AuthRole` over untagged `draftEnc`) pulled back to `Msg`
via `c.toWire`. -/
def sigPerRoleAuth (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → AuthRole → SK × VK)) :
    AuthScheme I (AuthRole → SK × VK) (I → AuthRole → VK) (Msg M R Nf T) T :=
  (sigPerRole sig keyGen).comap c.toWire

/-- `Deploy.lookupGen` (arbitrary, possibly randomized handle generator over `WireMsg`) pulled back
to `Msg` via `c.toWire`. -/
def lookupGenAuth [DecidableEq I] [DecidableEq T] (gen : List T → ProbComp T) :
    AuthScheme I Unit Unit (Msg M R Nf T) T :=
  (lookupGen I WireMsg gen).comap c.toWire

variable [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

omit [DecidableEq I] in
/-- Composing `D.reduction A` with `c.toWire` and `asciiTaggedEnc` preserves the `2 * n` query
bound. -/
theorem isQueryBounded_asciiTaggedReduction {P : Type} (D : Deployment I M R)
    {A : Adversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (((D.reduction A).comap c.toWire).comap asciiTaggedEnc pub).IsQueryBounded (2 * n) :=
  Auth.Adversary.isQueryBounded_comap asciiTaggedEnc (c.isQueryBounded_wireReduction D hA) pub

/-- Strong unforgeability of `macAsciiTaggedAuth` equals `Mac.sufAdv` on ASCII-labeled queries. -/
theorem macAsciiTaggedAuth_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (B : Auth.Adversary I K Unit (Msg M R Nf T) T β) :
    (c.macAsciiTaggedAuth mac keyGen).ufAdv B =
      mac.sufAdv keyGen ((B.comap c.toWire).comap asciiTaggedEnc) := by
  rw [macAsciiTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, macAsciiTagged_ufAdv]

/-- Strong unforgeability of `sigAsciiTaggedAuth` equals `Sig.sufAdv` on ASCII-labeled queries. -/
theorem sigAsciiTaggedAuth_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (B : Auth.Adversary I (SK × VK) (I → VK) (Msg M R Nf T) T β) :
    (c.sigAsciiTaggedAuth sig keyGen).ufAdv B =
      sig.sufAdv keyGen ((B.comap c.toWire).comap asciiTaggedEnc) := by
  rw [sigAsciiTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, sigAsciiTagged_ufAdv]

/-- Strong unforgeability of `sigPerRoleAuth` equals `Sig.sufAdv` over `I × AuthRole`. -/
theorem sigPerRoleAuth_ufAdv (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (B : Auth.Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) (Msg M R Nf T) T β) :
    (c.sigPerRoleAuth sig keyGen).ufAdv B =
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary
          ((B.comap c.toWire).comap fun x => (x.role, draftEnc x))) := by
  rw [sigPerRoleAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, sigPerRole_ufAdv_eq_sufAdv]

/-- Tag-exact `S7` over `sigPerRoleAuth`. -/
theorem S7_sigPerRole_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary (AuthRole → SK × VK) (I → AuthRole → VK) M R Nf T β) :
    Pr[S7_game D (c.sigPerRoleAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S7_game_le D _ A).trans_eq (c.sigPerRoleAuth_ufAdv sig keyGen _)

/-- `S9` over `sigPerRoleAuth`. -/
theorem S9_sigPerRole_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary (AuthRole → SK × VK) (I → AuthRole → VK) M R Nf T β)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (c.sigPerRoleAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S9_game_le D _ A hfix).trans_eq (c.sigPerRoleAuth_ufAdv sig keyGen _)

/-- `S10` over `sigPerRoleAuth` (under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). -/
theorem S10_sigPerRole_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary (AuthRole → SK × VK) (I → AuthRole → VK) M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.sigPerRoleAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S10_game_le D _ A hz ho).trans_eq (c.sigPerRoleAuth_ufAdv sig keyGen _)

/-- `S10b` over `sigPerRoleAuth`. -/
theorem S10b_sigPerRole_le (D : Deployment I M R) (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary (AuthRole → SK × VK) (I → AuthRole → VK) M R Nf T β) :
    Pr[S10b_game D (c.sigPerRoleAuth sig keyGen) A] ≤
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary
          (((D.reduction A).comap c.toWire).comap fun x => (x.role, draftEnc x))) :=
  (S10b_game_le D _ A).trans_eq (c.sigPerRoleAuth_ufAdv sig keyGen _)

/-- `lookupGenAuth` has zero strong unforgeability advantage for every handle generator `gen`. -/
theorem lookupGenAuth_ufAdv (gen : List T → ProbComp T)
    (B : Auth.Adversary I Unit Unit (Msg M R Nf T) T β) :
    (c.lookupGenAuth (I := I) gen).ufAdv B = 0 := by
  rw [lookupGenAuth, AuthScheme.ufAdv_comap _ c.toWire_injective, lookupGen_ufAdv]

/-- `lookupGenAuth` has zero tag-collision advantage against any `q`-query adversary whenever `gen`
avoids previously issued handles on logs of length `< q`. Because `WireCodec.encTag` embeds `T`
injectively into the finite type `Deploy.Field`, `T` is necessarily finite, so the `used.length < q`
guard (with `q ≤ |T|`) is required for non-vacuity; see `exampleCodec_lookupGen_collAdv` for a
concrete `Octets 32` witness with `q ≤ 2 ^ 256`. -/
theorem lookupGenAuth_collAdv (gen : List T → ProbComp T) {q : ℕ}
    (hgen : ∀ used, used.length < q → ∀ u ∈ (ProbComp.eval (gen used)).support, u ∉ used)
    (B : Auth.Adversary I Unit Unit (Msg M R Nf T) T β)
    (hB : ∀ pub, (B pub).IsQueryBounded q) :
    (c.lookupGenAuth (I := I) gen).collAdv B = 0 := by
  rw [lookupGenAuth, AuthScheme.collAdv_comap _ c.toWire_injective]
  exact lookupGen_collAdv gen hgen (B.comap c.toWire)
    (Auth.Adversary.isQueryBounded_comap c.toWire hB)

/-- The tag-exact `S7` violation game has probability zero over `lookupGenAuth`. -/
theorem S7_lookupGen_eq_zero (D : Deployment I M R) (gen : List T → ProbComp T)
    (A : Adversary Unit Unit M R Nf T β) :
    Pr[S7_game D (c.lookupGenAuth gen) A] = 0 :=
  le_antisymm ((S7_game_le D _ A).trans_eq (c.lookupGenAuth_ufAdv gen _)) ENNReal.toReal_nonneg

/-- The `S10` violation game has probability zero over `lookupGenAuth` under `FIX_ZERO_DEFAULT` and
`FIX_ONE_UPDATE`. -/
theorem S10_lookupGen_eq_zero (D : Deployment I M R) (gen : List T → ProbComp T)
    (A : Adversary Unit Unit M R Nf T β)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (c.lookupGenAuth gen) A] = 0 :=
  le_antisymm ((S10_game_le D _ A hz ho).trans_eq (c.lookupGenAuth_ufAdv gen _))
    ENNReal.toReal_nonneg

/-- The global `(ctx, nf)`-keyed `S8` violation game has probability zero over `lookupGenAuth`
against any `n`-query protocol adversary whenever `gen` avoids previously issued handles on logs of
length `< 2 * n` (`D.reduction A` makes at most `2 * n` authenticator queries). See
`exampleCodec_S8_global_ctx_lookupGen_eq_zero` for a concrete `Octets 32` witness with
`2 * n ≤ 2 ^ 256`. -/
theorem S8_global_ctx_lookupGen_eq_zero (D : Deployment I M R) (gen : List T → ProbComp T)
    {n : ℕ}
    (hgen : ∀ used, used.length < 2 * n → ∀ u ∈ (ProbComp.eval (gen used)).support, u ∉ used)
    (A : Adversary Unit Unit M R Nf T β) (hA : ∀ pub, (A pub).IsQueryBounded n)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S8_global_ctx_game D (c.lookupGenAuth gen) A] = 0 :=
  le_antisymm ((S8_global_ctx_game_le D _ A hn hfix).trans_eq
    (c.lookupGenAuth_collAdv gen hgen (D.reduction A) (D.isQueryBounded_reduction hA)))
    ENNReal.toReal_nonneg

end ExtraInstantiations

section ExtraSingleKey

variable {K SK VK M R Nf T β : Type} [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T] [Inhabited T] (c : WireCodec M R Nf T)

/-- `macAsciiTaggedAuth` with `N` i.i.d. keys reduces to single-key `vqForgeExperiment`
(loss `N`). -/
theorem ufAdv_macAsciiTaggedAuth_le_vqForge (mac : Mac K OctetString T) (keyGen : ProbComp K)
    (N : ℕ) (B : Auth.Adversary (Fin N) K Unit (Msg M R Nf T) T β) :
    (c.macAsciiTaggedAuth mac (OracleComp.replicateFin N keyGen)).ufAdv B ≤
      (N : ℝ) * Pr[vqForgeExperiment (((), ·) <$> keyGen) (Signer.ofSign mac.tag)
        (fun () => mac.verify)
        (mac.toVqForger keyGen N ((B.comap c.toWire).comap asciiTaggedEnc))] := by
  rw [macAsciiTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact macAsciiTagged_ufAdv_le_vqForge mac keyGen N (B.comap c.toWire)

/-- `sigAsciiTaggedAuth` with `N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `N`). -/
theorem ufAdv_sigAsciiTaggedAuth_le_sufCma (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (B : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) (Msg M R Nf T) T β) :
    (c.sigAsciiTaggedAuth sig (OracleComp.replicateFin N keyGen)).ufAdv B ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sig.toSufForger keyGen N ((B.comap c.toWire).comap asciiTaggedEnc))] := by
  rw [sigAsciiTaggedAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact sigAsciiTagged_ufAdv_le_sufCma sig keyGen N (B.comap c.toWire)

/-- `sigPerRoleAuth` with `3 * N` i.i.d. key pairs reduces to single-key `sufCmaExperiment`
(loss `3 * N`). -/
theorem ufAdv_sigPerRoleAuth_le_sufCma (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (B : Auth.Adversary (Fin N) (AuthRole → SK × VK) (Fin N → AuthRole → VK)
      (Msg M R Nf T) T β) :
    (c.sigPerRoleAuth sig (iidPerRoleKeyGen N keyGen)).ufAdv B ≤
      ((3 * N : ℕ) : ℝ) * Pr[(sig.toScheme keyGen).sufCmaExperiment
        (sigPerRoleSufForger sig keyGen N (B.comap c.toWire))] := by
  rw [sigPerRoleAuth, AuthScheme.ufAdv_comap _ c.toWire_injective]
  exact sigPerRole_ufAdv_le_sufCma sig keyGen N (B.comap c.toWire)

/-- Query bound (`2 * n`) for the single-key `macAsciiTaggedAuth` reduction of a protocol
adversary. -/
theorem isQueryBounded_macAsciiTaggedVqForger (mac : Mac K OctetString T) (keyGen : ProbComp K)
    {N : ℕ} (D : Deployment (Fin N) M R) {A : Adversary K Unit M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pk : Unit) :
    (mac.toVqForger keyGen N (((D.reduction A).comap c.toWire).comap asciiTaggedEnc)
      pk).IsQueryBounded (2 * n) :=
  mac.isQueryBounded_toVqForger keyGen N (c.isQueryBounded_asciiTaggedReduction D hA) pk

/-- Query bound (`2 * n`) for the single-key `sigAsciiTaggedAuth` reduction of a protocol
adversary. -/
theorem isQueryBounded_sigAsciiTaggedSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) {N : ℕ} (D : Deployment (Fin N) M R)
    {A : Adversary (SK × VK) (Fin N → VK) M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (vk : VK) :
    (sig.toSufForger keyGen N (((D.reduction A).comap c.toWire).comap asciiTaggedEnc)
      vk).IsQueryBounded (2 * n) :=
  sig.isQueryBounded_toSufForger keyGen N (c.isQueryBounded_asciiTaggedReduction D hA) vk

/-- Query bound (`3 * (2 * n)`) for the single-key `sigPerRoleAuth` reduction of a protocol
adversary. -/
theorem isQueryBounded_sigPerRoleSufForger (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (SK × VK)) {N : ℕ} (D : Deployment (Fin N) M R)
    {A : Adversary (AuthRole → SK × VK) (Fin N → AuthRole → VK) M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (vk : VK) :
    (sigPerRoleSufForger sig keyGen N ((D.reduction A).comap c.toWire)
      vk).IsQueryBounded (3 * (2 * n)) :=
  Deploy.isQueryBounded_sigPerRoleSufForger sig keyGen N (c.isQueryBounded_wireReduction D hA) vk

end ExtraSingleKey

/-! ### Opaque-receipt bridge (omitting plaintext `SpendParams` from receipts and refunds) -/

section Opaque

variable {M R Nf T : Type} (c : WireCodec M R Nf T)

/-- Pack a `Receipt` without its plaintext `SpendParams`, keeping only `(ctx, nf, tag)` as
`lp ctx || lp nf || lp tag` (at most `36006` octets). Note: unlike `{#receipts}`, which writes
`input || HMAC(k, input)` without a length prefix on the trailing tag, this applies a 2-octet `lp`
prefix to the trailing `tag` as well. -/
def encOpaqueReceipt (x : Receipt M R Nf T) : Field :=
  ⟨lp (c.encTag x.spent.ctx) ++ (lp (c.encNf x.spent.nf) ++ lp (c.encTag x.tag)), by
    have hctx := c.encTag_len x.spent.ctx
    have hnf := c.encNf_len x.spent.nf
    have ht := c.encTag_len x.tag
    simp only [List.length_append, length_lp]
    omega⟩

/-- `encOpaqueReceipt` uniquely determines `ctx`, `nf`, and `tag` (everything except `params`). -/
theorem encOpaqueReceipt_inj {x x' : Receipt M R Nf T}
    (h : c.encOpaqueReceipt x = c.encOpaqueReceipt x') :
    x.spent.ctx = x'.spent.ctx ∧ x.spent.nf = x'.spent.nf ∧ x.tag = x'.tag := by
  have hv := congrArg Subtype.val h
  dsimp only [encOpaqueReceipt] at hv
  obtain ⟨hctx, h₁⟩ := lp_append_inj hv
  obtain ⟨hnf, h₂⟩ := lp_append_inj h₁
  exact ⟨c.encTag_injective hctx, c.encNf_injective hnf, c.encTag_injective (lp_inj h₂)⟩

/-- **Opaque-receipt wire encoding** modeling `{#receipts}` and `{#refund-context}`: `.spend`
encodes the full `SpendParams`, whereas `.receipt` authenticates only `(ctx, nf)` and `.refund`
authenticates only `(amount, ctx, nf, tag)`, omitting plaintext `SpendParams` (and even the
plaintext `nonce`). Framing note: `encOpaqueReceipt` includes a 2-octet `lp` prefix on the trailing
`tag`, whereas `{#receipts}` appends `HMAC(k, input)` unprefixed. Unlike `toWire`, `toOpaqueWire` is
*not* injective when `SpendParams` has at least two elements (so an arbitrary `Auth.Adversary` wins
with probability `1` via `AuthScheme.rebindAdv_comap_eq_one`); `opaque_ufAdv_le` recovers full
`Msg` unforgeability specifically for protocol reductions `D.reduction A` under `FIX_SPEND_NONCE`,
up to an extra undischarged known-key `base.collAdv` term. -/
def toOpaqueWire : Msg M R Nf T → WireMsg
  | .spend p => .spend (u16ToU32 p.spend) (u16ToU32 p.maxTopUp)
      (c.encMod p.moderator) (c.encOptOrigin p.origin) (encodeOptNonce p.nonce)
  | .receipt x => .receipt (c.encTag x.ctx) (c.encNf x.nf)
  | .refund amount x => .refund (u16ToU32 amount) (c.encOpaqueReceipt x)

/-- `toOpaqueWire` preserves the authenticator role of every message. -/
@[simp] theorem toOpaqueWire_role (v : Msg M R Nf T) : (c.toOpaqueWire v).role = v.role := by
  cases v <;> rfl

/-- `toOpaqueWire` is injective on `.spend` messages. -/
theorem toOpaqueWire_spend_inj {p p' : SpendParams M R}
    (h : c.toOpaqueWire (.spend p) = c.toOpaqueWire (.spend p')) : p = p' :=
  Msg.spend.inj (c.toWire_injective h)

/-- Composing `D.reduction A` with `c.toOpaqueWire` preserves the `2 * n` query bound. -/
theorem isQueryBounded_opaqueReduction {I K P β : Type}
    [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]
    (D : Deployment I M R) {A : Adversary K P M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    ((D.reduction A).comap c.toOpaqueWire pub).IsQueryBounded (2 * n) :=
  Auth.Adversary.isQueryBounded_comap c.toOpaqueWire (D.isQueryBounded_reduction hA) pub

/-- Composing `D.reduction A` with `c.toOpaqueWire` and `asciiTaggedEnc` preserves the `2 * n` query
bound. -/
theorem isQueryBounded_opaqueAsciiTaggedReduction {I K P β : Type}
    [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]
    (D : Deployment I M R) {A : Adversary K P M R Nf T β} {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (((D.reduction A).comap c.toOpaqueWire).comap asciiTaggedEnc pub).IsQueryBounded (2 * n) :=
  Auth.Adversary.isQueryBounded_comap asciiTaggedEnc (c.isQueryBounded_opaqueReduction D hA) pub

private theorem collided_map_verified {I K V W T : Type}
    [DecidableEq I] [DecidableEq V] [DecidableEq W] [DecidableEq T]
    (enc : V → W) (a : Auth.State I K V T) (x : Issued I V T) (ok : Bool) :
    ((a.verified x ok).map enc).collided = (a.map enc).collided := by
  simp [Auth.State.collided, Auth.State.map]

private theorem collided_map_of_issued {I K V W T : Type}
    [DecidableEq I] [DecidableEq W] [DecidableEq T]
    {enc : V → W} {a : Auth.State I K V T} {x : Issued I V T}
    (h : ((a.issued x).map enc).collided = false) : (a.map enc).collided = false := by
  rw [Auth.State.map_issued] at h
  exact Auth.State.collided_of_collided_issued_eq_false h

private theorem forged_verified_eq_false_of_mem {I K V T : Type}
    [DecidableEq I] [DecidableEq V] [DecidableEq T]
    {a : Auth.State I K V T} {x : Issued I V T} (hf : a.forged = false)
    (hm : x.key ∉ a.corrupted → x ∈ a.log) : (a.verified x true).forged = false := by
  rw [Auth.State.verified_of_not_fresh (fun hfr => hfr.2 (hm hfr.1)) true]
  exact hf

private theorem params_eq_of_logged_challenges {I K : Type} [DecidableEq I] [DecidableEq T]
    {D : Deployment I M R} {s : State M R Nf T} {a : AState I K M R Nf T}
    (hcl : ChallengeLogged D s a) (hcol : (a.map c.toOpaqueWire).collided = false)
    {ch₁ ch₂ : Challenge M R T} (h₁ : ch₁ ∈ s.challenges) (h₂ : ch₂ ∈ s.challenges)
    (hctx : ch₁.ctx = ch₂.ctx) : ch₁.params = ch₂.params := by
  have hm₁ : (⟨D.keyOf ch₁.rp, .spend ch₁.params, ch₁.ctx⟩ :
      Issued I (Msg M R Nf T) T).map c.toOpaqueWire ∈ (a.map c.toOpaqueWire).log :=
    List.mem_map_of_mem (hcl ch₁ h₁)
  have hm₂ : (⟨D.keyOf ch₂.rp, .spend ch₂.params, ch₂.ctx⟩ :
      Issued I (Msg M R Nf T) T).map c.toOpaqueWire ∈ (a.map c.toOpaqueWire).log :=
    List.mem_map_of_mem (hcl ch₂ h₂)
  have hval :=
    (Auth.State.eq_of_collided_eq_false hcol hm₁ hm₂ (by simpa [Issued.map] using hctx)).2
  exact c.toOpaqueWire_spend_inj hval

variable {I K P β : Type} [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T]

/-- **Opaque-receipt unforgeability reduction (for protocol reductions `D.reduction A`).** Under
`FIX_SPEND_NONCE`, running `Moderation` over `base.comap c.toOpaqueWire` (where receipts and refunds
omit plaintext `SpendParams`) yields a strong forgery on the full `Msg` only if `base` suffers
either a strong forgery or a tag collision on the encoded issuance log: every accepted receipt or
refund carries a `ctx` traced on both sides to a logged `.spend` challenge, so collision freedom of
`base` forces the omitted `SpendParams` to match.

**Scope caveats:** This applies only to `D.reduction A`, not to an arbitrary `Auth.Adversary` (see
`toOpaqueWire`). Moreover, `base.collAdv` is an **undischarged, known-key** collision-resistance
assumption (it includes corrupted-key `issue` / `forge` queries after `corrupt` reveals `K`, is not
implied by PRF security or SUF-CMA, and is trivially broken on CBC-MAC, CMAC, or GMAC once any
single key is corrupted; see `AuthScheme.collAdv`), although this proof itself only compares
`.spend` challenges issued under the same currently uncorrupted key index. -/
theorem opaque_ufAdv_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true) :
    (base.comap c.toOpaqueWire).ufAdv (D.reduction A) ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) := by
  have hinv_all : ∀ z ∈ (Auth.law (base.comap c.toOpaqueWire) (D.reduction A)).support,
      Inv D z.1.2 z.2 ∧ ChallengeLogged D z.1.2 z.2 ∧
        (z.2.forgedUnder c.toOpaqueWire = false →
          (z.2.map c.toOpaqueWire).collided = false → z.2.forged = false) := by
    refine law_invariant (fun s a => Inv D s a ∧ ChallengeLogged D s a ∧
        (a.forgedUnder c.toOpaqueWire = false →
          (a.map c.toOpaqueWire).collided = false → a.forged = false))
      (fun keys => ⟨Inv.init D keys, ChallengeLogged.init D keys, fun _ _ => rfl⟩)
      (fun q s a ⟨hinv, hcl, hok⟩ resp s' a' hstep => ?_) A
    refine ⟨hinv.step hstep, hcl.step hstep, ?_⟩
    cases q with
    | challenge =>
      obtain ⟨_, -, -, rfl, rfl⟩ := step_challenge hstep
      intro hfu hcol
      exact hok hfu (collided_map_of_issued hcol)
    | present o p ctx nf imm =>
      rcases step_present hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, -, rt, -, -, rfl, rfl⟩
      · exact hok
      · intro hfu' hcol'
        rw [Auth.State.forgedUnder_issued] at hfu'
        have hcol : (a.map c.toOpaqueWire).collided = false := by
          have h₁ := collided_map_of_issued hcol'
          rwa [collided_map_verified] at h₁
        obtain ⟨hfu, hmem⟩ := Auth.State.of_forgedUnder_verified_eq_false hfu'
        have hf := hok hfu hcol
        rw [Auth.State.forged_issued]
        refine forged_verified_eq_false_of_mem hf fun hk => ?_
        obtain ⟨⟨yk, yv, yt⟩, hy, hyk, hyv, hyt⟩ := hmem hk
        dsimp only at hyk hyv hyt
        cases yv with
        | spend p' =>
          have hp : p' = p := c.toOpaqueWire_spend_inj hyv
          subst hyk; subst hp; subst hyt; exact hy
        | receipt _ => cases hyv
        | refund _ _ => cases hyv
    | deliver r x =>
      rcases step_deliver hstep with ⟨-, rfl, rfl, -⟩ | ⟨hc, -, -, rfl, rfl⟩
      · exact hok
      · intro hfu' hcol'
        rw [collided_map_verified] at hcol'
        obtain ⟨hfu, hmem⟩ := Auth.State.of_forgedUnder_verified_eq_false hfu'
        have hf := hok hfu hcol'
        refine forged_verified_eq_false_of_mem hf fun hk => ?_
        obtain ⟨⟨yk, yv, yt⟩, hy, hyk, hyv, hyt⟩ := hmem hk
        dsimp only at hyk hyv hyt
        cases yv with
        | spend _ => cases hyv
        | receipt sp' =>
          simp only [toOpaqueWire, WireMsg.receipt.injEq] at hyv
          have hctx : sp'.ctx = x.spent.ctx := c.encTag_injective hyv.1
          have hnf : sp'.nf = x.spent.nf := c.encNf_injective hyv.2
          obtain ⟨pr, hpr, hprk, hprr⟩ :=
            hinv.log_receipt ⟨yk, .receipt sp', yt⟩ hy (by simpa [hyk] using hk) sp' rfl
          dsimp only at hprk hprr
          obtain ⟨ch', hch', -, hch'p, hch'ctx⟩ :=
            hinv.presented_auth hf pr hpr (by rw [hprk, hyk]; exact hk)
          obtain ⟨ch, hch, -, hchp, hchctx⟩ := (hc.2 hn).1
          have hpeq : ch'.params = ch.params :=
            c.params_eq_of_logged_challenges hcl hcol' hch' hch
              (by rw [hch'ctx, hprr, hchctx, hctx])
          have hspp : sp'.params = x.spent.params := by
            rw [hprr] at hch'p
            exact hch'p.symm.trans (hpeq.trans hchp)
          have hsp : sp' = x.spent := by
            cases sp'; cases hx : x.spent
            simp only [hx] at hspp hctx hnf
            simp [hspp, hctx, hnf]
          subst hyk; subst hsp; subst hyt; exact hy
        | refund _ _ => cases hyv
    | authorize =>
      rcases step_authorize hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩
      · exact hok
      · intro hfu hcol
        exact hok hfu (collided_map_of_issued hcol)
    | finalize x refund =>
      rcases step_finalize hstep with ⟨-, rfl, rfl, -⟩ | ⟨_, -, -, -, rfl⟩ |
        ⟨pr, amt, t, hpr, -, -, -, -, rfl⟩
      · exact hok
      · exact hok
      · intro hfu' hcol'
        rw [collided_map_verified] at hcol'
        obtain ⟨hfu, hmem⟩ := Auth.State.of_forgedUnder_verified_eq_false hfu'
        have hf := hok hfu hcol'
        obtain ⟨hprmem, hprrec⟩ := State.of_presentationOf_eq_some hpr
        refine forged_verified_eq_false_of_mem hf fun hk => ?_
        obtain ⟨⟨yk, yv, yt⟩, hy, hyk, hyv, hyt⟩ := hmem hk
        dsimp only at hyk hyv hyt
        cases yv with
        | spend _ => cases hyv
        | receipt _ => cases hyv
        | refund amt' x' =>
          simp only [toOpaqueWire, WireMsg.refund.injEq] at hyv
          have hamt : amt' = amt := u16ToU32_injective hyv.1
          obtain ⟨hctx, hnf, htag⟩ := c.encOpaqueReceipt_inj hyv.2
          obtain ⟨g, hg, -, hgr, -, -⟩ :=
            hinv.log_refund ⟨yk, .refund amt' x', yt⟩ hy (by simpa [hyk] using hk) amt' x' rfl
          obtain ⟨ch', hch', -, hch'p, hch'ctx⟩ :=
            hinv.session_issued hn _ (hinv.session_of_mem_grants hg)
          dsimp only at hch'p hch'ctx
          obtain ⟨ch, hch, -, hchp, hchctx⟩ := hinv.presented_auth hf pr hprmem hk
          have hpeq : ch'.params = ch.params :=
            c.params_eq_of_logged_challenges hcl hcol' hch' hch
              (by rw [hch'ctx, hgr, hchctx, hprrec, hctx])
          have hxp : x'.spent.params = x.spent.params := by
            rw [hgr] at hch'p
            rw [hprrec] at hchp
            exact hch'p.symm.trans (hpeq.trans hchp)
          have hxeq : x' = x := by
            rcases x' with ⟨⟨p₁, c₁, n₁⟩, t₁⟩
            rcases x with ⟨⟨p₂, c₂, n₂⟩, t₂⟩
            dsimp only at hxp hctx hnf htag
            simp [hxp, hctx, hnf, htag]
          subst hyk; subst hamt; subst hxeq; subst hyt; exact hy
    | corrupt =>
      obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
      exact hok
    | forge =>
      rcases step_forge hstep with ⟨-, rfl, rfl, -⟩ | ⟨-, _, -, -, rfl, rfl⟩
      · exact hok
      · intro hfu hcol
        exact hok hfu (collided_map_of_issued hcol)
  have hsplit : (base.comap c.toOpaqueWire).ufAdv (D.reduction A) ≤
      Pr[Auth.exp (base.comap c.toOpaqueWire) (fun _ a => a.forgedUnder c.toOpaqueWire)
          (D.reduction A)] +
        Pr[Auth.exp (base.comap c.toOpaqueWire) (fun _ a => (a.map c.toOpaqueWire).collided)
          (D.reduction A)] := by
    refine Auth.pr_exp_le_add fun z hz hf => ?_
    by_cases hfu : z.2.forgedUnder c.toOpaqueWire = true
    · exact Or.inl hfu
    · by_cases hcol : (z.2.map c.toOpaqueWire).collided = true
      · exact Or.inr hcol
      · have hno := (hinv_all z hz).2.2 (by simpa using hfu) (by simpa using hcol)
        exact absurd (hno.symm.trans hf) Bool.false_ne_true
  rwa [AuthScheme.pr_forgedUnder_comap, AuthScheme.pr_collided_map_comap] at hsplit

/-- Tag-exact `S7` over an opaque-receipt deployment (`FIX_SPEND_NONCE` required; inherits the
undischarged known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem S7_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true) :
    Pr[S7_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S7_game_le D _ A).trans (c.opaque_ufAdv_le D base A hn)

/-- Exact-origin `S7` over an opaque-receipt deployment (`FIX_SPEND_NONCE` and origin binding;
inherits the undischarged known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem S7_exact_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S7_exact_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S7_exact_game_le D _ A hfix).trans (c.opaque_ufAdv_le D base A hn)

/-- `S9` over an opaque-receipt deployment (`FIX_SPEND_NONCE` and origin binding; inherits the
undischarged known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem S9_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S9_game_le D _ A hfix).trans (c.opaque_ufAdv_le D base A hn)

/-- `S10` over an opaque-receipt deployment (with `FIX_SPEND_NONCE`, `FIX_ZERO_DEFAULT`, and
`FIX_ONE_UPDATE`; inherits the undischarged known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem S10_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true)
    (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S10_game_le D _ A hz ho).trans (c.opaque_ufAdv_le D base A hn)

/-- `S10` without `FIX_ONE_UPDATE` over an opaque-receipt deployment (`FIX_ZERO_DEFAULT`,
`FIX_SPEND_NONCE`, and origin binding; inherits the undischarged known-key `collAdv` caveat of
`opaque_ufAdv_le`). -/
theorem S10_nonce_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S10_game_nonce_le D _ A hz hn hfix).trans (c.opaque_ufAdv_le D base A hn)

/-- `S10b` over an opaque-receipt deployment (`FIX_SPEND_NONCE` required; inherits the undischarged
known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem S10b_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hn : D.fixes.spendNonce = true) :
    Pr[S10b_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (S10b_game_le D _ A).trans (c.opaque_ufAdv_le D base A hn)

/-- Strict revocation over an opaque-receipt deployment (`FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, and
origin binding; inherits the undischarged known-key `collAdv` caveat of `opaque_ufAdv_le`). -/
theorem strict_revocation_opaque_le (D : Deployment I M R) (base : AuthScheme I K P WireMsg T)
    (A : Adversary K P M R Nf T β) (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_game D (base.comap c.toOpaqueWire) A] ≤
      base.ufAdv ((D.reduction A).comap c.toOpaqueWire) +
        base.collAdv ((D.reduction A).comap c.toOpaqueWire) :=
  (strict_revocation_game_le D _ A hz hn hfix).trans (c.opaque_ufAdv_le D base A hn)

/-- Opaque-receipt `S10` specialized to `Deploy.macAsciiTagged`. Unlike `mac.sufAdv` (which reduces
to `vqForgeExperiment`), `(mac.auth keyGen).collAdv` remains an **undischarged, known-key**
collision-resistance assumption (includes corrupted-key `issue` / `forge` queries after `corrupt`
reveals `K`; not implied by PRF security or SUF-CMA; trivially broken on CBC-MAC, CMAC, or GMAC once
any single key is corrupted; see `AuthScheme.collAdv`). -/
theorem S10_opaque_macAsciiTagged_le (D : Deployment I M R) (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → K)) (A : Adversary K Unit M R Nf T β)
    (hn : D.fixes.spendNonce = true) (hz : D.fixes.zeroDefault = true)
    (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D ((macAsciiTagged mac keyGen).comap c.toOpaqueWire) A] ≤
      mac.sufAdv keyGen (((D.reduction A).comap c.toOpaqueWire).comap asciiTaggedEnc) +
        (mac.auth keyGen).collAdv
          (((D.reduction A).comap c.toOpaqueWire).comap asciiTaggedEnc) := by
  simpa only [macAsciiTagged_ufAdv, macAsciiTagged_collAdv] using
    c.S10_opaque_le D (macAsciiTagged mac keyGen) A hn hz ho

end Opaque

end WireCodec

/-! ### Generic deployed bounds for any injective encoding `enc : Msg → W` -/

section Deployed

variable {I K P M R Nf T W β : Type} [DecidableEq I] [DecidableEq M] [DecidableEq R]
  [DecidableEq Nf] [DecidableEq T] [DecidableEq W]
  (D : Deployment I M R) (base : AuthScheme I K P W T) {enc : Msg M R Nf T → W}
  (henc : Function.Injective enc) (A : Adversary K P M R Nf T β)

include henc

/-- Spend-context authenticity (up to shared key) over `base.comap enc` for any injective `enc`. -/
theorem spend_context_deployed :
    Pr[spend_context_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (spend_context_game_le D _ A).trans_eq (base.ufAdv_comap henc _)

/-- Tag-exact `S7` over `base.comap enc` for any injective `enc`. -/
theorem S7_deployed :
    Pr[S7_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S7_game_le D _ A).trans_eq (base.ufAdv_comap henc _)

/-- Exact-origin `S7` over `base.comap enc` for any injective `enc`. -/
theorem S7_exact_deployed (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S7_exact_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S7_exact_game_le D _ A hfix).trans_eq (base.ufAdv_comap henc _)

/-- Payload-level `S7` over `base.comap enc` for any injective `enc` (requires only `eufAdv`). -/
theorem S7_payload_deployed :
    Pr[S7_payload_game D (base.comap enc) A] ≤ base.eufAdv ((D.reduction A).comap enc) :=
  (S7_payload_game_le D _ A).trans_eq (base.eufAdv_comap henc _)

omit [DecidableEq W] henc in
/-- Per-Relying-Party `S8` (full `Spent` payload) over `base.comap enc` (no injectivity needed). -/
theorem S8_deployed (enc : Msg M R Nf T → W) (hn : D.fixes.spendNonce = true) :
    Pr[S8_game D (base.comap enc) A] = 0 :=
  S8_game_eq_zero D _ A hn

/-- Per-Relying-Party `(ctx, nf)`-keyed `S8` over `base.comap enc` for any injective `enc`
(`base.collAdv` is an undischarged known-key collision-resistance assumption; see
`AuthScheme.collAdv`). -/
theorem S8_ctx_deployed (hn : D.fixes.spendNonce = true) :
    Pr[S8_ctx_game D (base.comap enc) A] ≤ base.collAdv ((D.reduction A).comap enc) :=
  (S8_ctx_game_le D _ A hn).trans_eq (base.collAdv_comap henc _)

/-- Global `(ctx, nf)`-keyed `S8` over `base.comap enc` for any injective `enc` (`base.collAdv` is
an undischarged known-key collision-resistance assumption; see `AuthScheme.collAdv`). -/
theorem S8_global_ctx_deployed (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S8_global_ctx_game D (base.comap enc) A] ≤ base.collAdv ((D.reduction A).comap enc) :=
  (S8_global_ctx_game_le D _ A hn hfix).trans_eq (base.collAdv_comap henc _)

/-- Nullifier-level `S8` over `base.comap enc` for any injective `enc`. -/
theorem S8_nullifier_deployed (hn : D.fixes.spendNonce = true) :
    Pr[S8_nullifier_game D (base.comap enc) A] ≤ base.eufAdv ((D.reduction A).comap enc) :=
  (S8_nullifier_game_le D _ A hn).trans_eq (base.eufAdv_comap henc _)

/-- `S9` over `base.comap enc` for any injective `enc`. -/
theorem S9_deployed (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S9_game_le D _ A hfix).trans_eq (base.ufAdv_comap henc _)

/-- `S10` (with `FIX_ONE_UPDATE`) over `base.comap enc` for any injective `enc`. -/
theorem S10_deployed (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S10_game_le D _ A hz ho).trans_eq (base.ufAdv_comap henc _)

/-- `S10` (without `FIX_ONE_UPDATE`) over `base.comap enc` for any injective `enc`. -/
theorem S10_nonce_deployed (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S10_game_nonce_le D _ A hz hn hfix).trans_eq (base.ufAdv_comap henc _)

/-- Strict revocation over `base.comap enc` for any injective `enc`. -/
theorem strict_revocation_deployed (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (strict_revocation_game_le D _ A hz hn hfix).trans_eq (base.ufAdv_comap henc _)

/-- `S10b` over `base.comap enc` for any injective `enc`. -/
theorem S10b_deployed :
    Pr[S10b_game D (base.comap enc) A] ≤ base.ufAdv ((D.reduction A).comap enc) :=
  (S10b_game_le D _ A).trans_eq (base.ufAdv_comap henc _)

end Deployed

/-! ### Concrete realistic `WireCodec` witness -/

/-- A second example Relying Party origin (`"https://other.example"`, 21 octets), distinct from
`Deploy.exampleOrigin` (22 octets). -/
def exampleOtherOrigin : Field :=
  ⟨asciiOctets "https://other.example", by decide⟩

/-- A concrete realistic `WireCodec` for one Moderator (`Deploy.exampleModeratorUrl`), two Relying
Party origins (`Deploy.exampleOrigin` and `exampleOtherOrigin`), 24-octet nullifiers, and 32-octet
tags (such as HMAC-SHA-256). -/
def exampleCodec : WireCodec Unit Bool (Octets 24) (Octets 32) where
  encMod _ := exampleModeratorUrl
  encOrigin
    | false => exampleOrigin
    | true => exampleOtherOrigin
  encNf nf := ⟨nf.toList, by simp⟩
  encTag t := ⟨t.toList, by simp⟩
  encMod_injective _ _ _ := rfl
  encOrigin_injective a b h := by
    cases a <;> cases b
    · rfl
    · exact absurd (congrArg (fun f : Field => f.val.length) h) (by decide)
    · exact absurd (congrArg (fun f : Field => f.val.length) h) (by decide)
    · rfl
  encNf_injective _ _ h := List.ofFn_inj.mp (congrArg Subtype.val h)
  encTag_injective _ _ h := List.ofFn_inj.mp (congrArg Subtype.val h)
  encOrigin_nonempty r := by cases r <;> decide
  encMod_len _ := by decide
  encOrigin_len r := by cases r <;> decide
  encNf_len _ := by simp
  encTag_len _ := by simp

/-- Deterministic deduplicating 32-octet handle generator: encodes `0, 1, ..., used.length` in
big-endian via `natToFixedBytesBE 32` and returns the first value absent from `used` (falling back
to `natToFixedBytesBE 32 0` if every candidate is already in `used`, which is possible only when
`used.length ≥ 2 ^ 256`). -/
def freshOctets32Gen (used : List (Octets 32)) : ProbComp (Octets 32) :=
  pure <| match ((List.range (used.length + 1)).map (natToFixedBytesBE 32)).find?
      (fun t => decide (t ∉ used)) with
    | some t => t
    | none => natToFixedBytesBE 32 0

/-- `freshOctets32Gen` always returns a handle outside `used` whenever `used.length < 2 ^ 256` (by
pigeonhole over `0, 1, ..., used.length`). -/
theorem freshOctets32Gen_fresh (used : List (Octets 32)) (hlen : used.length < 2 ^ 256) :
    ∀ u ∈ (ProbComp.eval (freshOctets32Gen used)).support, u ∉ used := by
  have hpow : (2 : ℕ) ^ 256 = 256 ^ 32 := by
    change (2 : ℕ) ^ (8 * 32) = (2 ^ 8) ^ 32
    rw [pow_mul]
  set cands := (List.range (used.length + 1)).map (natToFixedBytesBE 32)
  have hnd : cands.Nodup := by
    refine List.nodup_range.map_on fun x hx y hy hxy => ?_
    have hx' : x < 256 ^ 32 := by rw [List.mem_range] at hx; omega
    have hy' : y < 256 ^ 32 := by rw [List.mem_range] at hy; omega
    exact Deploy.i2osp_inj hx' hy' (congrArg FixedBytes.toList hxy)
  have hex : ∃ t ∈ cands, t ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : cands.toFinset ⊆ used.toFinset := fun t ht =>
      List.mem_toFinset.mpr (hall t (List.mem_toFinset.mp ht))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hcard
    have hle : used.toFinset.card ≤ used.length := List.toFinset_card_le used
    have hc : cands.length = used.length + 1 := by simp [cands]
    omega
  have hsome : (cands.find? fun t => decide (t ∉ used)).isSome :=
    List.find?_isSome.mpr (let ⟨t, ht, hnu⟩ := hex; ⟨t, ht, decide_eq_true hnu⟩)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  intro u hu
  simp only [freshOctets32Gen, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hu
  change u = match cands.find? (fun t => decide (t ∉ used)) with
    | some t => t | none => natToFixedBytesBE 32 0 at hu
  rw [ht] at hu
  subst hu
  have hok := List.find?_some ht
  exact of_decide_eq_true hok

/-- **Non-vacuity witness for `WireCodec.lookupGenAuth_collAdv`** on `exampleCodec` (finite 32-octet
handles `Octets 32`) for any query budget `q ≤ 2 ^ 256`. -/
theorem exampleCodec_lookupGen_collAdv {I β : Type} [DecidableEq I] {q : ℕ} (hq : q ≤ 2 ^ 256)
    (B : Auth.Adversary I Unit Unit (Msg Unit Bool (Octets 24) (Octets 32)) (Octets 32) β)
    (hB : ∀ pub, (B pub).IsQueryBounded q) :
    (exampleCodec.lookupGenAuth (I := I) freshOctets32Gen).collAdv B = 0 :=
  exampleCodec.lookupGenAuth_collAdv freshOctets32Gen
    (fun used hlen => freshOctets32Gen_fresh used (lt_of_lt_of_le hlen hq)) B hB

/-- **Non-vacuity witness for `WireCodec.S8_global_ctx_lookupGen_eq_zero`** on `exampleCodec`
(finite 32-octet handles `Octets 32`): for any deployment with `FIX_SPEND_NONCE` and origin binding
(such as `Fixes.draft` or `Fixes.all`) and any `n`-query protocol adversary with `2 * n ≤ 2 ^ 256`,
the global `(ctx, nf)`-keyed `S8` violation game has probability zero. -/
theorem exampleCodec_S8_global_ctx_lookupGen_eq_zero {I β : Type} [DecidableEq I]
    (D : Deployment I Unit Bool) {n : ℕ} (hnq : 2 * n ≤ 2 ^ 256)
    (A : Adversary Unit Unit Unit Bool (Octets 24) (Octets 32) β)
    (hA : ∀ pub, (A pub).IsQueryBounded n)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S8_global_ctx_game D (exampleCodec.lookupGenAuth freshOctets32Gen) A] = 0 :=
  exampleCodec.S8_global_ctx_lookupGen_eq_zero D freshOctets32Gen
    (fun used hlen => freshOctets32Gen_fresh used (lt_of_lt_of_le hlen hnq)) A hA hn hfix

end MoleSpec.Moderation
