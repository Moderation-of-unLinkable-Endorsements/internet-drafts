module

public import MoleSpec.Deploy.Comap
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian

/-!
# Encoding the authenticated values as octet strings

The Moderator Protocol gives, for a deployment where a Relying Party and a Moderator share a MAC
key, the octet strings to authenticate in each of the three roles (`{#spend-context}`,
`{#receipts}`, `{#refund-context}`):

```
spend context:   I2OSP(spend, 4) || I2OSP(max_top_up, 4) ||
                 len(moderator_url) || moderator_url || len(origin) || origin || nonce
receipt:         len(spend_context) || spend_context || len(nullifier) || nullifier
refund context:  I2OSP(refund_amount, 4) || len(receipt) || receipt
```

Note that `{#moderator-configuration-format}` allows `balance_width` in `1..64`, whereas
`I2OSP(..., 4)` in `{#spend-context}` and `{#refund-context}` caps wire amounts at 32 bits
(`U32`). The draft also does not specify the octet width of `len(...)` in these three formulas.

This module transcribes them with two-octet lengths as `draftEnc`, and with four-octet lengths as
`draftEnc4`. Each of the three formulas is injective on its own role
(`draftEnc_injective_of_role`). Across roles, because no label distinguishes them:

* **Two-octet `len`, full `U32` amounts:** `draftEnc` is *not* injective. Both a minimal witness
  (`draftEnc_collision`) and a realistic witness with `spend = refund = 2`, the draft's `https://`
  Moderator URL and origin, and a 32-octet nonce (`draftEnc_realistic_collision`, with
  `maxTopUp = 114 * 65536 = 7471104`, 23 bits) make a spend context and a refund context produce
  the same octet string.
* **Two-octet `len`, `U16` amounts, non-empty `spendContext`:** `draftEnc` is *accidentally*
  injective across all three roles (`draftEnc_injective_of_u16`), because the top two octets of
  every `U16` `I2OSP(·, 4)` field are `00 00`. A `draftEnc` collision therefore requires an
  amount `≥ 2 ^ 16` (such as `maxTopUp ≥ 2 ^ 16`), an empty `spendContext`
  (`draftEnc_empty_ctx_collision`), or a wider length prefix.
* **Four-octet `len`, `U16` amounts:** `draftEnc4` collides even inside `U16`, with
  `spend = refund = 2`, `maxTopUp = 116`, the same `https://` URL and origin, and a 32-octet
  nonce (`draftEnc4_u16_collision`).

These are wire-encoding collisions that break `AuthScheme.roleSepAdv` for any complete
authenticator over octet strings (`roleSepAdv_comap_draftEnc`,
`roleSepAdv_comap_draftEnc_realistic`). The colliding `receipt` field is a crafted octet string
rather than a live `input || HMAC(k, input)` receipt; see `MoleSpec.Moderation.Necessity` for the
distinction from a protocol-level refund forgery over a key-dependent MAC.

`taggedEnc` removes the ambiguity cleanly, following the domain-separation-plus-zero-octet
pattern of `DeriveRedemptionContext` (Moderator Protocol, "Issuance"): whereas
`DeriveRedemptionContext` prefixes an ASCII string label
(`"MOLE-Endorsement-Redemption-Context-v1" || 0x00`), `taggedEnc` uses a single octet naming the
role, a zero octet, and every variable-length field (including the nonce) preceded by its
two-octet length. It is unconditionally injective (`taggedEnc_injective`).

## Main definitions

* `MoleSpec.Deploy.WireMsg`, `MoleSpec.Deploy.WireMsg.IsU16Nonempty`: the inputs to the
  authenticator in the three roles, and the `U16` non-empty-`spendContext` subset.
* `MoleSpec.Deploy.draftEnc`, `MoleSpec.Deploy.draftEnc4`: the draft's untagged encoding with
  two-octet and four-octet length prefixes.
* `MoleSpec.Deploy.taggedEnc`: the encoding with a role label.

## Main results

* `MoleSpec.Deploy.draftEnc_collision`, `MoleSpec.Deploy.draftEnc_not_injective`: minimal
  spend-vs-refund collision under `draftEnc`.
* `MoleSpec.Deploy.draftEnc_spend_refund_collision`,
  `MoleSpec.Deploy.draftEnc_realistic_collision`: parametric and realistic (`spend = refund = 2`,
  `https://` URL/origin, 32-octet nonce) `U32` collisions under `draftEnc`.
* `MoleSpec.Deploy.draftEnc_empty_ctx_collision`: `U16` collision when `spendContext` is empty.
* `MoleSpec.Deploy.draftEnc4_u16_collision`: realistic `U16` collision under four-octet `len`.
* `MoleSpec.Deploy.draftEnc_injective_of_role`, `MoleSpec.Deploy.draftEnc_injective_of_u16`:
  within-role injectivity, and cross-role injectivity on `U16` with non-empty `spendContext`.
* `MoleSpec.Deploy.taggedEnc_injective`: `taggedEnc` is unconditionally injective.
* `MoleSpec.Deploy.roleSepAdv_comap_draftEnc`,
  `MoleSpec.Deploy.roleSepAdv_comap_draftEnc_realistic`: any complete authenticator for octet
  strings, used through `draftEnc`, has role-separation advantage one.
* **Proposed presentation-binding encodings (proposed anchor `presentation-binding`, ahead of the
  in-repo Moderator Protocol draft):** `credPresentationInput` / `derivePresentationDigest`
  (`"MOLE-Credential-Presentation-v1" || 0x00 || I2OSP(len(spend_context), 2) || spend_context ||
  presentation_binding`), `endorsePresentationInput` / `endorsePresentationInput16` /
  `deriveEndorsementPresentationDigest` (`"MOLE-Endorsement-Presentation-v1" || 0x00 ||
  redemption_context || presentation_binding`), `redemptionIssuanceInput`
  (`"MOLE-Redemption-Issuance-v1" || 0x00 || ...`), `receiptFields` / `receiptMacInput` /
  `receiptWire`, and the three-role `PresWireMsg` (`presDraftEnc`, `presTaggedEnc`,
  `presAsciiTaggedEnc`), together with fallible length-checked parsers (`parseField`,
  `parsePresentationBinding`, `credPresentationInput?`), injectivity, prefix-freeness,
  variable-length collision counterexamples, and cross-label domain separation.
-/

@[expose] public section

namespace MoleSpec.Deploy

open Cslib Cslib.Crypto

/-! ### Integers and length-prefixed fields -/

/-- A 32-bit amount, as the spend and refund amounts are on the wire. -/
abbrev U32 : Type := Balance 32

/-- Widen a 16-bit amount to a 32-bit wire amount without changing its value. -/
def u16ToU32 (x : U16) : U32 :=
  ⟨x.val, lt_trans x.isLt (by decide)⟩

/-- Widening a 16-bit amount to 32 bits preserves its natural-number value. -/
@[simp] theorem val_u16ToU32 (x : U16) : (u16ToU32 x).val = x.val := rfl

/-- Widening a 16-bit amount to 32 bits is injective. -/
theorem u16ToU32_injective : Function.Injective u16ToU32 := fun _ _ h =>
  Fin.ext (by simpa [u16ToU32] using congrArg (fun z : U32 => z.val) h)

/-- An octet string short enough for its length to fit two octets. -/
abbrev Field : Type := {b : OctetString // b.length < 65536}

/-- The empty field. -/
def Field.empty : Field := ⟨[], by decide⟩

/-- Convert an ASCII string to octets by taking each character's code point modulo `256`. -/
def asciiOctets (s : String) : OctetString :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- `I2OSP(x, n)`: the `n`-octet big-endian encoding of `x` (modulo `256 ^ n`). -/
def i2osp (n x : ℕ) : OctetString := (natToFixedBytesBE n x).toList

/-- `i2osp n x` has length `n`. -/
@[simp] theorem length_i2osp (n x : ℕ) : (i2osp n x).length = n :=
  FixedBytes.length_toList _

/-- `I2OSP(·, n)` is injective on the integers that fit `n` octets. -/
theorem i2osp_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n)
    (h : i2osp n x = i2osp n y) : x = y := by
  have h' := congrArg os2ip h
  rwa [i2osp, i2osp, os2ip_natToFixedBytesBE, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at h'

/-- A fixed-width integer can be split off the front of an octet string in one way only. -/
theorem i2osp_append_inj {n x y : ℕ} {s s' : OctetString} (hx : x < 256 ^ n)
    (hy : y < 256 ^ n) (h : i2osp n x ++ s = i2osp n y ++ s') : x = y ∧ s = s' := by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [length_i2osp, length_i2osp])
  exact ⟨i2osp_inj hx hy h₁, h₂⟩

/-- A four-octet big-endian integer splits into its high and low two-octet halves. -/
theorem i2osp_four_split {hi lo : ℕ} (hhi : hi < 65536) (hlo : lo < 65536) :
    i2osp 4 (hi * 65536 + lo) = i2osp 2 hi ++ i2osp 2 lo := by
  refine os2ip_injective_of_length_eq (by simp) ?_
  rw [os2ip_append, length_i2osp, i2osp, i2osp, i2osp, os2ip_natToFixedBytesBE,
    os2ip_natToFixedBytesBE, os2ip_natToFixedBytesBE,
    Nat.mod_eq_of_lt (by omega : hi * 65536 + lo < 256 ^ 4),
    Nat.mod_eq_of_lt (by omega : hi < 256 ^ 2),
    Nat.mod_eq_of_lt (by omega : lo < 256 ^ 2)]

/-- A 16-bit integer encoded in four octets begins with two zero octets (`i2osp 2 0`). -/
theorem i2osp_four_of_lt {x : ℕ} (hx : x < 65536) :
    i2osp 4 x = i2osp 2 0 ++ i2osp 2 x := by
  simpa using i2osp_four_split (hi := 0) (lo := x) (by decide) hx

/-- A 32-bit amount fits four octets. -/
theorem U32.lt (x : U32) : x.val < 256 ^ 4 := x.isLt

/-- The four-octet encoding of an amount can be split off the front in one way only. -/
theorem amount_append_inj {x y : U32} {s s' : OctetString}
    (h : i2osp 4 x.val ++ s = i2osp 4 y.val ++ s') : x = y ∧ s = s' := by
  obtain ⟨hxy, hs⟩ := i2osp_append_inj x.lt y.lt h
  exact ⟨Fin.ext hxy, hs⟩

/-- A field preceded by its two-octet length. -/
def lp (b : Field) : OctetString := i2osp 2 b.val.length ++ b.val

/-- The length of a two-octet length-prefixed field is `2 + b.val.length`. -/
@[simp] theorem length_lp (b : Field) : (lp b).length = 2 + b.val.length := by
  simp [lp]

/-- A field preceded by its four-octet length. -/
def lp4 (b : Field) : OctetString := i2osp 4 b.val.length ++ b.val

/-- The length of a four-octet length-prefixed field is `4 + b.val.length`. -/
@[simp] theorem length_lp4 (b : Field) : (lp4 b).length = 4 + b.val.length := by
  simp [lp4]

/-- A length-prefixed field can be split off the front of an octet string in one way only. -/
theorem lp_append_inj {a b : Field} {s s' : OctetString} (h : lp a ++ s = lp b ++ s') :
    a = b ∧ s = s' := by
  simp only [lp, List.append_assoc] at h
  obtain ⟨hlen, hrest⟩ := i2osp_append_inj (n := 2) a.property b.property h
  obtain ⟨h₁, h₂⟩ := List.append_inj hrest hlen
  exact ⟨Subtype.ext h₁, h₂⟩

/-- Length-prefixing is injective. -/
theorem lp_inj {a b : Field} (h : lp a = lp b) : a = b :=
  (lp_append_inj (s := []) (s' := []) (by simpa using h)).1

/-! ### The three inputs -/

/-- What a deployment authenticates in each role, as the draft's constructions take it: amounts
of four octets and octet strings. -/
inductive WireMsg where
  /-- The input for a spend context: the spend amount, the top-up bound, the Moderator's URL,
  the Relying Party's origin, and the nonce. -/
  | spend (spend maxTopUp : U32) (moderatorUrl origin nonce : Field)
  /-- The input for a receipt: the spend context and the nullifier of the presentation. -/
  | receipt (spendContext nullifier : Field)
  /-- The input for a refund context: the refund amount and the receipt. -/
  | refund (amount : U32) (receipt : Field)
  deriving DecidableEq

/-- The role of an input. -/
def WireMsg.role : WireMsg → AuthRole
  | .spend .. => .spendContext
  | .receipt .. => .receipt
  | .refund .. => .refundContext

/-- Whether a `WireMsg` uses only 16-bit amounts and (for receipts) a non-empty `spendContext`. -/
def WireMsg.IsU16Nonempty : WireMsg → Prop
  | .spend s t _ _ _ => s.val < 65536 ∧ t.val < 65536
  | .receipt c _ => 0 < c.val.length
  | .refund a _ => a.val < 65536

/-! ### Shared body encoding and the encoding of the draft -/

private def encBody (encNonce : Field → OctetString) : WireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ encNonce n)))
  | .receipt c nf => lp c ++ lp nf
  | .refund a r => i2osp 4 a.val ++ lp r

private theorem encBody_injective_of_role {encNonce : Field → OctetString}
    (hn : Function.Injective encNonce) {x y : WireMsg} (hrole : x.role = y.role)
    (h : encBody encNonce x = encBody encNonce y) : x = y := by
  cases x with
  | spend s t url o n =>
    cases y with
    | spend s' t' url' o' n' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      obtain ⟨rfl, h₂⟩ := amount_append_inj h₁
      obtain ⟨rfl, h₃⟩ := lp_append_inj h₂
      obtain ⟨rfl, h₄⟩ := lp_append_inj h₃
      rw [hn h₄]
    | receipt _ _ => cases hrole
    | refund _ _ => cases hrole
  | receipt c nf =>
    cases y with
    | spend => cases hrole
    | receipt c' nf' =>
      obtain ⟨rfl, h₁⟩ := lp_append_inj h
      rw [lp_inj h₁]
    | refund _ _ => cases hrole
  | refund a r =>
    cases y with
    | spend => cases hrole
    | receipt _ _ => cases hrole
    | refund a' r' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      rw [lp_inj h₁]

/-- The octet strings the Moderator Protocol authenticates, with two-octet lengths. The nonce
comes last and has no length. -/
def draftEnc : WireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ n.val)))
  | .receipt c nf => lp c ++ lp nf
  | .refund a r => i2osp 4 a.val ++ lp r

/-- The octet strings the Moderator Protocol authenticates when the unspecified `len(...)` prefix
is four octets wide. -/
def draftEnc4 : WireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp4 url ++ (lp4 o ++ n.val)))
  | .receipt c nf => lp4 c ++ lp4 nf
  | .refund a r => i2osp 4 a.val ++ lp4 r

/-- A minimal spend context for a spend of zero with a top-up bound of `6 * 2 ^ 16`, an empty URL,
an empty origin and an empty nonce. See `realisticCollidingSpend` for a witness with positive
amounts, `https://` URL/origin and a 32-octet nonce. -/
def collidingSpend : WireMsg := .spend 0 393216 Field.empty Field.empty Field.empty

/-- A minimal refund context for a refund of zero and a receipt of six zero octets. -/
def collidingRefund : WireMsg := .refund 0 ⟨[0, 0, 0, 0, 0, 0], by decide⟩

/-- **The encoding of the draft does not separate roles (minimal `U32` witness).** The spend
context `collidingSpend` and the refund context `collidingRefund` are different values of
different roles with the same encoding: the twelve octets
`00 00 00 00 00 06 00 00 00 00 00 00`. Read as a spend context, `00 06 00 00` is `maxTopUp`
(`6 * 2 ^ 16`, using the upper 16 bits of `U32`); read as a refund context, `00 06` is the length
of the receipt. Note that under two-octet `len`, `U16` amounts and non-empty `spendContext`,
`draftEnc` is injective (`draftEnc_injective_of_u16`); colliding requires an amount `≥ 2 ^ 16`
(such as `maxTopUp ≥ 2 ^ 16`), an empty `spendContext` (`draftEnc_empty_ctx_collision`), or a
four-octet `len` (`draftEnc4_u16_collision`). -/
theorem draftEnc_collision :
    collidingSpend ≠ collidingRefund ∧ collidingSpend.role ≠ collidingRefund.role ∧
      draftEnc collidingSpend = draftEnc collidingRefund :=
  ⟨by decide, by decide, by decide⟩

/-- The encoding of the draft is not injective on `WireMsg`. -/
theorem draftEnc_not_injective : ¬Function.Injective draftEnc := fun h =>
  draftEnc_collision.1 (h draftEnc_collision.2.2)

/-- **Parametric spend-vs-refund collision under `draftEnc`.** For any 32-bit amount `a`, URL
`url`, origin `o`, and nonce `n` whose combined suffix `i2osp 2 0 ++ lp url ++ lp o ++ n.val` has
length `L < 65536`, choosing `maxTopUp = L * 65536` produces the exact same `draftEnc` octet
string as `.refund a` on that suffix. -/
theorem draftEnc_spend_refund_collision (a : U32) (url o n : Field)
    (hL : 6 + url.val.length + o.val.length + n.val.length < 65536) :
    let L := 6 + url.val.length + o.val.length + n.val.length
    let t : U32 := ⟨L * 65536, by omega⟩
    let r : Field := ⟨i2osp 2 0 ++ (lp url ++ (lp o ++ n.val)), by
      simp only [List.length_append, length_i2osp, length_lp]; omega⟩
    draftEnc (.spend a t url o n) = draftEnc (.refund a r) := by
  dsimp only [draftEnc]
  have hsplit : i2osp 4 ((6 + url.val.length + o.val.length + n.val.length) * 65536) =
      i2osp 2 (6 + url.val.length + o.val.length + n.val.length) ++ i2osp 2 0 := by
    simpa using i2osp_four_split hL (lo := 0) (by decide)
  have hrlen : (i2osp 2 0 ++ (lp url ++ (lp o ++ n.val))).length =
      6 + url.val.length + o.val.length + n.val.length := by
    simp only [List.length_append, length_i2osp, length_lp]
    omega
  rw [hsplit]
  conv_rhs => rw [lp]
  dsimp only
  rw [hrlen]
  simp only [List.append_assoc]

/-- The example Moderator URL from the Moderator Protocol ("Spend Challenge"):
`"https://moderator.example/mole-moderator-configuration"` (54 octets). -/
def exampleModeratorUrl : Field :=
  ⟨asciiOctets "https://moderator.example/mole-moderator-configuration", by decide⟩

/-- The example Relying Party origin from the Moderator Protocol ("Spend Challenge"):
`"https://origin.example"` (22 octets). -/
def exampleOrigin : Field :=
  ⟨asciiOctets "https://origin.example", by decide⟩

/-- A 32-octet nonce (matching the length of `nonce = random(32)` in `{#spend-context}`). -/
def exampleNonce : Field :=
  ⟨List.replicate 32 0x42, by decide⟩

/-- A realistic colliding spend context under `draftEnc`: `spend = 2`, `maxTopUp = 7471104`
(`114 * 65536`, 23 bits, within `U32`), the draft's `https://` Moderator URL and origin, and a
32-octet nonce. -/
def realisticCollidingSpend : WireMsg :=
  .spend 2 ⟨114 * 65536, by decide⟩ exampleModeratorUrl exampleOrigin exampleNonce

/-- The refund context (`amount = 2`, 114-octet crafted receipt) colliding with
`realisticCollidingSpend` under `draftEnc`. -/
def realisticCollidingRefund : WireMsg :=
  .refund 2 ⟨i2osp 2 0 ++ (lp exampleModeratorUrl ++ (lp exampleOrigin ++ exampleNonce.val)),
    by
      have hu : exampleModeratorUrl.val.length = 54 := by decide
      have ho : exampleOrigin.val.length = 22 := by decide
      have hn : exampleNonce.val.length = 32 := by decide
      simp [hu, ho, hn]⟩

/-- **Realistic `U32` collision under `draftEnc`.** With `spend = refund = 2 > 0`, the draft's
non-empty `https://` URL (54 octets) and origin (22 octets), and a 32-octet nonce,
`realisticCollidingSpend` (`maxTopUp = 7471104`) and `realisticCollidingRefund` have distinct
roles and identical `draftEnc` encodings. (The 114-octet receipt field is crafted rather than a
live `input || HMAC(k, input)` receipt.) -/
theorem draftEnc_realistic_collision :
    realisticCollidingSpend ≠ realisticCollidingRefund ∧
      realisticCollidingSpend.role ≠ realisticCollidingRefund.role ∧
      exampleModeratorUrl.val.length = 54 ∧
      exampleOrigin.val.length = 22 ∧
      exampleNonce.val.length = 32 ∧
      draftEnc realisticCollidingSpend = draftEnc realisticCollidingRefund := by
  have hu : exampleModeratorUrl.val.length = 54 := by decide
  have ho : exampleOrigin.val.length = 22 := by decide
  have hn : exampleNonce.val.length = 32 := by decide
  refine ⟨by simp [realisticCollidingSpend, realisticCollidingRefund],
    by simp [realisticCollidingSpend, realisticCollidingRefund, WireMsg.role],
    hu, ho, hn, ?_⟩
  have h := draftEnc_spend_refund_collision 2 exampleModeratorUrl exampleOrigin exampleNonce
    (by omega)
  dsimp only at h
  have hL : 6 + exampleModeratorUrl.val.length + exampleOrigin.val.length +
      exampleNonce.val.length = 114 := by omega
  simpa only [realisticCollidingSpend, realisticCollidingRefund, hL] using h

/-- **Empty-`spendContext` `U16` collision under `draftEnc`.** Even with `U16` amounts, if a
receipt is allowed an empty `spendContext`, `.receipt [] [0, 0]` and `.refund 2 []` both encode to
`00 00 00 02 00 00`. -/
theorem draftEnc_empty_ctx_collision :
    let x : WireMsg := .receipt Field.empty ⟨[0, 0], by decide⟩
    let y : WireMsg := .refund 2 Field.empty
    x.role ≠ y.role ∧ draftEnc x = draftEnc y :=
  ⟨by decide, by decide⟩

/-- A realistic colliding spend context under four-octet-length `draftEnc4`, with both amounts
inside `U16`: `spend = 2`, `maxTopUp = 116`, the draft's `https://` URL and origin, and a
32-octet nonce. -/
def collidingSpend4 : WireMsg :=
  .spend 2 116 exampleModeratorUrl exampleOrigin exampleNonce

/-- The refund context (`amount = 2`, 116-octet crafted receipt) colliding with `collidingSpend4`
under `draftEnc4`. -/
def collidingRefund4 : WireMsg :=
  .refund 2 ⟨lp4 exampleModeratorUrl ++ (lp4 exampleOrigin ++ exampleNonce.val), by
    have hu : exampleModeratorUrl.val.length = 54 := by decide
    have ho : exampleOrigin.val.length = 22 := by decide
    have hn : exampleNonce.val.length = 32 := by decide
    simp [hu, ho, hn]⟩

/-- **Realistic `U16` collision under four-octet `len` (`draftEnc4`).** Because the draft does not
fix the octet width of `len(...)`, choosing four-octet lengths yields a collision inside `U16`
(`spend = refund = 2`, `maxTopUp = 116 < 65536`) with the draft's `https://` URL and origin and a
32-octet nonce. -/
theorem draftEnc4_u16_collision :
    collidingSpend4.IsU16Nonempty ∧ collidingRefund4.IsU16Nonempty ∧
      collidingSpend4.role ≠ collidingRefund4.role ∧
      draftEnc4 collidingSpend4 = draftEnc4 collidingRefund4 := by
  have hu : exampleModeratorUrl.val.length = 54 := by decide
  have ho : exampleOrigin.val.length = 22 := by decide
  have hn : exampleNonce.val.length = 32 := by decide
  refine ⟨⟨by decide, by decide⟩, by simp [collidingRefund4, WireMsg.IsU16Nonempty],
    by simp [collidingSpend4, collidingRefund4, WireMsg.role], ?_⟩
  have hrlen : (lp4 exampleModeratorUrl ++ (lp4 exampleOrigin ++ exampleNonce.val)).length =
      116 := by
    simp only [List.length_append, length_lp4, hu, ho, hn]
  simp only [collidingSpend4, collidingRefund4, draftEnc4]
  conv_rhs => rw [lp4]
  dsimp only
  rw [hrlen]
  rfl

/-- **Within a role, the encoding of the draft is injective.** Each of the three constructions
can be parsed back: the amounts have a fixed width, every other field but the last has a
length, and the nonce is what remains. -/
theorem draftEnc_injective_of_role {x y : WireMsg} (hrole : x.role = y.role)
    (h : draftEnc x = draftEnc y) : x = y := by
  refine encBody_injective_of_role Subtype.val_injective hrole ?_
  cases x <;> cases y <;> exact h

/-- **On `U16` amounts with non-empty `spendContext`, `draftEnc` is injective across all three
roles.** This holds only because `len(...)` is two octets while `I2OSP(·, 4)` pads every `U16`
amount with two leading zero octets; it fails for `maxTopUp ≥ 2 ^ 16`
(`draftEnc_realistic_collision`), for empty `spendContext` (`draftEnc_empty_ctx_collision`), and
for four-octet `len` (`draftEnc4_u16_collision`). -/
theorem draftEnc_injective_of_u16 {x y : WireMsg} (hx : x.IsU16Nonempty) (hy : y.IsU16Nonempty)
    (h : draftEnc x = draftEnc y) : x = y := by
  have hzero_ne_lp : ∀ {a : U32} {c : Field} {s s' : OctetString},
      a.val < 65536 → 0 < c.val.length → i2osp 4 a.val ++ s = lp c ++ s' → False := by
    intro a c s s' ha hc heq
    rw [i2osp_four_of_lt ha, lp, List.append_assoc, List.append_assoc] at heq
    have h0 := (i2osp_append_inj (n := 2) (by decide) c.property heq).1
    omega
  have hspend_ne_refund : ∀ {s t a : U32} {url o n r : Field},
      t.val < 65536 →
      draftEnc (.spend s t url o n) = draftEnc (.refund a r) → False := by
    intro s t a url o n r ht heq
    obtain ⟨-, h₁⟩ := amount_append_inj heq
    rw [i2osp_four_of_lt ht, lp, List.append_assoc] at h₁
    obtain ⟨hlen, hrest⟩ := i2osp_append_inj (n := 2) (by decide) r.property h₁
    have hlen' := congrArg List.length hrest
    simp only [List.length_append, length_i2osp, length_lp] at hlen'
    omega
  cases x with
  | spend s t url o n =>
    cases y with
    | spend => exact draftEnc_injective_of_role rfl h
    | receipt c nf => exact (hzero_ne_lp hx.1 hy h).elim
    | refund a r => exact (hspend_ne_refund hx.2 h).elim
  | receipt c nf =>
    cases y with
    | spend => exact (hzero_ne_lp hy.1 hx h.symm).elim
    | receipt => exact draftEnc_injective_of_role rfl h
    | refund a r => exact (hzero_ne_lp hy hx h.symm).elim
  | refund a r =>
    cases y with
    | spend => exact (hspend_ne_refund hy.2 h.symm).elim
    | receipt c nf => exact (hzero_ne_lp hx hy h).elim
    | refund => exact draftEnc_injective_of_role rfl h

/-- An input is determined by its role together with its encoding under `draftEnc`. -/
theorem role_draftEnc_injective :
    Function.Injective fun x : WireMsg => (x.role, draftEnc x) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact draftEnc_injective_of_role h.1 h.2

/-! ### The encoding with a role label -/

/-- The octet that names a role. -/
def roleOctet : AuthRole → Octet
  | .spendContext => 1
  | .receipt => 2
  | .refundContext => 3

/-- Distinct roles have distinct octets. -/
theorem roleOctet_injective : Function.Injective roleOctet := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The fields of an input after the role label: amounts in four octets, and every octet string,
the nonce included, preceded by its two-octet length. -/
def taggedBody : WireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ lp n)))
  | .receipt c nf => lp c ++ lp nf
  | .refund a r => i2osp 4 a.val ++ lp r

/-- The domain-separated encoding: the octet of the role, a zero octet, and the fields. -/
def taggedEnc (x : WireMsg) : OctetString := roleOctet x.role :: 0 :: taggedBody x

/-- **The encoding with a role label is injective.** The first octet gives the role, and within
a role every field can be split off the front in one way only. -/
theorem taggedEnc_injective : Function.Injective taggedEnc := by
  intro x y h
  simp only [taggedEnc, List.cons.injEq, true_and] at h
  obtain ⟨hrole, h⟩ := h
  refine encBody_injective_of_role (fun _ _ => lp_inj) (roleOctet_injective hrole) ?_
  cases x <;> cases y <;> exact h

/-- A NUL-terminated label prefix uniquely splits from its trailing payload whenever neither label
contains `0x00` (even if the payloads themselves contain `0x00`). -/
theorem append_zero_cons_inj {l₁ l₂ s₁ s₂ : OctetString}
    (h₁ : (0 : Octet) ∉ l₁) (h₂ : (0 : Octet) ∉ l₂)
    (h : l₁ ++ 0 :: s₁ = l₂ ++ 0 :: s₂) : l₁ = l₂ ∧ s₁ = s₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons b bs =>
      have hb : (0 : Octet) = b := (List.cons.inj h).1
      exact absurd (hb ▸ List.mem_cons_self) h₂
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have ha : a = (0 : Octet) := (List.cons.inj h).1
      exact absurd (ha ▸ List.mem_cons_self) h₁
    | cons b bs =>
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      obtain ⟨rfl, hs⟩ := ih (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) htail
      exact ⟨rfl, hs⟩

/-- Two octet strings prefixed by distinct NUL-free, NUL-terminated labels are always distinct,
regardless of their payloads. -/
theorem labeled_ne_of_label_ne {l₁ l₂ : OctetString} (s₁ s₂ : OctetString)
    (h₁ : (0 : Octet) ∉ l₁) (h₂ : (0 : Octet) ∉ l₂) (hne : l₁ ≠ l₂) :
    l₁ ++ 0 :: s₁ ≠ l₂ ++ 0 :: s₂ :=
  fun h => hne (append_zero_cons_inj h₁ h₂ h).1

/-- Prefix a message body with a zero-terminated per-role label `label x.role || 0x00 || body x`,
matching the domain-separation pattern of `DeriveRedemptionContext` and `DeriveChallengeDigest`. -/
def labeledEnc (label : AuthRole → OctetString) (body : WireMsg → OctetString)
    (x : WireMsg) : OctetString :=
  label x.role ++ 0 :: body x

/-- **Zero-terminated domain-separated encodings are injective.** Whenever `label` is injective and
contains no zero octet, and `body` is injective within each role, `labeledEnc label body` is
injective across all roles. -/
theorem labeledEnc_injective {label : AuthRole → OctetString} {body : WireMsg → OctetString}
    (hlabel : Function.Injective label) (hzero : ∀ r, (0 : Octet) ∉ label r)
    (hbody : ∀ {x y : WireMsg}, x.role = y.role → body x = body y → x = y) :
    Function.Injective (labeledEnc label body) := by
  intro x y h
  obtain ⟨hl, hb⟩ := append_zero_cons_inj (hzero x.role) (hzero y.role) h
  exact hbody (hlabel hl) hb

/-- Proposed ASCII domain-separation labels for the three authenticated Moderator Protocol values.
They are not yet in the in-repo `draft-authors-mole-moderator-protocol.md`; they follow the
`"MOLE-...-v1" || 0x00` convention of `DeriveRedemptionContext` and `DeriveChallengeDigest` and
match the proposed role-separation and `presentation-binding` draft updates
(`"MOLE-Spend-Context-v1"`, `"MOLE-Receipt-v1"`, `"MOLE-Refund-Context-v1"`). -/
def asciiRoleLabel : AuthRole → OctetString
  | .spendContext => asciiOctets "MOLE-Spend-Context-v1"
  | .receipt => asciiOctets "MOLE-Receipt-v1"
  | .refundContext => asciiOctets "MOLE-Refund-Context-v1"

/-- None of the ASCII role labels contains a zero octet. -/
theorem zero_not_mem_asciiRoleLabel (r : AuthRole) : (0 : Octet) ∉ asciiRoleLabel r := by
  cases r <;> decide

/-- Distinct roles have distinct ASCII labels. -/
theorem asciiRoleLabel_injective : Function.Injective asciiRoleLabel := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The proposed ASCII-labelled domain-separated encoding:
`asciiRoleLabel x.role || 0x00 || draftEnc x`, keeping the draft's two-octet length prefixes and
unprefixed trailing nonce (see `asciiRoleLabel` regarding non-normative label strings). -/
def asciiTaggedEnc : WireMsg → OctetString :=
  labeledEnc asciiRoleLabel draftEnc

/-- **The ASCII-labelled encoding is injective** across and within all three roles (for every
`Field` nonce, not only 32-octet nonces). -/
theorem asciiTaggedEnc_injective : Function.Injective asciiTaggedEnc :=
  labeledEnc_injective asciiRoleLabel_injective zero_not_mem_asciiRoleLabel
    draftEnc_injective_of_role

/-! ### Role confusion, for any authenticator -/

variable {I K P T : Type} [DecidableEq I] [DecidableEq T]

/-- **Role confusion under the encoding of the draft (minimal witness).** Let `S` be any complete
authenticator for octet strings, such as a MAC, used for the three roles through `draftEnc`. The
adversary that asks for a tag on `collidingSpend` (`maxTopUp = 393216`) and presents it as a tag
on `collidingRefund` wins the role-separation game with probability one. -/
theorem roleSepAdv_comap_draftEnc {S : AuthScheme I K P OctetString T} (hS : S.Complete)
    (i : I) :
    (S.comap draftEnc).roleSepAdv WireMsg.role
      (Auth.transplant i collidingSpend collidingRefund) = 1 :=
  AuthScheme.roleSepAdv_comap_eq_one hS draftEnc_collision.2.1 draftEnc_collision.2.2 i

/-- **Role confusion under the encoding of the draft (realistic witness).** For any complete
authenticator `S` for octet strings used through `draftEnc`, transplanting the tag of
`realisticCollidingSpend` (`spend = 2`, `maxTopUp = 7471104`, `https://` URL/origin, 32-octet
nonce) onto `realisticCollidingRefund` (`amount = 2`) wins the role-separation game with
probability one. -/
theorem roleSepAdv_comap_draftEnc_realistic {S : AuthScheme I K P OctetString T} (hS : S.Complete)
    (i : I) :
    (S.comap draftEnc).roleSepAdv WireMsg.role
      (Auth.transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  AuthScheme.roleSepAdv_comap_eq_one hS draftEnc_realistic_collision.2.1
    draftEnc_realistic_collision.2.2.2.2.2 i

/-- Cross-key-aware `crossRoleAdv` form of `roleSepAdv_comap_draftEnc` (minimal witness). -/
theorem crossRoleAdv_comap_draftEnc {S : AuthScheme I K P OctetString T} (hS : S.Complete)
    (i : I) :
    (S.comap draftEnc).crossRoleAdv WireMsg.role
      (Auth.transplant i collidingSpend collidingRefund) = 1 :=
  AuthScheme.crossRoleAdv_comap_eq_one hS draftEnc_collision.2.1 draftEnc_collision.2.2 i

/-- Cross-key-aware `crossRoleAdv` form of `roleSepAdv_comap_draftEnc_realistic`. -/
theorem crossRoleAdv_comap_draftEnc_realistic {S : AuthScheme I K P OctetString T} (hS : S.Complete)
    (i : I) :
    (S.comap draftEnc).crossRoleAdv WireMsg.role
      (Auth.transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  AuthScheme.crossRoleAdv_comap_eq_one hS draftEnc_realistic_collision.2.1
    draftEnc_realistic_collision.2.2.2.2.2 i

/-! ### Proposed presentation-binding `challenge_digest` and receipt encodings

The definitions below transcribe the proposed "Presentation Binding" section (proposed anchor
`presentation-binding`, ahead of the in-repo `draft-authors-mole-moderator-protocol.md`), keeping
the existing `WireMsg` and `draftEnc` above intact as the transcription of the in-repo draft:

```
DerivePresentationDigest (Credential):
  SHA-256("MOLE-Credential-Presentation-v1" || 0x00 ||
          I2OSP(len(spend_context), 2) || spend_context || presentation_binding)

Endorsement presentation (non-issuance):
  SHA-256("MOLE-Endorsement-Presentation-v1" || 0x00 ||
          redemption_context || presentation_binding)

Receipt:
  fields  = I2OSP(len(spend_context), 2) || spend_context ||
            I2OSP(len(nullifier), 2) || nullifier || presentation_binding
  receipt = fields || HMAC(k, "MOLE-Receipt-v1" || 0x00 || fields)
```
-/

/-- Parse an octet string as a two-octet-length-bounded `Field`, rejecting lengths `≥ 65536`
(matching RFC 8017 `I2OSP(len, 2)` and the rule that a `spend_context` or `sender_id` longer than
65535 octets is rejected). -/
def parseField (bs : OctetString) : Option Field :=
  if h : bs.length < 65536 then some ⟨bs, h⟩ else none

/-- `parseField bs = some f` iff `f.val = bs` (which implies `bs.length < 65536`). -/
@[simp] theorem parseField_eq_some_iff {bs : OctetString} {f : Field} :
    parseField bs = some f ↔ f.val = bs := by
  unfold parseField
  split_ifs with h
  · constructor
    · intro heq; exact congrArg Subtype.val (Option.some.inj heq).symm
    · intro heq; exact congrArg some (Subtype.ext heq.symm)
  · constructor
    · intro heq; cases heq
    · intro heq; exact absurd (heq ▸ f.property) h

/-- `parseField bs` rejects iff `65536 ≤ bs.length`. -/
@[simp] theorem parseField_eq_none_iff {bs : OctetString} :
    parseField bs = none ↔ 65536 ≤ bs.length := by
  unfold parseField
  split_ifs with h
  · simp [h]
  · simp [Nat.le_of_not_lt h]

/-- Parse a decoded `presentation_binding` octet string, accepting iff it is exactly 32 octets. -/
def parsePresentationBinding (bs : OctetString) : Option PresentationBinding :=
  if h : bs.length = 32 then some (FixedBytes.ofListExact bs h) else none

/-- `parsePresentationBinding bs = some pb` iff `pb.toList = bs`. -/
@[simp] theorem parsePresentationBinding_eq_some_iff {bs : OctetString}
    {pb : PresentationBinding} :
    parsePresentationBinding bs = some pb ↔ pb.toList = bs := by
  unfold parsePresentationBinding
  split_ifs with h
  · constructor
    · intro heq
      rw [← Option.some.inj heq, FixedBytes.toList_ofListExact]
    · intro heq
      refine congrArg some (List.ofFn_injective ?_)
      change (FixedBytes.ofListExact bs h).toList = pb.toList
      rw [FixedBytes.toList_ofListExact, heq]
  · constructor
    · intro heq; cases heq
    · intro heq
      exact absurd (heq ▸ FixedBytes.length_toList pb) h

/-- `parsePresentationBinding bs` rejects iff `bs.length ≠ 32`. -/
@[simp] theorem parsePresentationBinding_eq_none_iff {bs : OctetString} :
    parsePresentationBinding bs = none ↔ bs.length ≠ 32 := by
  unfold parsePresentationBinding
  split_ifs with h <;> simp [h]

/-- Round-trip: `parsePresentationBinding` recovers every 32-octet `PresentationBinding`. -/
@[simp] theorem parsePresentationBinding_toList (pb : PresentationBinding) :
    parsePresentationBinding pb.toList = some pb :=
  parsePresentationBinding_eq_some_iff.mpr rfl

/-- The ASCII label `"MOLE-Endorsement-Redemption-Context-v1"` (38 octets) from
`DeriveRedemptionContext` in the Moderator Protocol ("Issuance"). -/
def endorseRedemptionContextLabel : OctetString :=
  asciiOctets "MOLE-Endorsement-Redemption-Context-v1"

/-- The ASCII label `"MOLE-Redemption-Issuance-v1"` (27 octets) from `DeriveChallengeDigest` in the
Moderator Protocol ("Issuance"). -/
def redemptionIssuanceLabel : OctetString :=
  asciiOctets "MOLE-Redemption-Issuance-v1"

/-- The ASCII label `"MOLE-Credential-Presentation-v1"` (31 octets) from the proposed
`DerivePresentationDigest` procedure for Credential presentations. -/
def credPresentationLabel : OctetString :=
  asciiOctets "MOLE-Credential-Presentation-v1"

/-- The ASCII label `"MOLE-Endorsement-Presentation-v1"` (32 octets) for proposed non-issuance
Endorsement presentations carrying a `presentation_binding`. -/
def endorsePresentationLabel : OctetString :=
  asciiOctets "MOLE-Endorsement-Presentation-v1"

/-- `endorseRedemptionContextLabel` is 38 octets long. -/
@[simp] theorem length_endorseRedemptionContextLabel :
    endorseRedemptionContextLabel.length = 38 := by decide

/-- `redemptionIssuanceLabel` is 27 octets long. -/
@[simp] theorem length_redemptionIssuanceLabel :
    redemptionIssuanceLabel.length = 27 := by decide

/-- `credPresentationLabel` is 31 octets long. -/
@[simp] theorem length_credPresentationLabel :
    credPresentationLabel.length = 31 := by decide

/-- `endorsePresentationLabel` is 32 octets long. -/
@[simp] theorem length_endorsePresentationLabel :
    endorsePresentationLabel.length = 32 := by decide

/-- `endorseRedemptionContextLabel` contains no zero octet. -/
theorem zero_not_mem_endorseRedemptionContextLabel :
    (0 : Octet) ∉ endorseRedemptionContextLabel := by decide

/-- `redemptionIssuanceLabel` contains no zero octet. -/
theorem zero_not_mem_redemptionIssuanceLabel :
    (0 : Octet) ∉ redemptionIssuanceLabel := by decide

/-- `credPresentationLabel` contains no zero octet. -/
theorem zero_not_mem_credPresentationLabel :
    (0 : Octet) ∉ credPresentationLabel := by decide

/-- `endorsePresentationLabel` contains no zero octet. -/
theorem zero_not_mem_endorsePresentationLabel :
    (0 : Octet) ∉ endorsePresentationLabel := by decide

/-- The hash input of `DerivePresentationDigest` for Credential presentations:
`"MOLE-Credential-Presentation-v1" || 0x00 || I2OSP(len(spend_context), 2) || spend_context ||
presentation_binding`. -/
def credPresentationInput (spendContext : Field) (pb : PresentationBinding) : OctetString :=
  credPresentationLabel ++ (0 :: (lp spendContext ++ pb.toList))

/-- The length of `credPresentationInput sc pb` is `66 + sc.val.length`
(`31` label + `1` NUL + `2` length + `sc.val.length` + `32` binding). -/
@[simp] theorem length_credPresentationInput (spendContext : Field) (pb : PresentationBinding) :
    (credPresentationInput spendContext pb).length = 66 + spendContext.val.length := by
  simp only [credPresentationInput, List.length_append, length_credPresentationLabel,
    List.length_cons, length_lp, FixedBytes.length_toList]
  omega

/-- Fallible wire-level builder for `credPresentationInput`: rejects a `spend_context` longer than
65535 octets or a missing/non-32-octet `presentation_binding`. -/
def credPresentationInput? (spendContext : OctetString) (pb? : Option OctetString) :
    Option OctetString := do
  let sc ← parseField spendContext
  let rawPb ← pb?
  let pb ← parsePresentationBinding rawPb
  pure (credPresentationInput sc pb)

/-- `credPresentationInput?` succeeds iff `spendContext.length < 65536` and `pb?` is present with
length exactly `32`. -/
theorem credPresentationInput?_isSome_iff (spendContext : OctetString)
    (pb? : Option OctetString) :
    (credPresentationInput? spendContext pb?).isSome = true ↔
      spendContext.length < 65536 ∧ ∃ raw, pb? = some raw ∧ raw.length = 32 := by
  unfold credPresentationInput? parseField parsePresentationBinding
  split_ifs with hsc
  · cases pb? with
    | none => simp [hsc]
    | some raw =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      split_ifs with hpb <;> simp [hsc, hpb]
  · simp [hsc]

/-- `credPresentationInput?` rejects any `spend_context` longer than 65535 octets. -/
theorem credPresentationInput?_rejects_oversized {spendContext : OctetString}
    (h : 65536 ≤ spendContext.length) (pb? : Option OctetString) :
    credPresentationInput? spendContext pb? = none := by
  rw [← Option.not_isSome_iff_eq_none, credPresentationInput?_isSome_iff]
  rintro ⟨hlt, -⟩
  omega

/-- `credPresentationInput?` rejects a missing `presentation_binding`. -/
theorem credPresentationInput?_rejects_missing_pb (spendContext : OctetString) :
    credPresentationInput? spendContext none = none := by
  rw [← Option.not_isSome_iff_eq_none, credPresentationInput?_isSome_iff]
  rintro ⟨-, _, h, -⟩
  cases h

/-- `credPresentationInput?` rejects a `presentation_binding` whose decoded length is not 32. -/
theorem credPresentationInput?_rejects_bad_pb_len (spendContext : OctetString)
    {raw : OctetString} (h : raw.length ≠ 32) :
    credPresentationInput? spendContext (some raw) = none := by
  rw [← Option.not_isSome_iff_eq_none, credPresentationInput?_isSome_iff]
  rintro ⟨-, _, heq, hlen⟩
  exact h (Option.some.inj heq ▸ hlen)

/-- `DerivePresentationDigest`: apply a 32-octet hash (such as SHA-256) to
`credPresentationInput spendContext pb`. -/
def derivePresentationDigest (hash : OctetString → ChallengeDigest)
    (spendContext : Field) (pb : PresentationBinding) : ChallengeDigest :=
  hash (credPresentationInput spendContext pb)

/-- **Prefix-freeness of `credPresentationInput`.** Because `spend_context` is length-prefixed and
`presentation_binding` is fixed at 32 octets, `credPresentationInput` splits uniquely off the front
of any octet string. -/
theorem credPresentationInput_append_inj {sc₁ sc₂ : Field} {pb₁ pb₂ : PresentationBinding}
    {rest₁ rest₂ : OctetString}
    (h : credPresentationInput sc₁ pb₁ ++ rest₁ = credPresentationInput sc₂ pb₂ ++ rest₂) :
    sc₁ = sc₂ ∧ pb₁ = pb₂ ∧ rest₁ = rest₂ := by
  simp only [credPresentationInput, List.append_assoc, List.cons_append,
    List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hsc, htail⟩ := lp_append_inj h
  obtain ⟨hpb, hrest⟩ := List.append_inj htail (by simp)
  exact ⟨hsc, List.ofFn_injective hpb, hrest⟩

/-- `credPresentationInput` uniquely determines `spend_context` and `presentation_binding`. -/
theorem credPresentationInput_inj {sc₁ sc₂ : Field} {pb₁ pb₂ : PresentationBinding}
    (h : credPresentationInput sc₁ pb₁ = credPresentationInput sc₂ pb₂) :
    sc₁ = sc₂ ∧ pb₁ = pb₂ := by
  obtain ⟨hsc, hpb, -⟩ := credPresentationInput_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  exact ⟨hsc, hpb⟩

/-- **`credPresentationInput` is injective** on `Field × PresentationBinding` (including an empty
`spend_context`, which stays distinct from every non-empty `spend_context`). -/
theorem credPresentationInput_injective :
    Function.Injective fun p : Field × PresentationBinding => credPresentationInput p.1 p.2 := by
  rintro ⟨sc₁, pb₁⟩ ⟨sc₂, pb₂⟩ h
  obtain ⟨rfl, rfl⟩ := credPresentationInput_inj h
  rfl

/-- The hash input for a non-issuance Endorsement presentation carrying a `presentation_binding`:
`"MOLE-Endorsement-Presentation-v1" || 0x00 || redemption_context || presentation_binding`. -/
def endorsePresentationInput (redemptionContext : OctetString) (pb : PresentationBinding) :
    OctetString :=
  endorsePresentationLabel ++ (0 :: (redemptionContext ++ pb.toList))

/-- `endorsePresentationInput` specialized to the 16-octet `RedemptionContext` produced by
`DeriveRedemptionContext`. -/
def endorsePresentationInput16 (rc : RedemptionContext) (pb : PresentationBinding) : OctetString :=
  endorsePresentationInput rc.toList pb

/-- The length of `endorsePresentationInput rc pb` is `65 + rc.length`. -/
@[simp] theorem length_endorsePresentationInput (rc : OctetString) (pb : PresentationBinding) :
    (endorsePresentationInput rc pb).length = 65 + rc.length := by
  simp only [endorsePresentationInput, List.length_append, length_endorsePresentationLabel,
    List.length_cons, FixedBytes.length_toList]
  omega

/-- `endorsePresentationInput16` is always `81` octets long (`32 + 1 + 16 + 32`). -/
@[simp] theorem length_endorsePresentationInput16 (rc : RedemptionContext)
    (pb : PresentationBinding) :
    (endorsePresentationInput16 rc pb).length = 81 := by
  simp [endorsePresentationInput16]

/-- Apply a 32-octet hash (such as SHA-256) to `endorsePresentationInput rc pb`. -/
def deriveEndorsementPresentationDigest (hash : OctetString → ChallengeDigest)
    (redemptionContext : OctetString) (pb : PresentationBinding) : ChallengeDigest :=
  hash (endorsePresentationInput redemptionContext pb)

/-- `endorsePresentationInput` uniquely determines both `redemption_context` (even for
arbitrary-length `redemption_context`) and `presentation_binding`, because the trailing
`presentation_binding` has fixed length 32. -/
theorem endorsePresentationInput_inj {rc₁ rc₂ : OctetString} {pb₁ pb₂ : PresentationBinding}
    (h : endorsePresentationInput rc₁ pb₁ = endorsePresentationInput rc₂ pb₂) :
    rc₁ = rc₂ ∧ pb₁ = pb₂ := by
  simp only [endorsePresentationInput, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hrc, hpb⟩ := List.append_inj' h (by simp)
  exact ⟨hrc, List.ofFn_injective hpb⟩

/-- **`endorsePresentationInput` is injective** on `OctetString × PresentationBinding`. -/
theorem endorsePresentationInput_injective :
    Function.Injective fun p : OctetString × PresentationBinding =>
      endorsePresentationInput p.1 p.2 := by
  rintro ⟨rc₁, pb₁⟩ ⟨rc₂, pb₂⟩ h
  obtain ⟨rfl, rfl⟩ := endorsePresentationInput_inj h
  rfl

/-- **Prefix-freeness of `endorsePresentationInput16`.** With a 16-octet `RedemptionContext` and a
32-octet `PresentationBinding`, `endorsePresentationInput16` splits uniquely off the front of any
octet string. -/
theorem endorsePresentationInput16_append_inj {rc₁ rc₂ : RedemptionContext}
    {pb₁ pb₂ : PresentationBinding} {rest₁ rest₂ : OctetString}
    (h : endorsePresentationInput16 rc₁ pb₁ ++ rest₁ =
      endorsePresentationInput16 rc₂ pb₂ ++ rest₂) :
    rc₁ = rc₂ ∧ pb₁ = pb₂ ∧ rest₁ = rest₂ := by
  obtain ⟨hpre, hrest⟩ := List.append_inj h (by simp)
  obtain ⟨hrc, hpb⟩ := endorsePresentationInput_inj hpre
  exact ⟨List.ofFn_injective hrc, hpb, hrest⟩

/-- `endorsePresentationInput16` is injective on `RedemptionContext × PresentationBinding`. -/
theorem endorsePresentationInput16_injective :
    Function.Injective fun p : RedemptionContext × PresentationBinding =>
      endorsePresentationInput16 p.1 p.2 := by
  rintro ⟨rc₁, pb₁⟩ ⟨rc₂, pb₂⟩ h
  obtain ⟨rfl, rfl, -⟩ := endorsePresentationInput16_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  rfl

/-- **Necessity of fixing `presentation_binding` (or `redemption_context`) length.** Because
`endorsePresentationInput` puts no length prefix on `redemption_context`, letting both
`redemption_context` and `presentation_binding` vary in length lets an octet slide across the
boundary. -/
theorem endorsePresentationInput_collision_varLen :
    let raw (rc pb : OctetString) := endorsePresentationLabel ++ (0 :: (rc ++ pb))
    (([1] : OctetString), ([] : OctetString)) ≠ ([], [1]) ∧ raw [1] [] = raw [] [1] :=
  ⟨by decide, by decide⟩

/-- The hash input of `DeriveChallengeDigest` for Credential-issuance Endorsement redemptions
(Moderator Protocol, "Issuance"):
`"MOLE-Redemption-Issuance-v1" || 0x00 || redemption_context || I2OSP(len(issuance_request), 4) ||
issuance_request`. -/
def redemptionIssuanceInput (redemptionContext issuanceRequest : OctetString) : OctetString :=
  redemptionIssuanceLabel ++
    (0 :: (redemptionContext ++ (i2osp 4 issuanceRequest.length ++ issuanceRequest)))

/-- `redemptionIssuanceInput` is injective whenever the two `redemption_context` values have the
same length (for example, 16 octets from `DeriveRedemptionContext`). -/
theorem redemptionIssuanceInput_inj {rc₁ rc₂ req₁ req₂ : OctetString}
    (hrc : rc₁.length = rc₂.length)
    (h : redemptionIssuanceInput rc₁ req₁ = redemptionIssuanceInput rc₂ req₂) :
    rc₁ = rc₂ ∧ req₁ = req₂ := by
  simp only [redemptionIssuanceInput, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨h₁, hrest⟩ := List.append_inj h hrc
  obtain ⟨-, h₂⟩ := List.append_inj hrest (by rw [length_i2osp, length_i2osp])
  exact ⟨h₁, h₂⟩

/-! #### Receipt fields and wire messages carrying `presentation_binding` -/

/-- The proposed receipt `fields` octet string covering `spend_context`, `nullifier`, and the
32-octet `presentation_binding`:
`I2OSP(len(spend_context), 2) || spend_context || I2OSP(len(nullifier), 2) || nullifier ||
presentation_binding`. -/
def receiptFields (spendContext nullifier : Field) (pb : PresentationBinding) : OctetString :=
  lp spendContext ++ (lp nullifier ++ pb.toList)

/-- The length of `receiptFields sc nf pb` is `36 + sc.val.length + nf.val.length`. -/
@[simp] theorem length_receiptFields (spendContext nullifier : Field) (pb : PresentationBinding) :
    (receiptFields spendContext nullifier pb).length =
      36 + spendContext.val.length + nullifier.val.length := by
  simp only [receiptFields, List.length_append, length_lp, FixedBytes.length_toList]
  omega

/-- The proposed receipt MAC input: `"MOLE-Receipt-v1" || 0x00 || receiptFields sc nf pb`. -/
def receiptMacInput (spendContext nullifier : Field) (pb : PresentationBinding) : OctetString :=
  asciiRoleLabel .receipt ++ (0 :: receiptFields spendContext nullifier pb)

/-- The proposed wire receipt: `fields || tag` (with `tag = HMAC(k, receiptMacInput sc nf pb)` in
the shared-key MAC example). -/
def receiptWire (spendContext nullifier : Field) (pb : PresentationBinding) (tag : OctetString) :
    OctetString :=
  receiptFields spendContext nullifier pb ++ tag

/-- **Prefix-freeness of `receiptFields`.** Because `spend_context` and `nullifier` carry two-octet
length prefixes and `presentation_binding` is fixed at 32 octets, `receiptFields` splits uniquely
off the front of any trailing octet string (such as an unprefixed, even variable-length, MAC or
signature tag). -/
theorem receiptFields_append_inj {sc₁ sc₂ nf₁ nf₂ : Field} {pb₁ pb₂ : PresentationBinding}
    {rest₁ rest₂ : OctetString}
    (h : receiptFields sc₁ nf₁ pb₁ ++ rest₁ = receiptFields sc₂ nf₂ pb₂ ++ rest₂) :
    sc₁ = sc₂ ∧ nf₁ = nf₂ ∧ pb₁ = pb₂ ∧ rest₁ = rest₂ := by
  simp only [receiptFields, List.append_assoc] at h
  obtain ⟨hsc, h₁⟩ := lp_append_inj h
  obtain ⟨hnf, h₂⟩ := lp_append_inj h₁
  obtain ⟨hpb, hrest⟩ := List.append_inj h₂ (by simp)
  exact ⟨hsc, hnf, List.ofFn_injective hpb, hrest⟩

/-- `receiptFields` uniquely determines `spend_context`, `nullifier`, and `presentation_binding`. -/
theorem receiptFields_inj {sc₁ sc₂ nf₁ nf₂ : Field} {pb₁ pb₂ : PresentationBinding}
    (h : receiptFields sc₁ nf₁ pb₁ = receiptFields sc₂ nf₂ pb₂) :
    sc₁ = sc₂ ∧ nf₁ = nf₂ ∧ pb₁ = pb₂ := by
  obtain ⟨hsc, hnf, hpb, -⟩ := receiptFields_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  exact ⟨hsc, hnf, hpb⟩

/-- **`receiptFields` is injective** on `Field × Field × PresentationBinding`. -/
theorem receiptFields_injective :
    Function.Injective fun p : Field × Field × PresentationBinding =>
      receiptFields p.1 p.2.1 p.2.2 := by
  rintro ⟨sc₁, nf₁, pb₁⟩ ⟨sc₂, nf₂, pb₂⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := receiptFields_inj h
  rfl

/-- **`receiptWire` (`fields || tag`) is injective** even for variable-length tags, because
`receiptFields` is prefix-free. -/
theorem receiptWire_inj {sc₁ sc₂ nf₁ nf₂ : Field} {pb₁ pb₂ : PresentationBinding}
    {t₁ t₂ : OctetString}
    (h : receiptWire sc₁ nf₁ pb₁ t₁ = receiptWire sc₂ nf₂ pb₂ t₂) :
    sc₁ = sc₂ ∧ nf₁ = nf₂ ∧ pb₁ = pb₂ ∧ t₁ = t₂ :=
  receiptFields_append_inj h

/-- `receiptMacInput` is prefix-free. -/
theorem receiptMacInput_append_inj {sc₁ sc₂ nf₁ nf₂ : Field} {pb₁ pb₂ : PresentationBinding}
    {rest₁ rest₂ : OctetString}
    (h : receiptMacInput sc₁ nf₁ pb₁ ++ rest₁ = receiptMacInput sc₂ nf₂ pb₂ ++ rest₂) :
    sc₁ = sc₂ ∧ nf₁ = nf₂ ∧ pb₁ = pb₂ ∧ rest₁ = rest₂ := by
  simp only [receiptMacInput, List.append_assoc, List.cons_append, List.append_cancel_left_eq,
    List.cons.injEq, true_and] at h
  exact receiptFields_append_inj h

/-- **`receiptMacInput` is injective** on `Field × Field × PresentationBinding`. -/
theorem receiptMacInput_injective :
    Function.Injective fun p : Field × Field × PresentationBinding =>
      receiptMacInput p.1 p.2.1 p.2.2 := by
  rintro ⟨sc₁, nf₁, pb₁⟩ ⟨sc₂, nf₂, pb₂⟩ h
  obtain ⟨rfl, rfl, rfl, -⟩ := receiptMacInput_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  rfl

/-- A receipt carrying a 32-octet `presentation_binding` never shares `fields` with a legacy
two-field receipt `lp sc' ++ lp nf'` (the remaining 32 octets cannot equal `[]`). -/
theorem receiptFields_ne_legacy (sc nf sc' nf' : Field) (pb : PresentationBinding) :
    receiptFields sc nf pb ≠ lp sc' ++ lp nf' := by
  intro h
  have h' : lp sc ++ (lp nf ++ pb.toList) = lp sc' ++ (lp nf' ++ []) := by
    simpa [receiptFields] using h
  obtain ⟨-, h₁⟩ := lp_append_inj h'
  obtain ⟨-, h₂⟩ := lp_append_inj h₁
  have hlen := congrArg List.length h₂
  simp at hlen

/-- **Necessity of fixing `presentation_binding` length in `receiptWire`.** Because
`presentation_binding` has no length prefix in `fields`, letting both `presentation_binding` and
`tag` vary in length lets an octet shift from `presentation_binding` into `tag`. -/
theorem receiptWire_collision_varPb (sc nf : Field) :
    let raw (pb tag : OctetString) := (lp sc ++ (lp nf ++ pb)) ++ tag
    (([1] : OctetString), ([] : OctetString)) ≠ ([], [1]) ∧ raw [1] [] = raw [] [1] :=
  ⟨by decide, by simp [List.append_assoc]⟩

/-- The three-role authenticated wire message updated for the proposed `presentation-binding`
section: `.receipt` includes the 32-octet `presentationBinding`. -/
inductive PresWireMsg where
  /-- Spend-context input: spend, top-up bound, Moderator URL, Relying Party origin, and nonce. -/
  | spend (spend maxTopUp : U32) (moderatorUrl origin nonce : Field)
  /-- Receipt input: spend context, presentation nullifier, and 32-octet presentation binding. -/
  | receipt (spendContext nullifier : Field) (presentationBinding : PresentationBinding)
  /-- Refund-context input: refund amount and receipt bytes. -/
  | refund (amount : U32) (receipt : Field)
  deriving DecidableEq

/-- The `AuthRole` of a `PresWireMsg`. -/
def PresWireMsg.role : PresWireMsg → AuthRole
  | .spend .. => .spendContext
  | .receipt .. => .receipt
  | .refund .. => .refundContext

/-- Whether a `PresWireMsg` uses 16-bit amounts and (for receipts) a non-empty `spendContext`. -/
def PresWireMsg.IsU16Nonempty : PresWireMsg → Prop
  | .spend s t _ _ _ => s.val < 65536 ∧ t.val < 65536
  | .receipt c _ _ => 0 < c.val.length
  | .refund a _ => a.val < 65536

/-- Untagged two-octet-length body encoding of `PresWireMsg` (unprefixed trailing nonce on `.spend`,
`receiptFields` on `.receipt`). -/
def presDraftEnc : PresWireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ n.val)))
  | .receipt c nf pb => receiptFields c nf pb
  | .refund a r => i2osp 4 a.val ++ lp r

/-- Single-octet-tagged body of `PresWireMsg` (with length-prefixed nonce on `.spend` and
`receiptFields` on `.receipt`). -/
def presTaggedBody : PresWireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ lp n)))
  | .receipt c nf pb => receiptFields c nf pb
  | .refund a r => i2osp 4 a.val ++ lp r

/-- Single-octet-labelled domain-separated encoding of `PresWireMsg`. -/
def presTaggedEnc (x : PresWireMsg) : OctetString := roleOctet x.role :: 0 :: presTaggedBody x

/-- ASCII-labelled domain-separated encoding of `PresWireMsg`:
`asciiRoleLabel x.role || 0x00 || presDraftEnc x`. On `.receipt`, this equals `receiptMacInput`. -/
def presAsciiTaggedEnc (x : PresWireMsg) : OctetString :=
  asciiRoleLabel x.role ++ 0 :: presDraftEnc x

/-- On `.receipt`, `presAsciiTaggedEnc` is definitionally `receiptMacInput`. -/
@[simp] theorem presAsciiTaggedEnc_receipt (sc nf : Field) (pb : PresentationBinding) :
    presAsciiTaggedEnc (.receipt sc nf pb) = receiptMacInput sc nf pb := rfl

/-- Within a single role, `presDraftEnc` is injective. -/
theorem presDraftEnc_injective_of_role {x y : PresWireMsg} (hrole : x.role = y.role)
    (h : presDraftEnc x = presDraftEnc y) : x = y := by
  cases x with
  | spend s t url o n =>
    cases y with
    | spend s' t' url' o' n' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      obtain ⟨rfl, h₂⟩ := amount_append_inj h₁
      obtain ⟨rfl, h₃⟩ := lp_append_inj h₂
      obtain ⟨rfl, h₄⟩ := lp_append_inj h₃
      rw [Subtype.ext h₄]
    | receipt | refund => cases hrole
  | receipt c nf pb =>
    cases y with
    | receipt c' nf' pb' =>
      obtain ⟨rfl, rfl, rfl⟩ := receiptFields_inj h
      rfl
    | spend | refund => cases hrole
  | refund a r =>
    cases y with
    | refund a' r' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      rw [lp_inj h₁]
    | spend | receipt => cases hrole

/-- On `U16` amounts with non-empty `spendContext`, untagged `presDraftEnc` is injective across all
three roles (for the same fragile leading-`00 00` reason as `draftEnc_injective_of_u16`). -/
theorem presDraftEnc_injective_of_u16 {x y : PresWireMsg}
    (hx : x.IsU16Nonempty) (hy : y.IsU16Nonempty) (h : presDraftEnc x = presDraftEnc y) :
    x = y := by
  have hzero_ne_lp : ∀ {a : U32} {c : Field} {s s' : OctetString},
      a.val < 65536 → 0 < c.val.length → i2osp 4 a.val ++ s = lp c ++ s' → False := by
    intro a c s s' ha hc heq
    rw [i2osp_four_of_lt ha, lp, List.append_assoc, List.append_assoc] at heq
    have h0 := (i2osp_append_inj (n := 2) (by decide) c.property heq).1
    omega
  have hspend_ne_refund : ∀ {s t a : U32} {url o n r : Field},
      t.val < 65536 →
      presDraftEnc (.spend s t url o n) = presDraftEnc (.refund a r) → False := by
    intro s t a url o n r ht heq
    obtain ⟨-, h₁⟩ := amount_append_inj heq
    rw [i2osp_four_of_lt ht, lp, List.append_assoc] at h₁
    obtain ⟨hlen, hrest⟩ := i2osp_append_inj (n := 2) (by decide) r.property h₁
    have hlen' := congrArg List.length hrest
    simp only [List.length_append, length_i2osp, length_lp] at hlen'
    omega
  cases x with
  | spend =>
    cases y with
    | spend => exact presDraftEnc_injective_of_role rfl h
    | receipt => exact (hzero_ne_lp hx.1 hy h).elim
    | refund => exact (hspend_ne_refund hx.2 h).elim
  | receipt =>
    cases y with
    | spend => exact (hzero_ne_lp hy.1 hx h.symm).elim
    | receipt => exact presDraftEnc_injective_of_role rfl h
    | refund => exact (hzero_ne_lp hy hx h.symm).elim
  | refund =>
    cases y with
    | spend => exact (hspend_ne_refund hy.2 h.symm).elim
    | receipt => exact (hzero_ne_lp hx hy h).elim
    | refund => exact presDraftEnc_injective_of_role rfl h

/-- **Empty-`spendContext` `U16` collision persists under untagged `presDraftEnc`.** Without the
`"MOLE-Receipt-v1"` / `"MOLE-Refund-Context-v1"` role labels, `.receipt [] [0, 32] pb` and
`.refund 2 pb` share the exact same 38-octet encoding for every `pb : PresentationBinding`
(motivating `presAsciiTaggedEnc`, especially if empty spend contexts are ever permitted). -/
theorem presDraftEnc_empty_ctx_collision (pb : PresentationBinding) :
    let x : PresWireMsg := .receipt Field.empty ⟨[0, 32], by decide⟩ pb
    let y : PresWireMsg := .refund 2 ⟨pb.toList, by simp⟩
    x.role ≠ y.role ∧ presDraftEnc x = presDraftEnc y := by
  refine ⟨by simp [PresWireMsg.role], ?_⟩
  have hpre : i2osp 2 0 ++ (i2osp 2 2 ++ ([0, 32] : OctetString)) =
      i2osp 4 2 ++ i2osp 2 32 := by decide
  simp only [presDraftEnc, receiptFields, lp, Field.empty, List.length_nil, List.append_nil,
    List.length_cons, Nat.reduceAdd, FixedBytes.length_toList, ← List.append_assoc]
  have hpre' : i2osp 2 0 ++ i2osp 2 2 ++ ([0, 32] : OctetString) =
      i2osp 4 2 ++ i2osp 2 32 := by simpa [List.append_assoc] using hpre
  rw [show (2 : U32).val = 2 from rfl, hpre']

/-- `presTaggedEnc` is prefix-free across all three roles. -/
theorem presTaggedEnc_append_inj {x y : PresWireMsg} {s₁ s₂ : OctetString}
    (h : presTaggedEnc x ++ s₁ = presTaggedEnc y ++ s₂) : x = y ∧ s₁ = s₂ := by
  simp only [presTaggedEnc, List.cons_append, List.cons.injEq, true_and] at h
  have hrole := roleOctet_injective h.1
  have hb := h.2
  cases x with
  | spend =>
    cases y with
    | spend =>
      simp only [presTaggedBody, List.append_assoc] at hb
      obtain ⟨rfl, hb₁⟩ := amount_append_inj hb
      obtain ⟨rfl, hb₂⟩ := amount_append_inj hb₁
      obtain ⟨rfl, hb₃⟩ := lp_append_inj hb₂
      obtain ⟨rfl, hb₄⟩ := lp_append_inj hb₃
      obtain ⟨rfl, hs⟩ := lp_append_inj hb₄
      exact ⟨rfl, hs⟩
    | receipt | refund => cases hrole
  | receipt =>
    cases y with
    | receipt =>
      obtain ⟨rfl, rfl, rfl, hs⟩ := receiptFields_append_inj hb
      exact ⟨rfl, hs⟩
    | spend | refund => cases hrole
  | refund =>
    cases y with
    | refund =>
      simp only [presTaggedBody, List.append_assoc] at hb
      obtain ⟨rfl, hb₁⟩ := amount_append_inj hb
      obtain ⟨rfl, hs⟩ := lp_append_inj hb₁
      exact ⟨rfl, hs⟩
    | spend | receipt => cases hrole

/-- **`presTaggedEnc` is unconditionally injective** across and within all three roles. -/
theorem presTaggedEnc_injective : Function.Injective presTaggedEnc := fun _ _ h =>
  (presTaggedEnc_append_inj (s₁ := []) (s₂ := []) (by simpa using h)).1

/-- **`presAsciiTaggedEnc` is unconditionally injective** across and within all three roles
(including empty `spend_context` and full `U32` amounts). -/
theorem presAsciiTaggedEnc_injective : Function.Injective presAsciiTaggedEnc := by
  intro x y h
  obtain ⟨hl, hb⟩ := append_zero_cons_inj (zero_not_mem_asciiRoleLabel x.role)
    (zero_not_mem_asciiRoleLabel y.role) h
  exact presDraftEnc_injective_of_role (asciiRoleLabel_injective hl) hb

/-- A `presentation_binding`-carrying `receiptMacInput` never collides with any legacy
`asciiTaggedEnc` message (even a legacy `.receipt` sharing the `"MOLE-Receipt-v1"` label). -/
theorem receiptMacInput_ne_asciiTaggedEnc (sc nf : Field) (pb : PresentationBinding)
    (y : WireMsg) : receiptMacInput sc nf pb ≠ asciiTaggedEnc y := by
  intro h
  obtain ⟨hl, hb⟩ := append_zero_cons_inj (zero_not_mem_asciiRoleLabel .receipt)
    (zero_not_mem_asciiRoleLabel y.role) h
  have hrole := asciiRoleLabel_injective hl
  cases y with
  | spend | refund => cases hrole
  | receipt sc' nf' => exact receiptFields_ne_legacy sc nf sc' nf' pb hb

/-! #### Domain separation of presentation-binding hash inputs -/

/-- Credential presentation and non-issuance Endorsement presentation hash inputs never collide. -/
theorem credPresentationInput_ne_endorsePresentationInput (sc : Field)
    (pb₁ pb₂ : PresentationBinding) (rc : OctetString) :
    credPresentationInput sc pb₁ ≠ endorsePresentationInput rc pb₂ :=
  labeled_ne_of_label_ne _ _ zero_not_mem_credPresentationLabel
    zero_not_mem_endorsePresentationLabel (by decide)

/-- Credential presentation and Credential-issuance (`DeriveChallengeDigest`) hash inputs never
collide. -/
theorem credPresentationInput_ne_redemptionIssuanceInput (sc : Field) (pb : PresentationBinding)
    (rc req : OctetString) :
    credPresentationInput sc pb ≠ redemptionIssuanceInput rc req :=
  labeled_ne_of_label_ne _ _ zero_not_mem_credPresentationLabel
    zero_not_mem_redemptionIssuanceLabel (by decide)

/-- Non-issuance Endorsement presentation and Credential-issuance (`DeriveChallengeDigest`) hash
inputs never collide, keeping Endorsement Tokens for the two purposes apart. -/
theorem endorsePresentationInput_ne_redemptionIssuanceInput (rc₁ rc₂ req : OctetString)
    (pb : PresentationBinding) :
    endorsePresentationInput rc₁ pb ≠ redemptionIssuanceInput rc₂ req :=
  labeled_ne_of_label_ne _ _ zero_not_mem_endorsePresentationLabel
    zero_not_mem_redemptionIssuanceLabel (by decide)

/-- Credential presentation hash inputs never collide with `DeriveRedemptionContext` inputs. -/
theorem credPresentationInput_ne_redemptionContext (sc : Field) (pb : PresentationBinding)
    (rest : OctetString) :
    credPresentationInput sc pb ≠ endorseRedemptionContextLabel ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_credPresentationLabel
    zero_not_mem_endorseRedemptionContextLabel (by decide)

/-- Non-issuance Endorsement presentation hash inputs never collide with `DeriveRedemptionContext`
inputs. -/
theorem endorsePresentationInput_ne_redemptionContext (rc rest : OctetString)
    (pb : PresentationBinding) :
    endorsePresentationInput rc pb ≠ endorseRedemptionContextLabel ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_endorsePresentationLabel
    zero_not_mem_endorseRedemptionContextLabel (by decide)

/-- Credential presentation hash inputs never collide with any `asciiRoleLabel`-prefixed MAC input
(covering `asciiTaggedEnc`, `presAsciiTaggedEnc`, and `receiptMacInput`). -/
theorem credPresentationInput_ne_asciiRole (sc : Field) (pb : PresentationBinding)
    (r : AuthRole) (rest : OctetString) :
    credPresentationInput sc pb ≠ asciiRoleLabel r ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_credPresentationLabel
    (zero_not_mem_asciiRoleLabel r) (by cases r <;> decide)

/-- Non-issuance Endorsement presentation hash inputs never collide with any
`asciiRoleLabel`-prefixed MAC input (covering `asciiTaggedEnc`, `presAsciiTaggedEnc`, and
`receiptMacInput`). -/
theorem endorsePresentationInput_ne_asciiRole (rc : OctetString) (pb : PresentationBinding)
    (r : AuthRole) (rest : OctetString) :
    endorsePresentationInput rc pb ≠ asciiRoleLabel r ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_endorsePresentationLabel
    (zero_not_mem_asciiRoleLabel r) (by cases r <;> decide)

/-- `credPresentationInput` never collides with `presAsciiTaggedEnc` in any role. -/
theorem credPresentationInput_ne_presAsciiTaggedEnc (sc : Field) (pb : PresentationBinding)
    (x : PresWireMsg) : credPresentationInput sc pb ≠ presAsciiTaggedEnc x :=
  credPresentationInput_ne_asciiRole sc pb x.role (presDraftEnc x)

/-- `endorsePresentationInput` never collides with `presAsciiTaggedEnc` in any role. -/
theorem endorsePresentationInput_ne_presAsciiTaggedEnc (rc : OctetString)
    (pb : PresentationBinding) (x : PresWireMsg) :
    endorsePresentationInput rc pb ≠ presAsciiTaggedEnc x :=
  endorsePresentationInput_ne_asciiRole rc pb x.role (presDraftEnc x)

/-- `credPresentationInput` never collides with `taggedEnc` (octet 0 is `'M' = 77` vs.
`{1, 2, 3}`). -/
theorem credPresentationInput_ne_taggedEnc (sc : Field) (pb : PresentationBinding) (x : WireMsg) :
    credPresentationInput sc pb ≠ taggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (credPresentationInput sc pb)[0]? = credPresentationLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [taggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `endorsePresentationInput` never collides with `taggedEnc` (octet 0 is `'M' = 77` vs.
`{1, 2, 3}`). -/
theorem endorsePresentationInput_ne_taggedEnc (rc : OctetString) (pb : PresentationBinding)
    (x : WireMsg) : endorsePresentationInput rc pb ≠ taggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (endorsePresentationInput rc pb)[0]? = endorsePresentationLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [taggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `credPresentationInput` never collides with `presTaggedEnc`. -/
theorem credPresentationInput_ne_presTaggedEnc (sc : Field) (pb : PresentationBinding)
    (x : PresWireMsg) : credPresentationInput sc pb ≠ presTaggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (credPresentationInput sc pb)[0]? = credPresentationLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [presTaggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `endorsePresentationInput` never collides with `presTaggedEnc`. -/
theorem endorsePresentationInput_ne_presTaggedEnc (rc : OctetString) (pb : PresentationBinding)
    (x : PresWireMsg) : endorsePresentationInput rc pb ≠ presTaggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (endorsePresentationInput rc pb)[0]? = endorsePresentationLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [presTaggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

end MoleSpec.Deploy
