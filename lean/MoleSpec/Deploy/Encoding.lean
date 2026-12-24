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

private theorem append_zero_cons_inj {l₁ l₂ s₁ s₂ : OctetString}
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

/-- Proposed (non-normative) ASCII domain-separation labels for the three authenticated Moderator
Protocol values. These three strings do not appear in the current drafts; they follow the
`"MOLE-...-v1" || 0x00` convention of `DeriveRedemptionContext` and `DeriveChallengeDigest`. -/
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

end MoleSpec.Deploy
