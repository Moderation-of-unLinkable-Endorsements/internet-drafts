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

This module transcribes them, with two-octet lengths, as `draftEnc`. Each of the three is
injective on its own role. Together they are not: nothing says which of the three an octet
string encodes, and an octet string that parses as a refund context can also parse as a spend
context (`draftEnc_collision`). A MAC under one key shared by the three roles therefore accepts
a spend context as a refund context.

`taggedEnc` repairs this in the way the Moderator Protocol derives its own contexts
(`{#issuance}`, `DeriveRedemptionContext`): one octet that names the role, a zero octet, and
every field of variable length preceded by its length. It is injective
(`taggedEnc_injective`).

## Main definitions

* `MoleSpec.Deploy.WireMsg`: the inputs to the authenticator in the three roles, as octet
  strings and 32-bit amounts.
* `MoleSpec.Deploy.draftEnc`: the encoding the draft gives.
* `MoleSpec.Deploy.taggedEnc`: the encoding with a role label.

## Main results

* `MoleSpec.Deploy.draftEnc_collision`: a spend context and a refund context with the same
  encoding under `draftEnc`.
* `MoleSpec.Deploy.draftEnc_injective_of_role`: `draftEnc` is injective on each role.
* `MoleSpec.Deploy.taggedEnc_injective`: `taggedEnc` is injective.
* `MoleSpec.Deploy.roleSepAdv_comap_draftEnc`: any complete authenticator for octet strings,
  used through `draftEnc`, has role-separation advantage one.
-/

@[expose] public section

namespace MoleSpec.Deploy

open Cslib Cslib.Crypto

/-! ### Integers and length-prefixed fields -/

/-- A 32-bit amount, as the spend and refund amounts are on the wire. -/
abbrev U32 : Type := Balance 32

/-- An octet string short enough for its length to fit two octets. -/
abbrev Field : Type := {b : OctetString // b.length < 65536}

/-- The empty field. -/
def Field.empty : Field := ⟨[], by decide⟩

/-- `I2OSP(x, n)`: the `n`-octet big-endian encoding of `x`. -/
def i2osp (n x : ℕ) : OctetString := (natToFixedBytesBE n x).toList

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

/-- A 32-bit amount fits four octets. -/
theorem U32.lt (x : U32) : x.val < 256 ^ 4 := x.isLt

/-- The four-octet encoding of an amount can be split off the front in one way only. -/
theorem amount_append_inj {x y : U32} {s s' : OctetString}
    (h : i2osp 4 x.val ++ s = i2osp 4 y.val ++ s') : x = y ∧ s = s' := by
  obtain ⟨hxy, hs⟩ := i2osp_append_inj x.lt y.lt h
  exact ⟨Fin.ext hxy, hs⟩

/-- A field preceded by its two-octet length. -/
def lp (b : Field) : OctetString := i2osp 2 b.val.length ++ b.val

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

/-! ### The encoding of the draft -/

/-- The octet strings the Moderator Protocol authenticates, with two-octet lengths. The nonce
comes last and has no length. -/
def draftEnc : WireMsg → OctetString
  | .spend s t url o n => i2osp 4 s.val ++ (i2osp 4 t.val ++ (lp url ++ (lp o ++ n.val)))
  | .receipt c nf => lp c ++ lp nf
  | .refund a r => i2osp 4 a.val ++ lp r

/-- A spend context for a spend of zero with a top-up bound of `6 * 2 ^ 16`, an empty URL, an
empty origin and an empty nonce. -/
def collidingSpend : WireMsg := .spend 0 393216 Field.empty Field.empty Field.empty

/-- A refund context for a refund of zero and a receipt of six zero octets. -/
def collidingRefund : WireMsg := .refund 0 ⟨[0, 0, 0, 0, 0, 0], by decide⟩

/-- **The encoding of the draft does not separate roles.** The spend context `collidingSpend`
and the refund context `collidingRefund` are different values of different roles with the same
encoding: the twelve octets `00 00 00 00 00 06 00 00 00 00 00 00`. Read as a spend context, the
octets `00 06 00 00` are the top-up bound; read as a refund context, `00 06` is the length of
the receipt. -/
theorem draftEnc_collision :
    collidingSpend ≠ collidingRefund ∧ collidingSpend.role ≠ collidingRefund.role ∧
      draftEnc collidingSpend = draftEnc collidingRefund := by
  refine ⟨by decide, by decide, by decide⟩

/-- The encoding of the draft is not injective. -/
theorem draftEnc_not_injective : ¬Function.Injective draftEnc := fun h =>
  draftEnc_collision.1 (h draftEnc_collision.2.2)

/-- **Within a role, the encoding of the draft is injective.** Each of the three constructions
can be parsed back: the amounts have a fixed width, every other field but the last has a
length, and the nonce is what remains. -/
theorem draftEnc_injective_of_role {x y : WireMsg} (hrole : x.role = y.role)
    (h : draftEnc x = draftEnc y) : x = y := by
  cases x with
  | spend s t url o n =>
    cases y with
    | spend s' t' url' o' n' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      obtain ⟨rfl, h₂⟩ := amount_append_inj h₁
      obtain ⟨rfl, h₃⟩ := lp_append_inj h₂
      obtain ⟨rfl, h₄⟩ := lp_append_inj h₃
      rw [Subtype.ext h₄]
    | receipt c nf => cases hrole
    | refund a r => cases hrole
  | receipt c nf =>
    cases y with
    | spend s' t' url' o' n' => cases hrole
    | receipt c' nf' =>
      obtain ⟨rfl, h₁⟩ := lp_append_inj h
      rw [lp_inj h₁]
    | refund a r => cases hrole
  | refund a r =>
    cases y with
    | spend s' t' url' o' n' => cases hrole
    | receipt c nf => cases hrole
    | refund a' r' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      rw [lp_inj h₁]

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
the nonce included, preceded by its length. -/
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
  have hrole := roleOctet_injective hrole
  cases x with
  | spend s t url o n =>
    cases y with
    | spend s' t' url' o' n' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      obtain ⟨rfl, h₂⟩ := amount_append_inj h₁
      obtain ⟨rfl, h₃⟩ := lp_append_inj h₂
      obtain ⟨rfl, h₄⟩ := lp_append_inj h₃
      rw [lp_inj h₄]
    | receipt c nf => cases hrole
    | refund a r => cases hrole
  | receipt c nf =>
    cases y with
    | spend s' t' url' o' n' => cases hrole
    | receipt c' nf' =>
      obtain ⟨rfl, h₁⟩ := lp_append_inj h
      rw [lp_inj h₁]
    | refund a r => cases hrole
  | refund a r =>
    cases y with
    | spend s' t' url' o' n' => cases hrole
    | receipt c nf => cases hrole
    | refund a' r' =>
      obtain ⟨rfl, h₁⟩ := amount_append_inj h
      rw [lp_inj h₁]

/-! ### Role confusion, for any authenticator -/

variable {I K P T : Type} [DecidableEq I] [DecidableEq T]

/-- **Role confusion under the encoding of the draft.** Let `S` be any complete authenticator
for octet strings, such as a MAC, used for the three roles through `draftEnc`. The adversary
that asks for a tag on the spend context `collidingSpend` and presents it as a tag on the
refund context `collidingRefund` wins the role-separation game with probability one. -/
theorem roleSepAdv_comap_draftEnc {S : AuthScheme I K P OctetString T} (hS : S.Complete)
    (i : I) :
    (S.comap draftEnc).roleSepAdv WireMsg.role
      (Auth.transplant i collidingSpend collidingRefund) = 1 :=
  AuthScheme.roleSepAdv_comap_eq_one hS draftEnc_collision.2.1 draftEnc_collision.2.2 i

end MoleSpec.Deploy
