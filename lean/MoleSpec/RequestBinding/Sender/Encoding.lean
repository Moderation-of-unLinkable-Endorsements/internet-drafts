module

public import MoleSpec.Deploy.Encoding

/-!
# Byte-level encodings for sender binding

This module transcribes the octet-string formulas of the proposed sender-binding section
("Binding a Spend to the Sender of a Request", proposed anchor `sender-binding`, extending
`{#spend-context}` of the Moderator Protocol):

```
salt          = HMAC(k_rp, "MOLE-Sender-Salt-v1" || 0x00 || nonce)
commitment    = SHA-256("MOLE-Sender-Commitment-v1" || 0x00 || salt ||
                        I2OSP(len(sender_id), 2) || sender_id)
spend_context = nonce || commitment || HMAC(k, input || commitment)
```

and the accompanying rule that `sender_id` begins with a label identifying the authentication
mechanism from which it was derived.

## What the byte-level analysis shows

* **Salt input (`senderSaltInput`, `senderSaltInputFixed`).** Unconditionally injective on
  arbitrary-length nonces (`senderSaltInput_injective`) and on fixed-length `FixedBytes n` nonces
  (`senderSaltInputFixed_injective`).
* **Commitment input (`senderCommitInput`).** Injective whenever the two salts have the same
  length (`senderCommitInput_inj`, `senderCommitInput_inj_of_salt_length_eq`), and **prefix-free**
  whenever the salts have the same length and `sender_id.length < 2 ^ 16`
  (`senderCommitInput_append_inj`).
* **Role of `I2OSP(len(sender_id), 2)` and fixed-length `salt`.**
  * Omitting `I2OSP(len(sender_id), 2)` (`senderCommitInputNoLen`) does **not** introduce a
    standalone collision when `salt` has a fixed length (`senderCommitInputNoLen_inj_of_salt_len`),
    because `sender_id` is the trailing field.
  * It **does** collide when `salt` has variable length
    (`senderCommitInputNoLen_collision_varSalt`),
    and it breaks prefix-freeness even for a fixed-length salt when a trailing field is appended
    (`senderCommitInputNoLen_not_prefixFree`).
  * Conversely, keeping `I2OSP(len(sender_id), 2)` does **not** rescue a variable-length `salt`:
    `([], [0, 0])` and `([0, 2], [])` still collide (`senderCommitInput_collision_varSalt`),
    because `salt` itself carries no length prefix. Fixing the salt length (such as the 32-octet
    output of HMAC-SHA-256) is therefore essential.
  * Allowing `sender_id.length = 2 ^ 16` causes the total Lean model `Deploy.i2osp 2` to wrap
    modulo `256 ^ 2` to `00 00` and breaks prefix-freeness
    (`senderCommitInput_not_prefixFree_overflow`). RFC 8017 §4.1 `I2OSP` (and the Moderator
    Protocol) instead rejects lengths `≥ 2 ^ 16`; this theorem models a truncating/wrapping
    implementation and motivates bounding `sender_id` by `Deploy.Field`.
* **Domain separation.** `senderSaltInput` and `senderCommitInput` are disjoint from each other
  (`senderSaltInput_ne_senderCommitInput`), from every `Deploy.taggedEnc` role
  (`senderSaltInput_ne_taggedEnc`, `senderCommitInput_ne_taggedEnc`), from
  `boundSpendContextInput (Deploy.taggedEnc x) c`, and from the
  `"MOLE-Endorsement-Redemption-Context-v1" || 0x00` prefix. (Domain separation alone does not
  allow setting `k_rp = k`: see `MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding`.)
* **Bound spend-context input (`boundSpendContextInput`).** Injective for fixed-length commitments
  (`boundSpendContextInput_inj_of_commitment_len`), and colliding when both `input` and
  `commitment` vary in length (`boundSpendContextInput_collision_varLen`). Appended to
  `Deploy.taggedEnc`, it is unconditionally injective and disjoint from every unbound
  `Deploy.taggedEnc` message whenever `commitment` is non-empty
  (`boundSpendContextInput_taggedEnc_inj`, `boundSpendContextInput_taggedEnc_ne_taggedEnc`).
  Appended to the untagged `Deploy.draftEnc`, it is disjoint from unbound spend contexts of the
  same nonce length when `commitment` is non-empty (`boundSpendContextInput_draftEnc_ne_unbound`),
  but collides with an unbound spend context if nonces vary in length
  (`boundSpendContextInput_draftEnc_collision_varNonce`), and inherits `draftEnc`'s `U32`
  spend-versus-refund collision (`boundSpendContextInput_draftEnc_refund_collision`).
* **Method-labeled sender identifiers (`labeledSenderId`).** Separating a NUL-free method label
  from a raw identifier with `0x00` is injective (`labeledSenderId_inj`), whereas plain
  concatenation without a delimiter collides (`unlabeledSenderId_collision`).
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto MoleSpec.Deploy

/-! ### Domain-separation labels -/

/-- The ASCII label `"MOLE-Sender-Salt-v1"` (19 octets) prefixing PRF inputs for sender-binding
salts. -/
def senderSaltLabel : OctetString := asciiOctets "MOLE-Sender-Salt-v1"

/-- The ASCII label `"MOLE-Sender-Commitment-v1"` (25 octets) prefixing sender-binding commitment
inputs. -/
def senderCommitLabel : OctetString := asciiOctets "MOLE-Sender-Commitment-v1"

/-- The ASCII label `"MOLE-Endorsement-Redemption-Context-v1"` (38 octets) from
`DeriveRedemptionContext` in the Moderator Protocol ("Issuance"). -/
def redemptionContextLabel : OctetString := asciiOctets "MOLE-Endorsement-Redemption-Context-v1"

/-- `senderSaltLabel` is 19 octets long. -/
@[simp] theorem length_senderSaltLabel : senderSaltLabel.length = 19 := by decide

/-- `senderCommitLabel` is 25 octets long. -/
@[simp] theorem length_senderCommitLabel : senderCommitLabel.length = 25 := by decide

/-- `redemptionContextLabel` is 38 octets long. -/
@[simp] theorem length_redemptionContextLabel : redemptionContextLabel.length = 38 := by decide

/-! ### Salt-derivation input -/

/-- The PRF input for deriving the per-challenge sender-binding salt:
`"MOLE-Sender-Salt-v1" || 0x00 || nonce`. -/
def senderSaltInput (nonce : OctetString) : OctetString :=
  senderSaltLabel ++ (0 :: nonce)

/-- The length of `senderSaltInput nonce` is `20 + nonce.length`. -/
@[simp] theorem length_senderSaltInput (nonce : OctetString) :
    (senderSaltInput nonce).length = 20 + nonce.length := by
  simp only [senderSaltInput, List.length_append, length_senderSaltLabel, List.length_cons]
  omega

/-- `senderSaltInput` is unconditionally injective on arbitrary-length nonces. -/
theorem senderSaltInput_injective : Function.Injective senderSaltInput := by
  intro n₁ n₂ h
  simp only [senderSaltInput, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  exact h

/-- `senderSaltInput` restricted to fixed-length `n`-octet nonces, returning `20 + n` octets. For
the draft's 32-octet nonce (`n = 32`), this is a `FixedBytes 52` input suitable for a
finite-domain PRF. -/
def senderSaltInputFixed (n : ℕ) (nonce : FixedBytes n) : FixedBytes (20 + n) :=
  FixedBytes.ofListExact (senderSaltInput nonce.toList) (by simp)

/-- The list view of `senderSaltInputFixed` is `senderSaltInput` of the nonce's list view. -/
@[simp] theorem toList_senderSaltInputFixed (n : ℕ) (nonce : FixedBytes n) :
    (senderSaltInputFixed n nonce).toList = senderSaltInput nonce.toList :=
  FixedBytes.toList_ofListExact _ _

/-- `senderSaltInputFixed` is injective for every nonce length `n`. -/
theorem senderSaltInputFixed_injective (n : ℕ) : Function.Injective (senderSaltInputFixed n) := by
  intro n₁ n₂ h
  have hlist := congrArg FixedBytes.toList h
  rw [toList_senderSaltInputFixed, toList_senderSaltInputFixed] at hlist
  exact List.ofFn_injective (senderSaltInput_injective hlist)

/-! ### Sender-commitment input -/

/-- The hash input for committing to a sender identifier under a secret salt:
`"MOLE-Sender-Commitment-v1" || 0x00 || salt || I2OSP(len(sender_id), 2) || sender_id`. -/
def senderCommitInput (salt senderId : OctetString) : OctetString :=
  senderCommitLabel ++ (0 :: (salt ++ (Deploy.i2osp 2 senderId.length ++ senderId)))

/-- The length of `senderCommitInput salt senderId` is
`28 + salt.length + senderId.length`. -/
@[simp] theorem length_senderCommitInput (salt senderId : OctetString) :
    (senderCommitInput salt senderId).length = 28 + salt.length + senderId.length := by
  simp only [senderCommitInput, List.length_append, length_senderCommitLabel, List.length_cons,
    length_i2osp]
  omega

/-- For a `Deploy.Field` sender identifier (`length < 65536`), `senderCommitInput` uses
`Deploy.lp`. -/
theorem senderCommitInput_eq_lp (salt : OctetString) (senderId : Field) :
    senderCommitInput salt senderId.val =
      senderCommitLabel ++ (0 :: (salt ++ lp senderId)) := rfl

/-- `senderCommitInput` is injective whenever the two salts have the same length (even without
restricting `senderId.length`, because `i2osp 2` always occupies two octets and `senderId` is the
trailing field). -/
theorem senderCommitInput_inj_of_salt_length_eq {salt₁ salt₂ id₁ id₂ : OctetString}
    (hsalt : salt₁.length = salt₂.length)
    (h : senderCommitInput salt₁ id₁ = senderCommitInput salt₂ id₂) :
    salt₁ = salt₂ ∧ id₁ = id₂ := by
  simp only [senderCommitInput, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hs, hrest⟩ := List.append_inj h hsalt
  obtain ⟨-, hid⟩ := List.append_inj hrest (by rw [length_i2osp, length_i2osp])
  exact ⟨hs, hid⟩

/-- `senderCommitInput` is injective on fixed-length salts and sender identifiers shorter than
`2 ^ 16` octets. The length premises `_h₁` and `_h₂` record the RFC 8017 two-octet `I2OSP` domain;
standalone injectivity holds without them (`senderCommitInput_inj_of_salt_length_eq`), whereas
prefix-freeness (`senderCommitInput_append_inj`) requires them. -/
theorem senderCommitInput_inj {salt₁ salt₂ id₁ id₂ : OctetString}
    (hsalt : salt₁.length = salt₂.length) (_h₁ : id₁.length < 2 ^ 16)
    (_h₂ : id₂.length < 2 ^ 16)
    (h : senderCommitInput salt₁ id₁ = senderCommitInput salt₂ id₂) :
    salt₁ = salt₂ ∧ id₁ = id₂ :=
  senderCommitInput_inj_of_salt_length_eq hsalt h

/-- `senderCommitInput` is injective as a function of `(FixedBytes saltLen × Field)`. -/
theorem senderCommitInput_fixed_injective (saltLen : ℕ) :
    Function.Injective fun p : FixedBytes saltLen × Field =>
      senderCommitInput p.1.toList p.2.val := by
  rintro ⟨s₁, id₁⟩ ⟨s₂, id₂⟩ h
  obtain ⟨hs, hid⟩ := senderCommitInput_inj (by simp) id₁.property id₂.property h
  exact Prod.ext (List.ofFn_injective hs) (Subtype.ext hid)

/-- **Prefix-freeness of `senderCommitInput`.** When salts share a fixed length and sender
identifiers have length `< 2 ^ 16`, `senderCommitInput` can be split off the front of any
concatenated octet string in only one way. -/
theorem senderCommitInput_append_inj {salt₁ salt₂ id₁ id₂ rest₁ rest₂ : OctetString}
    (hsalt : salt₁.length = salt₂.length) (h₁ : id₁.length < 2 ^ 16)
    (h₂ : id₂.length < 2 ^ 16)
    (h : senderCommitInput salt₁ id₁ ++ rest₁ = senderCommitInput salt₂ id₂ ++ rest₂) :
    salt₁ = salt₂ ∧ id₁ = id₂ ∧ rest₁ = rest₂ := by
  simp only [senderCommitInput, List.append_assoc, List.cons_append, List.append_cancel_left_eq,
    List.cons.injEq, true_and] at h
  obtain ⟨hs, hrest⟩ := List.append_inj h hsalt
  obtain ⟨hlen, htail⟩ := i2osp_append_inj (n := 2) (by omega) (by omega) hrest
  obtain ⟨hid, hr⟩ := List.append_inj htail hlen
  exact ⟨hs, hid, hr⟩

/-- **Variable-length salts break `senderCommitInput` injectivity even with `I2OSP(len, 2)`.**
Because `salt` has no length prefix, `salt = []` with `sender_id = [0, 0]` produces the exact
same octet string as `salt = [0, 2]` with `sender_id = []`. Both sender identifiers are shorter
than `2 ^ 16`. -/
theorem senderCommitInput_collision_varSalt :
    let s₁ : OctetString := []
    let id₁ : OctetString := [0, 0]
    let s₂ : OctetString := [0, 2]
    let id₂ : OctetString := []
    (s₁, id₁) ≠ (s₂, id₂) ∧ id₁.length < 2 ^ 16 ∧ id₂.length < 2 ^ 16 ∧
      senderCommitInput s₁ id₁ = senderCommitInput s₂ id₂ :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **Length overflow breaks prefix-freeness of `senderCommitInput` under wrapping `Deploy.i2osp`.**
Even with a fixed-length salt, if `sender_id` reaches `2 ^ 16 = 65536` octets, the total Lean
model `Deploy.i2osp 2` wraps modulo `256 ^ 2` to `00 00`, colliding as a prefix with the empty
`sender_id` followed by the same `65536` octets. (RFC 8017 §4.1 `I2OSP` and the Moderator Protocol
reject lengths `≥ 2 ^ 16`; this theorem models a truncating/wrapping implementation and motivates
`Deploy.Field`.) -/
theorem senderCommitInput_not_prefixFree_overflow (salt : OctetString) :
    let big : OctetString := List.replicate 65536 0
    big ≠ [] ∧
      senderCommitInput salt big ++ [] = senderCommitInput salt [] ++ big := by
  intro big
  have hi : Deploy.i2osp 2 65536 = Deploy.i2osp 2 0 := by
    refine os2ip_injective_of_length_eq (by simp) ?_
    rw [Deploy.i2osp, Deploy.i2osp, os2ip_natToFixedBytesBE, os2ip_natToFixedBytesBE]
  refine ⟨fun h => by
    have hl := congrArg List.length h
    simp only [big, List.length_replicate, List.length_nil] at hl
    omega, ?_⟩
  simp only [senderCommitInput, List.append_nil, List.append_assoc, List.cons_append,
    List.length_nil, big, List.length_replicate, hi]

/-! ### Ablation: omitting `I2OSP(len(sender_id), 2)` -/

/-- The ablated commitment input omitting `I2OSP(len(sender_id), 2)`:
`"MOLE-Sender-Commitment-v1" || 0x00 || salt || sender_id`. -/
def senderCommitInputNoLen (salt senderId : OctetString) : OctetString :=
  senderCommitLabel ++ (0 :: (salt ++ senderId))

/-- **Fixed-length salt, standalone: no collision without `I2OSP(len(sender_id), 2)`.** Because
`sender_id` is the final field, omitting its two-octet length prefix still yields an injective
encoding whenever the salt has a fixed length. -/
theorem senderCommitInputNoLen_inj_of_salt_len {salt₁ salt₂ id₁ id₂ : OctetString}
    (hsalt : salt₁.length = salt₂.length)
    (h : senderCommitInputNoLen salt₁ id₁ = senderCommitInputNoLen salt₂ id₂) :
    salt₁ = salt₂ ∧ id₁ = id₂ := by
  simp only [senderCommitInputNoLen, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  exact List.append_inj h hsalt

/-- **Variable-length salt: omitting `I2OSP(len(sender_id), 2)` collides.** `([1], [])` and
`([], [1])` produce the same octet string. -/
theorem senderCommitInputNoLen_collision_varSalt :
    let s₁ : OctetString := [1]
    let id₁ : OctetString := []
    let s₂ : OctetString := []
    let id₂ : OctetString := [1]
    (s₁, id₁) ≠ (s₂, id₂) ∧
      senderCommitInputNoLen s₁ id₁ = senderCommitInputNoLen s₂ id₂ :=
  ⟨by decide, by decide⟩

/-- **Fixed-length salt, with trailing data: omitting `I2OSP(len(sender_id), 2)` is not
prefix-free.** For every salt (including a 32-octet salt), moving an octet from `sender_id` into
a trailing field produces the same octet string. -/
theorem senderCommitInputNoLen_not_prefixFree (salt : OctetString) (b : Octet) :
    senderCommitInputNoLen salt [] ++ [b] = senderCommitInputNoLen salt [b] ++ [] := by
  simp [senderCommitInputNoLen]

/-! ### Bound spend-context encoding -/

/-- The MAC input for a sender-bound spend context: `input || commitment`. -/
def boundSpendContextInput (input commitment : OctetString) : OctetString :=
  input ++ commitment

/-- The wire spend context for a sender-bound spend challenge:
`nonce || commitment || tag`. -/
def boundSpendContext (nonce commitment tag : OctetString) : OctetString :=
  nonce ++ (commitment ++ tag)

/-- The length of `boundSpendContextInput input commitment` is the sum of the two lengths. -/
@[simp] theorem length_boundSpendContextInput (input commitment : OctetString) :
    (boundSpendContextInput input commitment).length = input.length + commitment.length :=
  List.length_append

/-- `boundSpendContextInput` is injective whenever the commitment has a fixed length (for example,
32 octets for SHA-256). -/
theorem boundSpendContextInput_inj_of_commitment_len {in₁ in₂ c₁ c₂ : OctetString}
    (hc : c₁.length = c₂.length)
    (h : boundSpendContextInput in₁ c₁ = boundSpendContextInput in₂ c₂) :
    in₁ = in₂ ∧ c₁ = c₂ :=
  List.append_inj' h hc

/-- `boundSpendContextInput` collides when both `input` and `commitment` have variable length. -/
theorem boundSpendContextInput_collision_varLen :
    (([1] : OctetString), ([] : OctetString)) ≠ ([], [1]) ∧
      boundSpendContextInput [1] [] = boundSpendContextInput [] [1] :=
  ⟨by decide, by decide⟩

/-- `boundSpendContext` (`nonce || commitment || tag`) is injective whenever `nonce` and
`commitment` have fixed lengths (for example, 32 octets each). -/
theorem boundSpendContext_inj {n₁ n₂ c₁ c₂ t₁ t₂ : OctetString}
    (hn : n₁.length = n₂.length) (hc : c₁.length = c₂.length)
    (h : boundSpendContext n₁ c₁ t₁ = boundSpendContext n₂ c₂ t₂) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ t₁ = t₂ := by
  obtain ⟨h₁, hrest⟩ := List.append_inj h hn
  obtain ⟨h₂, h₃⟩ := List.append_inj hrest hc
  exact ⟨h₁, h₂, h₃⟩

/-- A bound wire spend context `nonce || commitment || tag` with a non-empty commitment is disjoint
from every unbound wire spend context `nonce' || tag'` when nonces and tags have fixed lengths.
(With variable-length tags, such as DER-encoded signatures, `boundSpendContext n c t` equals the
unbound `n ++ (c ++ t)`.) -/
theorem boundSpendContext_ne_unbound {n₁ c t₁ n₂ t₂ : OctetString}
    (hn : n₁.length = n₂.length) (ht : t₁.length = t₂.length) (hc : c ≠ []) :
    boundSpendContext n₁ c t₁ ≠ n₂ ++ t₂ := by
  intro h
  have hlen := congrArg List.length h
  simp only [boundSpendContext, List.length_append, hn, ht] at hlen
  exact hc (List.eq_nil_of_length_eq_zero (by omega))

/-- `Deploy.taggedEnc` is prefix-free: appending an arbitrary trailing octet string determines both
the `WireMsg` and the suffix. -/
theorem taggedEnc_append_inj {x y : WireMsg} {s₁ s₂ : OctetString}
    (h : taggedEnc x ++ s₁ = taggedEnc y ++ s₂) : x = y ∧ s₁ = s₂ := by
  simp only [taggedEnc, List.cons_append, List.cons.injEq, true_and] at h
  have hrole := roleOctet_injective h.1
  have hb := h.2
  cases x with
  | spend sp tp url o n =>
    cases y with
    | spend sp' tp' url' o' n' =>
      simp only [taggedBody, List.append_assoc] at hb
      obtain ⟨rfl, hb₁⟩ := amount_append_inj hb
      obtain ⟨rfl, hb₂⟩ := amount_append_inj hb₁
      obtain ⟨rfl, hb₃⟩ := lp_append_inj hb₂
      obtain ⟨rfl, hb₄⟩ := lp_append_inj hb₃
      obtain ⟨rfl, hs⟩ := lp_append_inj hb₄
      exact ⟨rfl, hs⟩
    | receipt _ _ => cases hrole
    | refund _ _ => cases hrole
  | receipt c nf =>
    cases y with
    | spend => cases hrole
    | receipt c' nf' =>
      simp only [taggedBody, List.append_assoc] at hb
      obtain ⟨rfl, hb₁⟩ := lp_append_inj hb
      obtain ⟨rfl, hs⟩ := lp_append_inj hb₁
      exact ⟨rfl, hs⟩
    | refund _ _ => cases hrole
  | refund a r =>
    cases y with
    | spend => cases hrole
    | receipt _ _ => cases hrole
    | refund a' r' =>
      simp only [taggedBody, List.append_assoc] at hb
      obtain ⟨rfl, hb₁⟩ := amount_append_inj hb
      obtain ⟨rfl, hs⟩ := lp_append_inj hb₁
      exact ⟨rfl, hs⟩

/-- Appending a commitment to `Deploy.taggedEnc` is unconditionally injective in both the
`WireMsg` and the commitment, even for variable-length commitments. -/
theorem boundSpendContextInput_taggedEnc_inj :
    Function.Injective fun p : WireMsg × OctetString =>
      boundSpendContextInput (taggedEnc p.1) p.2 := by
  rintro ⟨x, c₁⟩ ⟨y, c₂⟩ h
  obtain ⟨rfl, rfl⟩ := taggedEnc_append_inj h
  rfl

/-- Appending any non-empty commitment to `Deploy.taggedEnc x` never collides with any unbound
`Deploy.taggedEnc y` of any role (spend context, receipt, or refund context). -/
theorem boundSpendContextInput_taggedEnc_ne_taggedEnc (x y : WireMsg) {c : OctetString}
    (hc : c ≠ []) : boundSpendContextInput (taggedEnc x) c ≠ taggedEnc y := by
  intro h
  have h' : taggedEnc x ++ c = taggedEnc y ++ [] := by
    simpa [boundSpendContextInput] using h
  exact hc (taggedEnc_append_inj h').2

/-- Under the untagged `Deploy.draftEnc`, a bound spend context with a non-empty commitment is
disjoint from any unbound spend context whose nonce has the same length (for example, both 32
octets). -/
theorem boundSpendContextInput_draftEnc_ne_unbound (s₁ t₁ s₂ t₂ : U32)
    (url₁ o₁ n₁ url₂ o₂ n₂ : Field) {c : OctetString}
    (hn : n₁.val.length = n₂.val.length) (hc : c ≠ []) :
    boundSpendContextInput (draftEnc (.spend s₁ t₁ url₁ o₁ n₁)) c ≠
      draftEnc (.spend s₂ t₂ url₂ o₂ n₂) := by
  intro h
  simp only [boundSpendContextInput, draftEnc, List.append_assoc] at h
  obtain ⟨-, h⟩ := amount_append_inj h
  obtain ⟨-, h⟩ := amount_append_inj h
  obtain ⟨-, h⟩ := lp_append_inj h
  obtain ⟨-, h⟩ := lp_append_inj h
  have hlen := congrArg List.length h
  simp only [List.length_append, hn] at hlen
  exact hc (List.eq_nil_of_length_eq_zero (by omega))

/-- **Variable-length nonces allow a bound/unbound collision under `Deploy.draftEnc`.** Because
`draftEnc` leaves the trailing nonce without a length prefix, appending `c` to a spend context
with nonce `n` equals an unbound spend context with nonce `n ++ c` whenever the combined length
fits in two octets. -/
theorem boundSpendContextInput_draftEnc_collision_varNonce (s t : U32) (url o n : Field)
    (c : OctetString) (hlen : n.val.length + c.length < 65536) :
    let n' : Field := ⟨n.val ++ c, by simpa using hlen⟩
    boundSpendContextInput (draftEnc (.spend s t url o n)) c =
      draftEnc (.spend s t url o n') := by
  simp [boundSpendContextInput, draftEnc, List.append_assoc]

/-- **Bound spend contexts under `Deploy.draftEnc` inherit the `U32` spend-versus-refund
collision.** For any commitment `c` (including `[]`, or a 32-octet digest) whose combined suffix
with the spend parameters fits in two octets, choosing `maxTopUp = L * 65536` collides with a
crafted `WireMsg.refund`. -/
theorem boundSpendContextInput_draftEnc_refund_collision (a : U32) (url o n : Field)
    (c : OctetString) (hL : 6 + url.val.length + o.val.length + n.val.length + c.length < 65536) :
    let L := 6 + url.val.length + o.val.length + n.val.length + c.length
    let t : U32 := ⟨L * 65536, by omega⟩
    let r : Field := ⟨Deploy.i2osp 2 0 ++ (lp url ++ (lp o ++ (n.val ++ c))), by
      simp only [List.length_append, length_i2osp, length_lp]; omega⟩
    boundSpendContextInput (draftEnc (.spend a t url o n)) c = draftEnc (.refund a r) := by
  let n' : Field := ⟨n.val ++ c, by simp only [List.length_append]; omega⟩
  have hcol := draftEnc_spend_refund_collision a url o n' (by
    simp only [n', List.length_append]; omega)
  dsimp only [n'] at hcol ⊢
  have hbound := boundSpendContextInput_draftEnc_collision_varNonce a
    ⟨(6 + url.val.length + o.val.length + n.val.length + c.length) * 65536, by omega⟩
    url o n c (by omega)
  dsimp only at hbound
  rw [hbound]
  have hlen : 6 + url.val.length + o.val.length + (n.val ++ c).length =
      6 + url.val.length + o.val.length + n.val.length + c.length := by
    rw [List.length_append]; omega
  simpa only [hlen] using hcol

/-! ### Domain separation -/

/-- `senderSaltInput` and `senderCommitInput` never collide (they differ at octet index 12:
`'S'` versus `'C'`). -/
theorem senderSaltInput_ne_senderCommitInput (nonce salt senderId : OctetString) :
    senderSaltInput nonce ≠ senderCommitInput salt senderId := by
  intro h
  have h12 := congrArg (fun l : OctetString => l[12]?) h
  have hl : (senderSaltInput nonce)[12]? = senderSaltLabel[12]? :=
    List.getElem?_append_left (by simp)
  have hr : (senderCommitInput salt senderId)[12]? = senderCommitLabel[12]? :=
    List.getElem?_append_left (by simp)
  rw [hl, hr] at h12
  exact absurd h12 (by decide)

/-- `senderSaltInput` never collides with `Deploy.taggedEnc` in any role (octet 0 is `'M' = 77`,
whereas `roleOctet` is in `{1, 2, 3}`). -/
theorem senderSaltInput_ne_taggedEnc (nonce : OctetString) (x : WireMsg) :
    senderSaltInput nonce ≠ taggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (senderSaltInput nonce)[0]? = senderSaltLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [taggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `senderCommitInput` never collides with `Deploy.taggedEnc` in any role (octet 0 is `'M' = 77`,
whereas `roleOctet` is in `{1, 2, 3}`). -/
theorem senderCommitInput_ne_taggedEnc (salt senderId : OctetString) (x : WireMsg) :
    senderCommitInput salt senderId ≠ taggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (senderCommitInput salt senderId)[0]? = senderCommitLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [taggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `senderSaltInput` never collides with a bound `Deploy.taggedEnc` spend-context input. -/
theorem senderSaltInput_ne_boundTaggedEnc (nonce : OctetString) (x : WireMsg) (c : OctetString) :
    senderSaltInput nonce ≠ boundSpendContextInput (taggedEnc x) c := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (senderSaltInput nonce)[0]? = senderSaltLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [boundSpendContextInput, taggedEnc, List.cons_append, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `senderCommitInput` never collides with a bound `Deploy.taggedEnc` spend-context input. -/
theorem senderCommitInput_ne_boundTaggedEnc (salt senderId : OctetString) (x : WireMsg)
    (c : OctetString) :
    senderCommitInput salt senderId ≠ boundSpendContextInput (taggedEnc x) c := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (senderCommitInput salt senderId)[0]? = senderCommitLabel[0]? :=
    List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [boundSpendContextInput, taggedEnc, List.cons_append, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `senderSaltInput` never collides with any `DeriveRedemptionContext` hash input (octet 5 is
`'S'` versus `'E'`). -/
theorem senderSaltInput_ne_redemptionContext (nonce rest : OctetString) :
    senderSaltInput nonce ≠ redemptionContextLabel ++ (0 :: rest) := by
  intro h
  have h5 := congrArg (fun l : OctetString => l[5]?) h
  have hl : (senderSaltInput nonce)[5]? = senderSaltLabel[5]? :=
    List.getElem?_append_left (by simp)
  have hr : (redemptionContextLabel ++ (0 :: rest))[5]? = redemptionContextLabel[5]? :=
    List.getElem?_append_left (by simp)
  rw [hl, hr] at h5
  exact absurd h5 (by decide)

/-- `senderCommitInput` never collides with any `DeriveRedemptionContext` hash input (octet 5 is
`'S'` versus `'E'`). -/
theorem senderCommitInput_ne_redemptionContext (salt senderId rest : OctetString) :
    senderCommitInput salt senderId ≠ redemptionContextLabel ++ (0 :: rest) := by
  intro h
  have h5 := congrArg (fun l : OctetString => l[5]?) h
  have hl : (senderCommitInput salt senderId)[5]? = senderCommitLabel[5]? :=
    List.getElem?_append_left (by simp)
  have hr : (redemptionContextLabel ++ (0 :: rest))[5]? = redemptionContextLabel[5]? :=
    List.getElem?_append_left (by simp)
  rw [hl, hr] at h5
  exact absurd h5 (by decide)

/-! ### Method-labeled sender identifiers -/

/-- A sender identifier prefixed with a NUL-terminated label naming the authentication mechanism:
`label || 0x00 || raw`. -/
def labeledSenderId (label raw : OctetString) : OctetString :=
  label ++ (0 :: raw)

/-- `labeledSenderId` is injective on NUL-free mechanism labels (the first `0x00` octet uniquely
separates `label` from `raw`, even when `raw` itself contains `0x00`). -/
theorem labeledSenderId_inj {l₁ l₂ r₁ r₂ : OctetString}
    (h₁ : (0 : Octet) ∉ l₁) (h₂ : (0 : Octet) ∉ l₂)
    (h : labeledSenderId l₁ r₁ = labeledSenderId l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [labeledSenderId, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons b bs =>
      simp only [labeledSenderId, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | cons a as ih =>
    cases l₂ with
    | nil =>
      simp only [labeledSenderId, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) h₁
    | cons b bs =>
      simp only [labeledSenderId, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨has, hr⟩ := ih (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) htail
      exact ⟨congrArg (a :: ·) has, hr⟩

/-- Concatenating a mechanism label and a raw identifier without a delimiter collides across
distinct labels (`"a" || "bc" = "ab" || "c"`). -/
theorem unlabeledSenderId_collision :
    let l₁ := asciiOctets "a"
    let r₁ := asciiOctets "bc"
    let l₂ := asciiOctets "ab"
    let r₂ := asciiOctets "c"
    l₁ ≠ l₂ ∧ l₁ ++ r₁ = l₂ ++ r₂ :=
  ⟨by decide, by decide⟩

end MoleSpec.RequestBinding.Sender
