module

public import MoleSpec.Deploy.Encoding

/-!
# Byte-level encodings for sender binding

This module transcribes the octet-string formulas of the proposed sender-binding section
("Binding a Spend to the Sender of a Request", proposed anchor `sender-binding`, extending
`{#spend-context}` of the Moderator Protocol):

```
sender_id     = method || 0x00 || value
salt          = HMAC-SHA-256(k_rp, "MOLE-Sender-Salt-v1" || 0x00 || nonce)
commitment    = SHA-256("MOLE-Sender-Commitment-v1" || 0x00 || salt ||
                        I2OSP(len(sender_id), 2) || sender_id)
spend_context = nonce || commitment || HMAC(k, input || commitment)
```

where `nonce`, `salt`, and `commitment` are 32 octets each, `k_rp` is a Relying-Party-only secret
key of at least 32 octets (`k_rp ≠ k`), `method` is NUL-free ASCII, unauthenticated requests use
the reserved identifier `"none" || 0x00` (`method = "none"`, empty `value`), `sender_id` longer than
65535 octets is rejected, and any alternative construction fixes the lengths of `nonce`, `salt`, and
`commitment` or precedes each with its length.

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
* **Method-labeled sender identifiers and reserved unauthenticated sentinel (`labeledSenderId`,
  `unauthSenderId`, `AuthSenderId`, `encodeOptSenderId`).** Separating a NUL-free ASCII method label
  from a raw identifier with `0x00` is injective (`labeledSenderId_inj`), whereas plain
  concatenation without a delimiter collides (`unlabeledSenderId_collision`). Reserving `"none"` for
  unauthenticated requests (`unauthSenderId = "none" || 0x00`) ensures no authenticated sender
  identifier equals `unauthSenderId` (`labeledSenderId_ne_unauthSenderId`,
  `encodeOptSenderId_injective`), and `encodeAuthSenderId?` rejects non-ASCII, NUL-containing,
  `"none"`, or `> 65535`-octet identifiers.
* **Canonical 32-octet construction and length-prefixed alternatives.** `senderSaltInput32`,
  `deriveSenderSalt32`, `senderCommitInput32`, `deriveSenderCommitment32`,
  `boundSpendContextInput32`, and `boundSpendContext32` fix `nonce`, `salt`, and `commitment` to
  `Octets 32` (with `ValidSaltKey` recording `32 ≤ k_rp.length`), proving injectivity,
  prefix-freeness (including `senderCommitInput32_not_prefix`, blocking naive suffix extension on
  `sender_id` of length `< 65536`), and disjointness from `Deploy.asciiTaggedEnc` and
  `Deploy.presAsciiTaggedEnc` (with `boundSpendContextInput_asciiTaggedEnc_collision_varNonce` and
  `senderCommitInput_collision_varSalt_labeled` as variable-length necessity checks).
  `senderCommitInputLp`, `boundSpendContextInputLp`, `boundSpendContextLp`, and
  `boundSpendContextInput_taggedEnc_lp_append_inj` cover the length-prefixed rule for
  variable-length constructions. `MoleDomainLabel` proves pairwise domain separation across all
  nine `MOLE-*-v1` labels.
* **Additive HMAC-SHA-256 commitment variant and RFC 2104 helper.** Placing the fixed 32-octet
  `salt` in the HMAC key slot gives
  `HMAC-SHA-256(salt, "MOLE-Sender-Commitment-v1" || 0x00 || sender_id)` (`senderHmacCommitInput`,
  `deriveSenderHmacCommitment32`). Because nothing follows `sender_id`,
  `senderHmacCommitInput_injective` holds on arbitrary-length `OctetString`s with no
  `I2OSP(len, 2)` or `< 65536` bound (plus `senderHmacCommitInput_opt_injective` on
  `Option AuthSenderId` and `senderHmacCommitInput_optRaw_injective` on unbounded
  `Option { s : OctetString // s ≠ unauthSenderId }`), and `senderHmacCommitInput` is disjoint from
  `senderSaltInput`, `Deploy.taggedEnc`, `Deploy.asciiTaggedEnc`, and `Deploy.presAsciiTaggedEnc`.
  `rfc2104Hmac32` models RFC 2104 Section 2 with a 64-octet block size and a fixed 32-octet key
  (`padKey64_injective`, `xorPad_injective`, `padVarKey64_eq_padKey64`), extracting an explicit
  collision of the underlying `hash` from any same-salt or cross-salt HMAC collision
  (`rfc2104Hmac32CollPair`, `rfc2104Hmac32_collision_extract`), while
  `rfc2104_varKey_zeroPad_collision` shows why variable-length keys collide under zero-padding.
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

/-- `senderSaltLabel` contains no zero octet. -/
theorem zero_not_mem_senderSaltLabel : (0 : Octet) ∉ senderSaltLabel := by decide

/-- `senderCommitLabel` contains no zero octet. -/
theorem zero_not_mem_senderCommitLabel : (0 : Octet) ∉ senderCommitLabel := by decide

/-- **Variable-length salt collision on well-formed NUL-delimited `sender_id`s.** Even when both
sender identifiers are valid `method || 0x00 || value` values of distinct methods (and both fit in
two octets), omitting a fixed length or length prefix on `salt` allows a collision in
`senderCommitInput`. -/
theorem senderCommitInput_collision_varSalt_labeled :
    let sid₂ : OctetString := labeledSenderId (asciiOctets "b") []
    let sid₁ : OctetString :=
      labeledSenderId (asciiOctets "a") (Deploy.i2osp 2 sid₂.length ++ sid₂)
    let s₁ : OctetString := []
    let s₂ : OctetString := Deploy.i2osp 2 sid₁.length ++ asciiOctets "a" ++ [0]
    sid₁ ≠ sid₂ ∧ sid₁.length < 2 ^ 16 ∧ sid₂.length < 2 ^ 16 ∧
      senderCommitInput s₁ sid₁ = senderCommitInput s₂ sid₂ :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### Reserved unauthenticated `sender_id` and ASCII NUL-free method labels -/

/-- The reserved method label `"none"` (4 octets) assigned to requests without authentication. -/
def unauthMethodLabel : OctetString := asciiOctets "none"

/-- The reserved `sender_id` shared by all unauthenticated requests: `"none" || 0x00` (5 octets,
`method = "none"`, empty `value`). -/
def unauthSenderId : OctetString := labeledSenderId unauthMethodLabel []

/-- `unauthSenderId` is 5 octets long. -/
@[simp] theorem length_unauthSenderId : unauthSenderId.length = 5 := by decide

/-- `unauthSenderId` packaged as a `Deploy.Field` (`5 < 65536`). -/
def unauthSenderIdField : Field := ⟨unauthSenderId, by decide⟩

/-- An octet string consists strictly of non-NUL ASCII octets (`1 ≤ b ≤ 127`). -/
def IsAsciiNoNul (m : OctetString) : Prop := ∀ b ∈ m, 0 < b.val ∧ b.val < 128

/-- Computable decision procedure for `IsAsciiNoNul`. -/
instance instDecidableIsAsciiNoNul (m : OctetString) : Decidable (IsAsciiNoNul m) :=
  List.decidableBAll (fun b : Octet => 0 < b.val ∧ b.val < 128) m

/-- Every `IsAsciiNoNul` octet string omits the `0x00` delimiter octet. -/
theorem IsAsciiNoNul.zero_not_mem {m : OctetString} (h : IsAsciiNoNul m) : (0 : Octet) ∉ m :=
  fun hm => Nat.lt_irrefl 0 (h 0 hm).1

/-- `unauthMethodLabel` consists of non-NUL ASCII octets. -/
theorem isAsciiNoNul_unauthMethodLabel : IsAsciiNoNul unauthMethodLabel := by decide

/-- `unauthMethodLabel` contains no zero octet. -/
theorem zero_not_mem_unauthMethodLabel : (0 : Octet) ∉ unauthMethodLabel :=
  isAsciiNoNul_unauthMethodLabel.zero_not_mem

/-- A valid method label for an *authenticated* request: non-NUL ASCII and distinct from the
reserved `"none"` label. -/
def ValidAuthMethod (m : OctetString) : Prop := IsAsciiNoNul m ∧ m ≠ unauthMethodLabel

/-- Computable decision procedure for `ValidAuthMethod`. -/
instance instDecidableValidAuthMethod (m : OctetString) : Decidable (ValidAuthMethod m) :=
  inferInstanceAs (Decidable (IsAsciiNoNul m ∧ m ≠ unauthMethodLabel))

/-- **No authenticated method produces the reserved unauthenticated `sender_id`.** For any NUL-free
method label `m ≠ "none"` and any raw `value` (even empty or containing `0x00`),
`labeledSenderId m value ≠ unauthSenderId`. -/
theorem labeledSenderId_ne_unauthSenderId {m value : OctetString}
    (hm : (0 : Octet) ∉ m) (hne : m ≠ unauthMethodLabel) :
    labeledSenderId m value ≠ unauthSenderId :=
  fun h => hne (labeledSenderId_inj hm zero_not_mem_unauthMethodLabel h).1

/-- A well-formed authenticated `sender_id` in the proposed `sender-binding` example: a non-NUL
ASCII `method ≠ "none"` and a `value` whose NUL-delimited encoding `method || 0x00 || value` is at
most 65535 octets long. -/
@[ext] structure AuthSenderId where
  /-- Authentication-method label (non-NUL ASCII, not `"none"`). -/
  method : OctetString
  /-- Method-specific identifier value (arbitrary octets, may contain `0x00`). -/
  value : OctetString
  /-- `method` is non-NUL ASCII and not the reserved `"none"` label. -/
  validMethod : ValidAuthMethod method
  /-- `method || 0x00 || value` fits in a two-octet `I2OSP` length (`≤ 65535` octets). -/
  fits : (labeledSenderId method value).length < 65536
  deriving DecidableEq

/-- Encode an `AuthSenderId` as a `Deploy.Field` (`method || 0x00 || value`). -/
def AuthSenderId.toField (s : AuthSenderId) : Field :=
  ⟨labeledSenderId s.method s.value, s.fits⟩

/-- `AuthSenderId.toField` is injective. -/
theorem AuthSenderId.toField_injective : Function.Injective AuthSenderId.toField := by
  intro s₁ s₂ h
  obtain ⟨hm, hv⟩ := labeledSenderId_inj s₁.validMethod.1.zero_not_mem
    s₂.validMethod.1.zero_not_mem (congrArg Subtype.val h)
  exact AuthSenderId.ext hm hv

/-- No `AuthSenderId` encodes to `unauthSenderIdField`. -/
theorem AuthSenderId.toField_ne_unauth (s : AuthSenderId) :
    s.toField ≠ unauthSenderIdField := fun h =>
  labeledSenderId_ne_unauthSenderId s.validMethod.1.zero_not_mem s.validMethod.2
    (congrArg Subtype.val h)

/-- `AuthSenderId` is nonempty (witnessed by method `"a"` and empty value). -/
instance instNonemptyAuthSenderId : Nonempty AuthSenderId :=
  ⟨⟨asciiOctets "a", [], by decide, by decide⟩⟩

/-- Fallible encoder for an authenticated `sender_id`: rejects non-ASCII or NUL-containing method
labels, the reserved `"none"` label, and encodings longer than 65535 octets. -/
def encodeAuthSenderId? (method value : OctetString) : Option AuthSenderId :=
  if hm : ValidAuthMethod method then
    if hf : (labeledSenderId method value).length < 65536 then
      some ⟨method, value, hm, hf⟩
    else none
  else none

/-- `encodeAuthSenderId?` succeeds iff `ValidAuthMethod method` and the encoded length is
`< 65536`. -/
theorem encodeAuthSenderId?_isSome_iff (method value : OctetString) :
    (encodeAuthSenderId? method value).isSome = true ↔
      ValidAuthMethod method ∧ (labeledSenderId method value).length < 65536 := by
  unfold encodeAuthSenderId?
  split_ifs with hm hf
  · simp [hm, hf]
  · simp [hm, hf]
  · simp [hm]

/-- Map an optional authenticated sender identifier to its `Deploy.Field` wire encoding:
`none` maps to the reserved `unauthSenderIdField` (`"none" || 0x00`), and `some s` maps to
`s.toField` (`s.method || 0x00 || s.value`). -/
def encodeOptSenderId : Option AuthSenderId → Field
  | none => unauthSenderIdField
  | some s => s.toField

/-- Every authenticated `some s` encodes strictly differently from the unauthenticated `none`. -/
theorem encodeOptSenderId_some_ne_none (s : AuthSenderId) :
    encodeOptSenderId (some s) ≠ encodeOptSenderId none :=
  s.toField_ne_unauth

/-- **`encodeOptSenderId` is injective** across all authenticated senders and the reserved
unauthenticated sender identifier. -/
theorem encodeOptSenderId_injective : Function.Injective encodeOptSenderId := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => exact absurd h.symm s.toField_ne_unauth
  | some s₁ =>
    cases b with
    | none => exact absurd h s₁.toField_ne_unauth
    | some s₂ => exact congrArg some (AuthSenderId.toField_injective h)

/-! ### Canonical fixed 32-octet construction (`nonce`, `salt`, `commitment`) -/

/-- Canonical 32-octet spend-challenge nonce in the proposed `sender-binding` example. -/
abbrev SenderNonce : Type := Octets 32

/-- Canonical 32-octet sender-binding salt (HMAC-SHA-256 output). -/
abbrev SenderSalt : Type := Octets 32

/-- Canonical 32-octet sender commitment (SHA-256 or HMAC-SHA-256 output). -/
abbrev SenderCommitment : Type := Octets 32

/-- Minimum-length predicate for the Relying Party's secret salt key `k_rp` (at least 32 octets;
independence from the shared RP–Moderator key `k` is enforced in the security games). -/
def ValidSaltKey (kRp : OctetString) : Prop := 32 ≤ kRp.length

/-- The canonical 52-octet HMAC-SHA-256 input for a 32-octet nonce:
`"MOLE-Sender-Salt-v1" || 0x00 || nonce`. -/
def senderSaltInput32 (nonce : SenderNonce) : Octets 52 :=
  senderSaltInputFixed 32 nonce

/-- **`senderSaltInput32` is injective** on 32-octet nonces. -/
theorem senderSaltInput32_injective : Function.Injective senderSaltInput32 :=
  senderSaltInputFixed_injective 32

/-- Derive the 32-octet per-challenge salt via HMAC-SHA-256 (abstracted as `hmacSha256`) under the
Relying Party's secret key `kRp`: `HMAC-SHA-256(k_rp, "MOLE-Sender-Salt-v1" || 0x00 || nonce)`. -/
def deriveSenderSalt32 {K : Type} (hmacSha256 : K → Octets 52 → SenderSalt) (kRp : K)
    (nonce : SenderNonce) : SenderSalt :=
  hmacSha256 kRp (senderSaltInput32 nonce)

/-- The canonical commitment hash input with a fixed 32-octet salt and a `Field`-bounded
`sender_id` (`≤ 65535` octets):
`"MOLE-Sender-Commitment-v1" || 0x00 || salt || I2OSP(len(sender_id), 2) || sender_id`. -/
def senderCommitInput32 (salt : SenderSalt) (senderId : Field) : OctetString :=
  senderCommitInput salt.toList senderId.val

/-- The length of `senderCommitInput32 salt senderId` is `60 + senderId.val.length`. -/
@[simp] theorem length_senderCommitInput32 (salt : SenderSalt) (senderId : Field) :
    (senderCommitInput32 salt senderId).length = 60 + senderId.val.length := by
  simp only [senderCommitInput32, length_senderCommitInput, FixedBytes.length_toList]

/-- Compute the 32-octet sender commitment via SHA-256 (abstracted as `sha256`). -/
def deriveSenderCommitment32 (sha256 : OctetString → SenderCommitment) (salt : SenderSalt)
    (senderId : Field) : SenderCommitment :=
  sha256 (senderCommitInput32 salt senderId)

/-- **Prefix-freeness of `senderCommitInput32`.** -/
theorem senderCommitInput32_append_inj {s₁ s₂ : SenderSalt} {id₁ id₂ : Field}
    {rest₁ rest₂ : OctetString}
    (h : senderCommitInput32 s₁ id₁ ++ rest₁ = senderCommitInput32 s₂ id₂ ++ rest₂) :
    s₁ = s₂ ∧ id₁ = id₂ ∧ rest₁ = rest₂ := by
  obtain ⟨hs, hid, hr⟩ := senderCommitInput_append_inj (by simp) id₁.property id₂.property h
  exact ⟨List.ofFn_injective hs, Subtype.ext hid, hr⟩

/-- `senderCommitInput32` uniquely determines the 32-octet salt and `Field` sender identifier. -/
theorem senderCommitInput32_inj {s₁ s₂ : SenderSalt} {id₁ id₂ : Field}
    (h : senderCommitInput32 s₁ id₁ = senderCommitInput32 s₂ id₂) :
    s₁ = s₂ ∧ id₁ = id₂ := by
  obtain ⟨hs, hid, -⟩ := senderCommitInput32_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  exact ⟨hs, hid⟩

/-- **`senderCommitInput32` is injective** on `SenderSalt × Field`. -/
theorem senderCommitInput32_injective :
    Function.Injective fun p : SenderSalt × Field => senderCommitInput32 p.1 p.2 :=
  senderCommitInput_fixed_injective 32

/-- **No `senderCommitInput32` is a proper prefix of another.** In particular, for a fixed salt,
appending any non-empty suffix (such as Merkle–Damgård padding plus extra octets) to
`senderCommitInput32 s id₁` can never yield `senderCommitInput32 s id₂` for another `Field`-bounded
`id₂ ≠ id₁`. (This rules out naive suffix extension; full secret-prefix MAC security of SHA-256
remains an explicit assumption in `Sender.Moderator`.) -/
theorem senderCommitInput32_not_prefix {s₁ s₂ : SenderSalt} {id₁ id₂ : Field}
    (hne : (s₁, id₁) ≠ (s₂, id₂)) :
    ¬ (senderCommitInput32 s₁ id₁ <+: senderCommitInput32 s₂ id₂) := by
  rintro ⟨t, ht⟩
  have h' : senderCommitInput32 s₁ id₁ ++ t = senderCommitInput32 s₂ id₂ ++ [] := by
    simpa using ht
  obtain ⟨rfl, rfl, -⟩ := senderCommitInput32_append_inj h'
  exact hne rfl

/-- **`senderCommitInput32` composed with `encodeOptSenderId` is injective** on
`SenderSalt × Option AuthSenderId`, separating every authenticated sender and the reserved
unauthenticated sender `"none" || 0x00`. -/
theorem senderCommitInput32_opt_injective :
    Function.Injective fun p : SenderSalt × Option AuthSenderId =>
      senderCommitInput32 p.1 (encodeOptSenderId p.2) := by
  rintro ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ h
  obtain ⟨rfl, hid⟩ := senderCommitInput32_inj h
  exact Prod.ext rfl (encodeOptSenderId_injective hid)

/-- The canonical bound spend-context MAC input with a fixed 32-octet commitment:
`input || commitment`. -/
def boundSpendContextInput32 (input : OctetString) (commitment : SenderCommitment) : OctetString :=
  boundSpendContextInput input commitment.toList

/-- **`boundSpendContextInput32` is injective** even for arbitrary-length `input`, because the
trailing `commitment` is fixed at 32 octets. -/
theorem boundSpendContextInput32_injective :
    Function.Injective fun p : OctetString × SenderCommitment =>
      boundSpendContextInput32 p.1 p.2 := by
  rintro ⟨in₁, c₁⟩ ⟨in₂, c₂⟩ h
  obtain ⟨hin, hc⟩ := boundSpendContextInput_inj_of_commitment_len (by simp) h
  exact Prod.ext hin (List.ofFn_injective hc)

/-- The canonical wire spend context with 32-octet `nonce` and 32-octet `commitment`:
`nonce || commitment || tag`. -/
def boundSpendContext32 (nonce : SenderNonce) (commitment : SenderCommitment) (tag : OctetString) :
    OctetString :=
  boundSpendContext nonce.toList commitment.toList tag

/-- The length of `boundSpendContext32 n c t` is `64 + t.length` (independent of whether the
challenged request was authenticated, provided `t.length` is fixed). -/
@[simp] theorem length_boundSpendContext32 (nonce : SenderNonce) (commitment : SenderCommitment)
    (tag : OctetString) :
    (boundSpendContext32 nonce commitment tag).length = 64 + tag.length := by
  simp only [boundSpendContext32, boundSpendContext, List.length_append, FixedBytes.length_toList]
  omega

/-- `boundSpendContext32` uniquely determines `nonce`, `commitment`, and `tag` (even for
variable-length `tag`). -/
theorem boundSpendContext32_inj {n₁ n₂ : SenderNonce} {c₁ c₂ : SenderCommitment}
    {t₁ t₂ : OctetString}
    (h : boundSpendContext32 n₁ c₁ t₁ = boundSpendContext32 n₂ c₂ t₂) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ t₁ = t₂ := by
  obtain ⟨hn, hc, ht⟩ := boundSpendContext_inj (by simp) (by simp) h
  exact ⟨List.ofFn_injective hn, List.ofFn_injective hc, ht⟩

/-- **`boundSpendContext32` is injective** on `SenderNonce × SenderCommitment × OctetString`. -/
theorem boundSpendContext32_injective :
    Function.Injective fun p : SenderNonce × SenderCommitment × OctetString =>
      boundSpendContext32 p.1 p.2.1 p.2.2 := by
  rintro ⟨n₁, c₁, t₁⟩ ⟨n₂, c₂, t₂⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := boundSpendContext32_inj h
  rfl

/-- A canonical 32-octet-bound wire spend context is disjoint from any unbound `nonce' || tag'`
with a 32-octet nonce and equal-length tag. -/
theorem boundSpendContext32_ne_unbound (n₁ n₂ : SenderNonce) (c : SenderCommitment)
    {t₁ t₂ : OctetString} (ht : t₁.length = t₂.length) :
    boundSpendContext32 n₁ c t₁ ≠ n₂.toList ++ t₂ :=
  boundSpendContext_ne_unbound (by simp) ht (fun h => by
    have hl := congrArg List.length h
    simp at hl)

/-- Under the ASCII-labelled `Deploy.asciiTaggedEnc` (where `.spend` ends with an unprefixed
`nonce`), appending a commitment `c` to a spend context with a fixed-length (e.g. 32-octet) nonce
is injective in all spend parameters, the nonce, and `c` (even for variable-length `c`). -/
theorem boundSpendContextInput_asciiTaggedEnc_inj {s₁ t₁ s₂ t₂ : U32}
    {url₁ o₁ n₁ url₂ o₂ n₂ : Field} {c₁ c₂ : OctetString}
    (hn : n₁.val.length = n₂.val.length)
    (h : boundSpendContextInput (asciiTaggedEnc (.spend s₁ t₁ url₁ o₁ n₁)) c₁ =
      boundSpendContextInput (asciiTaggedEnc (.spend s₂ t₂ url₂ o₂ n₂)) c₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ url₁ = url₂ ∧ o₁ = o₂ ∧ n₁ = n₂ ∧ c₁ = c₂ := by
  simp only [boundSpendContextInput, asciiTaggedEnc, labeledEnc, WireMsg.role, draftEnc,
    List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq,
    true_and] at h
  obtain ⟨rfl, h₁⟩ := amount_append_inj h
  obtain ⟨rfl, h₂⟩ := amount_append_inj h₁
  obtain ⟨rfl, h₃⟩ := lp_append_inj h₂
  obtain ⟨rfl, h₄⟩ := lp_append_inj h₃
  obtain ⟨hn', hc'⟩ := List.append_inj h₄ hn
  exact ⟨rfl, rfl, rfl, rfl, Subtype.ext hn', hc'⟩

/-- Under `Deploy.asciiTaggedEnc`, a bound spend-context MAC input with a non-empty commitment is
disjoint from every unbound `asciiTaggedEnc y` of any role (assuming equal-length, e.g. 32-octet,
nonces when `y` is `.spend`). -/
theorem boundSpendContextInput_asciiTaggedEnc_ne_asciiTaggedEnc (s t : U32) (url o n : Field)
    {c : OctetString} (hc : c ≠ []) (y : WireMsg)
    (hn : ∀ s' t' url' o' n', y = .spend s' t' url' o' n' → n.val.length = n'.val.length) :
    boundSpendContextInput (asciiTaggedEnc (.spend s t url o n)) c ≠ asciiTaggedEnc y := by
  intro h
  have h' : asciiRoleLabel .spendContext ++
      (0 :: (draftEnc (.spend s t url o n) ++ c)) =
      asciiRoleLabel y.role ++ (0 :: draftEnc y) := by
    simpa [boundSpendContextInput, asciiTaggedEnc, labeledEnc, WireMsg.role,
      List.append_assoc] using h
  obtain ⟨hl, -⟩ := append_zero_cons_inj (zero_not_mem_asciiRoleLabel .spendContext)
    (zero_not_mem_asciiRoleLabel y.role) h'
  have hrole := asciiRoleLabel_injective hl
  cases y with
  | receipt | refund => cases hrole
  | spend s' t' url' o' n' =>
    have hEq : boundSpendContextInput (asciiTaggedEnc (.spend s t url o n)) c =
        boundSpendContextInput (asciiTaggedEnc (.spend s' t' url' o' n')) [] := by
      simpa [boundSpendContextInput] using h
    exact hc (boundSpendContextInput_asciiTaggedEnc_inj (hn _ _ _ _ _ rfl) hEq).2.2.2.2.2

/-- Under `Deploy.presAsciiTaggedEnc`, a bound spend-context MAC input with a non-empty commitment
is disjoint from every unbound `presAsciiTaggedEnc y` of any role (including receipts carrying a
32-octet `presentation_binding`, assuming equal-length nonces when `y` is `.spend`). -/
theorem boundSpendContextInput_asciiTaggedEnc_ne_presAsciiTaggedEnc (s t : U32) (url o n : Field)
    {c : OctetString} (hc : c ≠ []) (y : PresWireMsg)
    (hn : ∀ s' t' url' o' n', y = .spend s' t' url' o' n' → n.val.length = n'.val.length) :
    boundSpendContextInput (asciiTaggedEnc (.spend s t url o n)) c ≠ presAsciiTaggedEnc y := by
  intro h
  have h' : asciiRoleLabel .spendContext ++
      (0 :: (draftEnc (.spend s t url o n) ++ c)) =
      asciiRoleLabel y.role ++ (0 :: presDraftEnc y) := by
    simpa [boundSpendContextInput, asciiTaggedEnc, labeledEnc, presAsciiTaggedEnc, WireMsg.role,
      List.append_assoc] using h
  obtain ⟨hl, -⟩ := append_zero_cons_inj (zero_not_mem_asciiRoleLabel .spendContext)
    (zero_not_mem_asciiRoleLabel y.role) h'
  have hrole := asciiRoleLabel_injective hl
  cases y with
  | receipt | refund => cases hrole
  | spend s' t' url' o' n' =>
    have hEq : boundSpendContextInput (asciiTaggedEnc (.spend s t url o n)) c =
        boundSpendContextInput (asciiTaggedEnc (.spend s' t' url' o' n')) [] := by
      simpa [boundSpendContextInput, asciiTaggedEnc, labeledEnc, presAsciiTaggedEnc,
        presDraftEnc, draftEnc, WireMsg.role, PresWireMsg.role] using h
    exact hc (boundSpendContextInput_asciiTaggedEnc_inj (hn _ _ _ _ _ rfl) hEq).2.2.2.2.2

/-- Specialization of `boundSpendContextInput_asciiTaggedEnc_ne_presAsciiTaggedEnc` to a canonical
32-octet `SenderNonce` and 32-octet `SenderCommitment`. -/
theorem boundSpendContextInput32_asciiTaggedEnc_ne_presAsciiTaggedEnc (s t : U32) (url o : Field)
    (n : SenderNonce) (c : SenderCommitment) (y : PresWireMsg)
    (hn : ∀ s' t' url' o' n', y = .spend s' t' url' o' n' → n'.val.length = 32) :
    boundSpendContextInput32 (asciiTaggedEnc (.spend s t url o ⟨n.toList, by simp⟩)) c ≠
      presAsciiTaggedEnc y :=
  boundSpendContextInput_asciiTaggedEnc_ne_presAsciiTaggedEnc s t url o ⟨n.toList, by simp⟩
    (fun hc => by have hl := congrArg List.length hc; simp at hl) y
    (fun s' t' url' o' n' hy => by simp [hn s' t' url' o' n' hy])

/-- **Variable-length nonce and commitment collision under `Deploy.asciiTaggedEnc`.** If both
`nonce` and `commitment` may vary in length, octets `x` shift freely between the trailing
unprefixed `nonce` and `commitment` (even with the `"MOLE-Spend-Context-v1"` role label). -/
theorem boundSpendContextInput_asciiTaggedEnc_collision_varNonce (s t : U32) (url o n : Field)
    (x c : OctetString) (hlen : n.val.length + x.length < 65536) :
    let n' : Field := ⟨n.val ++ x, by simpa using hlen⟩
    boundSpendContextInput (asciiTaggedEnc (.spend s t url o n)) (x ++ c) =
      boundSpendContextInput (asciiTaggedEnc (.spend s t url o n')) c := by
  simp [boundSpendContextInput, asciiTaggedEnc, labeledEnc, draftEnc, WireMsg.role,
    List.append_assoc]

/-! ### Length-prefixed alternatives for variable-length constructions -/

/-- Length-prefixed commitment input for an alternative construction with a variable-length salt
(`< 65536` octets):
`"MOLE-Sender-Commitment-v1" || 0x00 || I2OSP(len(salt), 2) || salt || I2OSP(len(sender_id), 2) ||
sender_id`. -/
def senderCommitInputLp (salt senderId : Field) : OctetString :=
  senderCommitLabel ++ (0 :: (lp salt ++ lp senderId))

/-- `senderCommitInputLp` is prefix-free for arbitrary variable-length `Field` salts and sender
identifiers. -/
theorem senderCommitInputLp_append_inj {s₁ s₂ id₁ id₂ : Field} {rest₁ rest₂ : OctetString}
    (h : senderCommitInputLp s₁ id₁ ++ rest₁ = senderCommitInputLp s₂ id₂ ++ rest₂) :
    s₁ = s₂ ∧ id₁ = id₂ ∧ rest₁ = rest₂ := by
  simp only [senderCommitInputLp, List.append_assoc, List.cons_append,
    List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hs, h₁⟩ := lp_append_inj h
  obtain ⟨hid, hr⟩ := lp_append_inj h₁
  exact ⟨hs, hid, hr⟩

/-- **`senderCommitInputLp` is injective** on `Field × Field`. -/
theorem senderCommitInputLp_injective :
    Function.Injective fun p : Field × Field => senderCommitInputLp p.1 p.2 := by
  rintro ⟨s₁, id₁⟩ ⟨s₂, id₂⟩ h
  obtain ⟨rfl, rfl, -⟩ := senderCommitInputLp_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  rfl

/-- Length-prefixed bound spend-context MAC input for variable-length `input` and `commitment`:
`I2OSP(len(input), 2) || input || I2OSP(len(commitment), 2) || commitment`. -/
def boundSpendContextInputLp (input commitment : Field) : OctetString :=
  lp input ++ lp commitment

/-- `boundSpendContextInputLp` is prefix-free. -/
theorem boundSpendContextInputLp_append_inj {in₁ in₂ c₁ c₂ : Field} {rest₁ rest₂ : OctetString}
    (h : boundSpendContextInputLp in₁ c₁ ++ rest₁ = boundSpendContextInputLp in₂ c₂ ++ rest₂) :
    in₁ = in₂ ∧ c₁ = c₂ ∧ rest₁ = rest₂ := by
  simp only [boundSpendContextInputLp, List.append_assoc] at h
  obtain ⟨hin, h₁⟩ := lp_append_inj h
  obtain ⟨hc, hr⟩ := lp_append_inj h₁
  exact ⟨hin, hc, hr⟩

/-- **`boundSpendContextInputLp` is injective** on `Field × Field`. -/
theorem boundSpendContextInputLp_injective :
    Function.Injective fun p : Field × Field => boundSpendContextInputLp p.1 p.2 := by
  rintro ⟨in₁, c₁⟩ ⟨in₂, c₂⟩ h
  obtain ⟨rfl, rfl, -⟩ := boundSpendContextInputLp_append_inj (rest₁ := []) (rest₂ := [])
    (by simpa using h)
  rfl

/-- When the spend-context input already length-prefixes its nonce (as in `Deploy.taggedEnc`),
appending a length-prefixed commitment `lp c` is prefix-free (hence injective) for arbitrary
variable-length `Field` nonces and commitments. -/
theorem boundSpendContextInput_taggedEnc_lp_append_inj {x y : WireMsg} {c₁ c₂ : Field}
    {rest₁ rest₂ : OctetString}
    (h : boundSpendContextInput (taggedEnc x) (lp c₁) ++ rest₁ =
      boundSpendContextInput (taggedEnc y) (lp c₂) ++ rest₂) :
    x = y ∧ c₁ = c₂ ∧ rest₁ = rest₂ := by
  simp only [boundSpendContextInput, List.append_assoc] at h
  obtain ⟨hx, h₁⟩ := taggedEnc_append_inj h
  obtain ⟨hc, hr⟩ := lp_append_inj h₁
  exact ⟨hx, hc, hr⟩

/-- Length-prefixed wire spend context for variable-length `nonce` and `commitment`:
`I2OSP(len(nonce), 2) || nonce || I2OSP(len(commitment), 2) || commitment || tag`. -/
def boundSpendContextLp (nonce commitment : Field) (tag : OctetString) : OctetString :=
  lp nonce ++ (lp commitment ++ tag)

/-- **`boundSpendContextLp` is injective** for arbitrary variable-length `Field` nonces and
commitments and arbitrary-length tags. -/
theorem boundSpendContextLp_inj {n₁ n₂ c₁ c₂ : Field} {t₁ t₂ : OctetString}
    (h : boundSpendContextLp n₁ c₁ t₁ = boundSpendContextLp n₂ c₂ t₂) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ t₁ = t₂ := by
  obtain ⟨hn, h₁⟩ := lp_append_inj h
  obtain ⟨hc, ht⟩ := lp_append_inj h₁
  exact ⟨hn, hc, ht⟩

/-! ### Unified domain separation across all nine `MOLE-*-v1` labels -/

/-- All nine NUL-terminated `"MOLE-*-v1"` ASCII domain-separation labels across the Moderator
Protocol and the proposed role-separation, `sender-binding`, and `presentation-binding` updates. -/
inductive MoleDomainLabel where
  /-- `"MOLE-Spend-Context-v1"` (`Deploy.asciiRoleLabel .spendContext`). -/
  | spendContext
  /-- `"MOLE-Receipt-v1"` (`Deploy.asciiRoleLabel .receipt`). -/
  | receipt
  /-- `"MOLE-Refund-Context-v1"` (`Deploy.asciiRoleLabel .refundContext`). -/
  | refundContext
  /-- `"MOLE-Endorsement-Redemption-Context-v1"` (`DeriveRedemptionContext`). -/
  | endorsementRedemptionContext
  /-- `"MOLE-Redemption-Issuance-v1"` (`DeriveChallengeDigest`). -/
  | redemptionIssuance
  /-- `"MOLE-Credential-Presentation-v1"` (`DerivePresentationDigest`). -/
  | credentialPresentation
  /-- `"MOLE-Endorsement-Presentation-v1"` (non-issuance Endorsement presentation). -/
  | endorsementPresentation
  /-- `"MOLE-Sender-Salt-v1"` (sender-binding salt derivation). -/
  | senderSalt
  /-- `"MOLE-Sender-Commitment-v1"` (sender-binding commitment). -/
  | senderCommitment
  deriving DecidableEq, Repr

/-- The ASCII octet string of each `MoleDomainLabel`. -/
def MoleDomainLabel.octets : MoleDomainLabel → OctetString
  | .spendContext => asciiRoleLabel .spendContext
  | .receipt => asciiRoleLabel .receipt
  | .refundContext => asciiRoleLabel .refundContext
  | .endorsementRedemptionContext => endorseRedemptionContextLabel
  | .redemptionIssuance => redemptionIssuanceLabel
  | .credentialPresentation => credPresentationLabel
  | .endorsementPresentation => endorsePresentationLabel
  | .senderSalt => senderSaltLabel
  | .senderCommitment => senderCommitLabel

/-- None of the nine `MoleDomainLabel` strings contains a zero octet. -/
theorem MoleDomainLabel.zero_not_mem (l : MoleDomainLabel) : (0 : Octet) ∉ l.octets := by
  cases l <;> decide

/-- All nine `MoleDomainLabel` strings are pairwise distinct. -/
theorem MoleDomainLabel.octets_injective : Function.Injective MoleDomainLabel.octets := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **Pairwise domain separation across all nine `MOLE-*-v1` labels.** Any two inputs prefixed by
distinct `MoleDomainLabel`s and `0x00` are disjoint, regardless of their trailing payloads. -/
theorem MoleDomainLabel.encode_ne_of_ne {l₁ l₂ : MoleDomainLabel} (hne : l₁ ≠ l₂)
    (s₁ s₂ : OctetString) : l₁.octets ++ (0 :: s₁) ≠ l₂.octets ++ (0 :: s₂) :=
  labeled_ne_of_label_ne s₁ s₂ l₁.zero_not_mem l₂.zero_not_mem
    (fun h => hne (MoleDomainLabel.octets_injective h))

/-- `senderSaltInput` never collides with any `Deploy.asciiRoleLabel`-prefixed input (including
`asciiTaggedEnc`, `presAsciiTaggedEnc`, `receiptMacInput`, and bound `asciiTaggedEnc` spend
contexts). -/
theorem senderSaltInput_ne_asciiRole (nonce : OctetString) (r : AuthRole) (rest : OctetString) :
    senderSaltInput nonce ≠ asciiRoleLabel r ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_senderSaltLabel
    (zero_not_mem_asciiRoleLabel r) (by cases r <;> decide)

/-- `senderCommitInput` never collides with any `Deploy.asciiRoleLabel`-prefixed input. -/
theorem senderCommitInput_ne_asciiRole (salt senderId : OctetString) (r : AuthRole)
    (rest : OctetString) :
    senderCommitInput salt senderId ≠ asciiRoleLabel r ++ (0 :: rest) :=
  labeled_ne_of_label_ne _ _ zero_not_mem_senderCommitLabel
    (zero_not_mem_asciiRoleLabel r) (by cases r <;> decide)

/-- `senderSaltInput` never collides with `Deploy.credPresentationInput`. -/
theorem senderSaltInput_ne_credPresentationInput (nonce : OctetString) (sc : Field)
    (pb : PresentationBinding) :
    senderSaltInput nonce ≠ credPresentationInput sc pb :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderSalt) (l₂ := .credentialPresentation)
    (by decide) _ _

/-- `senderCommitInput` never collides with `Deploy.credPresentationInput`. -/
theorem senderCommitInput_ne_credPresentationInput (salt senderId : OctetString) (sc : Field)
    (pb : PresentationBinding) :
    senderCommitInput salt senderId ≠ credPresentationInput sc pb :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderCommitment) (l₂ := .credentialPresentation)
    (by decide) _ _

/-- `senderSaltInput` never collides with `Deploy.endorsePresentationInput`. -/
theorem senderSaltInput_ne_endorsePresentationInput (nonce rc : OctetString)
    (pb : PresentationBinding) :
    senderSaltInput nonce ≠ endorsePresentationInput rc pb :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderSalt) (l₂ := .endorsementPresentation)
    (by decide) _ _

/-- `senderCommitInput` never collides with `Deploy.endorsePresentationInput`. -/
theorem senderCommitInput_ne_endorsePresentationInput (salt senderId rc : OctetString)
    (pb : PresentationBinding) :
    senderCommitInput salt senderId ≠ endorsePresentationInput rc pb :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderCommitment) (l₂ := .endorsementPresentation)
    (by decide) _ _

/-- `senderSaltInput` never collides with `Deploy.redemptionIssuanceInput`. -/
theorem senderSaltInput_ne_redemptionIssuanceInput (nonce rc req : OctetString) :
    senderSaltInput nonce ≠ redemptionIssuanceInput rc req :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderSalt) (l₂ := .redemptionIssuance)
    (by decide) _ _

/-- `senderCommitInput` never collides with `Deploy.redemptionIssuanceInput`. -/
theorem senderCommitInput_ne_redemptionIssuanceInput (salt senderId rc req : OctetString) :
    senderCommitInput salt senderId ≠ redemptionIssuanceInput rc req :=
  MoleDomainLabel.encode_ne_of_ne (l₁ := .senderCommitment) (l₂ := .redemptionIssuance)
    (by decide) _ _

/-! ### Additive HMAC-SHA-256 sender-commitment input and RFC 2104 (fixed 32-octet key) -/

/-- The HMAC message input for the additive HMAC-SHA-256 sender-commitment variant:
`"MOLE-Sender-Commitment-v1" || 0x00 || sender_id`. Because the 32-octet `salt` sits in the HMAC
key slot and nothing trails `sender_id`, no `I2OSP(len(sender_id), 2)` prefix or `< 65536` length
bound is needed. -/
def senderHmacCommitInput (senderId : OctetString) : OctetString :=
  senderCommitLabel ++ [0] ++ senderId

/-- Reassociate `senderHmacCommitInput` into the `label ++ (0 :: payload)` form used by
`MoleDomainLabel`. -/
theorem senderHmacCommitInput_eq_cons (senderId : OctetString) :
    senderHmacCommitInput senderId = senderCommitLabel ++ (0 :: senderId) := by
  simp [senderHmacCommitInput]

/-- The length of `senderHmacCommitInput senderId` is `26 + senderId.length`. -/
@[simp] theorem length_senderHmacCommitInput (senderId : OctetString) :
    (senderHmacCommitInput senderId).length = 26 + senderId.length := by
  simp only [senderHmacCommitInput, List.length_append, length_senderCommitLabel,
    List.length_singleton]

/-- Compute the 32-octet HMAC-SHA-256 sender commitment:
`HMAC-SHA-256(salt, "MOLE-Sender-Commitment-v1" || 0x00 || sender_id)`. -/
def deriveSenderHmacCommitment32 (hmacSha256 : SenderSalt → OctetString → SenderCommitment)
    (salt : SenderSalt) (senderId : OctetString) : SenderCommitment :=
  hmacSha256 salt (senderHmacCommitInput senderId)

/-- **`senderHmacCommitInput` is unconditionally injective on arbitrary-length `OctetString`s** (no
`I2OSP(len, 2)` prefix or `< 65536` bound required). -/
theorem senderHmacCommitInput_injective : Function.Injective senderHmacCommitInput := by
  intro id₁ id₂ h
  simpa only [senderHmacCommitInput, List.append_cancel_left_eq] using h

/-- **`senderHmacCommitInput` composed with `encodeOptSenderId` is injective** on
`Option AuthSenderId`, separating every authenticated sender from the reserved unauthenticated
sentinel `"none" || 0x00`. -/
theorem senderHmacCommitInput_opt_injective :
    Function.Injective fun w : Option AuthSenderId =>
      senderHmacCommitInput (encodeOptSenderId w).val := by
  intro w₁ w₂ h
  exact encodeOptSenderId_injective (Subtype.ext (senderHmacCommitInput_injective h))

/-- Map an optional arbitrary-length authenticated `sender_id` (any `OctetString` distinct from the
reserved `unauthSenderId`, with no `< 65536` cap) to its wire encoding, sending `none` to
`unauthSenderId` (`"none" || 0x00`). -/
def encodeOptRawSenderId : Option { s : OctetString // s ≠ unauthSenderId } → OctetString
  | none => unauthSenderId
  | some s => s.val

/-- `encodeOptRawSenderId` is injective on arbitrary-length `sender_id`s distinct from
`unauthSenderId`. -/
theorem encodeOptRawSenderId_injective : Function.Injective encodeOptRawSenderId := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => exact absurd h.symm s.property
  | some s₁ =>
    cases b with
    | none => exact absurd h s₁.property
    | some s₂ => exact congrArg some (Subtype.ext h)

/-- **`senderHmacCommitInput` composed with `encodeOptRawSenderId` is injective** on unbounded
optional `sender_id`s (no `< 65536` bound). -/
theorem senderHmacCommitInput_optRaw_injective :
    Function.Injective fun w : Option { s : OctetString // s ≠ unauthSenderId } =>
      senderHmacCommitInput (encodeOptRawSenderId w) :=
  senderHmacCommitInput_injective.comp encodeOptRawSenderId_injective

/-- `senderHmacCommitInput` never collides with `senderSaltInput`. -/
theorem senderHmacCommitInput_ne_senderSaltInput (senderId nonce : OctetString) :
    senderHmacCommitInput senderId ≠ senderSaltInput nonce := by
  rw [senderHmacCommitInput_eq_cons]
  exact MoleDomainLabel.encode_ne_of_ne (l₁ := .senderCommitment) (l₂ := .senderSalt)
    (by decide) _ _

/-- `senderHmacCommitInput` never collides with `Deploy.taggedEnc` in any role (octet 0 is
`'M' = 77`, whereas `roleOctet` is in `{1, 2, 3}`). -/
theorem senderHmacCommitInput_ne_taggedEnc (senderId : OctetString) (x : WireMsg) :
    senderHmacCommitInput senderId ≠ taggedEnc x := by
  intro h
  have h0 := congrArg (fun l : OctetString => l[0]?) h
  have hl : (senderHmacCommitInput senderId)[0]? = senderCommitLabel[0]? := by
    rw [senderHmacCommitInput_eq_cons]
    exact List.getElem?_append_left (by simp)
  rw [hl] at h0
  simp only [taggedEnc, List.getElem?_cons_zero] at h0
  cases hr : x.role <;> rw [hr] at h0 <;> exact absurd h0 (by decide)

/-- `senderHmacCommitInput` never collides with any `Deploy.asciiRoleLabel`-prefixed input. -/
theorem senderHmacCommitInput_ne_asciiRole (senderId : OctetString) (r : AuthRole)
    (rest : OctetString) :
    senderHmacCommitInput senderId ≠ asciiRoleLabel r ++ (0 :: rest) := by
  rw [senderHmacCommitInput_eq_cons]
  exact labeled_ne_of_label_ne _ _ zero_not_mem_senderCommitLabel
    (zero_not_mem_asciiRoleLabel r) (by cases r <;> decide)

/-- `senderHmacCommitInput` never collides with `Deploy.asciiTaggedEnc` in any role. -/
theorem senderHmacCommitInput_ne_asciiTaggedEnc (senderId : OctetString) (x : WireMsg) :
    senderHmacCommitInput senderId ≠ asciiTaggedEnc x :=
  senderHmacCommitInput_ne_asciiRole senderId x.role (draftEnc x)

/-- `senderHmacCommitInput` never collides with `Deploy.presAsciiTaggedEnc` in any role (including
receipts carrying a 32-octet `presentation_binding`). -/
theorem senderHmacCommitInput_ne_presAsciiTaggedEnc (senderId : OctetString) (x : PresWireMsg) :
    senderHmacCommitInput senderId ≠ presAsciiTaggedEnc x :=
  senderHmacCommitInput_ne_asciiRole senderId x.role (presDraftEnc x)

/-- RFC 2104 Section 2 inner-pad byte `ipad = 0x36`. -/
def hmacIpad : Octet := 0x36

/-- RFC 2104 Section 2 outer-pad byte `opad = 0x5c`. -/
def hmacOpad : Octet := 0x5c

/-- Zero-pad a fixed 32-octet key on the right to SHA-256's 64-octet block size (RFC 2104 Section
2, `32 ≤ 64`, so no long-key hashing occurs). -/
def padKey64 (key : Octets 32) : OctetString :=
  key.toList ++ List.replicate 32 0

/-- `padKey64` always produces a 64-octet block. -/
@[simp] theorem length_padKey64 (key : Octets 32) : (padKey64 key).length = 64 := by
  simp [padKey64]

/-- **`padKey64` is injective on fixed 32-octet keys.** Fixing the key length at 32 octets (`≤ 64`)
avoids both RFC 2104 long-key hashing and trailing-zero key-padding collisions. -/
theorem padKey64_injective : Function.Injective padKey64 := by
  intro k₀ k₁ h
  simp only [padKey64, List.append_cancel_right_eq] at h
  exact List.ofFn_injective h

/-- XOR every octet of `bs` with a constant pad byte `pad`. -/
def xorPad (pad : Octet) (bs : OctetString) : OctetString :=
  bs.map fun b => ⟨b.val ^^^ pad.val, Nat.xor_lt_two_pow b.isLt pad.isLt⟩

/-- `xorPad` preserves octet-string length. -/
@[simp] theorem length_xorPad (pad : Octet) (bs : OctetString) :
    (xorPad pad bs).length = bs.length :=
  List.length_map _

/-- `xorPad pad` is an involution. -/
theorem xorPad_involutive (pad : Octet) (bs : OctetString) :
    xorPad pad (xorPad pad bs) = bs := by
  simp only [xorPad, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id bs]
  refine List.map_congr_left fun b _ => Fin.ext ?_
  simp [Nat.xor_assoc, Nat.xor_self]

/-- **`xorPad pad` is injective** for every pad octet `pad`. -/
theorem xorPad_injective (pad : Octet) : Function.Injective (xorPad pad) := fun a b h => by
  rw [← xorPad_involutive pad a, ← xorPad_involutive pad b, h]

/-- RFC 2104 Section 2 HMAC specialized to a 64-octet-block, 32-octet-output hash function (such as
SHA-256) and a fixed 32-octet key:
`hash ((key' ⊕ opad) || hash ((key' ⊕ ipad) || msg))` where `key' = padKey64 key`. (Does not model
FIPS 180-4's `< 2^64`-bit input-length limit.) -/
def rfc2104Hmac32 (hash : OctetString → Octets 32) (key : Octets 32) (msg : OctetString) :
    Octets 32 :=
  let key' := padKey64 key
  hash (xorPad hmacOpad key' ++ (hash (xorPad hmacIpad key' ++ msg)).toList)

/-- Explicit, computable collision extractor for `rfc2104Hmac32`: given `(k₀, m₀)` and `(k₁, m₁)`,
returns the inner hash-input pair when `k₀ = k₁` and the inner digests agree, and the outer
hash-input pair otherwise. -/
def rfc2104Hmac32CollPair (hash : OctetString → Octets 32) (k₀ : Octets 32) (m₀ : OctetString)
    (k₁ : Octets 32) (m₁ : OctetString) : OctetString × OctetString :=
  let in₀ := xorPad hmacIpad (padKey64 k₀) ++ m₀
  let in₁ := xorPad hmacIpad (padKey64 k₁) ++ m₁
  let h₀ := hash in₀
  let h₁ := hash in₁
  if k₀ = k₁ ∧ h₀ = h₁ then (in₀, in₁)
  else (xorPad hmacOpad (padKey64 k₀) ++ h₀.toList, xorPad hmacOpad (padKey64 k₁) ++ h₁.toList)

/-- **Collision extraction for `rfc2104Hmac32` (same-salt and cross-salt).** Whenever
`rfc2104Hmac32 hash k₀ m₀ = rfc2104Hmac32 hash k₁ m₁` with `(k₀, m₀) ≠ (k₁, m₁)`,
`rfc2104Hmac32CollPair` returns a distinct pair `(x, y)` colliding under `hash` (covering both
`k₀ = k₁` and `k₀ ≠ k₁`, with no factor-of-2 loss). -/
theorem rfc2104Hmac32_collision_extract (hash : OctetString → Octets 32)
    {k₀ k₁ : Octets 32} {m₀ m₁ : OctetString}
    (hne : (k₀, m₀) ≠ (k₁, m₁))
    (heq : rfc2104Hmac32 hash k₀ m₀ = rfc2104Hmac32 hash k₁ m₁) :
    let p := rfc2104Hmac32CollPair hash k₀ m₀ k₁ m₁
    p.1 ≠ p.2 ∧ hash p.1 = hash p.2 := by
  dsimp only [rfc2104Hmac32CollPair]
  split_ifs with hin
  · obtain ⟨hk, hh⟩ := hin
    refine ⟨fun h => ?_, hh⟩
    subst hk
    simp only [List.append_cancel_left_eq] at h
    exact hne (Prod.ext rfl h)
  · refine ⟨fun h => ?_, heq⟩
    obtain ⟨hkx, hhl⟩ := List.append_inj h (by simp)
    have hk : k₀ = k₁ := padKey64_injective (xorPad_injective hmacOpad hkx)
    have hh : hash (xorPad hmacIpad (padKey64 k₀) ++ m₀) =
        hash (xorPad hmacIpad (padKey64 k₁) ++ m₁) := List.ofFn_injective hhl
    exact hin ⟨hk, hh⟩

/-- RFC 2104 Section 2 key normalization for a variable-length key and a 64-octet block size: keys
longer than 64 octets are hashed to 32 octets, and the result is zero-padded on the right to 64
octets. -/
def padVarKey64 (hash : OctetString → Octets 32) (key : OctetString) : OctetString :=
  let k := if 64 < key.length then (hash key).toList else key
  k ++ List.replicate (64 - k.length) 0

/-- On fixed 32-octet keys, RFC 2104 variable-length key normalization reduces to `padKey64` (no
hashing of the key). -/
@[simp] theorem padVarKey64_eq_padKey64 (hash : OctetString → Octets 32) (key : Octets 32) :
    padVarKey64 hash key.toList = padKey64 key := by
  simp [padVarKey64, padKey64]

/-- **Necessity of fixing the HMAC key length for cross-salt binding.** Under RFC 2104
variable-length key normalization, `k = [1]` and `k ++ [0] = [1, 0]` are distinct keys of length
`≤ 64` that zero-pad to the exact same 64-octet block (for every `hash`). -/
theorem rfc2104_varKey_zeroPad_collision (hash : OctetString → Octets 32) :
    let k : OctetString := [1]
    k ≠ k ++ [0] ∧ padVarKey64 hash k = padVarKey64 hash (k ++ [0]) := by
  refine ⟨by decide, ?_⟩
  simp only [padVarKey64, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    show ¬ (64 < 1) by decide, show ¬ (64 < 2) by decide, ↓reduceIte]
  decide

end MoleSpec.RequestBinding.Sender
