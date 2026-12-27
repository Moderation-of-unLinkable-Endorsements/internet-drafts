module

public import MoleSpec.RequestBinding.Sender.Vouching
public import MoleSpec.RequestBinding.Sender.Encoding
public import MoleSpec.RequestBinding.Presentation
public import MoleSpec.Deploy.MultiKey
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete sender-authenticator instantiations

This module instantiates `SenderAuth` for the mechanisms listed in the proposed sender-binding
section and records which of Property 1 (binding) and Property 2 (vouching) each achieves:

* **HTTP Message Signatures (RFC 9421) + `Content-Digest` (RFC 9530), e.g. Web Bot Auth:** covers
  `(hdr, dg body)`. Property 1: yes. Property 2: yes, `N * eufCmaExperiment + digestAdv`
  (`vouched_signature`).
* **Client TLS certificate or TLS exporter value:** covers the full `Request`. Property 1: yes.
  Property 2: yes, `conn.eufAdv` (`vouched_connection`).
* **HTTP Message Signatures without `Content-Digest`; DPoP (RFC 9449):** covers `hdr` only.
  Property 1: yes. Property 2: no (`headers_only_swap` in `Necessity.lean`).
* **Cookie or bearer token:** covers `()` (token ignores input). Property 1: yes (per token
  holder). Property 2: no (`bearer_swap` in `Necessity.lean`).

It also provides:

* `AuthMethod` and `encodeMethodId`: NUL-free ASCII mechanism labels feeding `labeledSenderId` so
  a Relying Party accepting multiple mechanisms obtains injective `OctetString` sender identifiers
  (`MethodSeparated.injective_encodeMethodId`).
* `draftHashCommitment` and `draftHashCommitment_binding_le_hashColl`: instantiating
  `Credential.HashCommitment` with `senderCommitInput` over fixed-length salts and `Deploy.Field`
  sender identifiers, reducing `Commitment.Scheme.bindingExperiment` to collision resistance of
  the underlying hash function (plus 32-octet `draftHashCommitment32`, `draftOptHashCommitment32`,
  and `draftOptHashCommitment32_binding_le_hashColl`).
* `draftHmacCommitment32`, `draftOptHmacCommitment32`, and `draftOptMethodHmacCommitment32`
  (additive HMAC-SHA-256 commitment variant over `senderHmacCommitInput`, with no `I2OSP(len, 2)`
  or `< 65536` cap on `draftHmacCommitment32` and `draftOptMethodHmacCommitment32`), reducing both
  same-salt and cross-salt `Commitment.Scheme.bindingExperiment` of `rfc2104Hmac32 sha256` directly
  to `hashCollExp` of `sha256` (`draftHmacCommitment32_binding_le_hashColl`,
  `draftOptHmacCommitment32_binding_le_hashColl`,
  `draftOptMethodHmacCommitment32_binding_le_hashColl`).
* `toEufForger`, `isQueryBounded_toEufForger`, `sig_eufAdv_le_eufCma`,
  `ofScheme_eufAdv_le_eufCma`: the `Fin N` i.i.d. existential-unforgeability counterpart of
  `Deploy.Sig.sufAdv_le_sufCma`, discharging `N`-key `Deploy.Sig.eufAdv` (even with adaptive
  corruption and without verification-query loss) directly to `cslib-frontier`'s single-key
  `Signature.Scheme.eufCmaExperiment` with factor `N` and query budget `q`.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability MoleSpec.Deploy Auth
open scoped ENNReal

/-! ### Authentication-method labels -/

/-- The six sender-authentication mechanisms discussed in the proposed sender-binding section. -/
inductive AuthMethod where
  /-- HTTP Message Signatures (RFC 9421), such as Web Bot Auth. -/
  | httpMsgSig
  /-- Demonstrating Proof of Possession (DPoP, RFC 9449). -/
  | dpop
  /-- Mutual TLS with a client certificate. -/
  | tlsClientCert
  /-- A value exported from the TLS connection (scoped to that single connection). -/
  | tlsExporter
  /-- An HTTP session cookie (including one set in the challenge response). -/
  | cookie
  /-- An HTTP bearer token. -/
  | bearer
  deriving DecidableEq, Repr

/-- Distinct, NUL-free ASCII label for each `AuthMethod`. These six strings are illustrative
examples rather than labels standardized by the proposed sender-binding section. -/
def AuthMethod.label : AuthMethod → OctetString
  | .httpMsgSig => asciiOctets "http-msg-sig"
  | .dpop => asciiOctets "dpop"
  | .tlsClientCert => asciiOctets "tls-client-cert"
  | .tlsExporter => asciiOctets "tls-exporter"
  | .cookie => asciiOctets "cookie"
  | .bearer => asciiOctets "bearer"

/-- No `AuthMethod.label` contains the `0x00` delimiter octet. -/
theorem AuthMethod.zero_not_mem_label (m : AuthMethod) : (0 : Octet) ∉ m.label := by
  cases m <;> decide

/-- Distinct `AuthMethod`s have distinct ASCII labels. -/
theorem AuthMethod.label_injective : Function.Injective AuthMethod.label := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Encode a `TaggedId AuthMethod OctetString` as `label || 0x00 || raw`. -/
def encodeMethodId (t : TaggedId AuthMethod OctetString) : OctetString :=
  labeledSenderId t.method.label t.raw

/-- The octet length of `encodeMethodId t` is `t.method.label.length + 1 + t.raw.length`. -/
@[simp] theorem length_encodeMethodId (t : TaggedId AuthMethod OctetString) :
    (encodeMethodId t).length = t.method.label.length + 1 + t.raw.length := by
  simp only [encodeMethodId, labeledSenderId, List.length_append, List.length_cons]
  omega

/-- Package `encodeMethodId t` as a `Deploy.Field` (for use with `draftHashCommitment`) whenever
the encoded length fits in two octets (`< 65536`). -/
def encodeMethodIdField (t : TaggedId AuthMethod OctetString)
    (h : t.method.label.length + 1 + t.raw.length < 65536) : Field :=
  ⟨encodeMethodId t, by simpa only [length_encodeMethodId] using h⟩

/-- `encodeMethodId` is injective across all six methods and arbitrary raw octet strings. -/
theorem encodeMethodId_injective : Function.Injective encodeMethodId := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  obtain ⟨hl, hr⟩ := labeledSenderId_inj m₁.zero_not_mem_label m₂.zero_not_mem_label h
  exact congrArg₂ TaggedId.mk (AuthMethod.label_injective hl) hr

/-- A `MethodSeparated` sender assignment encoded via `encodeMethodId` is injective into
`OctetString`. -/
theorem MethodSeparated.injective_encodeMethodId {J E : Type}
    {methodOf : Principal J E → AuthMethod} {rawOf : Principal J E → OctetString}
    (h : MethodSeparated methodOf rawOf) :
    Function.Injective fun p => encodeMethodId ⟨methodOf p, rawOf p⟩ :=
  encodeMethodId_injective.comp h.injective_taggedId

/-- Every `AuthMethod.label` consists of non-NUL ASCII octets. -/
theorem AuthMethod.isAsciiNoNul_label (m : AuthMethod) : IsAsciiNoNul m.label := by
  cases m <;> decide

/-- No `AuthMethod.label` equals the reserved unauthenticated label `"none"`. -/
theorem AuthMethod.label_ne_unauth (m : AuthMethod) : m.label ≠ unauthMethodLabel := by
  cases m <;> decide

/-- Every `AuthMethod.label` is a `ValidAuthMethod`. -/
theorem AuthMethod.validAuthMethod_label (m : AuthMethod) : ValidAuthMethod m.label :=
  ⟨m.isAsciiNoNul_label, m.label_ne_unauth⟩

/-- No `encodeMethodId` ever equals the reserved unauthenticated `unauthSenderId`
(`"none" || 0x00`). -/
theorem encodeMethodId_ne_unauthSenderId (t : TaggedId AuthMethod OctetString) :
    encodeMethodId t ≠ unauthSenderId :=
  labeledSenderId_ne_unauthSenderId t.method.zero_not_mem_label t.method.label_ne_unauth

/-- Package a bounded `TaggedId AuthMethod OctetString` as an `AuthSenderId`. -/
def encodeMethodAuthId (t : TaggedId AuthMethod OctetString)
    (h : t.method.label.length + 1 + t.raw.length < 65536) : AuthSenderId where
  method := t.method.label
  value := t.raw
  validMethod := t.method.validAuthMethod_label
  fits := by
    change (encodeMethodId t).length < 65536
    rwa [length_encodeMethodId]

/-- Encode an optional `TaggedId AuthMethod OctetString`, mapping `none` to the reserved
`unauthSenderId` (`"none" || 0x00`). -/
def encodeOptMethodId : Option (TaggedId AuthMethod OctetString) → OctetString
  | none => unauthSenderId
  | some t => encodeMethodId t

/-- `encodeOptMethodId` is injective across all six methods, arbitrary raw octet strings, and the
reserved unauthenticated identifier `none`. -/
theorem encodeOptMethodId_injective : Function.Injective encodeOptMethodId := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some t => exact absurd h.symm (encodeMethodId_ne_unauthSenderId t)
  | some t₁ =>
    cases b with
    | none => exact absurd h (encodeMethodId_ne_unauthSenderId t₁)
    | some t₂ => exact congrArg some (encodeMethodId_injective h)

/-- A `MethodSeparated` sender assignment extended with `none ↦ unauthSenderId` is injective into
`OctetString`. -/
theorem MethodSeparated.injective_encodeOptMethodId {J E : Type}
    {methodOf : Principal J E → AuthMethod} {rawOf : Principal J E → OctetString}
    (h : MethodSeparated methodOf rawOf) :
    Function.Injective fun w : Option (Principal J E) =>
      encodeOptMethodId (w.map fun p => ⟨methodOf p, rawOf p⟩) :=
  encodeOptMethodId_injective.comp (Option.map_injective h.injective_taggedId)

/-! ### Hash-based commitment using `senderCommitInput` -/

/-- `Deploy.Field` is non-trivial (it contains `[]` and `[0]`). -/
theorem field_nontrivial : ∃ x₀ x₁ : Field, x₀ ≠ x₁ :=
  ⟨Field.empty, ⟨[0], by decide⟩, by decide⟩

/-- The `HashCommitment` induced by a (possibly keyed) hash function `hash` applied to
`senderCommitInput salt sender_id` with fixed-length `saltLen`-octet salts and `Deploy.Field`
sender identifiers (`length < 2 ^ 16`). For SHA-256, take `CK = Unit`, `saltLen = 32`,
`C = FixedBytes 32` (and `openGen = ProbComp.uniform (FixedBytes 32)` to apply `hiding_prf_draft`
or `hiding_prf_draft_fixed`). As with any unkeyed compressing hash (`CK = Unit`), concrete binding
is meaningful only against the explicit reduction (an unbounded adversary can hardcode a
collision). Only *binding* is reduced here (`draftHashCommitment_binding_le_hashColl`); hiding in
the random-oracle model is not mechanized. -/
def draftHashCommitment {CK C : Type} (saltLen : ℕ) (keyGen : ProbComp CK)
    (hash : CK → OctetString → C) (openGen : ProbComp (FixedBytes saltLen)) :
    Credential.HashCommitment CK Field C (FixedBytes saltLen) where
  keyGen := keyGen
  com ck id r := hash ck (senderCommitInput r.toList id.val)
  openGen := openGen

/-- Keyed hash-collision experiment over `OctetString`. -/
def hashCollExp {CK C : Type} [DecidableEq C] (keyGen : ProbComp CK)
    (hash : CK → OctetString → C) (B : CK → ProbComp (OctetString × OctetString)) :
    Experiment := do
  let ck ← keyGen
  let (x, y) ← B ck
  pure (decide (x ≠ y ∧ hash ck x = hash ck y))

/-- Any binding adversary against `draftHashCommitment` yields a collision finder against `hash`
with at least the same success probability, because `senderCommitInput` is injective on
fixed-length salts. -/
theorem draftHashCommitment_binding_le_hashColl {CK C : Type} [DecidableEq C]
    (saltLen : ℕ) (keyGen : ProbComp CK) (hash : CK → OctetString → C)
    (openGen : ProbComp (FixedBytes saltLen))
    (B : CK → ProbComp (Commitment.BindingCollision Field C (FixedBytes saltLen))) :
    Pr[((draftHashCommitment saltLen keyGen hash openGen).toScheme
        field_nontrivial).bindingExperiment B] ≤
      Pr[hashCollExp keyGen hash fun ck =>
        (fun w => (senderCommitInput w.opening₀.toList w.msg₀.val,
          senderCommitInput w.opening₁.toList w.msg₁.val)) <$> B ck] := by
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, hashCollExp, draftHashCommitment,
    Credential.HashCommitment.toScheme, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun w _ => ?_
  simp only [Commitment.Scheme.isBindingCollision, ProbComp.eval_pure]
  by_cases hwin : w.msg₀ ≠ w.msg₁ ∧
      hash ck (senderCommitInput w.opening₀.toList w.msg₀.val) = w.commitment ∧
      hash ck (senderCommitInput w.opening₁.toList w.msg₁.val) = w.commitment
  · obtain ⟨hne, h₀, h₁⟩ := hwin
    have hxne : senderCommitInput w.opening₀.toList w.msg₀.val ≠
        senderCommitInput w.opening₁.toList w.msg₁.val := fun heq =>
      hne (Subtype.ext (senderCommitInput_inj_of_salt_length_eq (by simp) heq).2)
    simp [hne, h₀, h₁, hxne]
  · rw [PMF.pure_apply, ite_eq_right]
    · exact zero_le
    · intro h
      have h' := h.symm
      simp only [Bool.and_eq_true] at h'
      exact hwin ⟨of_decide_eq_true h'.1.1, of_decide_eq_true h'.1.2, of_decide_eq_true h'.2⟩

/-- Canonical 32-octet-salt, 32-octet-output `draftHashCommitment` over `Deploy.Field` (e.g.
`CK = Unit`, `hash = fun _ => SHA-256`, `openGen = ProbComp.uniform SenderSalt`). -/
def draftHashCommitment32 {CK : Type} (keyGen : ProbComp CK)
    (hash : CK → OctetString → SenderCommitment) (openGen : ProbComp SenderSalt) :
    Credential.HashCommitment CK Field SenderCommitment SenderSalt :=
  draftHashCommitment 32 keyGen hash openGen

/-- Canonical 32-octet `HashCommitment` over `Option AuthSenderId`, encoding `none` to the reserved
`unauthSenderIdField` (`"none" || 0x00`) and `some s` to `s.toField` (`method || 0x00 || value`)
via `encodeOptSenderId`. -/
def draftOptHashCommitment32 {CK : Type} (keyGen : ProbComp CK)
    (hash : CK → OctetString → SenderCommitment) (openGen : ProbComp SenderSalt) :
    Credential.HashCommitment CK (Option AuthSenderId) SenderCommitment SenderSalt :=
  commitComap (draftHashCommitment32 keyGen hash openGen) encodeOptSenderId

/-- **Binding of `draftOptHashCommitment32` reduces to `hashCollExp`.** Because
`senderCommitInput32_opt_injective` separates every authenticated sender and the reserved
unauthenticated sentinel `"none" || 0x00` under 32-octet salts, any binding adversary yields a
collision of `hash` with at least the same probability. -/
theorem draftOptHashCommitment32_binding_le_hashColl {CK : Type}
    (keyGen : ProbComp CK) (hash : CK → OctetString → SenderCommitment)
    (openGen : ProbComp SenderSalt)
    (B : CK → ProbComp (Commitment.BindingCollision (Option AuthSenderId) SenderCommitment
      SenderSalt)) :
    Pr[((draftOptHashCommitment32 keyGen hash openGen).toScheme
        option_nontrivial).bindingExperiment B] ≤
      Pr[hashCollExp keyGen hash fun ck =>
        (fun w => (senderCommitInput32 w.opening₀ (encodeOptSenderId w.msg₀),
          senderCommitInput32 w.opening₁ (encodeOptSenderId w.msg₁))) <$> B ck] := by
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, hashCollExp, draftOptHashCommitment32,
    draftHashCommitment32, draftHashCommitment, commitComap, senderCommitInput32,
    Credential.HashCommitment.toScheme, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun w _ => ?_
  simp only [Commitment.Scheme.isBindingCollision, ProbComp.eval_pure]
  by_cases hwin : w.msg₀ ≠ w.msg₁ ∧
      hash ck (senderCommitInput w.opening₀.toList (encodeOptSenderId w.msg₀).val) = w.commitment ∧
      hash ck (senderCommitInput w.opening₁.toList (encodeOptSenderId w.msg₁).val) = w.commitment
  · obtain ⟨hne, h₀, h₁⟩ := hwin
    have hxne : senderCommitInput w.opening₀.toList (encodeOptSenderId w.msg₀).val ≠
        senderCommitInput w.opening₁.toList (encodeOptSenderId w.msg₁).val := fun heq =>
      hne (Prod.mk.inj (senderCommitInput32_opt_injective heq)).2
    simp [hne, h₀, h₁, hxne]
  · rw [PMF.pure_apply, ite_eq_right]
    · exact zero_le
    · intro h
      have h' := h.symm
      simp only [Bool.and_eq_true] at h'
      exact hwin ⟨of_decide_eq_true h'.1.1, of_decide_eq_true h'.1.2, of_decide_eq_true h'.2⟩

/-! ### Additive HMAC-SHA-256 commitment using `senderHmacCommitInput` -/

/-- `OctetString` is non-trivial (it contains `[]` and `[0]`). -/
theorem octetString_nontrivial : ∃ x₀ x₁ : OctetString, x₀ ≠ x₁ :=
  ⟨[], [0], by decide⟩

/-- `TaggedId AuthMethod OctetString` is nonempty (witnessed by `httpMsgSig` and `[]`). -/
instance instNonemptyTaggedAuthMethodOctets : Nonempty (TaggedId AuthMethod OctetString) :=
  ⟨⟨.httpMsgSig, []⟩⟩

/-- Additive 32-octet HMAC-based `HashCommitment` over **arbitrary-length** `OctetString` sender
identifiers (no `I2OSP(len, 2)` prefix or `< 65536` bound):
`com () senderId salt = hmac salt ("MOLE-Sender-Commitment-v1" || 0x00 || senderId)`.
With `hmac = rfc2104Hmac32 sha256`, binding reduces to `hashCollExp` of `sha256`
(`draftHmacCommitment32_binding_le_hashColl`); with `openGen = ProbComp.uniform SenderSalt`, hiding
reduces in the standard model to 1-query `PRF.prfAdvantage` of `hmac` (see
`hmacCommitment_hiding_le_prf` and `hiding_opt_prf_hmac32` in `Hiding.lean`). -/
def draftHmacCommitment32 (hmac : SenderSalt → OctetString → SenderCommitment)
    (openGen : ProbComp SenderSalt) :
    Credential.HashCommitment Unit OctetString SenderCommitment SenderSalt where
  keyGen := pure ()
  com _ id r := deriveSenderHmacCommitment32 hmac r id
  openGen := openGen

/-- Additive 32-octet HMAC-based `HashCommitment` over `Option AuthSenderId`, encoding `none` to
`unauthSenderId` (`"none" || 0x00`) and `some s` to `s.toField.val` (`method || 0x00 || value`) via
`encodeOptSenderId`. Mirrors `draftOptHashCommitment32` for drop-in switching. -/
def draftOptHmacCommitment32 (hmac : SenderSalt → OctetString → SenderCommitment)
    (openGen : ProbComp SenderSalt) :
    Credential.HashCommitment Unit (Option AuthSenderId) SenderCommitment SenderSalt :=
  commitComap (draftHmacCommitment32 hmac openGen) fun w => (encodeOptSenderId w).val

/-- Additive 32-octet HMAC-based `HashCommitment` over arbitrary-length
`Option (TaggedId AuthMethod OctetString)` (no `< 65536` bound), encoding `none` to
`unauthSenderId` (`"none" || 0x00`) and `some t` to `encodeMethodId t` via `encodeOptMethodId`. -/
def draftOptMethodHmacCommitment32 (hmac : SenderSalt → OctetString → SenderCommitment)
    (openGen : ProbComp SenderSalt) :
    Credential.HashCommitment Unit (Option (TaggedId AuthMethod OctetString)) SenderCommitment
      SenderSalt :=
  commitComap (draftHmacCommitment32 hmac openGen) encodeOptMethodId

/-- **Binding of `commitComap (draftHmacCommitment32 (rfc2104Hmac32 sha256) openGen) enc` reduces
to `hashCollExp` of `sha256`** for any injective `enc : M → OctetString`, covering both same-salt
(`opening₀ = opening₁`) and cross-salt (`opening₀ ≠ opening₁`) collisions via
`rfc2104Hmac32CollPair` (with no factor-of-2 loss). -/
theorem draftHmacCommitment32_comap_binding_le_hashColl {M : Type} [DecidableEq M]
    (hM : ∃ x₀ x₁ : M, x₀ ≠ x₁) {enc : M → OctetString} (henc : Function.Injective enc)
    (sha256 : OctetString → SenderCommitment) (openGen : ProbComp SenderSalt)
    (B : Unit → ProbComp (Commitment.BindingCollision M SenderCommitment SenderSalt)) :
    Pr[((commitComap (draftHmacCommitment32 (rfc2104Hmac32 sha256) openGen) enc).toScheme
        hM).bindingExperiment B] ≤
      Pr[hashCollExp (pure ()) (fun _ => sha256) fun ck =>
        (fun w => rfc2104Hmac32CollPair sha256
          w.opening₀ (senderHmacCommitInput (enc w.msg₀))
          w.opening₁ (senderHmacCommitInput (enc w.msg₁))) <$> B ck] := by
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, hashCollExp, commitComap, draftHmacCommitment32,
    deriveSenderHmacCommitment32, Credential.HashCommitment.toScheme, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun w _ => ?_
  simp only [Commitment.Scheme.isBindingCollision, ProbComp.eval_pure]
  by_cases hwin : w.msg₀ ≠ w.msg₁ ∧
      rfc2104Hmac32 sha256 w.opening₀ (senderHmacCommitInput (enc w.msg₀)) = w.commitment ∧
      rfc2104Hmac32 sha256 w.opening₁ (senderHmacCommitInput (enc w.msg₁)) = w.commitment
  · obtain ⟨hne, h₀, h₁⟩ := hwin
    have hpne : (w.opening₀, senderHmacCommitInput (enc w.msg₀)) ≠
        (w.opening₁, senderHmacCommitInput (enc w.msg₁)) := fun hp =>
      hne (henc (senderHmacCommitInput_injective (Prod.mk.inj hp).2))
    obtain ⟨hxne, hxeq⟩ := rfc2104Hmac32_collision_extract sha256 hpne (h₀.trans h₁.symm)
    simp [hne, h₀, h₁, hxne, hxeq]
  · rw [PMF.pure_apply, ite_eq_right]
    · exact zero_le
    · intro h
      have h' := h.symm
      simp only [Bool.and_eq_true] at h'
      exact hwin ⟨of_decide_eq_true h'.1.1, of_decide_eq_true h'.1.2, of_decide_eq_true h'.2⟩

/-- **Binding of `draftHmacCommitment32` (with `rfc2104Hmac32 sha256`) reduces to `hashCollExp` of
`sha256`** on arbitrary-length `OctetString` sender identifiers, covering both same-salt and
cross-salt collisions. -/
theorem draftHmacCommitment32_binding_le_hashColl
    (sha256 : OctetString → SenderCommitment) (openGen : ProbComp SenderSalt)
    (B : Unit → ProbComp (Commitment.BindingCollision OctetString SenderCommitment SenderSalt)) :
    Pr[((draftHmacCommitment32 (rfc2104Hmac32 sha256) openGen).toScheme
        octetString_nontrivial).bindingExperiment B] ≤
      Pr[hashCollExp (pure ()) (fun _ => sha256) fun ck =>
        (fun w => rfc2104Hmac32CollPair sha256
          w.opening₀ (senderHmacCommitInput w.msg₀)
          w.opening₁ (senderHmacCommitInput w.msg₁)) <$> B ck] :=
  draftHmacCommitment32_comap_binding_le_hashColl octetString_nontrivial Function.injective_id
    sha256 openGen B

/-- **Binding of `draftOptHmacCommitment32` (with `rfc2104Hmac32 sha256`) reduces to `hashCollExp`
of `sha256`** over `Option AuthSenderId` (including `some s` vs. `none`), covering both same-salt
and cross-salt collisions. -/
theorem draftOptHmacCommitment32_binding_le_hashColl
    (sha256 : OctetString → SenderCommitment) (openGen : ProbComp SenderSalt)
    (B : Unit → ProbComp (Commitment.BindingCollision (Option AuthSenderId) SenderCommitment
      SenderSalt)) :
    Pr[((draftOptHmacCommitment32 (rfc2104Hmac32 sha256) openGen).toScheme
        option_nontrivial).bindingExperiment B] ≤
      Pr[hashCollExp (pure ()) (fun _ => sha256) fun ck =>
        (fun w => rfc2104Hmac32CollPair sha256
          w.opening₀ (senderHmacCommitInput (encodeOptSenderId w.msg₀).val)
          w.opening₁ (senderHmacCommitInput (encodeOptSenderId w.msg₁).val)) <$> B ck] :=
  draftHmacCommitment32_comap_binding_le_hashColl option_nontrivial
    (Subtype.val_injective.comp encodeOptSenderId_injective) sha256 openGen B

/-- **Binding of `draftOptMethodHmacCommitment32` (with `rfc2104Hmac32 sha256`) reduces to
`hashCollExp` of `sha256`** over arbitrary-length `Option (TaggedId AuthMethod OctetString)` (no
`< 65536` bound), covering both same-salt and cross-salt collisions. -/
theorem draftOptMethodHmacCommitment32_binding_le_hashColl
    (sha256 : OctetString → SenderCommitment) (openGen : ProbComp SenderSalt)
    (B : Unit → ProbComp (Commitment.BindingCollision (Option (TaggedId AuthMethod OctetString))
      SenderCommitment SenderSalt)) :
    Pr[((draftOptMethodHmacCommitment32 (rfc2104Hmac32 sha256) openGen).toScheme
        option_nontrivial).bindingExperiment B] ≤
      Pr[hashCollExp (pure ()) (fun _ => sha256) fun ck =>
        (fun w => rfc2104Hmac32CollPair sha256
          w.opening₀ (senderHmacCommitInput (encodeOptMethodId w.msg₀))
          w.opening₁ (senderHmacCommitInput (encodeOptMethodId w.msg₁))) <$> B ck] :=
  draftHmacCommitment32_comap_binding_le_hashColl option_nontrivial
    encodeOptMethodId_injective sha256 openGen B

/-! ### Multi-key `Sig.eufAdv` to single-key `Signature.Scheme.eufCmaExperiment` -/

section MultiKeyEuf

private theorem runWith_map_eq_of_terminal {Q S R α : Type} {spec : Q → Type}
    (first second : (q : Q) → StateT S PMF (spec q)) (obs : S → Option R)
    (hstep : ∀ q s, obs s = none →
      first q s = second q s ∨
      ∃ r, (∀ z ∈ (first q s).support, obs z.2 = some r) ∧
           (∀ z ∈ (second q s).support, obs z.2 = some r))
    (h₁ : ∀ q s r, obs s = some r → ∀ z ∈ (first q s).support, obs z.2 = some r)
    (h₂ : ∀ q s r, obs s = some r → ∀ z ∈ (second q s).support, obs z.2 = some r)
    (prog : ProbOracleComp spec α) (s : S) :
    (ProbOracleComp.runWith first prog s).map (fun x => obs x.2) =
      (ProbOracleComp.runWith second prog s).map (fun x => obs x.2) := by
  have settled (o : (q : Q) → StateT S PMF (spec q))
      (hs : ∀ q s r, obs s = some r → ∀ z ∈ (o q s).support, obs z.2 = some r)
      (p : ProbOracleComp spec α) (s : S) (r : R) (hr : obs s = some r) :
      (ProbOracleComp.runWith o p s).map (fun x => obs x.2) = PMF.pure (some r) := by
    simpa only [hr] using ProbOracleComp.map_runWith_of_frozen o (fun t => obs t = some r)
      obs (fun q t ht a t' hm => let hn := hs q t r ht (a, t') hm; ⟨hn, hn.trans ht.symm⟩) p s hr
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun c => ih c s)
  | query_bind q next ih =>
    cases hs : obs s with
    | some r => exact (settled first h₁ _ s r hs).trans (settled second h₂ _ s r hs).symm
    | none =>
      rcases hstep q s hs with heq | ⟨r, hr₁, hr₂⟩
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind, heq]
        exact congrArg _ (funext fun (a, t) => ih a t)
      · have hl : (ProbOracleComp.runWith first (ProbOracleComp.query q >>= next) s).map
            (fun x => obs x.2) = PMF.pure (some r) := by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some r))
            fun z hz => settled first h₁ (next z.1) z.2 r (hr₁ z hz)).trans (PMF.bind_const _ _)
        have hr : (ProbOracleComp.runWith second (ProbOracleComp.query q >>= next) s).map
            (fun x => obs x.2) = PMF.pure (some r) := by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
          exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some r))
            fun z hz => settled second h₂ (next z.1) z.2 r (hr₂ z hz)).trans (PMF.bind_const _ _)
        exact hl.trans hr.symm

private def projLog {I W T : Type} [DecidableEq I] (slot : I) (log : List (Issued I W T)) :
    List (W × T) :=
  log.filterMap fun x => if x.key = slot then some (x.value, x.tag) else none

private theorem mem_projLog_fst_iff {I W T : Type} [DecidableEq I]
    (slot : I) (log : List (Issued I W T)) (w : W) :
    w ∈ (projLog slot log).map Prod.fst ↔ ∃ y ∈ log, y.key = slot ∧ y.value = w := by
  simp only [projLog, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨w', t'⟩, ⟨y, hy, h⟩, rfl⟩
    by_cases hk : y.key = slot
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨y, hy, hk, h.1⟩
    · simp [hk] at h
  · rintro ⟨y, hy, hk, rfl⟩
    exact ⟨(y.value, y.tag), ⟨y, hy, by simp [hk]⟩, rfl⟩

private def isEufAt {I W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (f : Forgery I W T) : Bool :=
  decide (f.record.key = slot) && f.newValue

private def eufForgedAt {I K W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (a : Auth.State I K W T) : Bool :=
  a.forgeries.any (isEufAt slot)

private def firstEufAt {I K W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (a : Auth.State I K W T) : Option (W × T) :=
  (a.forgeries.find? (isEufAt slot)).map fun f => (f.record.value, f.record.tag)

private theorem isSome_firstEufAt {I K W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (a : Auth.State I K W T) :
    (firstEufAt slot a).isSome = eufForgedAt slot a := by
  apply Bool.eq_iff_iff.mpr
  simp [firstEufAt, eufForgedAt, List.find?_isSome]

private def eufOutcome {I K W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (a : Auth.State I K W T) : Option Bool :=
  if eufForgedAt slot a then some true
  else if slot ∈ a.corrupted then some false
  else none

private theorem decide_eufOutcome_true {I K W T : Type} [DecidableEq I] [DecidableEq W]
    (slot : I) (a : Auth.State I K W T) :
    decide (eufOutcome slot a = some true) = eufForgedAt slot a := by
  unfold eufOutcome
  cases hf : eufForgedAt slot a <;> by_cases hc : slot ∈ a.corrupted <;> simp [hc]

private theorem eufOutcome_corrupt {I K W T : Type} [DecidableEq I] [DecidableEq W]
    {slot i : I} {a : Auth.State I K W T} {r : Bool}
    (h : eufOutcome slot a = some r) : eufOutcome slot (a.corrupt i) = some r := by
  unfold eufOutcome at h ⊢
  change (if eufForgedAt slot a then some true
    else if slot ∈ (a.corrupt i).corrupted then some false else none) = some r
  cases hfa : eufForgedAt slot a
  · rw [hfa] at h
    by_cases hc : slot ∈ a.corrupted
    · simp only [Bool.false_eq_true, ↓reduceIte, hc] at h
      simp [Auth.State.corrupted_corrupt, hc, h]
    · simp [hc] at h
  · simpa [hfa] using h

private theorem eufOutcome_step {I K P W T : Type} [DecidableEq I] [DecidableEq W] [DecidableEq T]
    {S : AuthScheme I K P W T} {slot : I} {q : Auth.Query I W T}
    {a : Auth.State I K W T} {r : Bool} (h : eufOutcome slot a = some r) :
    ∀ z ∈ (Auth.step S q a).support, eufOutcome slot z.2 = some r := by
  intro z hz
  cases q with
  | issue _ _ => rw [(mem_support_step_issue.mp hz).2]; exact h
  | corrupt _ => rw [mem_support_step_corrupt.mp hz]; exact eufOutcome_corrupt h
  | verify i w t =>
    rw [(mem_support_step_verify.mp hz).2]
    unfold eufOutcome at h ⊢
    cases hfa : eufForgedAt slot a
    · rw [hfa] at h
      by_cases hc : slot ∈ a.corrupted
      · simp only [Bool.false_eq_true, ↓reduceIte, hc] at h
        have hfa' : eufForgedAt slot (a.verified ⟨i, w, t⟩ z.1) = false := by
          unfold Auth.State.verified
          split_ifs with hcond
          · have hne : i ≠ slot := fun heq => hcond.2.1 (heq ▸ hc)
            simpa [eufForgedAt, isEufAt, hne] using hfa
          · exact hfa
        simp [hfa', hc, h]
      · simp [hc] at h
    · rw [hfa] at h
      simp only [↓reduceIte] at h
      have hfa' : eufForgedAt slot (a.verified ⟨i, w, t⟩ z.1) = true := by
        unfold Auth.State.verified
        split_ifs
        · simp [eufForgedAt, show ∃ f ∈ a.forgeries, isEufAt slot f = true by
            simpa [eufForgedAt] using hfa]
        · exact hfa
      simp [hfa', h]

private def eufDummy {I K W T : Type} [Inhabited T] (dummyK : K) :
    (q : Auth.Query I W T) → q.Resp K
  | .issue _ _ => default
  | .verify _ _ _ => false
  | .corrupt _ => dummyK

private noncomputable def eufStopOracle {I K P W T : Type}
    [DecidableEq I] [DecidableEq W] [DecidableEq T] [Inhabited T]
    (S : AuthScheme I K P W T) (slot : I) (dummyK : K) (q : Auth.Query I W T) :
    StateT (Auth.State I K W T) PMF (q.Resp K) := fun a =>
  if eufForgedAt slot a || decide (slot ∈ a.corrupted) then
    PMF.pure (eufDummy dummyK q, a)
  else
    match q with
    | .corrupt i =>
      if i = slot then PMF.pure (dummyK, a.corrupt slot) else Auth.step S (.corrupt i) a
    | .issue i w => Auth.step S (.issue i w) a
    | .verify i w t => Auth.step S (.verify i w t) a

private theorem eufStopOracle_keys {I K P W T : Type}
    [DecidableEq I] [DecidableEq W] [DecidableEq T] [Inhabited T]
    (S : AuthScheme I K P W T) (slot : I) (dummyK : K) (keys : I → K)
    (q : Auth.Query I W T) (a : Auth.State I K W T) (hk : a.keys = keys) :
    ∀ r a', (r, a') ∈ (eufStopOracle S slot dummyK q a).support → a'.keys = keys := by
  intro r a' hm
  unfold eufStopOracle at hm
  split_ifs at hm
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hk
  · cases q with
    | issue _ _ =>
      have ha' : a' = _ := (mem_support_step_issue.mp hm).2
      rw [ha', Auth.State.keys_issued, hk]
    | verify _ _ _ =>
      have ha' : a' = _ := (mem_support_step_verify.mp hm).2
      rw [ha', Auth.State.keys_verified, hk]
    | corrupt i =>
      dsimp only at hm
      split_ifs at hm
      · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2, Auth.State.keys_corrupt, hk]
      · rw [(Prod.mk.inj (mem_support_step_corrupt.mp hm)).2, Auth.State.keys_corrupt, hk]

private theorem runWith_eufStopOracle {I K P W T β : Type}
    [DecidableEq I] [DecidableEq W] [DecidableEq T] [Inhabited T]
    (S : AuthScheme I K P W T) (slot : I) (dummyK : K)
    (prog : ProbOracleComp (Auth.Spec I K W T) β) (a : Auth.State I K W T) :
    (ProbOracleComp.runWith (Auth.step S) prog a).map (fun z => eufForgedAt slot z.2) =
      (ProbOracleComp.runWith (eufStopOracle S slot dummyK) prog a).map
        (fun z => eufForgedAt slot z.2) := by
  have hobs := runWith_map_eq_of_terminal (Auth.step S) (eufStopOracle S slot dummyK)
    (eufOutcome slot)
    (fun q s hs => by
      have hfa : eufForgedAt slot s = false := by
        by_contra h; simp [eufOutcome, show eufForgedAt slot s = true by simpa using h] at hs
      have hc : slot ∉ s.corrupted := fun h => by simp [eufOutcome, hfa, h] at hs
      have hstop : (eufForgedAt slot s || decide (slot ∈ s.corrupted)) = false := by simp [hfa, hc]
      cases q with
      | issue _ _ => exact Or.inl (by simp [eufStopOracle, hstop])
      | verify _ _ _ => exact Or.inl (by simp [eufStopOracle, hstop])
      | corrupt i =>
        by_cases hi : i = slot
        · subst hi
          refine Or.inr ⟨false, fun z hz => ?_, fun z hz => ?_⟩
          · rw [mem_support_step_corrupt.mp hz]
            simp [eufOutcome, show eufForgedAt i (s.corrupt i) = false from hfa]
          · simp only [eufStopOracle, hstop, Bool.false_eq_true, ↓reduceIte,
              PMF.mem_support_pure_iff] at hz
            rw [hz]
            simp [eufOutcome, show eufForgedAt i (s.corrupt i) = false from hfa]
        · exact Or.inl (by simp [eufStopOracle, hstop, hi]))
    (fun _ _ _ hr => eufOutcome_step hr)
    (fun q s r hr z hz => by
      unfold eufStopOracle at hz
      split_ifs at hz
      · rw [(PMF.mem_support_pure_iff _ _).mp hz]; exact hr
      · cases q with
        | issue _ _ => exact eufOutcome_step hr z hz
        | verify _ _ _ => exact eufOutcome_step hr z hz
        | corrupt i =>
          dsimp only at hz
          split_ifs at hz
          · rw [(PMF.mem_support_pure_iff _ _).mp hz]; exact eufOutcome_corrupt hr
          · exact eufOutcome_step hr z hz)
    prog a
  have hmap := congrArg (PMF.map fun o : Option Bool => decide (o = some true)) hobs
  simpa only [PMF.map_comp, Function.comp_def, decide_eufOutcome_true] using hmap

variable {SK VK W T β : Type}

/-- Stateful handler routing slot `slot` of an `N`-key signature adversary to a single-key signing
oracle for `Signature.Scheme.eufCmaExperiment`. It verifies slot `slot` locally using `vk`,
simulates all other slots with `localKeys`, and stops forwarding as soon as a valid signature on a
**never-signed message** is observed on `slot` (ignoring mauled signatures on already-signed
messages) or `corrupt slot` is called. -/
def eufSlotHandler [Inhabited T] [DecidableEq W] (sig : Deploy.Sig SK VK W T) {N : ℕ}
    (slot : Fin N) (vk : VK) (localKeys : Fin N → SK × VK) (q : Auth.Query (Fin N) W T) :
    StateT (Deploy.Sig.SlotState W T) (ProbOracleComp (fun _ : W => T)) (q.Resp (SK × VK)) :=
  fun st =>
    if st.found.isSome || st.aborted then
      match q with
      | .issue _ _ => pure (default, st)
      | .verify _ _ _ => pure (false, st)
      | .corrupt _ => pure (localKeys slot, st)
    else
      match q with
      | .issue i w =>
        if i = slot then do
          let t ← ProbOracleComp.query (spec := fun _ : W => T) w
          pure (t, { st with slotLog := st.slotLog ++ [(w, t)] })
        else do
          let t ← ProbOracleComp.sample (sig.sign (localKeys i).1 w)
          pure (t, st)
      | .verify i w t =>
        if i = slot then
          let ok := sig.verify vk w t
          let found := if ok && decide (w ∉ st.slotLog.map Prod.fst) then some (w, t) else none
          pure (ok, { st with found := found })
        else pure (sig.verify (localKeys i).2 w t, st)
      | .corrupt i =>
        if i = slot then pure (localKeys slot, { st with aborted := true })
        else pure (localKeys i, st)

/-- Single-key `Signature.Scheme.eufCmaExperiment` forger built from an `N`-key signature
adversary (with verification queries and adaptive corruption), guessing `slot : Fin N` uniformly. -/
def toEufForger [Inhabited W] [Inhabited T] [DecidableEq W]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) :
    (N : ℕ) → Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) W T β → Signature.Forger VK W T
  | 0, _, _ => pure (default, default)
  | n + 1, A, vk => do
    let slot ← ProbOracleComp.sample (ProbComp.unifFin n)
    let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin (n + 1) keyGen)
    let vks := Function.update (fun i => (localKeys i).2) slot vk
    let (_, st) ←
      (ProbOracleComp.simulateState (eufSlotHandler sig slot vk localKeys) (A vks)).run {}
    pure (st.found.getD (default, default))

/-- `toEufForger` makes at most `q` signing queries when `A` makes at most `q` total queries. -/
theorem isQueryBounded_toEufForger [Inhabited W] [Inhabited T] [DecidableEq W]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    {A : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) W T β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (vk : VK) :
    (toEufForger sig keyGen N A vk).IsQueryBounded q := by
  cases N with
  | zero => exact .pure _ q
  | succ n =>
    refine ProbOracleComp.isCostBounded_sample_bind fun slot =>
      ProbOracleComp.isCostBounded_sample_bind fun localKeys =>
        OracleComp.IsCostBounded.bind_pure ?_
    simpa only [Nat.one_mul] using ProbOracleComp.simulateState_isQueryBounded
      (eufSlotHandler sig slot vk localKeys) (k := 1) (fun qr st => by
        unfold eufSlotHandler
        split_ifs
        · cases qr <;> exact .pure _ 1
        · cases qr with
          | issue i w =>
            dsimp only; split_ifs
            · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
            · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (by omega)
          | verify i w t =>
            dsimp only; split_ifs <;> exact .pure _ 1
          | corrupt i =>
            dsimp only; split_ifs <;> exact .pure _ 1) (hA _) {}

private theorem firstEufAt_verified_self [DecidableEq W] [DecidableEq T] {N : ℕ}
    {slot : Fin N} {a : Auth.State (Fin N) (SK × VK) W T}
    (hc : slot ∉ a.corrupted) (hfind : a.forgeries.find? (isEufAt slot) = none)
    (w : W) (t : T) (ok : Bool) :
    firstEufAt slot (a.verified ⟨slot, w, t⟩ ok) =
      if ok && decide (w ∉ (projLog slot a.log).map Prod.fst) then some (w, t) else none := by
  cases ok with
  | false => simp [firstEufAt, hfind]
  | true =>
    by_cases hw : w ∈ (projLog slot a.log).map Prod.fst
    · obtain ⟨y, hy, hyk, hyv⟩ := (mem_projLog_fst_iff slot a.log w).mp hw
      have hnv : (Forgery.mk ⟨slot, w, t⟩ a.log).newValue = false := by
        simp only [Forgery.newValue, Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨y, hy, hyk, hyv⟩
      rw [ite_eq_right (by simp [hw])]
      unfold Auth.State.verified
      split_ifs
      · simp [firstEufAt, List.find?_append, hfind, isEufAt, hnv]
      · simp [firstEufAt, hfind]
    · have hnot : (⟨slot, w, t⟩ : Issued (Fin N) W T) ∉ a.log := fun hm =>
        hw ((mem_projLog_fst_iff slot a.log w).mpr ⟨⟨slot, w, t⟩, hm, rfl, rfl⟩)
      have hnv : (Forgery.mk ⟨slot, w, t⟩ a.log).newValue = true := by
        simp only [Forgery.newValue, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
          decide_eq_true_eq, not_and]
        intro y hy hyk hyv
        exact hw ((mem_projLog_fst_iff slot a.log w).mpr ⟨y, hy, hyk, hyv⟩)
      simp [Auth.State.verified, Auth.State.Fresh, hc, hnot, firstEufAt, List.find?_append, hfind,
        isEufAt, hnv, hw]

private theorem eufStopSig_found_valid [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (keys : Fin N → SK × VK) (dummyK : SK × VK)
    (prog : ProbOracleComp (Auth.Spec (Fin N) (SK × VK) W T) β) :
    ∀ z ∈ (ProbOracleComp.runWith
      (eufStopOracle (sig.auth (OracleComp.replicateFin N keyGen)) slot dummyK)
      prog (Auth.State.init keys)).support,
      ∀ w t, firstEufAt slot z.2 = some (w, t) →
        sig.verify (keys slot).2 w t = true ∧ w ∉ (projLog slot z.2.log).map Prod.fst := by
  intro z hz
  refine (ProbOracleComp.runWith_invariant _
    (fun a => a.keys = keys ∧ ∀ w t, firstEufAt slot a = some (w, t) →
      sig.verify (keys slot).2 w t = true ∧ w ∉ (projLog slot a.log).map Prod.fst)
    (fun q a ⟨hk, hinv⟩ r a' hm => ?_) prog (Auth.State.init keys)
    ⟨rfl, fun _ _ h => by simp [firstEufAt] at h⟩ z.1 z.2 hz).2
  refine ⟨eufStopOracle_keys _ slot dummyK keys q a hk r a' hm, ?_⟩
  unfold eufStopOracle at hm
  split_ifs at hm with hstop
  · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2]; exact hinv
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hstop
    obtain ⟨hfa, hc⟩ := hstop
    have hfind : a.forgeries.find? (isEufAt slot) = none := by
      have : (firstEufAt slot a).isSome = false := by rw [isSome_firstEufAt, hfa]
      simpa [firstEufAt] using this
    cases q with
    | issue _ _ =>
      have ha' : a' = _ := (mem_support_step_issue.mp hm).2
      rw [ha']; intro _ _ h; simp [firstEufAt, hfind] at h
    | corrupt i =>
      dsimp only at hm
      split_ifs at hm
      · rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2]
        intro _ _ h; simp [firstEufAt, hfind] at h
      · rw [(Prod.mk.inj (mem_support_step_corrupt.mp hm)).2]
        intro _ _ h; simp [firstEufAt, hfind] at h
    | verify i w t =>
      obtain ⟨hok, ha'⟩ := mem_support_step_verify.mp hm
      have hok : r = sig.verify (keys i).2 w t := by simpa [Verdict, Deploy.Sig.auth, hk] using hok
      dsimp only at ha'
      rw [ha']
      by_cases hi : i = slot
      · subst hi
        intro w' t' h
        rw [firstEufAt_verified_self hc hfind] at h
        split_ifs at h with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨hok.symm.trans hcond.1, by simpa using hcond.2⟩
      · intro _ _ h
        unfold Auth.State.verified at h
        split_ifs at h <;> simp [firstEufAt, List.find?_append, hfind, isEufAt, hi] at h

private theorem eufStopSig_sim [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (sk : SK) (vk : VK) (localKeys : Fin N → SK × VK)
    (prog : ProbOracleComp (Auth.Spec (Fin N) (SK × VK) W T) β) :
    let keys := Function.update localKeys slot (sk, vk)
    let oOuter : (w : W) → StateT (List (W × T)) PMF T :=
      fun w log => (ProbComp.eval (sig.sign sk w)).map fun t => (t, log ++ [(w, t)])
    let oJoint : (q : Auth.Query (Fin N) W T) →
        StateT (Deploy.Sig.SlotState W T × List (W × T)) PMF (q.Resp (SK × VK)) :=
      fun q st =>
        (ProbOracleComp.runWith oOuter ((eufSlotHandler sig slot vk localKeys q).run st.1) st.2).map
          fun ⟨⟨r, s'⟩, e'⟩ => (r, s', e')
    let rep : Auth.State (Fin N) (SK × VK) W T → Deploy.Sig.SlotState W T × List (W × T) :=
      fun a => (⟨projLog slot a.log, firstEufAt slot a, decide (slot ∈ a.corrupted)⟩,
        projLog slot a.log)
    (ProbOracleComp.runWith
        (eufStopOracle (sig.auth (OracleComp.replicateFin N keyGen)) slot (localKeys slot))
        prog (Auth.State.init keys)).map (fun (r, a') => (r, rep a')) =
      ProbOracleComp.runWith oJoint prog ({}, []) := by
  intro keys oOuter oJoint rep
  have hinit : rep (Auth.State.init keys) = ({}, []) := by simp [rep, projLog, firstEufAt]
  rw [← hinit]
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ rep (fun a => a.keys = keys)
    (eufStopOracle_keys _ slot (localKeys slot) keys) (fun q a hk => ?_) prog _ rfl
  by_cases hs : (eufForgedAt slot a || decide (slot ∈ a.corrupted)) = true
  · cases q <;> simp only [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hs,
      ↓reduceIte, eufDummy, StateT.run, ProbOracleComp.runWith_pure, PMF.pure_map]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hs
    obtain ⟨hfa, hc⟩ := hs
    have hfind : a.forgeries.find? (isEufAt slot) = none := by
      have : (firstEufAt slot a).isSome = false := by rw [isSome_firstEufAt, hfa]
      simpa [firstEufAt] using this
    cases q with
    | issue i w =>
      by_cases hi : i = slot
      · subst hi
        simp only [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          Auth.oracle, issueOracle, Deploy.Sig.auth, hk, keys, Function.update_self, oOuter,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          pmf_norm, Auth.State.corrupted_issued, Auth.State.log_issued, projLog,
          List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        rfl
      · simp only [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc, hi,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          Auth.oracle, issueOracle, Deploy.Sig.auth, hk, keys, Function.update_of_ne hi,
          ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm,
          Auth.State.corrupted_issued, Auth.State.log_issued, projLog, List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, List.append_nil]
        rfl
    | verify i w t =>
      by_cases hi : i = slot
      · subst hi
        simp only [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          Auth.oracle, verifyOracle, Deploy.Sig.auth, hk, keys, Function.update_self,
          ProbOracleComp.runWith_pure, pmf_norm, Auth.State.corrupted_verified,
          Auth.State.log_verified, firstEufAt_verified_self hc hfind]
      · have hfst : ∀ ok : Bool, firstEufAt slot (a.verified ⟨i, w, t⟩ ok) =
            firstEufAt slot a := by
          intro ok; unfold Auth.State.verified
          split_ifs
          · simp [firstEufAt, List.find?_append, hfind, isEufAt, hi]
          · rfl
        simp only [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc, hi,
          decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run, Auth.step,
          Auth.oracle, verifyOracle, Deploy.Sig.auth, hk, keys, Function.update_of_ne hi,
          ProbOracleComp.runWith_pure, pmf_norm, Auth.State.corrupted_verified,
          Auth.State.log_verified, hfst]
    | corrupt i =>
      by_cases hi : i = slot
      · subst hi
        simp [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc, StateT.run,
          ProbOracleComp.runWith_pure, show firstEufAt i (a.corrupt i) = firstEufAt i a from rfl]
      · simp [eufStopOracle, oJoint, eufSlotHandler, rep, isSome_firstEufAt, hfa, hc, hi,
          Ne.symm hi, StateT.run, Auth.step, Auth.oracle, corruptOracle, hk, keys,
          ProbOracleComp.runWith_pure,
          show firstEufAt slot (a.corrupt i) = firstEufAt slot a from rfl]

private theorem eval_eufSlot_le [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) {N : ℕ} (slot : Fin N)
    (A : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    ((Auth.law (sig.auth (OracleComp.replicateFin N keyGen)) A).map
      (fun z => eufForgedAt slot z.2)) true ≤
    ProbComp.eval ((sig.toScheme keyGen).eufCmaExperiment (fun vk => do
      let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin N keyGen)
      let vks := Function.update (fun i => (localKeys i).2) slot vk
      let (_, st) ←
        (ProbOracleComp.simulateState (eufSlotHandler sig slot vk localKeys) (A vks)).run {}
      pure (st.found.getD (default, default)))) true := by
  have hupd : ProbComp.eval (OracleComp.replicateFin N keyGen) =
      (ProbComp.eval keyGen).bind fun kp =>
        (ProbComp.eval (OracleComp.replicateFin N keyGen)).map fun r =>
          Function.update r slot kp :=
    (ProbComp.eval_bind_pi_update (fun _ : Fin N => keyGen) slot).symm
  conv_lhs =>
    rw [Auth.law_eq]
    simp only [Deploy.Sig.auth, ProbComp.eval_map]
    rw [hupd]
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, Deploy.Sig.toScheme,
    show ∀ sk : SK, Signer.ofSign sig.sign sk = fun _ m => some (sig.sign sk m) from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨sk, vk⟩ _ =>
    PMF.bind_apply_mono_on_support _ true fun localKeys _ => ?_
  let keys := Function.update localKeys slot (sk, vk)
  let vks := Function.update (fun i => (localKeys i).2) slot vk
  have hvks : (fun i => (keys i).2) = vks := by
    funext i; by_cases hi : i = slot <;> simp [keys, vks, hi]
  let S := sig.auth (OracleComp.replicateFin N keyGen)
  let oOuter : (w : W) → StateT (List (W × T)) PMF T :=
    fun w log => (ProbComp.eval (sig.sign sk w)).map fun t => (t, log ++ [(w, t)])
  let oJoint : (q : Auth.Query (Fin N) W T) →
      StateT (Deploy.Sig.SlotState W T × List (W × T)) PMF (q.Resp (SK × VK)) :=
    fun q st =>
      (ProbOracleComp.runWith oOuter ((eufSlotHandler sig slot vk localKeys q).run st.1) st.2).map
        fun ⟨⟨r, s'⟩, e'⟩ => (r, s', e')
  have hstop := runWith_eufStopOracle S slot (localKeys slot) (A vks) (Auth.State.init keys)
  have hsim := eufStopSig_sim sig keyGen slot sk vk localKeys (A vks)
  have hrhs : (ProbOracleComp.runWith oOuter
        ((ProbOracleComp.simulateState (eufSlotHandler sig slot vk localKeys) (A vks)).run {})
        []).bind (fun x => PMF.pure
          (sig.verify vk (x.1.2.found.getD (default, default)).1
            (x.1.2.found.getD (default, default)).2 &&
            freshMessage (x.1.2.found.getD (default, default)).1
              (x.1.2.found.getD (default, default)).2 x.2)) =
      (ProbOracleComp.runWith (eufStopOracle S slot (localKeys slot)) (A vks)
        (Auth.State.init keys)).map (fun z =>
          sig.verify vk ((firstEufAt slot z.2).getD (default, default)).1
            ((firstEufAt slot z.2).getD (default, default)).2 &&
            freshMessage ((firstEufAt slot z.2).getD (default, default)).1
              ((firstEufAt slot z.2).getD (default, default)).2 (projLog slot z.2.log)) := by
    rw [ProbOracleComp.runWith_simulateState, PMF.bind_map]
    change (ProbOracleComp.runWith oJoint (A vks) ({}, [])).map _ = _
    rw [← hsim, PMF.map_comp]
    rfl
  dsimp only
  rw [show (fun i => (Function.update localKeys slot (sk, vk) i).2) = vks from hvks]
  change ((ProbOracleComp.runWith (Auth.step S) (A vks) (Auth.State.init keys)).map
      (fun z => eufForgedAt slot z.2)) true ≤
    ((ProbOracleComp.runWith oOuter
      ((ProbOracleComp.simulateState (eufSlotHandler sig slot vk localKeys) (A vks)).run {})
      []).bind _) true
  rw [hstop, hrhs]
  refine PMF.map_true_mono _ fun z hz hfa => ?_
  have hsome : (firstEufAt slot z.2).isSome = true := by rwa [isSome_firstEufAt]
  obtain ⟨⟨w, t⟩, hwt⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hv, hfresh⟩ := eufStopSig_found_valid sig keyGen slot keys (localKeys slot) (A vks)
    z hz w t hwt
  simp only [keys, Function.update_self] at hv
  simp [hwt, hv, freshMessage, hfresh]

/-- **Multi-key signature `eufAdv` to single-key `Signature.Scheme.eufCmaExperiment` (loss `N`).**
When `N` key pairs are sampled independently and identically (i.i.d.) from `keyGen`, the
existential unforgeability advantage of any `N`-key signature adversary `A` (with verification
queries and adaptive corruption) is at most `N` times the single-key `eufCmaExperiment` success
probability of `toEufForger`, with no verification-query loss. -/
theorem sig_eufAdv_le_eufCma [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (sig : Deploy.Sig SK VK W T) (keyGen : ProbComp (SK × VK)) (N : ℕ)
    (A : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    sig.eufAdv (OracleComp.replicateFin N keyGen) A ≤
      (N : ℝ) * Pr[(sig.toScheme keyGen).eufCmaExperiment (toEufForger sig keyGen N A)] := by
  cases N with
  | zero =>
    have hz : sig.eufAdv (OracleComp.replicateFin 0 keyGen) A = 0 :=
      Auth.pr_exp_eq_zero fun z _ => by
        cases hf : z.2.forgeries with
        | nil => simp [Auth.State.eufForged, hf]
        | cons f _ => exact f.record.key.elim0
    rw [hz]; simp
  | succ n =>
    let S := sig.auth (OracleComp.replicateFin (n + 1) keyGen)
    let μ : PMF (Bool × Fin (n + 1)) :=
      (Auth.law S A).map fun z =>
        (z.2.eufForged,
          ((z.2.forgeries.find? Forgery.newValue).map fun f => f.record.key).getD 0)
    have hguess := Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess μ
    have hfst : μ.map Prod.fst = ProbComp.eval (S.eufExp A) := by
      simp only [μ, PMF.map_comp, Function.comp_def, AuthScheme.eufExp, Auth.exp,
        OracleGame.eval_run, Auth.law, Auth.game, OracleGame.law]
      rfl
    rw [hfst, Fintype.card_fin] at hguess
    have hmass : ProbComp.eval (S.eufExp A) true ≤
        ((n + 1 : ℕ) : ℝ≥0∞) *
          ProbComp.eval ((sig.toScheme keyGen).eufCmaExperiment
            (toEufForger sig keyGen (n + 1) A)) true := by
      have hsingle : ProbComp.eval ((sig.toScheme keyGen).eufCmaExperiment
            (toEufForger sig keyGen (n + 1) A)) =
          (PMF.uniformOfFintype (Fin (n + 1))).bind fun slot =>
            ProbComp.eval ((sig.toScheme keyGen).eufCmaExperiment (fun vk => do
              let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin (n + 1) keyGen)
              let vks := Function.update (fun i => (localKeys i).2) slot vk
              let (_, st) ←
                (ProbOracleComp.simulateState (eufSlotHandler sig slot vk localKeys)
                  (A vks)).run {}
              pure (st.found.getD (default, default)))) := by
        simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, Deploy.Sig.toScheme,
          toEufForger,
          show ∀ sk : SK, Signer.ofSign sig.sign sk = fun _ m => some (sig.sign sk m)
            from fun _ => rfl,
          ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbComp.eval_bind,
          ProbComp.eval_map, ProbComp.eval_pure, ProbOracleComp.eval_runState,
          ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin, PMF.bind_map, PMF.bind_bind,
          Function.comp_def]
        pmf_swap with slot
        rfl
      rw [hguess, hsingle]
      refine mul_le_mul_of_nonneg_left
        (PMF.bind_apply_mono_on_support _ true fun slot _ => ?_) zero_le
      refine le_trans ?_ (eval_eufSlot_le sig keyGen slot A)
      simp only [μ, PMF.map_comp, Function.comp_def]
      refine PMF.map_true_mono _ fun z _ hz => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      have hsome : (z.2.forgeries.find? Forgery.newValue).isSome = true := by
        rw [List.find?_isSome]; exact List.any_eq_true.mp hz.1
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
      have hmem := List.mem_of_find?_eq_some hf
      have hnv := List.find?_some hf
      have hkey : f.record.key = slot := by simpa [hf] using hz.2
      exact List.any_eq_true.mpr ⟨f, hmem, by simp [isEufAt, hkey, hnv]⟩
    have hne : ((n + 1 : ℕ) : ℝ≥0∞) *
        ProbComp.eval ((sig.toScheme keyGen).eufCmaExperiment
          (toEufForger sig keyGen (n + 1) A)) true ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
    have hr := ENNReal.toReal_mono hne hmass
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr

/-- `sig_eufAdv_le_eufCma` stated directly for a `Cslib.Crypto.Signature.Scheme`. -/
theorem ofScheme_eufAdv_le_eufCma [Inhabited W] [Inhabited T] [DecidableEq W] [DecidableEq T]
    (S : Signature.Scheme VK SK W T) (N : ℕ)
    (A : Auth.Adversary (Fin N) (SK × VK) (Fin N → VK) W T β) :
    (Deploy.Sig.ofScheme S).eufAdv (OracleComp.replicateFin N (Prod.swap <$> S.keyGen)) A ≤
      (N : ℝ) * Pr[S.eufCmaExperiment
        (toEufForger (Deploy.Sig.ofScheme S) (Prod.swap <$> S.keyGen) N A)] := by
  refine (sig_eufAdv_le_eufCma (Deploy.Sig.ofScheme S) (Prod.swap <$> S.keyGen) N A).trans_eq ?_
  congr 2
  have hkg : ProbComp.eval
      ((Deploy.Sig.ofScheme S).toScheme (Prod.swap <$> S.keyGen)).keyGen =
      ProbComp.eval S.keyGen := by
    simp [Deploy.Sig.toScheme]
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, ProbComp.eval_bind]
  rw [hkg]
  rfl

end MultiKeyEuf

/-! ### 1. HTTP Message Signatures covering `Content-Digest` (RFC 9421 + RFC 9530) -/

/-- Coverage projection of an HTTP Message Signature that covers the selected header components
and a digest `dg` of the request body (`Content-Digest`, RFC 9530). This abstraction assumes that
(i) the RP verifies the signed `Content-Digest` header equals `dg req.body`, (ii) RFC 9421
signature-base serialization of `(hdr, dg body)` is injective (no component-canonicalization
ambiguity), and (iii) `Hdr` holds only the *covered* header components (when uncovered headers are
also present, use `vouchedBody_of_coversBodyDigest`). -/
def signatureCover {Hdr C T D : Type} (dg : Body C T → D) (req : Request Hdr C T) : Hdr × D :=
  (req.hdr, dg req.body)

/-- `signatureCover dg` satisfies `CoversRequestDigest`. -/
theorem signatureCover_coversRequestDigest {Hdr C T D : Type} (dg : Body C T → D) :
    CoversRequestDigest (signatureCover (Hdr := Hdr) dg) dg := by
  intro r₁ r₂ h
  exact Prod.mk.inj h

/-- `SenderAuth` for `N` honest signers with i.i.d. key pairs drawn from a `cslib-frontier`
`Signature.Scheme`, covering `(hdr, dg body)` (RFC 9421 + RFC 9530, e.g. Web Bot Auth). Here
`ident` is static and independent of the sampled verification keys, so no `S.keyGen` or
key-thumbprint hash-collision term is charged. -/
def signatureAuth {E VK SK SenderId Hdr C T D Ev : Type}
    (S : Signature.Scheme VK SK (Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → SenderId) (dg : Body C T → D) :
    SenderAuth (Fin N) E (SK × VK) (Fin N → VK) SenderId Hdr C T (Hdr × D) Ev where
  scheme := (Deploy.Sig.ofScheme S).auth (OracleComp.replicateFin N (Prod.swap <$> S.keyGen))
  ident := ident
  covers := signatureCover dg

/-- `signatureAuth` is complete whenever the underlying `Signature.Scheme` is `Correct`. -/
theorem signatureAuth_complete {E VK SK SenderId Hdr C T D Ev : Type}
    {S : Signature.Scheme VK SK (Hdr × D) Ev} (hS : S.Correct) (N : ℕ)
    (ident : Principal (Fin N) E → SenderId) (dg : Body C T → D) :
    (signatureAuth S N ident dg).scheme.Complete := by
  refine Deploy.Sig.Complete.auth fun keys hkeys i w σ hσ => ?_
  have hupd : ProbComp.eval (OracleComp.replicateFin N (Prod.swap <$> S.keyGen)) =
      (ProbComp.eval (Prod.swap <$> S.keyGen)).bind fun kp =>
        (ProbComp.eval (OracleComp.replicateFin N (Prod.swap <$> S.keyGen))).map fun r =>
          Function.update r i kp :=
    (ProbComp.eval_bind_pi_update (fun _ : Fin N => Prod.swap <$> S.keyGen) i).symm
  rw [hupd, PMF.mem_support_bind_iff] at hkeys
  obtain ⟨kp, hkp, hr⟩ := hkeys
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨⟨vk, sk⟩, hvs, rfl⟩ := hkp
  simp only [Function.update_self, Prod.fst_swap, Prod.snd_swap, Deploy.Sig.ofScheme] at hσ ⊢
  exact hS (vk, sk) hvs w σ hσ

section SignatureBounds

variable {R : RpTypes} {E VK SK D Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq R.Hdr]
  [DecidableEq D] [DecidableEq Ev]

/-- Single-key `eufCmaExperiment` forger obtained by composing `toEufForger` with `senderAdv` for
`signatureAuth`. -/
def signatureForger [Inhabited R.Hdr] [Inhabited D] [Inhabited Ev]
    (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Signature.Forger VK (R.Hdr × D) Ev :=
  toEufForger (Deploy.Sig.ofScheme S) (Prod.swap <$> S.keyGen) N
    (senderAdv rp (signatureAuth S N ident dg) A)

omit [DecidableEq Ev] in
/-- `signatureForger` makes at most `q` signing queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_signatureForger [Inhabited R.Hdr] [Inhabited D] [Inhabited Ev]
    (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    {A : Adversary R (Fin N) E (Fin N → VK) Ev β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (vk : VK) :
    (signatureForger rp S N ident dg A vk).IsQueryBounded q :=
  isQueryBounded_toEufForger _ _ N (isQueryBounded_senderAdv rp _ hA) vk

/-- **Vouching for HTTP Message Signatures + `Content-Digest` (abstract `AuthScheme`).** For any
`AuthScheme` over `R.Hdr × D` with `signatureCover dg`, `Pr[vouchedExp]` is bounded by
`sig.eufAdv` plus `digestAdv dg`. -/
theorem vouched_signature_auth {J SK' PS : Type} [DecidableEq J] (rp : RpConfig R)
    (sig : AuthScheme J SK' PS (R.Hdr × D) Ev) (ident : Principal J E → R.SenderId)
    (dg : Body R.Com R.Tag → D) (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp ⟨sig, ident, signatureCover dg⟩ A] ≤
      sig.eufAdv (senderAdv rp ⟨sig, ident, signatureCover dg⟩ A) +
        digestAdv dg (digestRed rp ⟨sig, ident, signatureCover dg⟩ A) :=
  vouched_of_coversRequestDigest rp ⟨sig, ident, signatureCover dg⟩ dg
    (signatureCover_coversRequestDigest dg) A

/-- **Vouching for HTTP Message Signatures + `Content-Digest` (discharged to
`Signature.Scheme.eufCmaExperiment`).** With `N` honest signers holding i.i.d. key pairs of
`S`, a receipt POST accepted for an honest signer was signed by that signer, except with
probability at most `N * Pr[S.eufCmaExperiment (signatureForger ...)]` plus `digestAdv dg`. -/
theorem vouched_signature [Inhabited R.Hdr] [Inhabited D] [Inhabited Ev]
    (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[vouchedExp rp (signatureAuth S N ident dg) A] ≤
      (N : ℝ) * Pr[S.eufCmaExperiment (signatureForger rp S N ident dg A)] +
        digestAdv dg (digestRed rp (signatureAuth S N ident dg) A) :=
  (vouched_signature_auth rp _ ident dg A).trans
    (add_le_add (ofScheme_eufAdv_le_eufCma S N _) le_rfl)

/-- Tight single-signer (`N = 1`) specialization of `vouched_signature`. -/
theorem vouched_signature_one [Inhabited R.Hdr] [Inhabited D] [Inhabited Ev]
    (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev)
    (ident : Principal (Fin 1) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (A : Adversary R (Fin 1) E (Fin 1 → VK) Ev β) :
    Pr[vouchedExp rp (signatureAuth S 1 ident dg) A] ≤
      Pr[S.eufCmaExperiment (signatureForger rp S 1 ident dg A)] +
        digestAdv dg (digestRed rp (signatureAuth S 1 ident dg) A) := by
  simpa only [Nat.cast_one, one_mul] using vouched_signature rp S 1 ident dg A

/-- Stateful binding (`Mode.keep`) for `signatureAuth`, assuming `Function.Injective ident`:
violation probability `0` (no `S.keyGen` or thumbprint-hash collision term; see `signatureAuth`). -/
theorem binding_signature_keep [DecidableEq E] (rp : RpConfig R)
    (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (hmode : rp.mode = .keep) (hid : Function.Injective ident)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[bindingExp rp (signatureAuth S N ident dg) A] = 0 :=
  binding_keep rp (signatureAuth S N ident dg) hmode hid A

/-- Stateless binding (`Mode.commit`) for `signatureAuth`, assuming `Function.Injective ident`
(and an uncorrupted `rp.msch`). -/
theorem binding_signature_std [DecidableEq E] (rp : RpConfig R)
    (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (hmode : rp.mode = .commit) (hid : Function.Injective ident)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[bindingExp rp (signatureAuth S N ident dg) A] ≤
      rp.msch.ufAdv (authAdv rp (signatureAuth S N ident dg) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (signatureAuth S N ident dg) A)] :=
  binding_std rp (signatureAuth S N ident dg) hmode hid hId A

/-- Joint binding and vouching in `Mode.keep` for `signatureAuth`, assuming
`Function.Injective ident`, discharged to `Signature.Scheme.eufCmaExperiment` and `digestAdv` with
zero `rp.msch` or commitment-binding cost. -/
theorem bound_and_vouched_signature_keep [DecidableEq E] [Inhabited R.Hdr] [Inhabited D]
    [Inhabited Ev] (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (hmode : rp.mode = .keep) (hid : Function.Injective ident)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[boundAndVouchedExp rp (signatureAuth S N ident dg) A] ≤
      (N : ℝ) * Pr[S.eufCmaExperiment (signatureForger rp S N ident dg A)] +
        digestAdv dg (digestRed rp (signatureAuth S N ident dg) A) := by
  refine (vouched_keep rp (signatureAuth S N ident dg) hmode hid A).trans (add_le_add ?_ ?_)
  · exact ofScheme_eufAdv_le_eufCma S N _
  · exact coverAdv_le_digestAdv (signatureCover_coversRequestDigest dg) _

/-- Joint binding and vouching in `Mode.commit` for `signatureAuth` (`eufAdv` form), assuming
`Function.Injective ident`, discharged to `Signature.Scheme.eufCmaExperiment`, `digestAdv`,
`rp.msch.eufAdv`, and `Commitment.Scheme.bindingExperiment`. -/
theorem bound_and_vouched_signature_euf [DecidableEq E] [Inhabited R.Hdr] [Inhabited D]
    [Inhabited Ev] (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (hmode : rp.mode = .commit) (hid : Function.Injective ident)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[boundAndVouchedExp rp (signatureAuth S N ident dg) A] ≤
      ((N : ℝ) * Pr[S.eufCmaExperiment (signatureForger rp S N ident dg A)] +
        digestAdv dg (digestRed rp (signatureAuth S N ident dg) A)) +
      (rp.msch.eufAdv (authAdv rp (signatureAuth S N ident dg) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (signatureAuth S N ident dg) A)]) := by
  refine (vouched_and_bound_std_euf rp (signatureAuth S N ident dg) hmode hid hId A).trans
    (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact ofScheme_eufAdv_le_eufCma S N _
  · exact coverAdv_le_digestAdv (signatureCover_coversRequestDigest dg) _

/-- Joint binding and vouching in `Mode.commit` for `signatureAuth`, assuming
`Function.Injective ident`, discharged to `Signature.Scheme.eufCmaExperiment`, `digestAdv`,
`rp.msch.ufAdv`, and `Commitment.Scheme.bindingExperiment`. -/
theorem bound_and_vouched_signature [DecidableEq E] [Inhabited R.Hdr] [Inhabited D] [Inhabited Ev]
    (rp : RpConfig R) (S : Signature.Scheme VK SK (R.Hdr × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R.SenderId) (dg : Body R.Com R.Tag → D)
    (hmode : rp.mode = .commit) (hid : Function.Injective ident)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R (Fin N) E (Fin N → VK) Ev β) :
    Pr[boundAndVouchedExp rp (signatureAuth S N ident dg) A] ≤
      ((N : ℝ) * Pr[S.eufCmaExperiment (signatureForger rp S N ident dg A)] +
        digestAdv dg (digestRed rp (signatureAuth S N ident dg) A)) +
      (rp.msch.ufAdv (authAdv rp (signatureAuth S N ident dg) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (signatureAuth S N ident dg) A)]) := by
  refine (vouched_and_bound_std rp (signatureAuth S N ident dg) hmode hid hId A).trans ?_
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · exact ofScheme_eufAdv_le_eufCma S N _
  · exact coverAdv_le_digestAdv (signatureCover_coversRequestDigest dg) _

end SignatureBounds

/-! ### 2. Authenticated TLS connections (client certificate / TLS exporter) -/

/-- Coverage projection of an authenticated TLS connection: the entire request (headers and
body). -/
def connectionCover {Hdr C T : Type} (req : Request Hdr C T) : Request Hdr C T := req

/-- `connectionCover` covers the entire request. -/
theorem connectionCover_coversRequest {Hdr C T : Type} :
    CoversRequest (connectionCover (Hdr := Hdr) (C := C) (T := T)) :=
  Function.injective_id

/-- `SenderAuth` for an authenticated TLS connection (mutual TLS with a client certificate, or a
TLS exporter value). For a TLS exporter value, each connection is its own `Principal`, so the
receipt must be delivered on the same connection that received the challenge. TLS itself is
abstracted by `conn`, and `ident` is static and independent of `conn.keyGen` (no certificate-hash
or exporter-collision term is charged). -/
def connectionAuth {J E SK PS SenderId Hdr C T Ev : Type}
    (conn : AuthScheme J SK PS (Request Hdr C T) Ev)
    (ident : Principal J E → SenderId) :
    SenderAuth J E SK PS SenderId Hdr C T (Request Hdr C T) Ev where
  scheme := conn
  ident := ident
  covers := connectionCover

section ConnectionBounds

variable {R : RpTypes} {J E SK PS Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq R.Hdr]
  [DecidableEq J] [DecidableEq Ev]

/-- **Vouching for authenticated connections (client certificate / TLS exporter).** Because the
connection covers the full request, there is no coverage-collision term: `Pr[vouchedExp]` is at
most `conn.eufAdv`. -/
theorem vouched_connection (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp (connectionAuth conn ident) A] ≤
      conn.eufAdv (senderAdv rp (connectionAuth conn ident) A) :=
  vouched_of_coversRequest rp (connectionAuth conn ident) connectionCover_coversRequest A

/-- `vouched_connection` stated with strong unforgeability `conn.ufAdv`. -/
theorem vouched_connection_uf (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp (connectionAuth conn ident) A] ≤
      conn.ufAdv (senderAdv rp (connectionAuth conn ident) A) :=
  (vouched_connection rp conn ident A).trans (AuthScheme.eufAdv_le_ufAdv _ _)

/-- Stateful binding (`Mode.keep`) for `connectionAuth`, assuming `Function.Injective ident`:
violation probability `0`. -/
theorem binding_connection_keep [DecidableEq E] (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .keep)
    (hid : Function.Injective ident) (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp (connectionAuth conn ident) A] = 0 :=
  binding_keep rp (connectionAuth conn ident) hmode hid A

/-- Stateless binding (`Mode.commit`) for `connectionAuth`, assuming `Function.Injective ident`. -/
theorem binding_connection_std [DecidableEq E] (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hid : Function.Injective ident) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp (connectionAuth conn ident) A] ≤
      rp.msch.ufAdv (authAdv rp (connectionAuth conn ident) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (connectionAuth conn ident) A)] :=
  binding_std rp (connectionAuth conn ident) hmode hid hId A

/-- Joint binding and vouching in `Mode.keep` for `connectionAuth`, assuming
`Function.Injective ident`. -/
theorem bound_and_vouched_connection_keep [DecidableEq E] (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .keep)
    (hid : Function.Injective ident) (A : Adversary R J E PS Ev β) :
    Pr[boundAndVouchedExp rp (connectionAuth conn ident) A] ≤
      conn.eufAdv (senderAdv rp (connectionAuth conn ident) A) := by
  have h := vouched_keep rp (connectionAuth conn ident) hmode hid A
  simpa only [connectionAuth, coverAdv_eq_zero_of_coversRequest connectionCover_coversRequest,
    add_zero] using h

/-- Joint binding and vouching in `Mode.commit` for `connectionAuth`, assuming
`Function.Injective ident`. -/
theorem bound_and_vouched_connection_std [DecidableEq E] (rp : RpConfig R)
    (conn : AuthScheme J SK PS (Request R.Hdr R.Com R.Tag) Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hid : Function.Injective ident) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[boundAndVouchedExp rp (connectionAuth conn ident) A] ≤
      conn.eufAdv (senderAdv rp (connectionAuth conn ident) A) +
        (rp.msch.ufAdv (authAdv rp (connectionAuth conn ident) A) +
          Pr[(rp.commit.toScheme hId).bindingExperiment
            (bindRed rp (connectionAuth conn ident) A)]) := by
  have h := vouched_and_bound_std rp (connectionAuth conn ident) hmode hid hId A
  simpa only [connectionAuth, coverAdv_eq_zero_of_coversRequest connectionCover_coversRequest,
    add_zero] using h

end ConnectionBounds

/-! ### 3. Headers-only proofs (HTTP Message Signatures without `Content-Digest`, DPoP) -/

/-- Coverage projection that covers only non-body components (method, URI, headers) and omits the
request body, modeling RFC 9421 without `Content-Digest` and DPoP (RFC 9449). -/
def headerCover {Hdr C T : Type} (req : Request Hdr C T) : Hdr := req.hdr

/-- `SenderAuth` for headers-only sender proofs (HTTP Message Signatures omitting `Content-Digest`,
or DPoP). Satisfies Property 1 (`binding_headersOnly_keep`, `binding_headersOnly_std`, for
injective, static `ident`), but fails Property 2 with probability `1` (`headers_only_swap` in
`Necessity.lean`). -/
def headersOnlyAuth {J E SK PS SenderId Hdr C T Ev : Type}
    (scheme : AuthScheme J SK PS Hdr Ev) (ident : Principal J E → SenderId) :
    SenderAuth J E SK PS SenderId Hdr C T Hdr Ev where
  scheme := scheme
  ident := ident
  covers := headerCover

section HeadersOnlyBounds

variable {R : RpTypes} {J E SK PS Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq R.Hdr]
  [DecidableEq J] [DecidableEq E] [DecidableEq Ev]

/-- Stateful binding (`Mode.keep`) still holds for `headersOnlyAuth`, assuming
`Function.Injective ident`, with violation probability `0`. -/
theorem binding_headersOnly_keep (rp : RpConfig R) (scheme : AuthScheme J SK PS R.Hdr Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .keep)
    (hid : Function.Injective ident) (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp (headersOnlyAuth scheme ident) A] = 0 :=
  binding_keep rp (headersOnlyAuth scheme ident) hmode hid A

/-- Stateless binding (`Mode.commit`) still holds for `headersOnlyAuth`, assuming
`Function.Injective ident`. -/
theorem binding_headersOnly_std (rp : RpConfig R) (scheme : AuthScheme J SK PS R.Hdr Ev)
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hid : Function.Injective ident) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp (headersOnlyAuth scheme ident) A] ≤
      rp.msch.ufAdv (authAdv rp (headersOnlyAuth scheme ident) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (headersOnlyAuth scheme ident) A)] :=
  binding_std rp (headersOnlyAuth scheme ident) hmode hid hId A

end HeadersOnlyBounds

/-! ### 4. Cookies and bearer tokens -/

/-- A bearer-credential `AuthScheme`: the evidence is the secret token itself, independent of the
covered value `Covered`, and verification checks equality with the stored token. -/
def bearerScheme {J Covered Ev : Type} [DecidableEq Ev] (keyGen : ProbComp (J → Ev)) :
    AuthScheme J Ev Unit Covered Ev :=
  (Deploy.Mac.ofDet fun tok _ => tok).auth keyGen

/-- `bearerScheme` is complete. -/
theorem bearerScheme_complete {J Covered Ev : Type} [DecidableEq Ev]
    (keyGen : ProbComp (J → Ev)) : (bearerScheme (Covered := Covered) keyGen).Complete :=
  (Deploy.Mac.complete_ofDet _).auth keyGen

/-- `SenderAuth` for a cookie or bearer token (covering `()` and presenting the token itself).
Satisfies Property 1 (`binding_bearer_keep`, `binding_bearer_std`, for injective `ident`), where
"the sender" is any party holding the token; fails Property 2 with probability `1` once the token
is observed (`bearer_swap` in `Necessity.lean`). Here `ident` is static and independent of the
tokens sampled by `keyGen`, so no token-collision or cookie-hash-collision term is charged. -/
def bearerAuth {J E SenderId Hdr C T Ev : Type} [DecidableEq Ev]
    (keyGen : ProbComp (J → Ev)) (ident : Principal J E → SenderId) :
    SenderAuth J E Ev Unit SenderId Hdr C T Unit Ev where
  scheme := bearerScheme keyGen
  ident := ident
  covers := fun _ => ()

section BearerBounds

variable {R : RpTypes} {J E Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq E] [DecidableEq Ev]

/-- Stateful binding (`Mode.keep`) still holds for `bearerAuth` (where "the sender" is any holder
of the token), assuming `Function.Injective ident`: violation probability `0` (no token or
cookie-hash collision term; see `bearerAuth`). -/
theorem binding_bearer_keep (rp : RpConfig R) (keyGen : ProbComp (J → Ev))
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .keep)
    (hid : Function.Injective ident) (A : Adversary R J E Unit Ev β) :
    Pr[bindingExp rp (bearerAuth keyGen ident) A] = 0 :=
  binding_keep rp (bearerAuth keyGen ident) hmode hid A

/-- Stateless binding (`Mode.commit`) still holds for `bearerAuth` (where "the sender" is any
holder of the token), assuming `Function.Injective ident`. -/
theorem binding_bearer_std (rp : RpConfig R) (keyGen : ProbComp (J → Ev))
    (ident : Principal J E → R.SenderId) (hmode : rp.mode = .commit)
    (hid : Function.Injective ident) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E Unit Ev β) :
    Pr[bindingExp rp (bearerAuth keyGen ident) A] ≤
      rp.msch.ufAdv (authAdv rp (bearerAuth keyGen ident) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (bearerAuth keyGen ident) A)] :=
  binding_std rp (bearerAuth keyGen ident) hmode hid hId A

end BearerBounds

/-! ### 5. Platform-signed Mode 2 requests (`presentation_binding` covering `Signature-Agent`) -/

/-- Non-receipt request header for a platform-signed Mode 2 delivery request: carries the
`Presentation.PlatformBindingInput` (the platform's `Signature-Agent` and the remaining covered
non-receipt request parts) together with the Client-chosen `blindLen`-octet random blinding value
sent to the Relying Party (and withheld from the Moderator). -/
@[ext] structure PlatformHdr (Agent ReqParts : Type) (blindLen : ℕ) where
  /-- Covered platform input (`signatureAgent` and `requestParts`). -/
  input : Presentation.PlatformBindingInput Agent ReqParts
  /-- Fresh Client-chosen blinding value (at least 16 octets / 128 bits in `platformSigProfile`). -/
  blind : Octets blindLen
  deriving DecidableEq

/-- Default `PlatformHdr` when `Agent` and `ReqParts` are inhabited (used for `signatureForger`). -/
instance instInhabitedPlatformHdr {Agent ReqParts : Type} {blindLen : ℕ}
    [Inhabited Agent] [Inhabited ReqParts] : Inhabited (PlatformHdr Agent ReqParts blindLen) :=
  ⟨⟨⟨default, default⟩, fun _ => 0⟩⟩

/-- Recompute `presentation_binding` for a `PlatformHdr` under a `Presentation.AppProfile` and a
32-octet hash function (such as SHA-256). -/
def platformComputePresBind {Agent ReqParts : Type}
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (hash : OctetString → PresentationBinding)
    (h : PlatformHdr Agent ReqParts P.blindLen) : PresentationBinding :=
  P.eval hash h.blind h.input

/-- Convert an optional `PlatformHdr` collision pair into an `OctetString × OctetString` collision
finder for `MoleOnly.digestCollAdv` (falling back to `([], [])` on `none`). -/
def platformCollToOctets {Agent ReqParts : Type}
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (out : Option (PlatformHdr Agent ReqParts P.blindLen ×
      PlatformHdr Agent ReqParts P.blindLen)) : OctetString × OctetString :=
  match out with
  | none => ([], [])
  | some (h₁, h₂) => (P.encode h₁.blind h₁.input, P.encode h₂.blind h₂.input)

/-- Collision advantage against `platformComputePresBind P hash` is bounded by
`MoleOnly.digestCollAdv hash` (because `P.encode` is injective in `(blind, signatureAgent,
requestParts)`). -/
theorem pr_collExp_platformComputePresBind_le {Agent ReqParts : Type}
    [DecidableEq Agent] [DecidableEq ReqParts]
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (hash : OctetString → PresentationBinding)
    (B : ProbComp (Option (PlatformHdr Agent ReqParts P.blindLen ×
      PlatformHdr Agent ReqParts P.blindLen))) :
    Pr[collExp (platformComputePresBind P hash) B] ≤
      (MoleOnly.digestCollAdv hash (platformCollToOctets P <$> B) : ℝ) := by
  rw [MoleOnly.coe_digestCollAdv]
  refine pr_le_of_eval_le ?_
  simp only [collExp, MoleOnly.collExperiment, Functor.map_map, ProbComp.eval_bind,
    ProbComp.eval_map]
  change (ProbComp.eval B).bind _ true ≤ (ProbComp.eval B).bind _ true
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases out with
  | none => simp [platformCollToOctets, ProbComp.eval_pure]
  | some p =>
    rcases p with ⟨h₁, h₂⟩
    simp only [platformCollToOctets, platformComputePresBind, Presentation.AppProfile.eval,
      ProbComp.eval_pure]
    by_cases hc : h₁ ≠ h₂ ∧ hash (P.encode h₁.blind h₁.input) = hash (P.encode h₂.blind h₂.input)
    · have hene : P.encode h₁.blind h₁.input ≠ P.encode h₂.blind h₂.input := fun heq => by
        obtain ⟨hb, hi⟩ := P.encode_inj heq
        exact hc.1 (PlatformHdr.ext hi hb)
      simp [hc.1, hc.2, hene]
    · simp [hc, PMF.pure_apply]

section PlatformBounds

variable {R₀ : RpTypes} {Agent ReqParts E VK SK D Ev β : Type}
  [DecidableEq R₀.SenderId] [DecidableEq R₀.Com] [DecidableEq R₀.Tag]
  [DecidableEq Agent] [DecidableEq ReqParts] [DecidableEq E] [DecidableEq D] [DecidableEq Ev]

omit [DecidableEq E] in
/-- **Platform-signed Mode 2: `Signature-Agent` binding.** When `rp.computePresBind` evaluates an
`AppProfile` over `PlatformBindingInput Agent ReqParts` (such as `Presentation.platformSigProfile`)
and `rp.checkPresBind = true`, an accepted receipt whose moderated `presentation_binding` came from
`intended n` must carry the `Signature-Agent` of some header in `intended n`, except with
probability at most `rp.msch.eufAdv` plus `MoleOnly.digestCollAdv hash`. -/
theorem platform_sigAgent_bound_le {J SK' PS Covered : Type}
    [DecidableEq J] [DecidableEq Covered]
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (hash : OctetString → PresentationBinding)
    (rp : RpConfig { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen })
    (sa : ({ R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen } : RpTypes).SenderAuth
      J E SK' PS Covered Ev)
    (hchk : rp.checkPresBind = true)
    (hpb : rp.computePresBind = platformComputePresBind P hash)
    (intended : ℕ → List (PlatformHdr Agent ReqParts P.blindLen))
    (A : Adversary { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen } J E PS Ev β) :
    Pr[presProjExp rp sa (fun h => h.input.signatureAgent) intended A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        (MoleOnly.digestCollAdv hash
          (platformCollToOctets P <$> presCollRed rp sa intended A) : ℝ) := by
  refine (presBound_proj_le rp sa hchk (fun h => h.input.signatureAgent) intended A).trans
    (add_le_add le_rfl ?_)
  rw [hpb]
  exact pr_collExp_platformComputePresBind_le P hash _

/-- **Platform-signed Mode 2: joint sender binding and presentation binding (`Mode.keep`).** -/
theorem platform_bound_and_presBound_keep
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (rp : RpConfig { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen })
    (S : Signature.Scheme VK SK (PlatformHdr Agent ReqParts P.blindLen × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R₀.SenderId) (dg : Body R₀.Com R₀.Tag → D)
    (hmode : rp.mode = .keep) (hchk : rp.checkPresBind = true) (hid : Function.Injective ident)
    (A : Adversary { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen }
      (Fin N) E (Fin N → VK) Ev β) :
    Pr[boundAndPresBoundExp rp (signatureAuth S N ident dg) A] ≤
      rp.msch.eufAdv (authAdv rp (signatureAuth S N ident dg) A) :=
  bound_and_presBound_keep rp (signatureAuth S N ident dg) hmode hchk hid A

/-- **Platform-signed Mode 2: joint sender binding, presentation binding, and vouching
(`Mode.commit`).** Composes all three guarantees for `signatureAuth` (RFC 9421 + `Content-Digest`)
over `PlatformHdr`: presentation binding ties the receipt to `(Signature-Agent, requestParts,
blind)`, sender binding ties the receipt to the challenged platform, and vouching ensures the
honest platform signed the delivered `(hdr, dg body)`. -/
theorem platform_bound_presBound_and_vouched_commit
    [Inhabited Agent] [Inhabited ReqParts] [Inhabited D] [Inhabited Ev]
    (P : Presentation.AppProfile (Presentation.PlatformBindingInput Agent ReqParts))
    (rp : RpConfig { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen })
    (S : Signature.Scheme VK SK (PlatformHdr Agent ReqParts P.blindLen × D) Ev) (N : ℕ)
    (ident : Principal (Fin N) E → R₀.SenderId) (dg : Body R₀.Com R₀.Tag → D)
    (hmode : rp.mode = .commit) (hchk : rp.checkPresBind = true)
    (hid : Function.Injective ident) (hId : ∃ x₀ x₁ : Option R₀.SenderId, x₀ ≠ x₁)
    (A : Adversary { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen }
      (Fin N) E (Fin N → VK) Ev β) :
    Pr[boundPresBoundAndVouchedExp rp (signatureAuth S N ident dg) A] ≤
      ((N : ℝ) * Pr[S.eufCmaExperiment (signatureForger rp S N ident dg A)] +
        digestAdv dg (digestRed (R := { R₀ with Hdr := PlatformHdr Agent ReqParts P.blindLen })
          rp (signatureAuth S N ident dg) A)) +
      (rp.msch.eufAdv (authAdv rp (signatureAuth S N ident dg) A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment
          (bindRed rp (signatureAuth S N ident dg) A)]) := by
  refine (bound_presBound_and_vouched_std_euf rp (signatureAuth S N ident dg)
    hmode hchk hid hId A).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact ofScheme_eufAdv_le_eufCma S N _
  · exact coverAdv_le_digestAdv (signatureCover_coversRequestDigest dg) _

end PlatformBounds

end MoleSpec.RequestBinding.Sender
