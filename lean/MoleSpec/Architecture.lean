module

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# MOLE architecture

The vocabulary shared by every other module of this specification: who the parties are, which
messages they exchange, what an adversary may corrupt, how credit balances evolve, and what a
Moderator publishes about itself. Each definition names the draft section it transcribes, by
the section's `{#anchor}`, so that the Lean text and the drafts can be read side by side.

Nothing here is cryptographic. Schemes, games and security statements live in later modules and
take these types as parameters.

## Main definitions

* `MoleSpec.Draft`, `MoleSpec.SectionRef`: the drafts this specification follows, and pointers
  into them.
* `MoleSpec.Role`, `MoleSpec.Party`: the four roles, and the parties of a deployment.
* `MoleSpec.Flow`, `MoleSpec.Message`: the protocol flows, and the messages on the wire with their
  senders and receivers.
* `MoleSpec.PrivacyGoal`, `MoleSpec.SecurityGoal`: the goals stated by the architecture draft.
* `MoleSpec.CorruptQuery`, `MoleSpec.Corruption`: what an adversary may corrupt, and the record
  of what it has corrupted.
* `MoleSpec.Balance`, `MoleSpec.U16`, `MoleSpec.Balance.update`: credit balances of a given bit
  width and the spend-then-refund update.
* `MoleSpec.Standing`: the two-valued `ok`/`blocked` Credential state.
* `MoleSpec.EndorsementPolicy`, `MoleSpec.CredentialKey`, `MoleSpec.ModeratorConfig`: the
  Moderator configuration and its well-formedness conditions.
* `MoleSpec.IhatParams`, `MoleSpec.ActParams`: the length parameters fixed by the VOLE-IHAT and
  VOLE-ACT drafts.

## Main results

* `MoleSpec.Message.client_is_endpoint`: every message is sent or received by the Client, so
  Anchors, Moderators and Relying Parties never send each other a message of the protocol.
* `MoleSpec.Corruption.le_corrupt`: corruption only grows.
* `MoleSpec.Balance.update_eq_some_iff`, `MoleSpec.Balance.val_add_of_update_eq_some`: when the
  update is defined, and conservation of credit.
* `MoleSpec.Standing.map_toBalance_update`: the `ok`/`blocked` state is the 16-bit balance
  restricted to the values `1` and `0`, with every presentation spending one credit.
-/

@[expose] public section

namespace MoleSpec

/-! ### The drafts -/

/-- The MOLE Internet-Drafts that this specification follows. -/
inductive Draft where
  /-- The MOLE Architecture: roles, flows, goals and threat models. -/
  | architecture
  /-- The MOLE Endorsement Protocol: Endorsement issuance and presentation. -/
  | anchorProtocol
  /-- The MOLE Moderator Protocol: Moderator configuration, spend challenges, and Credential
  issuance, presentation and update. -/
  | moderatorProtocol
  /-- VOLE-IHAT: the post-quantum Endorsement scheme. -/
  | voleIhat
  /-- VOLE-ACT: the post-quantum Credential scheme. -/
  | voleAct
  deriving DecidableEq, Repr, Fintype

/-- The name of a draft's source file in this repository, without the `.md` extension. -/
def Draft.docname : Draft → String
  | .architecture => "draft-jms-mole-architecture"
  | .anchorProtocol => "draft-authors-mole-anchor-protocol"
  | .moderatorProtocol => "draft-authors-mole-moderator-protocol"
  | .voleIhat => "draft-authors-mole-vole-ihat"
  | .voleAct => "draft-authors-mole-vole-act"

/-- A section of a draft, named by the anchor the draft source gives it: either an explicit
`{#anchor}` after the heading, or the anchor generated from the heading's text. -/
structure SectionRef where
  /-- The draft containing the section. -/
  draft : Draft
  /-- The section's anchor, without the leading `#`. -/
  anchor : String
  deriving DecidableEq, Repr

/-- The address of a section in the Editor's Copy of the drafts. -/
def SectionRef.url (r : SectionRef) : String :=
  "https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/" ++
    r.draft.docname ++ ".html#" ++ r.anchor

/-! ### Roles and parties -/

/-- The roles of a MOLE deployment. Client, Anchor and Moderator are defined by the architecture
draft ("Conventions and Definitions"); the Relying Party is defined by the Moderator Protocol
(`{#conventions-and-definitions}`). -/
inductive Role where
  /-- An entity that seeks access to resources controlled by a Moderator. -/
  | client
  /-- An entity that grants Endorsements to Clients based on a trust relationship. -/
  | anchor
  /-- An entity that consumes Endorsement redemptions and Credential presentations from Clients
  and issues Credentials according to an access policy. -/
  | moderator
  /-- An HTTP origin or service hosting a protected resource, which solicits spend operations
  from Clients and verifies the resulting spend proofs with a Moderator. -/
  | relyingParty
  deriving DecidableEq, Repr, Fintype

/-- A party of a deployment with Clients `C`, Anchors `A`, Moderators `M` and Relying Parties
`R`. A deployment has many parties in each role. -/
inductive Party (C A M R : Type) where
  /-- The Client `c`. -/
  | client (c : C)
  /-- The Anchor `a`. -/
  | anchor (a : A)
  /-- The Moderator `m`. -/
  | moderator (m : M)
  /-- The Relying Party `r`. -/
  | relyingParty (r : R)
  deriving DecidableEq

/-- The role a party plays. -/
@[simp] def Party.role {C A M R : Type} : Party C A M R → Role
  | .client _ => .client
  | .anchor _ => .anchor
  | .moderator _ => .moderator
  | .relyingParty _ => .relyingParty

/-! ### Flows and messages -/

/-- The protocol flows. The architecture draft names Endorsement, Redeem & Issue, and
Presentation ("Flows"); the Moderator Protocol separates the Credential update that follows a
presentation into a flow of its own. -/
inductive Flow where
  /-- An Anchor grants an Endorsement to a Client. -/
  | endorsement
  /-- A Client redeems an Endorsement at a Moderator and obtains a Credential. -/
  | redeemIssue
  /-- A Client answers a Relying Party's spend challenge by presenting its Credential to the
  Moderator, and returns the Moderator's receipt. -/
  | presentation
  /-- A Client turns a receipt into an updated Credential. -/
  | update
  deriving DecidableEq, Repr, Fintype

/-- The messages on the wire, one constructor per message. The names in parentheses are the
ones the drafts use. -/
inductive Message where
  /-- Client to Anchor (`TokenRequest`): a blinded request for an Endorsement. -/
  | endorsementRequest
  /-- Anchor to Client (`TokenResponse`): the Anchor's grant, which the Client finalizes into
  a stored Endorsement. -/
  | endorsementResponse
  /-- Relying Party to Client (`Mole-Spend-Challenge`): the spend amount, the top-up bound, the
  Moderator to use, and the spend context that authenticates them. -/
  | spendChallenge
  /-- Client to Moderator (`Token` with `IssuanceRequest`): an Endorsement presentation bound
  to a Credential issuance request. -/
  | issuanceRequest
  /-- Moderator to Client (`IssuanceResponse`): the new Credential, pending finalization. -/
  | issuanceResponse
  /-- Client to Moderator (`PresentationAndUpdate`): a Credential presentation for a spend
  challenge. -/
  | presentationRequest
  /-- Moderator to Client (`Receipt`, optionally with an `Update`): proof that the presentation
  was accepted. -/
  | receiptResponse
  /-- Client to Relying Party (`Receipt`, and later `Mole-Spend-Receipt`): the receipt, as proof
  of the spend. -/
  | receiptDelivery
  /-- Relying Party to Client (`Mole-Update`): the receipt to finalize and the refund context
  for it. -/
  | updateOffer
  /-- Client to Moderator (`receipt`, optionally with `refund_context`): a request to finalize
  the presented Credential. -/
  | finalizeRequest
  /-- Moderator to Client (`Update`): the updated Credential, pending finalization. -/
  | updateResponse
  deriving DecidableEq, Repr, Fintype

namespace Message

/-- The role that sends a message. -/
def sender : Message → Role
  | endorsementRequest => .client
  | endorsementResponse => .anchor
  | spendChallenge => .relyingParty
  | issuanceRequest => .client
  | issuanceResponse => .moderator
  | presentationRequest => .client
  | receiptResponse => .moderator
  | receiptDelivery => .client
  | updateOffer => .relyingParty
  | finalizeRequest => .client
  | updateResponse => .moderator

/-- The role that receives a message. -/
def receiver : Message → Role
  | endorsementRequest => .anchor
  | endorsementResponse => .client
  | spendChallenge => .client
  | issuanceRequest => .moderator
  | issuanceResponse => .client
  | presentationRequest => .moderator
  | receiptResponse => .client
  | receiptDelivery => .relyingParty
  | updateOffer => .client
  | finalizeRequest => .moderator
  | updateResponse => .client

/-- The flow a message belongs to. -/
def flow : Message → Flow
  | endorsementRequest | endorsementResponse => .endorsement
  | issuanceRequest | issuanceResponse => .redeemIssue
  | spendChallenge | presentationRequest | receiptResponse | receiptDelivery => .presentation
  | updateOffer | finalizeRequest | updateResponse => .update

/-- Every message is sent or received by the Client. In particular, Anchors and Moderators never
communicate directly (Endorsement Protocol, `{#introduction}`), and the spend contexts, receipts
and refund contexts that a Relying Party and a Moderator authenticate to each other travel
through the Client. How those two share keys, or otherwise coordinate, is left to the deployment
(Moderator Protocol, `{#spend-context}`) and is not a message of the protocol. -/
theorem client_is_endpoint (m : Message) : m.sender = .client ∨ m.receiver = .client := by
  cases m <;> simp [sender, receiver]

/-- No message is sent by a role to itself. -/
theorem sender_ne_receiver (m : Message) : m.sender ≠ m.receiver := by
  cases m <;> simp [sender, receiver]

/-- Anchors take part in the Endorsement flow only: no message of a later flow reaches the
Anchor that granted an Endorsement. -/
theorem flow_eq_endorsement_of_anchor (m : Message)
    (h : m.sender = .anchor ∨ m.receiver = .anchor) : m.flow = .endorsement := by
  cases m <;> simp_all [sender, receiver, flow]

end Message

/-! ### Goals -/

/-- The privacy goals for Clients (architecture draft, `{#privacy-properties}`). They are meant
to hold against Anchors and Moderators that collude, deviate from the protocol, and may later
have access to a cryptographically relevant quantum computer. -/
inductive PrivacyGoal where
  /-- *Endorsement Grants and Redemptions are Unlinkable*: neither the Moderator nor the Anchor
  can link the session in which an Endorsement was granted to the session in which it was
  redeemed. -/
  | grantRedemptionUnlinkable
  /-- *Endorsement Redemptions are Anchor-hiding*: a redemption reveals only that the granting
  Anchor belongs to the Moderator's Anchor Set. -/
  | anchorHiding
  /-- *Credential Issuances and Presentations are Unlinkable*: presentations are unlinkable to
  each other and to the Redeem & Issue flow that produced the Credential. -/
  | issuancePresentationUnlinkable
  deriving DecidableEq, Repr, Fintype

/-- The security goals for Moderators (architecture draft, "Security Goals and Threat Model").
They are meant to hold against adversaries that control any number of Clients and any Anchors
outside the Moderator's Anchor Set, and that have no quantum computer. -/
inductive SecurityGoal where
  /-- An accepted Endorsement corresponds to exactly one Endorsement granted by a trusted
  Anchor. -/
  | endorsementOneToOne
  /-- An accepted Credential is one the Moderator previously issued, and once presented it is
  not accepted again unless the Moderator re-issues it. -/
  | credentialSingleUse
  deriving DecidableEq, Repr, Fintype

/-- Where the architecture draft states a privacy goal. -/
def PrivacyGoal.ref (_ : PrivacyGoal) : SectionRef := ⟨.architecture, "privacy-properties"⟩

/-- Where the architecture draft states a security goal. -/
def SecurityGoal.ref (_ : SecurityGoal) : SectionRef :=
  ⟨.architecture, "security-goals-and-threat-model"⟩

/-! ### Corruption -/

/-- What an adversary may corrupt during a security game, taking over the party's keys and
state. Clients are not listed: in games about a Moderator's security the adversary plays every
Client from the start, and in games about a Client's privacy the adversary plays every Anchor
and Moderator. -/
inductive CorruptQuery (A M R : Type) where
  /-- Corrupt Anchor `a`: the adversary may grant Endorsements in `a`'s name. -/
  | anchor (a : A)
  /-- Corrupt Moderator `m`: the adversary may issue Credentials with arbitrary state in `m`'s
  name. -/
  | moderator (m : M)
  /-- Corrupt Relying Party `r`: the adversary learns the keys `r` shares with its Moderator. -/
  | relyingParty (r : R)
  deriving DecidableEq

/-- The parties an adversary has corrupted so far. -/
@[ext] structure Corruption (A M R : Type) where
  /-- The corrupted Anchors. -/
  anchors : Finset A := ∅
  /-- The corrupted Moderators. -/
  moderators : Finset M := ∅
  /-- The corrupted Relying Parties. -/
  relyingParties : Finset R := ∅

namespace Corruption

variable {A M R : Type}

/-- Nobody is corrupted at the start of a game. -/
instance : EmptyCollection (Corruption A M R) := ⟨{}⟩

/-- The empty corruption record has no corrupted Anchors. -/
@[simp] theorem anchors_empty : (∅ : Corruption A M R).anchors = ∅ := rfl

/-- The empty corruption record has no corrupted Moderators. -/
@[simp] theorem moderators_empty : (∅ : Corruption A M R).moderators = ∅ := rfl

/-- The empty corruption record has no corrupted Relying Parties. -/
@[simp] theorem relyingParties_empty : (∅ : Corruption A M R).relyingParties = ∅ := rfl

/-- One corruption record is below another when it corrupts no more parties. -/
instance : PartialOrder (Corruption A M R) where
  le c d := c.anchors ⊆ d.anchors ∧ c.moderators ⊆ d.moderators ∧
    c.relyingParties ⊆ d.relyingParties
  le_refl _ := ⟨subset_rfl, subset_rfl, subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_antisymm _ _ h₁ h₂ := Corruption.ext (subset_antisymm h₁.1 h₂.1)
    (subset_antisymm h₁.2.1 h₂.2.1) (subset_antisymm h₁.2.2 h₂.2.2)

/-- One corruption record is below another exactly when each role's corrupted set is a subset. -/
theorem le_def {c d : Corruption A M R} :
    c ≤ d ↔ c.anchors ⊆ d.anchors ∧ c.moderators ⊆ d.moderators ∧
      c.relyingParties ⊆ d.relyingParties := Iff.rfl

/-- Nobody corrupted is the least corruption record. -/
theorem empty_le (c : Corruption A M R) : ∅ ≤ c :=
  ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩

/-- The Anchors of `anchors`, typically a Moderator's Anchor Set, are all uncorrupted. The
security goals are stated for Moderators whose trusted Anchors are honest. -/
def AnchorsHonest (c : Corruption A M R) (anchors : List A) : Prop := ∀ a ∈ anchors, a ∉ c.anchors

/-- Corrupting more parties can only falsify the honesty of an Anchor Set. -/
theorem AnchorsHonest.anti {c d : Corruption A M R} {anchors : List A} (h : c ≤ d)
    (hd : d.AnchorsHonest anchors) : c.AnchorsHonest anchors :=
  fun a ha hc => hd a ha (h.1 hc)

/-- Every Anchor Set is honest when nobody is corrupted. -/
@[simp] theorem anchorsHonest_empty (anchors : List A) :
    (∅ : Corruption A M R).AnchorsHonest anchors := fun _ _ => Finset.notMem_empty _

variable [DecidableEq A] [DecidableEq M] [DecidableEq R]

instance (c : Corruption A M R) (anchors : List A) : Decidable (c.AnchorsHonest anchors) :=
  inferInstanceAs (Decidable (∀ a ∈ anchors, a ∉ c.anchors))

/-- Record a corruption. -/
def corrupt (c : Corruption A M R) : CorruptQuery A M R → Corruption A M R
  | .anchor a => { c with anchors := insert a c.anchors }
  | .moderator m => { c with moderators := insert m c.moderators }
  | .relyingParty r => { c with relyingParties := insert r c.relyingParties }

/-- Corrupting an Anchor inserts it into the corrupted Anchors. -/
@[simp] theorem mem_anchors_corrupt_anchor {c : Corruption A M R} {a b : A} :
    b ∈ (c.corrupt (.anchor a)).anchors ↔ b = a ∨ b ∈ c.anchors := Finset.mem_insert

/-- Corrupting a Moderator inserts it into the corrupted Moderators. -/
@[simp] theorem mem_moderators_corrupt_moderator {c : Corruption A M R} {m n : M} :
    n ∈ (c.corrupt (.moderator m)).moderators ↔ n = m ∨ n ∈ c.moderators := Finset.mem_insert

/-- Corrupting a Relying Party inserts it into the corrupted Relying Parties. -/
@[simp] theorem mem_relyingParties_corrupt_relyingParty {c : Corruption A M R} {r s : R} :
    s ∈ (c.corrupt (.relyingParty r)).relyingParties ↔ s = r ∨ s ∈ c.relyingParties :=
  Finset.mem_insert

/-- Corruption only grows: a corrupted party stays corrupted. -/
theorem le_corrupt (c : Corruption A M R) (q : CorruptQuery A M R) : c ≤ c.corrupt q := by
  cases q
  · exact ⟨Finset.subset_insert _ _, subset_rfl, subset_rfl⟩
  · exact ⟨subset_rfl, Finset.subset_insert _ _, subset_rfl⟩
  · exact ⟨subset_rfl, subset_rfl, Finset.subset_insert _ _⟩

/-- Corrupting a Moderator or a Relying Party leaves the honesty of an Anchor Set unchanged. -/
theorem anchorsHonest_corrupt_iff_of_not_anchor {c : Corruption A M R} {q : CorruptQuery A M R}
    (hq : ∀ a, q ≠ .anchor a) (anchors : List A) :
    (c.corrupt q).AnchorsHonest anchors ↔ c.AnchorsHonest anchors := by
  cases q with
  | anchor a => exact absurd rfl (hq a)
  | moderator m => exact Iff.rfl
  | relyingParty r => exact Iff.rfl

end Corruption

/-! ### Octet strings -/

/-- One octet. -/
abbrev Octet : Type := Cslib.Crypto.Byte

/-- An octet string of length `n`. -/
abbrev Octets (n : ℕ) : Type := Cslib.Crypto.FixedBytes n

/-- An octet string of any length. -/
abbrev OctetString : Type := List Octet

/-- The `redemption_context` that an Endorsement presentation is bound to: 16 octets, derived
by Client and Moderator from the Moderator's origin (Endorsement Protocol,
`{#endorsement-presentation}`; Moderator Protocol, "Issuance", `DeriveRedemptionContext`). -/
abbrev RedemptionContext : Type := Octets 16

/-- The `challenge_digest` that an Endorsement or Credential presentation is bound to: 32 octets.
For Credential issuance it is derived from the redemption context and the exact Credential issuance
request (Endorsement Protocol, `{#endorsement-presentation}`; Moderator Protocol, "Issuance",
`DeriveChallengeDigest`). Under the proposed `presentation-binding` section of the Moderator
Protocol, Credential presentations and non-issuance Endorsement presentations derive it from
`spend_context` (resp. `redemption_context`) and an opaque 32-octet `PresentationBinding`. -/
abbrev ChallengeDigest : Type := Octets 32

/-- The opaque 32-octet `presentation_binding` carried by every MOLE presentation under the proposed
"Presentation Binding" section (proposed anchor `presentation-binding`) of the Moderator Protocol.
The Client computes it under an application profile over what the presentation is for; MOLE itself
treats the 32 octets as opaque and hashes them into `ChallengeDigest`. -/
abbrev PresentationBinding : Type := Octets 32

/-- The all-zero 32-octet `PresentationBinding` (used as a computable default or placeholder in
fallback reductions and sender-only tests). -/
def PresentationBinding.zero : PresentationBinding := fun _ => 0

/-! ### Credit balances -/

/-- A credit balance of bit width `w`: a natural number below `2 ^ w`. The width is the
`balance_width` of a Moderator's credential key (Moderator Protocol,
`{#moderator-configuration-format}`). -/
abbrev Balance (w : ℕ) : Type := Fin (2 ^ w)

/-- A 16-bit credit balance. -/
abbrev U16 : Type := Balance 16

/-- A 16-bit balance is a natural number below `65536`. -/
theorem U16_eq : U16 = Fin 65536 := rfl

namespace Balance

variable {w : ℕ}

/-- Spend `s` credits from the balance `c` and then receive a refund of `r` credits, giving
`c - s + r`. The update is defined when the balance covers the spend, `s ≤ c`, and the result
fits the width, `c - s + r < 2 ^ w`; otherwise the spend is refused.

In VOLE-ACT (`{#spending}`) the refund is deferred in the signed tag: given a committed balance `t`
and a previous refund `x` (so `c = t + x`), the Client proves `s ≤ t + x` and `t + x - s < 2 ^ w`
in zero knowledge, and the Issuer then chooses the new refund `r` when it signs the updated state.
The spend proof therefore checks the previous refund `x`, not `c - s + r < 2 ^ w` for the new
refund `r`, which the draft defers to the next spend. -/
def update (c : Balance w) (s r : ℕ) : Option (Balance w) :=
  if h : s ≤ c.val ∧ c.val - s + r < 2 ^ w then some ⟨c.val - s + r, h.2⟩ else none

/-- The update is defined exactly when the balance covers the spend and the result fits, and
then the new balance is `c - s + r`. -/
theorem update_eq_some_iff {c c' : Balance w} {s r : ℕ} :
    c.update s r = some c' ↔
      s ≤ c.val ∧ c.val - s + r < 2 ^ w ∧ c'.val = c.val - s + r := by
  unfold update
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    exact ⟨fun hc => ⟨h.1, h.2, hc.symm⟩, fun hc => hc.2.2.symm⟩
  · simp only [false_iff]
    exact fun hc => h ⟨hc.1, hc.2.1⟩

/-- The update is refused exactly when the spend exceeds the balance or the result would
overflow. -/
theorem update_eq_none_iff {c : Balance w} {s r : ℕ} :
    c.update s r = none ↔ c.val < s ∨ 2 ^ w ≤ c.val - s + r := by
  unfold update
  split_ifs with h
  · simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

/-- Credit is conserved: the new balance plus the spend is the old balance plus the refund. -/
theorem val_add_of_update_eq_some {c c' : Balance w} {s r : ℕ} (h : c.update s r = some c') :
    c'.val + s = c.val + r := by
  obtain ⟨hs, -, hc⟩ := update_eq_some_iff.mp h
  omega

/-- A spend larger than the balance is refused, whatever refund is offered. -/
theorem update_eq_none_of_lt {c : Balance w} {s : ℕ} (h : c.val < s) (r : ℕ) :
    c.update s r = none :=
  update_eq_none_iff.mpr (Or.inl h)

/-- An empty balance cannot spend: revocation by zeroing the balance cannot be undone by the
Client. -/
theorem update_eq_none_of_val_eq_zero {c : Balance w} {s : ℕ} (hc : c.val = 0) (hs : 0 < s)
    (r : ℕ) : c.update s r = none :=
  update_eq_none_of_lt (hc ▸ hs) r

/-- Spending nothing and receiving no refund leaves the balance unchanged. -/
@[simp] theorem update_zero_zero (c : Balance w) : c.update 0 0 = some c :=
  update_eq_some_iff.mpr ⟨Nat.zero_le _, by simp, by simp⟩

end Balance

/-! ### The two-valued specialization -/

/-- The standing of a Client at a Moderator that only distinguishes Clients in good standing
from blocked ones. -/
inductive Standing where
  /-- The Client may not present. -/
  | blocked
  /-- The Client may present. -/
  | ok
  deriving DecidableEq, Repr, Fintype

namespace Standing

/-- A standing as a 16-bit balance: `ok` is one credit and `blocked` is none. -/
def toBalance : Standing → U16
  | blocked => 0
  | ok => 1

/-- A blocked standing encodes as balance `0`. -/
@[simp] theorem val_toBalance_blocked : (toBalance blocked).val = 0 := rfl

/-- A standing of `ok` encodes as balance `1`. -/
@[simp] theorem val_toBalance_ok : (toBalance ok).val = 1 := rfl

/-- Distinct standings are distinct balances. -/
theorem toBalance_injective : Function.Injective toBalance := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)

/-- Present once, after which the Moderator either reinstates the Client or leaves it blocked.
A blocked Client cannot present. -/
def update : Standing → (reinstate : Bool) → Option Standing
  | ok, true => some ok
  | ok, false => some blocked
  | blocked, _ => none

/-- The two-valued Credential is the 16-bit Credential restricted to the balances `1` and `0`:
each presentation spends one credit, and the Moderator's refund is one credit to reinstate the
Client and none to block it. -/
theorem map_toBalance_update (st : Standing) (reinstate : Bool) :
    (st.update reinstate).map toBalance =
      st.toBalance.update 1 (if reinstate then 1 else 0) := by
  cases st <;> cases reinstate <;> rfl

/-- Blocking is permanent from the Client's side: no refund lets a blocked Client present. -/
theorem update_toBalance_blocked (r : ℕ) : (toBalance blocked).update 1 r = none :=
  Balance.update_eq_none_of_val_eq_zero rfl Nat.one_pos r

end Standing

/-! ### Moderator configuration -/

/-- A registered token type, a two-octet unsigned integer (Endorsement Protocol,
`{#iana-token-types}`). -/
abbrev TokenType : Type := Fin 65536

/-- `VOLE-AT`: publicly verifiable and not issuer-hiding, so not usable as an Endorsement. -/
def TokenType.voleAt : TokenType := 0x7013

/-- `VOLE-IHAT`: publicly verifiable and issuer-hiding. -/
def TokenType.voleIhat : TokenType := 0x7014

/-- An entry of a Moderator's Anchor Set (Moderator Protocol,
`{#moderator-configuration-format}`, `anchor-entry`). -/
structure AnchorEntry (PK : Type) where
  /-- The Anchor's public key. -/
  publicKey : PK
  /-- The Anchor's Endorsement grant endpoint. -/
  grantUrl : String

/-- An Endorsement policy a Moderator accepts (`endorsement-policy`). Client and Moderator must
use the same policy, and the Moderator must not choose it per Client. -/
structure EndorsementPolicy (PK Ctx : Type) where
  /-- The Endorsement type, which must be registered as issuer-hiding. -/
  type : TokenType
  /-- The context bound into Endorsements when they are issued, shared across Clients and
  Anchors, such as an issuance epoch. -/
  issuanceContext : Ctx
  /-- The number of times one Endorsement may be shown in one redemption context. -/
  presentationLimit : ℕ
  /-- The Anchor Set, in the order Client and Moderator must both use. -/
  anchors : List (AnchorEntry PK)

namespace EndorsementPolicy

variable {PK Ctx : Type}

/-- The ordered public keys of the Anchor Set. A redemption hides the granting Anchor among
them, so their number bounds the anonymity the policy offers. -/
def anchorSet (p : EndorsementPolicy PK Ctx) : List PK := p.anchors.map (·.publicKey)

/-- The structural requirements the Moderator Protocol places on a policy
(`{#moderator-configuration-format}`). Registry, encoding, scheme-specific and URL checks are
omitted here: that `type` is registered with `Issuer-Hiding: Y`, that `issuanceContext`,
`presentationLimit` and the Anchor Set size meet the selected type's bounds (such as
`IhatParams.maxAnchors`), that keys and contexts are valid unpadded base64url, and that each
`grantUrl` is an HTTPS URL without userinfo, query string or fragment. -/
structure WellFormed (p : EndorsementPolicy PK Ctx) : Prop where
  /-- An Endorsement can be shown at least once. -/
  one_le_presentationLimit : 1 ≤ p.presentationLimit
  /-- The presentation limit fits two octets. -/
  presentationLimit_le : p.presentationLimit ≤ 65535
  /-- The Anchor Set is not empty. -/
  anchors_ne_nil : p.anchors ≠ []
  /-- The Anchor Set has no repeated key. -/
  nodup_anchorSet : p.anchorSet.Nodup

/-- A show index is valid for a policy when it is below the presentation limit. -/
def ValidShowIndex (p : EndorsementPolicy PK Ctx) (showIndex : ℕ) : Prop :=
  showIndex < p.presentationLimit

instance (p : EndorsementPolicy PK Ctx) (showIndex : ℕ) : Decidable (p.ValidShowIndex showIndex) :=
  inferInstanceAs (Decidable (showIndex < p.presentationLimit))

/-- A well-formed policy has an Anchor Set with at least one key. -/
theorem WellFormed.length_anchorSet_pos {p : EndorsementPolicy PK Ctx} (h : p.WellFormed) :
    0 < p.anchorSet.length := by
  rw [anchorSet, List.length_map]
  exact List.length_pos_of_ne_nil h.anchors_ne_nil

/-- A well-formed policy admits the show index `0`. -/
theorem WellFormed.validShowIndex_zero {p : EndorsementPolicy PK Ctx} (h : p.WellFormed) :
    p.ValidShowIndex 0 := h.one_le_presentationLimit

end EndorsementPolicy

/-- A credential key a Moderator publishes (`credential-key`). -/
structure CredentialKey (PK Ctx : Type) where
  /-- The Credential type. -/
  credentialType : Fin 65536
  /-- The parameter set and key format, scoped to the Credential type. -/
  ciphersuite : String
  /-- The Moderator's public key. -/
  publicKey : PK
  /-- The epoch or policy of the Credentials under the key. -/
  credentialContext : Ctx
  /-- The balance width `L`, in bits, fixed for the lifetime of the key and context. -/
  balanceWidth : ℕ
  /-- The balance of every new Credential under the key. -/
  initialBalance : ℕ
  /-- Whether the key is used to issue new Credentials. A key that is not remains active for
  presenting and updating the Credentials it issued. -/
  issuance : Bool

namespace CredentialKey

variable {PK Ctx : Type}

/-- The balance requirements the Moderator Protocol places on a credential key
(`{#moderator-configuration-format}`). Registry, encoding and scheme-specific checks are omitted
here: that `credentialType` and `ciphersuite` are supported, that `publicKey` and
`credentialContext` are valid unpadded base64url, and that `credentialContext` fits the maximum
length allowed by the credential specification. -/
structure WellFormed (k : CredentialKey PK Ctx) : Prop where
  /-- The balance width is at least one bit. -/
  one_le_balanceWidth : 1 ≤ k.balanceWidth
  /-- The balance width is at most 64 bits. -/
  balanceWidth_le : k.balanceWidth ≤ 64
  /-- The initial balance fits the balance width. -/
  initialBalance_lt : k.initialBalance < 2 ^ k.balanceWidth

/-- The initial balance of a well-formed key, as a balance of the key's width. -/
def initial (k : CredentialKey PK Ctx) (h : k.WellFormed) : Balance k.balanceWidth :=
  ⟨k.initialBalance, h.initialBalance_lt⟩

/-- The underlying natural number of `CredentialKey.initial` is `initialBalance`. -/
@[simp] theorem val_initial (k : CredentialKey PK Ctx) (h : k.WellFormed) :
    (k.initial h).val = k.initialBalance := rfl

/-- Two keys compete for new issuance when both are issuance keys for the same Credential type
and ciphersuite. -/
def Competes (k₁ k₂ : CredentialKey PK Ctx) : Prop :=
  k₁.issuance = true ∧ k₂.issuance = true ∧ k₁.credentialType = k₂.credentialType ∧
    k₁.ciphersuite = k₂.ciphersuite

end CredentialKey

/-- A Moderator's published configuration (`moderator-configuration`), with Anchor keys `APK`,
Endorsement issuance contexts `ICtx`, Moderator keys `MPK` and credential contexts `CCtx`. -/
structure ModeratorConfig (APK ICtx MPK CCtx : Type) where
  /-- The endpoint for Credential issuance. -/
  issueUrl : String
  /-- The endpoint for Credential presentation. -/
  presentUrl : String
  /-- The endpoint for Credential update. -/
  finalizeUrl : String
  /-- The active credential keys. -/
  credentialKeys : List (CredentialKey MPK CCtx)
  /-- The accepted Endorsement policies. -/
  endorsements : List (EndorsementPolicy APK ICtx)

/-- The structural requirements the Moderator Protocol places on a configuration
(`{#moderator-configuration-format}`). Clients must reject a configuration that violates them.
Endpoint URL checks are omitted here: `issueUrl`, `presentUrl` and `finalizeUrl` must be HTTPS URLs
without userinfo, query strings or fragments, and the registry, encoding, scheme-specific and
`grantUrl` checks noted on `EndorsementPolicy.WellFormed` and `CredentialKey.WellFormed` are
likewise omitted. -/
structure ModeratorConfig.WellFormed {APK ICtx MPK CCtx : Type}
    (cfg : ModeratorConfig APK ICtx MPK CCtx) : Prop where
  /-- There is at least one credential key. -/
  credentialKeys_ne_nil : cfg.credentialKeys ≠ []
  /-- There is at least one Endorsement policy. -/
  endorsements_ne_nil : cfg.endorsements ≠ []
  /-- Every credential key is well formed. -/
  credentialKey_wellFormed : ∀ k ∈ cfg.credentialKeys, k.WellFormed
  /-- Every Endorsement policy is well formed. -/
  endorsement_wellFormed : ∀ p ∈ cfg.endorsements, p.WellFormed
  /-- No two entries are issuance keys for the same Credential type and ciphersuite. -/
  pairwise_not_competes : cfg.credentialKeys.Pairwise fun k₁ k₂ => ¬k₁.Competes k₂

/-- A configuration as it appears on the wire, where keys and contexts are octet strings. -/
abbrev WireModeratorConfig : Type :=
  ModeratorConfig OctetString OctetString OctetString OctetString

/-! ### Length parameters of the concrete schemes -/

/-- The length parameters of VOLE-IHAT, in octets unless stated otherwise (VOLE-IHAT,
`{#preliminaries}` and `{#protocol}`). -/
structure IhatParams where
  /-- `nf_len`: the nullifier length. -/
  nullifierLen : ℕ
  /-- `r_len`: the commitment opening length. -/
  openingLen : ℕ
  /-- `ctx_len`: the length of the issuance and redemption contexts. -/
  contextLen : ℕ
  /-- The length of `challenge_digest`. -/
  challengeDigestLen : ℕ
  /-- `MAX_ANCHORS`: the largest number of Anchors in an Anchor Set. -/
  maxAnchors : ℕ
  /-- `n`: the length of a UOV signature. -/
  signatureLen : ℕ
  /-- `m`: the length of a UOV target. -/
  targetLen : ℕ

/-- The values the VOLE-IHAT draft fixes. -/
def IhatParams.draft : IhatParams where
  nullifierLen := 24
  openingLen := 16
  contextLen := 16
  challengeDigestLen := 32
  maxAnchors := 64
  signatureLen := 119
  targetLen := 45

/-- The commitment of VOLE-IHAT (`{#commitment}`) fills one 100-octet permutation state: a
7-octet domain separation tag, the opening padded to 25 octets, both contexts, the nullifier,
and zero padding. This records the current draft's early-binding, unsalted layout;
`MoleSpec.Endorsement` models the salted, proof-free, late-binding variant. -/
theorem IhatParams.draft_commitment_state :
    let p := IhatParams.draft
    7 + (p.openingLen + (25 - p.openingLen)) + p.contextLen + p.contextLen + p.nullifierLen +
      (68 - p.nullifierLen - 2 * p.contextLen) = 100 := by decide

/-- The contexts of VOLE-IHAT have the length the MOLE layer requires of a redemption
context. -/
theorem IhatParams.draft_contextLen : IhatParams.draft.contextLen = 16 := rfl

/-- The length parameters of VOLE-ACT, in octets (VOLE-ACT, `{#parameters}`). -/
structure ActParams where
  /-- `L`: the credit length. Credits and refunds are below `2 ^ (8 * L)`. -/
  creditLen : ℕ
  /-- `nf_len`: the nullifier length. -/
  nullifierLen : ℕ
  /-- `ctx_len`: the issuance context length. -/
  contextLen : ℕ
  /-- `r_len`: the commitment opening length. -/
  openingLen : ℕ
  /-- The length of a commitment. -/
  commitmentLen : ℕ
  /-- `n`: the length of a UOV signature. -/
  signatureLen : ℕ
  /-- `m`: the length of a UOV target. -/
  targetLen : ℕ

/-- The values the VOLE-ACT draft fixes. -/
def ActParams.draft : ActParams where
  creditLen := 8
  nullifierLen := 24
  contextLen := 16
  openingLen := 16
  commitmentLen := 32
  signatureLen := 119
  targetLen := 45

/-- The commitment of VOLE-ACT (`{#commitment}`) fills one 100-octet permutation state. -/
theorem ActParams.draft_commitment_state :
    let p := ActParams.draft
    7 + (p.openingLen + (25 - p.openingLen)) + p.contextLen + p.creditLen + p.nullifierLen +
      (68 - p.nullifierLen - p.contextLen - p.creditLen) = 100 := by decide

/-- The tag of VOLE-ACT (`{#tag}`) fills one 100-octet permutation state. -/
theorem ActParams.draft_tag_state :
    let p := ActParams.draft
    7 + 25 + p.commitmentLen + p.creditLen + (36 - p.creditLen) = 100 := by decide

/-- VOLE-ACT credits are 64 bits wide, the largest `balance_width` a Moderator may publish, so
every published balance width, and the 16-bit width in particular, fits a VOLE-ACT credit. -/
theorem ActParams.draft_credit_bits : 8 * ActParams.draft.creditLen = 64 := rfl

end MoleSpec
