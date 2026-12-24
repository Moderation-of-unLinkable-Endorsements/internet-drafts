module

public import MoleSpec.Architecture
public import MoleSpec.Games
import Mathlib.Tactic.DeriveFintype

/-!
# Authenticators

A Relying Party and a Moderator never exchange a message: everything one of them tells the other
travels through the Client (`MoleSpec.Message.client_is_endpoint`). The Moderator Protocol
therefore has three values that one of the two produces, the Client carries, and the other
checks: the spend context, the receipt and the refund context. The draft leaves their
construction to the deployment and names three options: a MAC under a shared key, a digital
signature, and an identifier that the checking party looks up out of band.

This module gives the interface that covers all three. An authenticator has keys, one for each
*key index*, a randomized procedure that issues a tag for a value, and a randomized procedure
that verifies a value against a tag. Both procedures may read the record of everything issued so
far, which is what an out-of-band lookup does and what a MAC or a signature ignores.

A key index stands for one pairing of a Moderator with its Relying Parties. When every Relying
Party has its own index the keys are per Relying Party; when several share an index they share a
key, as Relying Parties on one platform may. The protocol modules take the assignment of indices
to Relying Parties as a parameter.

## Main definitions

* `MoleSpec.AuthRole`: the three roles a value can play.
* `MoleSpec.Issued`: the record of one issued value.
* `MoleSpec.AuthScheme`: an authenticator.
* `MoleSpec.AuthScheme.Complete`: every tag the authenticator issues verifies.
* `MoleSpec.AuthScheme.Deterministic`: issuing for the same index and value always yields the same
  tag.
-/

@[expose] public section

namespace MoleSpec

open Cslib

/-- The three roles in which a Relying Party and a Moderator authenticate a value to each
other. -/
inductive AuthRole where
  /-- A spend context: the Relying Party authenticates the parameters of a spend challenge to the
  Moderator (Moderator Protocol, `{#spend-context}`). -/
  | spendContext
  /-- A receipt: the Moderator tells the Relying Party that a presentation answered a spend
  challenge (`{#receipts}`). -/
  | receipt
  /-- A refund context: the Relying Party tells the Moderator the refund for a receipt
  (`{#refund-context}`). -/
  | refundContext
  deriving DecidableEq, Repr, Fintype

/-- Where the Moderator Protocol describes the values of a role. -/
def AuthRole.ref : AuthRole → SectionRef
  | .spendContext => ⟨.moderatorProtocol, "spend-context"⟩
  | .receipt => ⟨.moderatorProtocol, "receipts"⟩
  | .refundContext => ⟨.moderatorProtocol, "refund-context"⟩

/-- The party that issues the values of a role. The other of the two verifies them. -/
def AuthRole.issuer : AuthRole → Role
  | .spendContext => .relyingParty
  | .receipt => .moderator
  | .refundContext => .relyingParty

/-- The record of one issued value: the key index it was issued under, the value, and the tag
that was returned for it. -/
structure Issued (I V T : Type) where
  /-- The key index the value was issued under. -/
  key : I
  /-- The value. -/
  value : V
  /-- The tag issued for the value. -/
  tag : T
  deriving DecidableEq

namespace Issued

variable {I V W T : Type}

/-- Re-encode the value of a record. -/
def map (f : V → W) (x : Issued I V T) : Issued I W T := ⟨x.key, f x.value, x.tag⟩

/-- Re-encoding preserves the key index of a record. -/
@[simp] theorem map_key (f : V → W) (x : Issued I V T) : (x.map f).key = x.key := rfl

/-- Re-encoding applies `f` to the value of a record. -/
@[simp] theorem map_value (f : V → W) (x : Issued I V T) : (x.map f).value = f x.value := rfl

/-- Re-encoding preserves the tag of a record. -/
@[simp] theorem map_tag (f : V → W) (x : Issued I V T) : (x.map f).tag = x.tag := rfl

/-- Re-encoding with an injective function loses nothing. -/
theorem map_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (map (I := I) (T := T) f) := by
  rintro ⟨i, v, t⟩ ⟨j, w, u⟩ h
  simp only [map, mk.injEq] at h
  obtain ⟨rfl, hv, rfl⟩ := h
  rw [hf hv]

end Issued

/-- An authenticator for values of type `V`, with key indices `I`, keys `K`, public parameters
`P` and tags `T`.

`issue` and `verify` are run by the two parties that share the key of an index. Each may flip
coins and may read the records issued so far under every index, oldest first. A MAC and a
signature scheme ignore the records. An out-of-band lookup uses nothing else: there the tag is
an identifier, and verifying it means finding the record. -/
structure AuthScheme (I K P V T : Type) where
  /-- Sample the public parameters, which an adversary sees, and the key of every index. -/
  keyGen : ProbComp (P × (I → K))
  /-- Issue a tag for a value under the key of an index. -/
  issue : K → List (Issued I V T) → I → V → ProbComp T
  /-- Decide whether a tag is valid for a value under the key of an index. -/
  verify : K → List (Issued I V T) → I → V → T → ProbComp Bool

namespace AuthScheme

variable {I K P V T : Type}

/-- An authenticator is complete when, for keys that `keyGen` can produce, a tag it issued for
a value is accepted for that value under the same key index, at any later time: whatever else
has been recorded since. -/
structure Complete (S : AuthScheme I K P V T) : Prop where
  /-- A tag that `issue` can return verifies whenever its record is among the issued ones. -/
  verify_of_issue : ∀ pk ∈ (ProbComp.eval S.keyGen).support,
    ∀ (log : List (Issued I V T)) (i : I) (v : V),
    ∀ t ∈ (ProbComp.eval (S.issue (pk.2 i) log i v)).support,
    ∀ log' : List (Issued I V T), ⟨i, v, t⟩ ∈ log' →
    ∀ ok ∈ (ProbComp.eval (S.verify (pk.2 i) log' i v t)).support, ok = true

/-- An authenticator issues deterministically (independently of the log and of internal coins)
when, for every key assignment `keyGen` can produce, two calls to `issue` on the same index and
value always return the same tag. Deterministic MACs (such as HMAC) satisfy this; randomized
signatures and counter-based lookups do not. -/
def Deterministic (S : AuthScheme I K P V T) : Prop :=
  ∀ pk ∈ (ProbComp.eval S.keyGen).support,
    ∀ (log₁ log₂ : List (Issued I V T)) (i : I) (v : V),
    ∀ t₁ ∈ (ProbComp.eval (S.issue (pk.2 i) log₁ i v)).support,
    ∀ t₂ ∈ (ProbComp.eval (S.issue (pk.2 i) log₂ i v)).support, t₁ = t₂

end AuthScheme

end MoleSpec
