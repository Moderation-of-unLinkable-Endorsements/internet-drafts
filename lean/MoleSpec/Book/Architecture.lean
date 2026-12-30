import VersoManual
import MoleSpec.Architecture

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

open MoleSpec

#doc (Manual) "Architecture" =>
%%%
tag := "architecture"
%%%

This chapter fixes the vocabulary the rest of the specification uses: who the parties are,
which messages they exchange, what an adversary may corrupt, how a credit balance evolves, and
what a Moderator publishes about itself. Nothing here is cryptographic. Schemes and security
statements come later and take these types as parameters.

The definitions transcribe the drafts. Each one names the section it comes from by that
section's anchor, so `{#privacy-properties}` in the architecture draft is the section whose
address ends in `#privacy-properties`.

# The drafts
%%%
tag := "drafts"
%%%

{docstring MoleSpec.Draft}

{docstring MoleSpec.SectionRef}

# Roles and parties
%%%
tag := "roles"
%%%

The architecture draft defines three roles. The Moderator Protocol adds a fourth, the Relying
Party, which hosts the protected resource and asks the Client to spend.

{docstring MoleSpec.Role}

A deployment has many parties in each role: many Clients, several Anchors, and Moderators and
Relying Parties that choose independently whom to trust.

{docstring MoleSpec.Party}

# Flows and messages
%%%
tag := "messages"
%%%

{docstring MoleSpec.Flow}

The messages are listed once, with the role that sends each and the role that receives it.

{docstring MoleSpec.Message}

{docstring MoleSpec.Message.sender}

{docstring MoleSpec.Message.receiver}

Listing the messages makes a structural property of MOLE a theorem rather than a remark. Every
message has the Client at one end:

{docstring MoleSpec.Message.client_is_endpoint}

So an Anchor never talks to a Moderator, and what a Relying Party and its Moderator
authenticate to each other is carried by the Client. The drafts leave those two free to share
keys or coordinate in other ways outside the protocol. An Anchor is confined further:

{docstring MoleSpec.Message.flow_eq_endorsement_of_anchor}

These are statements about a finite table, and Lean can also check them by enumeration:

```lean
example :
    Message.spendChallenge.sender = Role.relyingParty :=
  rfl

example : ∀ m : Message,
    m.sender = .client ∨ m.receiver = .client := by
  decide

example : ∀ m : Message,
    m.sender ≠ .anchor ∨ m.receiver ≠ .moderator := by
  decide
```

# Goals
%%%
tag := "goals"
%%%

The architecture draft states three privacy goals for Clients and two security goals for
Moderators. Later chapters formalize them as concrete theorems labeled `S1`–`S10b`, `H1`–`H2`, and
`P_GRANT` / `P_CROSS` / `P_MULTI` / `P_CRED` (rather than reusing these constructor names).

{docstring MoleSpec.PrivacyGoal}

{docstring MoleSpec.SecurityGoal}

# Corruption
%%%
tag := "corruption"
%%%

The two kinds of goal face different adversaries. Privacy must hold against Anchors and
Moderators that collude, so in a privacy game the adversary plays all of them. Security is
promised to a Moderator whose trusted Anchors are honest, so in a security game the adversary
plays every Client and may take over other parties as the game proceeds.

{docstring MoleSpec.CorruptQuery}

{docstring MoleSpec.Corruption}

{docstring MoleSpec.Corruption.corrupt}

A corrupted party stays corrupted, which is what lets a game decide at the end whether the
parties a theorem depends on were honest throughout:

{docstring MoleSpec.Corruption.le_corrupt}

{docstring MoleSpec.Corruption.AnchorsHonest}

# Credit balances
%%%
tag := "balances"
%%%

A Credential carries a balance. A presentation spends from it, and the Moderator may refund
part of the spend or add to it.

{docstring MoleSpec.Balance}

{docstring MoleSpec.Balance.update}

The update is partial, and the two ways it can fail are the two checks a Credential scheme has
to enforce: the balance covers the spend, and the result fits the width.

{docstring MoleSpec.Balance.update_eq_some_iff}

{docstring MoleSpec.Balance.val_add_of_update_eq_some}

With 16-bit balances:

```lean
example : (100 : U16).update 2 1 = some 99 := by decide

example : (5 : U16).update 6 0 = none := by decide

example : (65535 : U16).update 0 1 = none := by decide
```

## Good standing as a balance
%%%
tag := "standing"
%%%

A Moderator that only wants to tell Clients in good standing from blocked ones needs two
states, not sixty-five thousand.

{docstring MoleSpec.Standing}

{docstring MoleSpec.Standing.toBalance}

{docstring MoleSpec.Standing.update}

This is not a second protocol. It is the 16-bit Credential used with balances zero and one:

{docstring MoleSpec.Standing.map_toBalance_update}

So a statement proved for all 16-bit balances applies to the two-valued Credential. In
particular, a blocked Client cannot present again with spend `1`, whatever refund it is offered
(and {name}`Balance.update_eq_none_of_val_eq_zero` covers any positive spend `s > 0`):

{docstring MoleSpec.Standing.update_toBalance_blocked}

# Moderator configuration
%%%
tag := "configuration"
%%%

A Moderator publishes the Endorsement policies it accepts and the keys it issues Credentials
under. Clients must obtain the same configuration as each other, and must reject one that is
not well formed.

{docstring MoleSpec.EndorsementPolicy}

{docstring MoleSpec.EndorsementPolicy.anchorSet}

{docstring MoleSpec.EndorsementPolicy.WellFormed}

{docstring MoleSpec.CredentialKey}

{docstring MoleSpec.CredentialKey.WellFormed}

{docstring MoleSpec.ModeratorConfig}

{docstring MoleSpec.ModeratorConfig.WellFormed}

The credential key of the example configuration in the Moderator Protocol has a 16-bit balance
and gives each new Credential 100 credits. It is well formed:

```lean
private def exampleKey : CredentialKey String String where
  credentialType := 1
  ciphersuite := "P256-SHA256"
  publicKey := "AjRx..."
  credentialContext := "bW9kZXJhdG9yLXYx"
  balanceWidth := 16
  initialBalance := 100
  issuance := true

example : exampleKey.WellFormed :=
  ⟨by decide, by decide, by decide⟩
```

# Lengths in the concrete schemes
%%%
tag := "lengths"
%%%

The post-quantum schemes fix the lengths of nullifiers, contexts and openings so that each
commitment is one call to a 100-octet permutation. The values are recorded here, and the
arithmetic of the layouts is checked.

{docstring MoleSpec.IhatParams}

{docstring MoleSpec.IhatParams.draft}

{docstring MoleSpec.IhatParams.draft_commitment_state}

{docstring MoleSpec.ActParams}

{docstring MoleSpec.ActParams.draft}

{docstring MoleSpec.ActParams.draft_commitment_state}

{docstring MoleSpec.ActParams.draft_tag_state}

Across both request-binding modes, the proposed `presentation-binding` extension also introduces a
shared 32-octet opaque {name}`PresentationBinding` (distinct in role from the 32-octet
{name}`ChallengeDigest` computed from it, with {name}`PresentationBinding.zero` for unpopulated or
ablated defaults):

{docstring MoleSpec.ChallengeDigest}

{docstring MoleSpec.PresentationBinding}

{docstring MoleSpec.PresentationBinding.zero}
