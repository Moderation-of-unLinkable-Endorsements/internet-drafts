module

public import MoleSpec.Architecture
public import MoleSpec.Auth
public import MoleSpec.Composed
public import MoleSpec.Credential
public import MoleSpec.Deploy
public import MoleSpec.Endorsement
public import MoleSpec.Games
public import MoleSpec.Moderation

/-!
# A Lean specification of MOLE

The specification and security proofs for Moderation of unLinkable Endorsements. Importing this
module imports all of them. The book that presents them is a separate library, `MoleSpecBook`.

* `MoleSpec.Architecture`: parties, messages, corruption, balances and configuration.
* `MoleSpec.Games`: games, adversaries, and the hops between games.
* `MoleSpec.Endorsement`: salted, proof-free, late-binding VOLE-IHAT security, privacy and
  necessity results.
* `MoleSpec.Auth`, `MoleSpec.Deploy`, `MoleSpec.Moderation`: authenticated values, concrete
  encodings and deployments (MAC, signature, lookup), and the moderation protocol with its
  security bounds and necessity counterexamples.
* `MoleSpec.Credential`, `MoleSpec.Composed`: entry points for the remaining layers, empty so far.
-/
