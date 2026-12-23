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
* `MoleSpec.Endorsement`, `MoleSpec.Credential`, `MoleSpec.Auth`, `MoleSpec.Deploy`,
  `MoleSpec.Moderation`, `MoleSpec.Composed`: the layers of the protocol, each importing the
  modules of its directory. They are empty so far.
-/
