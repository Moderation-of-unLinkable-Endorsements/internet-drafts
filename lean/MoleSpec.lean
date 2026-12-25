module

public import MoleSpec.Architecture
public import MoleSpec.Auth
public import MoleSpec.Composed
public import MoleSpec.Credential
public import MoleSpec.Deploy
public import MoleSpec.Endorsement
public import MoleSpec.Games
public import MoleSpec.Moderation
public import MoleSpec.RequestBinding

/-!
# A Lean specification of MOLE

The specification and security proofs for Moderation of unLinkable Endorsements. Importing this
module imports all of them. The book that presents them is a separate library, `MoleSpecBook`.

* `MoleSpec.Architecture`: parties, messages, corruption, balances and configuration.
* `MoleSpec.Games`: games, adversaries, and the hops between games.
* `MoleSpec.Endorsement`: salted, proof-free, late-binding VOLE-IHAT security, privacy, adaptive
  interactive games, and necessity results.
* `MoleSpec.Credential`: abstract and salted, proof-free VOLE-ACT credentials (including 16-bit
  balances, the binary specialization, and simultaneous multi-Moderator/all-context bounds),
  primitive discharges, stored-credential authenticity, selective failure, key-check separation,
  and binding ablation counterexamples.
* `MoleSpec.Auth`, `MoleSpec.Deploy`, `MoleSpec.Moderation`: authenticated values (including
  tag-collision advantage and three-way forgery splits), concrete encodings and deployments (MAC,
  signature, per-role signature, lookup, parameterized `lookupGen`, and proposed
  `presentation_binding` digest and `PresWireMsg` receipt encodings), and the moderation protocol
  with its security bounds, temporal trace wrapper, opaque-receipt bridge, additive
  `presentation_binding` wrapper, and necessity counterexamples.
* `MoleSpec.Composed`: the composed three-layer protocol joining Endorsements, 16-bit Credentials
  and Moderation, with explicit single-layer reductions, end-to-end security (including
  simultaneous, split, and `revGame` companion bounds) and unlinkability bounds, and consistency
  witnesses.
* `MoleSpec.RequestBinding`: request binding for MOLE, covering shared opaque 32-octet
  `presentation_binding` application profiles and Moderator privacy
  (`MoleSpec.RequestBinding.Presentation`), Mode 1 MOLE-only HTTP request signing and opaque
  presentation binding for Endorsements and Credential spends (`MoleSpec.RequestBinding.MoleOnly`),
  and Mode 2 sender (requester) binding, malicious-Moderator binding, and receipt-carried
  `presentation_binding` with a separate sender authenticator (`MoleSpec.RequestBinding.Sender`).
-/
