module

public import MoleSpec.RequestBinding.MoleOnly
public import MoleSpec.RequestBinding.Sender

/-!
# Request binding

Mechanisms that bind a MOLE spend (or Endorsement presentation) to the HTTP request carrying it,
so a receipt or presentation cannot be substituted onto a different request or sender.

* `MoleSpec.RequestBinding.MoleOnly`: Mode 1 MOLE-only HTTP request signing, where a single MOLE
  proof (an Endorsement redemption or a Credential spend) directly signs an HTTP request via its
  RFC 9421 Section 2.5 signature base, with no separate sender authenticator. Covers normalized
  requests, header-carried and candidate/prototype `;body` (`application/http-signed-body+cbor`)
  transport, `HashCR` bridges, Endorsement and Credential-spend request binding, quota
  conservation, replay prevention, revocation, unlinkability, necessity counterexamples, and
  non-vacuous witnesses. Its headline theorems are listed in `MoleSpec.RequestBinding.MoleOnly`.
* `MoleSpec.RequestBinding.Sender`: Mode 2 sender (requester) binding, where a Relying Party
  receives both a MOLE Receipt and separate evidence of who sends an HTTP request (such as HTTP
  Message Signatures, DPoP, client TLS certificates, TLS exporters, cookies, or bearer tokens).
  Covers byte-level encodings and domain separation, stateful (`Mode.keep`) and stateless
  (`Mode.commit`) binding, vouching, Moderator hiding, concrete authenticator instances, necessity
  counterexamples, and non-vacuous witnesses. Its headline theorems are listed in
  `MoleSpec.RequestBinding.Sender`.
-/
