module

public import MoleSpec.RequestBinding.Sender

/-!
# Request binding

Mechanisms that bind a MOLE spend (or Endorsement presentation) to the HTTP request carrying it,
so a receipt or presentation cannot be substituted onto a different request or sender.

* `MoleSpec.RequestBinding.Sender`: Mode 2 sender (requester) binding, where a Relying Party
  receives both a MOLE Receipt and separate evidence of who sends an HTTP request (such as HTTP
  Message Signatures, DPoP, client TLS certificates, TLS exporters, cookies, or bearer tokens).
  Covers byte-level encodings and domain separation, stateful (`Mode.keep`) and stateless
  (`Mode.commit`) binding, vouching, Moderator hiding, concrete authenticator instances, necessity
  counterexamples, and non-vacuous witnesses. Its headline theorems are listed in
  `MoleSpec.RequestBinding.Sender`.

Mode 1 MOLE-only request signing (binding requests without a separate sender authenticator) will
join this module as a sibling submodule next.
-/
