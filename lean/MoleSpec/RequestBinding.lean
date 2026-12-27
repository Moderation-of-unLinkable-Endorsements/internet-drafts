module

public import MoleSpec.RequestBinding.Presentation
public import MoleSpec.RequestBinding.MoleOnly
public import MoleSpec.RequestBinding.Sender

/-!
# Request binding

Mechanisms that bind a MOLE spend (or Endorsement presentation) to the HTTP request carrying it,
so a receipt or presentation cannot be substituted onto a different request or sender.

* `MoleSpec.RequestBinding.Presentation`: shared opaque 32-octet `presentation_binding` application
  profiles (`AppProfile`, NUL-delimited label, `≥ 16`-octet / `≥ 128`-bit fresh blinding value,
  injective input encoding), collision-resistance composition (including tight `1×` shared-hash
  `digestCollAdv_twoStage_sameHash_le`), illustrative `rfc9421Profile`, text-form
  `rfc9421TextProfile` (over `ValidRfc9421Base`), and `platformSigProfile`
  (covering `Signature-Agent`), standard-model multi-challenge and random-oracle-model
  single-challenge Moderator hiding, and necessity counterexamples for omitted, reused, or
  RP-leaked blinding values.
* `MoleSpec.RequestBinding.MoleOnly`: Mode 1 MOLE-only HTTP request signing, where a single MOLE
  proof (an Endorsement redemption or a Credential spend) directly signs an HTTP request via its
  RFC 9421 Section 2.5 signature base — or, in `MoleOnly.PresentationBind`, via the proposed opaque
  32-octet `presentation_binding` (`DerivePresentationDigest` and
  `"MOLE-Endorsement-Presentation-v1"`) instantiated by `rfc9421Profile` — with no separate sender
  authenticator. Covers normalized requests, header-carried and candidate/prototype `;body`
  (`application/http-signed-body+cbor`) transport, `HashCR` bridges, Endorsement and
  Credential-spend request binding, cross-purpose Endorsement separation, `redemption_context`
  non-contamination, quota conservation, replay prevention, revocation, unlinkability, necessity
  counterexamples, and non-vacuous witnesses. Its headline theorems are listed in
  `MoleSpec.RequestBinding.MoleOnly`.
* `MoleSpec.RequestBinding.Sender`: Mode 2 sender (requester) binding and receipt-carried
  `presentation_binding`, where a Relying Party receives both a MOLE Receipt and separate evidence
  of who sends an HTTP request (such as HTTP Message Signatures, DPoP, client TLS certificates, TLS
  exporters, cookies, or bearer tokens). Covers fixed 32-octet byte-level encodings, the reserved
  unauthenticated `"none" || 0x00` identifier and 9-label domain separation, stateful (`Mode.keep`)
  and mandatory-commitment stateless (`Mode.commit`) binding (plus ablated `Mode.commitOmitUnauth`),
  malicious-Moderator binding (`Sender.Moderator`), vouching, authenticated-or-not Moderator hiding,
  concrete authenticator and platform-signed `Signature-Agent` instances, necessity counterexamples,
  and non-vacuous witnesses. Its headline theorems are listed in `MoleSpec.RequestBinding.Sender`.

## Headline results (`MoleSpec.RequestBinding.Presentation`)

```
-- MoleSpec.RequestBinding.Presentation: application profiles, composition, and privacy
`MoleSpec.RequestBinding.Presentation.AppProfile.blindBits_ge,
`MoleSpec.RequestBinding.Presentation.AppProfile.card_blind_ge,
`MoleSpec.RequestBinding.Presentation.AppProfile.encode_inj,
`MoleSpec.RequestBinding.Presentation.AppProfile.encode_injective,
`MoleSpec.RequestBinding.Presentation.AppProfile.encode_ne_labeled,
`MoleSpec.RequestBinding.Presentation.AppProfile.encode_ne_of_label_ne,
`MoleSpec.RequestBinding.Presentation.AppProfile.crossProfile_eq_implies_coll,
`MoleSpec.RequestBinding.Presentation.AppProfile.binding_le_keyedColl,
`MoleSpec.RequestBinding.Presentation.AppProfile.binding_le_digestCollAdv,
`MoleSpec.RequestBinding.Presentation.digestCollAdv_comp_le,
`MoleSpec.RequestBinding.Presentation.digestCollAdv_twoStage_sameHash_le,
`MoleSpec.RequestBinding.Presentation.digestCollAdv_derivePresentationDigest_eq,
`MoleSpec.RequestBinding.Presentation.digestCollAdv_deriveEndorsementPresentationDigest_eq,
`MoleSpec.RequestBinding.Presentation.digestCollAdv_appProfile_eq,
`MoleSpec.RequestBinding.Presentation.encodePlatformInput_injective,
`MoleSpec.RequestBinding.Presentation.platformInput_unprefixed_collision,
`MoleSpec.RequestBinding.Presentation.encodeSignatureBaseOctets_injective,
`MoleSpec.RequestBinding.Presentation.rfc9421ProfileLabel_ne_platformSigProfileLabel,
`MoleSpec.RequestBinding.Presentation.rfc9421Profile_ne_platformSigProfile,
`MoleSpec.RequestBinding.Presentation.encodeValidRfc9421Base_injective,
`MoleSpec.RequestBinding.Presentation.rfc9421TextProfile_ne_platformSigProfile,
`MoleSpec.RequestBinding.Presentation.presBind_hiding_eq,
`MoleSpec.RequestBinding.Presentation.presBind_hiding,
`MoleSpec.RequestBinding.Presentation.AppProfile.hiding_le,
`MoleSpec.RequestBinding.Presentation.presBind_rom_hiding_le,
`MoleSpec.RequestBinding.Presentation.presBind_rom_hiding_le_128,
`MoleSpec.RequestBinding.Presentation.rfc9421Profile_rom_hiding_le_128,
`MoleSpec.RequestBinding.Presentation.rfc9421TextProfile_rom_hiding_le_128,
`MoleSpec.RequestBinding.Presentation.isQueryBounded_unblindedGuessAttacker,
`MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_eq,
`MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_eq_one,
`MoleSpec.RequestBinding.Presentation.isQueryBounded_reusedBlindLinkAttacker,
`MoleSpec.RequestBinding.Presentation.reused_blind_presBind_link_eq,
`MoleSpec.RequestBinding.Presentation.reused_blind_presBind_link_eq_one,
`MoleSpec.RequestBinding.Presentation.isQueryBounded_colludingRpAttacker,
`MoleSpec.RequestBinding.Presentation.colluding_rp_presBind_guess_eq,
`MoleSpec.RequestBinding.Presentation.colluding_rp_presBind_guess_eq_one,
`MoleSpec.RequestBinding.Presentation.unblinded_presBind_guess_witness
```
-/
