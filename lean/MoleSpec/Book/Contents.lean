import VersoManual
import MoleSpec.Book.Style
import MoleSpec.Book.Architecture
import MoleSpec.Book.Games
import MoleSpec.Book.Endorsement
import MoleSpec.Book.Credential
import MoleSpec.Book.AuthDeploy
import MoleSpec.Book.Moderation
import MoleSpec.Book.Composed
import MoleSpec.Book.RequestBinding
import MoleSpec.Book.Assumptions
import MoleSpec.Book.Attacks
import MoleSpec.Book.ReviewEndorsement
import MoleSpec.Book.ReviewCredential
import MoleSpec.Book.ReviewModeration
import MoleSpec.Book.ReviewRequestBinding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

#doc (Manual) "A Lean Specification of MOLE" =>
%%%
tag := "mole-spec"
shortTitle := "MOLE in Lean"
%%%

MOLE, Moderation of unLinkable Endorsements, lets a service limit access by clients it cannot
identify. An Anchor that knows a Client vouches for it with an Endorsement. A Moderator turns
the Endorsement into a Credential whose balance it can adjust, without learning which Anchor
vouched. The Client then spends from that Credential to reach Relying Parties. The steps are
designed so that none can be linked to another. The protocol is specified by a family of
Internet-Drafts.

This book is a specification of the same protocol in Lean 4, with proofs about it. It follows
the drafts section by section: each Lean definition names the section it transcribes, and where
the drafts state a security or privacy goal the book states a theorem. Hover over any highlighted
Lean identifier to inspect its type and documentation, or click any documented name to jump to its
definition.

Every layer of the VOLE-based MOLE stack, their three-layer composition, and both request-binding
modes—Mode 1 (MOLE-only HTTP request signing over RFC 9421) and Mode 2 (tying a spend to an
external sender authenticator)—are checked in this revision (the repository's other four
drafts—EC-IHAT, EC-ACT, HTTP transport, and `draft-jms-mole-protocols`—are outside `lean/`). The
table below maps each chapter to its primary drafts and current status:

::::scroll
:::table +header (align := left)
*
  * Chapter
  * Primary draft(s)
  * Contents
  * Status
*
  * {ref "architecture"}[Architecture]
  * `draft-jms-mole-architecture`, Moderator, VOLE-IHAT/ACT
  * Roles, messages, corruption, balances, and Moderator configuration
  * {badge "proved"}[Checked]
*
  * {ref "games"}[Games]
  * — (proof framework)
  * Oracle games, concrete advantage, game hops, and query-bounded reductions
  * {badge "proved"}[Checked]
*
  * {ref "endorsement"}[Endorsements]
  * `draft-authors-mole-anchor-protocol`, `draft-authors-mole-vole-ihat`
  * Salted, proof-free, late-binding VOLE-IHAT (cf.
    {name MoleSpec.IhatParams.draft_commitment_state}`IhatParams.draft_commitment_state`):
    `S1`, `S2`, `S3a`/`S3b`/joint, `P_GRANT`/`P_CROSS`/`P_MULTI`, `H1`, adaptive interactive
    games, discharges, and necessity
  * {badge "proved"}[Checked]
*
  * {ref "credential"}[Credentials]
  * `draft-authors-mole-vole-act`, `draft-authors-mole-moderator-protocol`
  * Salted proof-free VOLE-ACT (`U16` & binary): `H2`, `S4`, `S5`, `S6`, simultaneous bounds,
    stored-Credential authenticity, `P_CRED`, discharges, and ablations
  * {badge "proved"}[Checked]
*
  * {ref "auth-deploy"}[Authenticators and Deployments]
  * `draft-authors-mole-moderator-protocol`
  * Abstract `AuthScheme` (`ufAdv`/`eufAdv`/`collAdv`, 3-way splits), `draftEnc`/`draftEnc4` vs.
    `taggedEnc`/`asciiTaggedEnc`, proposed `presentation_binding` digest and `PresWireMsg` receipt
    encodings, MAC, `sigTagged`/`sigAsym`/`sigPerRole`, `lookup`/`lookupGen`, and single-key
    `Fin N` reductions
  * {badge "proved"}[Checked]
*
  * {ref "moderation"}[The Moderation Protocol]
  * `draft-authors-mole-moderator-protocol`
  * Multi-RP/Moderator protocol, `Fixes`, `S5`, `S7`–`S10b`, global/`(ctx, nf)` `S8`, 3-way
    splits, temporal traces, 16-bit caps, necessity, `WireCodec` (incl. opaque receipts), and the
    additive `presentation_binding` wrapper (`Moderation.PresentationBinding`)
  * {badge "proved"}[Checked]
*
  * {ref "composed"}[Three-Layer Composition]
  * All five modeled drafts
  * `jointGame`, `bindingExp`, `revGame`, `e2ePrivGame`: rate limits, `S1`–`S10b`, simultaneous
    and `revGame` HTTP bounds, VOLE discharge, unlinkability, and witnesses
  * {badge "proved"}[Checked]
*
  * {ref "request-binding"}[Request Binding]
  * RFC 9421, Anchor, VOLE-IHAT/ACT, proposed `presentation-binding`, `endorsement-binding`, and
    `sender-binding`
  * Shared `RequestBinding.Presentation` (`AppProfile`, `≥ 128`-bit blinding, ROM hiding, guessing
    attacks). Mode 1 (`RequestBinding.MoleOnly`): RFC 9421 & candidate `;body` framing, `HashCR`,
    Endorsement & Credential spend signing, opaque `presentation_binding` (`PresentationBind`),
    `actBindAdv` discharge, fast path, unlinkability, necessity, and witnesses. Mode 2
    (`RequestBinding.Sender`): fixed 32-octet encodings, reserved `"none" || 0x00` sentinel,
    mandatory-commitment `Mode.commit`, malicious-Moderator binding (`Sender.Moderator`),
    receipt-carried `presentation_binding` & `Signature-Agent`, vouching, authenticated-or-not
    hiding, instances, necessity, and witnesses
  * {badge "proved"}[Checked]
*
  * {ref "assumptions"}[Assumptions and Axiom Ledger]
  * Cross-cutting reference
  * Goal catalog, discharged vs. assumed primitives, query overhead, and axiom audit
  * {badge "proved"}[Checked]
*
  * {ref "attacks"}[Counterexamples and Sharpness]
  * Cross-cutting reference
  * Before/after gap catalog, exact `S10` boundary, and zero-hypothesis witnesses
  * {badge "proved"}[Checked]
*
  * {ref "review-endorsement"}[Endorsement Reviewer Guide]
  * Reviewer guide (`VOLE-IHAT`)
  * Reading-order games, headline theorems, and assumptions with verified `file:line` pointers
  * {badge "proved"}[Checked]
*
  * {ref "review-credential"}[Credential Reviewer Guide]
  * Reviewer guide (`VOLE-ACT`)
  * Reading-order games, headline theorems, and assumptions with verified `file:line` pointers
  * {badge "proved"}[Checked]
*
  * {ref "review-moderation"}[Moderation Reviewer Guide]
  * Reviewer guide (Moderation & Composed)
  * Reading-order games, headline theorems, and assumptions with verified `file:line` pointers
  * {badge "proved"}[Checked]
*
  * {ref "review-request-binding"}[Request Binding Reviewer Guide]
  * Reviewer guide (Mode 1 & Mode 2)
  * Reading-order games, headline theorems, and assumptions with verified `file:line` pointers
  * {badge "proved"}[Checked]
:::
::::

# What is checked
%%%
tag := "what-is-checked"
%%%

Every definition and theorem displayed in this book is read from the Lean source when the book
is built, and every example is checked by Lean. A page showing a statement that Lean does not
accept does not build.

:::paragraph
Three things stand behind a theorem stated here:

 * Lean's kernel has checked its proof.
 * The proof uses no axiom beyond the three of Lean's standard logic, {lean}`propext`,
   {lean}`Classical.choice` and {lean}`Quot.sound`. A script audits every declaration of the
   library (excluding `MoleSpec.Book.*`) for this, so an unfinished proof cannot be passed off as a
   result (see {ref "axiom-audit"}[The axiom-audit contract]).
 * The library builds without warnings.
:::

One thing does not: nothing checks that a Lean definition says what the corresponding draft
says. That is a matter of reading the two side by side, which is why each definition cites its
section, why the definitions are kept short, and why each chapter calls out where its model
diverges from the current draft text.

{include 0 MoleSpec.Book.Architecture}

{include 0 MoleSpec.Book.Games}

{include 0 MoleSpec.Book.Endorsement}

{include 0 MoleSpec.Book.Credential}

{include 0 MoleSpec.Book.AuthDeploy}

{include 0 MoleSpec.Book.Moderation}

{include 0 MoleSpec.Book.Composed}

{include 0 MoleSpec.Book.RequestBinding}

{include 0 MoleSpec.Book.Assumptions}

{include 0 MoleSpec.Book.Attacks}

{include 0 MoleSpec.Book.ReviewEndorsement}

{include 0 MoleSpec.Book.ReviewCredential}

{include 0 MoleSpec.Book.ReviewModeration}

{include 0 MoleSpec.Book.ReviewRequestBinding}
