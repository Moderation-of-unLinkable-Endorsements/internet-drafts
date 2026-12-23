import VersoManual
import MoleSpec.Book.Architecture
import MoleSpec.Book.Games

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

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
the drafts state a security or privacy goal the book states a theorem.

:::paragraph
The book is a work in progress. It has two chapters so far:

 * {ref "architecture"}[Architecture] fixes the vocabulary: parties, messages, corruption,
   credit balances and the configuration a Moderator publishes.
 * {ref "games"}[Games] fixes how security is stated and proved: games with oracles,
   adversaries that query them, and the moves between games.

Neither chapter makes a cryptographic claim. Chapters on Endorsements, Credentials, the
moderation protocol and their composition will build on these two.
:::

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
   library for this, so an unfinished proof cannot be passed off as a result.
 * The library builds without warnings.
:::

One thing does not: nothing checks that a Lean definition says what the corresponding draft
says. That is a matter of reading the two side by side, which is why each definition cites its
section and why the definitions are kept short.

{include 0 MoleSpec.Book.Architecture}

{include 0 MoleSpec.Book.Games}
