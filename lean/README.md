# MOLE in Lean

A specification of MOLE in [Lean 4](https://lean-lang.org), with machine-checked proofs about
it, and a book that presents both. It follows the drafts in the parent directory section by
section.

This is a work in progress. So far it contains the shared vocabulary, the framework for security
games, and all three individual protocol layers: Endorsements, Credentials, and the
authenticator, deployment and moderation protocol layers. The composed three-layer protocol and
the matching book chapters are still to come.

| Path | Contents |
| --- | --- |
| `MoleSpec/Architecture.lean` | Parties, messages, corruption, credit balances, Moderator configuration |
| `MoleSpec/Games.lean` | Games with oracles, adversaries, and the hops between games |
| `MoleSpec/Endorsement.lean`, `Endorsement/` | Endorsement (VOLE-IHAT) security, batch privacy, key secrecy and necessity results |
| `MoleSpec/Credential.lean`, `Credential/` | Credential (VOLE-ACT) conservation, revocation, binary specialization, privacy, discharges and ablations |
| `MoleSpec/Auth.lean`, `Auth/` | Abstract authenticated-value scheme and multi-key unforgeability split |
| `MoleSpec/Deploy.lean`, `Deploy/` | Encodings (`draftEnc`, `taggedEnc`) and MAC, signature and lookup deployments |
| `MoleSpec/Moderation.lean`, `Moderation/` | Moderation protocol, security bounds, 16-bit refund caps and necessity counterexamples |
| `MoleSpec/Composed.lean` | Entry point for the composed three-layer protocol, empty so far |
| `MoleSpec/Book/` | The book, written with [Verso](https://github.com/leanprover/verso) |
| `scripts/CheckAxioms.lean` | Audit of the axioms every declaration depends on |

## Quick start

Install [elan](https://github.com/leanprover/elan), the Lean version manager. It reads the Lean
version from `lean-toolchain` and installs it on first use. Then, from this directory:

```sh
# Download prebuilt dependencies instead of compiling them (about 9 GB on disk).
lake exe cache get
lake cache get --service=cslib-frontier --package=cslib-frontier \
  --repo=cslib-community/complexitylib --mappings-only

# Check the specification and every proof.
lake build MoleSpec

# Check that no proof depends on an axiom beyond Lean's standard three.
lake env lean scripts/CheckAxioms.lean

# Typecheck every Lean snippet in the book and render it to _site/.
lake exe mole-spec-book
python3 -m http.server --directory _site 8000   # then open http://localhost:8000
```

The first `lake` command clones the dependencies, which takes a few minutes. The first build of
the book compiles Verso, which takes a few more. Later builds are incremental.

The second download is optional. If it fails, use `--service=cslib-frontier-mirror`, or skip it
and Lake compiles what it needs from source.

## What the checks establish

`lake build --wfail` builds the specification, the proofs and the book, and fails on any error
or warning. A proof left unfinished with `sorry` is a warning, so it fails the build.

`scripts/CheckAxioms.lean` then inspects every declaration of the library and fails if one
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. This catches
`sorry`, axioms declared by the library, and `native_decide`, including behind private helper
lemmas. It also checks that the theorems the book points to still exist under their names.

`lake exe mole-spec-book` reads each definition and theorem it displays from the compiled
library, and checks each example, so the book cannot show a statement that Lean has not
accepted.

None of this checks that a Lean definition says what the corresponding draft says. That is
checked by reading: each definition names the draft section it transcribes.

Continuous integration runs the same three commands and uploads the rendered book as the
`mole-spec-book` artifact of each run.

## Dependencies

All versions are pinned, in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

| Dependency | Version | Used for |
| --- | --- | --- |
| Lean | 4.37.0 | |
| [cslib-frontier](https://github.com/cslib-community/cslib-frontier) | `061333a4d0af` | Probabilistic programs with oracles, games, advantage |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | as pinned by cslib | Mathematics |
| [Verso](https://github.com/leanprover/verso) | `v4.37.0` | The book |

The revision of cslib-frontier is the last one on its main branch that uses Lean 4.37.0. To
move to a newer one, change `lean-toolchain` to the Lean version it uses, set `rev` for
`cslib-frontier` and the matching release tag for `verso` in `lakefile.toml`, run `lake update`,
and download the prebuilt dependencies again.

## Conventions

Files of the specification are Lean modules: they begin with `module`, import with
`public import`, and put their contents in `@[expose] public section`. Files of the book and
scripts are ordinary Lean files.

Every definition and theorem has a documentation comment, since the book displays them. A
definition that transcribes a draft names the section by its anchor, as in `{#spend-context}`.

Statements are concrete: they bound probabilities by explicit expressions and count oracle
queries, and do not refer to a machine model or to running time.
