# MOLE in Lean

A specification of MOLE in [Lean 4](https://lean-lang.org), with machine-checked proofs about
it, and a book that presents both. It follows the drafts in the parent directory section by
section, except where the scheme variants noted below are ahead of the current draft text.

This is a work in progress (and has not yet received independent human cryptographic review). It
contains the shared vocabulary, the framework for security games, all three individual protocol
layers (Endorsements, Credentials, and the authenticator, deployment and moderation protocol
layers), the composed three-layer protocol, and both request-binding modes in
`MoleSpec/RequestBinding/` (shared opaque 32-octet `presentation_binding` application profiles in
`Presentation.lean`, Mode 1 MOLE-only HTTP request signing and presentation binding in `MoleOnly/`,
and Mode 2 sender binding, malicious-Moderator binding, and receipt-carried `presentation_binding`
in `Sender/`): 97 non-book modules, 20,832 audited declarations, 2,338 public theorems, and
1,675 unique registered headline theorems. The interactive Verso book renders 18 HTML pages with
2,604 unique docstring embeds and 6 script-free figures, covering the shared chapters, the three
individual layers (including their additive extensions: Credentials challenge binding and adaptive
continuing-chain unlinkability, parameterized 1 to 64 bit balances with `U32` wire amounts in
Moderation and Composed, weak-SE `com'` vs. strong-SE full-presentation spend binding, interleaved
`.honest` spend signing, and uniform 32-octet random-nonce birthday terms), the three-layer
composition chapter, the request-binding chapter, the assumption and axiom ledger (including the
extractor and simulator efficiency audit), the counterexample catalog, and four per-layer Reviewer
Guide pages with verified `file:line` pointers (plus landing, summary, find, and search pages;
1,675 of 1,675 headline theorems embedded). Each of the five core MOLE drafts in the
parent directory (`draft-jms-mole-architecture.md`,
`draft-authors-mole-anchor-protocol.md`, `draft-authors-mole-moderator-protocol.md`,
`draft-authors-mole-vole-ihat.md`, and `draft-authors-mole-vole-act.md`) includes a non-normative
`{#formal-verification-summary}` cross-reference list at the end of its Security Considerations
section linking its properties to verified headline theorems, Lean modules, and book pages.

**Scheme variants vs. current draft text:** `MoleSpec/Endorsement/` models the salted, proof-free,
late-binding variant of VOLE-IHAT, whereas `draft-authors-mole-vole-ihat.md` (and the layout check
`IhatParams.draft_commitment_state` in `Architecture.lean`) still describes the early-binding,
proof-bearing, unsalted, single-show construction, and `draft-authors-mole-anchor-protocol.md` is
late-binding, proof-bearing, and unsalted. Likewise, `MoleSpec/Credential/` models the salted,
proof-free variant of VOLE-ACT (signing `(com, salt, is_init, ctx_cred, amount)`), whereas
`draft-authors-mole-vole-act.md` still describes unsalted, proof-bearing issuance and an unsalted
two-argument `Tag()`. The proposed `sender-binding` update (fixed 32-octet `nonce`/`salt`/
`commitment`, reserved `"none" || 0x00` unauthenticated sender identifier, mandatory commitment in
`Mode.commit`, the additive `HMAC-SHA-256` sender-commitment variant alongside plain `SHA-256`,
and malicious-Moderator binding) and the proposed `presentation-binding` /
`endorsement-binding` update (opaque 32-octet `presentation_binding` in `Deploy.PresWireMsg`,
`Moderation.PresentationBinding`, `RequestBinding.Presentation`, `MoleOnly.PresentationBind`, and
`RequestBinding.Sender`) are likewise ahead of the parent directory's draft files; `Deploy.WireMsg`,
`Moderation.Msg`, and `MoleSpec.Composed` remain unchanged alongside the additive extensions.

| Path | Contents |
| --- | --- |
| `MoleSpec/Architecture.lean` | Parties, messages, corruption, balances, configuration |
| `MoleSpec/Games.lean` | Oracle games, adversaries, and hops between games |
| `MoleSpec/Endorsement/` | Salted, proof-free, late-binding VOLE-IHAT and necessity proofs |
| `MoleSpec/Credential/` | Salted, proof-free VOLE-ACT, discharges, binary case, ablations |
| `MoleSpec/Auth/` | Abstract authenticator and multi-key unforgeability split |
| `MoleSpec/Deploy/` | Encodings and MAC, signature, and lookup deployments |
| `MoleSpec/Moderation/` | Moderation protocol, security bounds, refund caps, ablations |
| `MoleSpec/Composed/` | Three-layer composed games, reductions, security, and privacy |
| `MoleSpec/RequestBinding/` | Request binding (shared `presentation_binding`, Mode 1, Mode 2) |
| `MoleSpec/Book/` | The book, written with [Verso][verso] |
| `scripts/CheckAxioms.lean` | Axiom, constant-safety, reachability, and headline audit |
| `scripts/check_draft_refs.py` | Draft anchor, headline, module-path, and book-page check |

Each layer directory has a matching entry-point module `MoleSpec/<Layer>.lean`.

## Quick start

Install [elan](https://github.com/leanprover/elan), the Lean version manager. It reads the Lean
version from `lean-toolchain` and installs it on first use. Then, from this directory:

```sh
# Download prebuilt dependencies instead of compiling them (about 9 GB on disk).
lake exe cache get
lake cache get --service=cslib-frontier --package=cslib-frontier \
  --repo=cslib-community/complexitylib --mappings-only

# Build the specification, every proof, and the book (fail on warnings or stray output).
lake build --wfail --iofail

# Check that no proof depends on an axiom beyond Lean's standard three.
lake env lean scripts/CheckAxioms.lean

# Typecheck every Lean snippet in the book and render it to _site/.
lake exe mole-spec-book

# Verify draft anchors, headline theorems, module paths, and rendered book pages.
python3 scripts/check_draft_refs.py --site _site

python3 -m http.server --directory _site 8000   # then open http://localhost:8000
```

The first `lake` command clones the dependencies, which takes a few minutes. The first build of
the book compiles Verso, which takes a few more. Later builds are incremental.

The second download is optional. If it fails, use `--service=cslib-frontier-mirror`, or skip it
and Lake compiles what it needs from source.

## What the checks establish

`lake build --wfail --iofail` builds the specification, the proofs and the book, and fails on any
error, warning, or stray info output (such as `#check` or `#print`). A proof left unfinished with
`sorry` is a warning, so it fails the build.

`scripts/CheckAxioms.lean` then inspects every declaration of the library and fails if one
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. This catches
`sorry`, axioms declared by the library, and `native_decide`, including behind private helper
lemmas. It also checks that every non-book `.lean` file under `MoleSpec/` is imported by
`MoleSpec.lean`, rejects `opaque`, `axiom`, `partial`, `@[extern]`, and user-written `unsafe` or
`@[implemented_by]` constants (allowing only Lean-generated `*.ctorIdx` / `*.ctorIdx._impl` on
safe inductive types and `*._unsafe_rec` on safe recursive definitions), and verifies that the
registered headline theorems exist without duplicates.

`lake exe mole-spec-book` reads each definition and theorem it displays from the compiled
library, and checks each example, so the book cannot show a statement that Lean has not
accepted.

`scripts/check_draft_refs.py` (run from the repository root as
`python3 lean/scripts/check_draft_refs.py --site lean/_site`) verifies that every `{#anchor}` cited
in the Lean sources and `lean/README.md` exists as an explicit anchor in the five core drafts, that
`SectionRef` literals (anonymous constructors, `SectionRef.mk`, and struct literals, including
multiline and `Draft.`-qualified forms) resolve in their target core draft, and that each core
draft's `{#formal-verification-summary}` subsection (including its heading) contains no uppercase
BCP 14 keywords. It checks every entry's `MoleSpec.*` theorems against `CheckAxioms.lean`
`headlineTheorems`, every prose `MoleSpec.*` theorem against declared non-private theorems in
`lean/MoleSpec/`, every cited `lean/` path and `.html` book page (plus any `#fragment` ID, rejecting
prefix typos, bad extensions, and `..` traversal), and per-entry `(theorem, module, book page)`
pairing. When `--site` is omitted, valid book pages and anchors are derived from
`MoleSpec/Book/Contents.lean` and the included `#doc (Manual)` chapters. It also parses every
`file:line` pointer across the four Verso Reviewer Guide pages (`MoleSpec/Book/Review*.lean`) and
verifies that each target file exists under `lean/`, each line number is in range, and each named
declaration starts on that exact line.

None of this checks that a Lean definition says what the corresponding draft says. That is
checked by reading: each definition names the draft section it transcribes.

In continuous integration, `.github/workflows/lean.yml` runs the same four commands and uploads the
rendered book as the `mole-spec-book` artifact whenever `lean/**` or `.github/workflows/lean.yml`
changes. A separate lightweight workflow, `.github/workflows/lean-refs.yml`, runs
`python3 lean/scripts/check_draft_refs.py` (without `--site`) whenever `draft-*.md`,
`lean/README.md`, `lean/MoleSpec.lean`, `lean/MoleSpec/**`, `lean/scripts/CheckAxioms.lean`,
`lean/scripts/check_draft_refs.py`, or `.github/workflows/lean-refs.yml` changes, so draft-only
pull requests and pushes to `main` are checked without rebuilding Lean.

## Dependencies

All versions are pinned, in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

| Dependency | Version | Used for |
| --- | --- | --- |
| Lean | 4.37.0 | |
| [cslib-frontier][cslib] | `061333a4d0af` | Probabilistic programs, oracles, games, advantage |
| [Mathlib][mathlib] | as pinned by cslib | Mathematics |
| [Verso][verso] | `v4.37.0` | The book |

[cslib]: https://github.com/cslib-community/cslib-frontier
[mathlib]: https://github.com/leanprover-community/mathlib4
[verso]: https://github.com/leanprover/verso

The revision of cslib-frontier is the last one on its main branch that uses Lean 4.37.0. To
move to a newer one, change `lean-toolchain` to the Lean version it uses, set `rev` for
`cslib-frontier` and the matching release tag for `verso` in `lakefile.toml`, run `lake update`,
and download the prebuilt dependencies again.

## Conventions

Files of the specification are Lean modules: they begin with `module`, import dependencies needed
in their interface with `public import` (plain `import` is allowed for proof-only dependencies
such as tactics), and put their contents in `@[expose] public section`. Files of the book and
scripts are ordinary Lean files.

Every definition and theorem has a documentation comment, since the book displays them. A
definition that transcribes a draft names the section by its anchor, as in `{#spend-context}`.

Statements are concrete: they bound probabilities by explicit expressions and count oracle
queries, and do not refer to a machine model or to running time.
