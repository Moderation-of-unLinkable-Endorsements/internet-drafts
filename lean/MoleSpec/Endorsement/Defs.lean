module

public import MoleSpec.Architecture
public import MoleSpec.Games
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Probability.PMF.Bool

/-!
# Endorsement interfaces

The variant specified here combines the late binding of the Anchor Protocol (`{#vole-ihat}`,
`{#presentation-creation}`) with the salted signature option discussed in VOLE-IHAT `{#security}`.
It uses a tagged commitment and **no issuance proof**. By contrast, the VOLE-IHAT draft itself
(see `MoleSpec.IhatParams.draft_commitment_state`, `{#commitment}`) is early-binding,
proof-bearing, and unsalted, and the Anchor Protocol's `{#vole-ihat-request}` carries a
proof-bearing `blinded_request` while `{#vole-ihat-response}` verifies that proof and returns an
unsalted response. Here the randomized signature on `tag(c, ctx_iss)` packages the Anchor salt
with the signature body, and only the commitment and issuance context are needed before redemption.

## Modeling scope

* **Plain-model extraction and zero knowledge.** `Extractor` is a deterministic, stateless,
  straight-line function with no common reference string, trapdoor, or random-oracle access, and
  no running-time bound. Fiat-Shamir VOLEitH has no plain-model stateless straight-line extractor;
  bridging it to the interfaces here requires a separate random-oracle-observing (or rewinding)
  and programmable-random-oracle analysis, which is not formalized here. Likewise, because
  reductions count oracle queries rather than running time, instantiating `Extractor` with an
  unbounded (for example `Classical.choice`) function makes downstream computational reductions
  that call it vacuous.
* **Distributional equations.** `IhatScheme.saltUniform`, `IhatScheme.sign_eq`, and
  `IhatPrivScheme.uniformKeys` are stated as `ProbComp.eval` equalities so concrete samplers (such
  as byte-wise uniform sampling) can instantiate them without syntactic equality of programs.
* **Descriptive salt fields.** The salt-packaging fields of `IhatScheme` are used by
  `IhatScheme.issueResp` and the signature-malleability ablation in `Necessity`. Every positive
  security and privacy theorem treats `cfg.mint.sig` as a single salted signature scheme.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent

/-- A commit-and-prove scheme with proof-free issuance and salted Anchor signatures. The
signature scheme's message is the *unsalted* tag. Its randomized signing algorithm, not the
Client, samples the salt, and the signature verifier receives the salt in the response. The nine
salt-packaging fields (`Salt` through `verify_eq`) are descriptive: they are used by
`IhatScheme.issueResp` and the salt-malleability ablation, while positive security and privacy
theorems treat `cfg.mint.sig` as a whole. -/
structure IhatScheme (C : IhatCarriers) [DecidableEq C.PK] where
  /-- Underlying generic commit-and-prove IHAT configuration. -/
  cfg : IhatConfig C
  /-- Issuance operates in proof-free tagged mode (`proofFreeIssue = true`). -/
  proofFree : cfg.proofFreeIssue = true
  /-- Issuance proofs carry at most one value (typically `Unit`), so `req.proof` produced by
  `S.scheme.issueReq` cannot leak `(nfKey, r)` to a malicious Anchor. -/
  emptyProof : Subsingleton C.IssueProof
  /-- The Anchor accepts every issuance proof, so issuance requests need no proof of opening. -/
  acceptIssue : ∀ stmt pf, cfg.mint.issueProof.verify stmt pf = true
  /-- Carrier type for the per-signature salt sampled by the Anchor. -/
  Salt : Type
  /-- Carrier type for the signature body accompanying the salt. -/
  Body : Type
  /-- Bijection packing a `(salt, body)` pair into a wire signature `C.Sig`. -/
  pack : Salt × Body ≃ C.Sig
  /-- Sampler for the Anchor's per-signature salt. -/
  saltGen : ProbComp Salt
  /-- A fresh uniform draw, in distribution, from a nontrivial finite salt space on each
  signature. -/
  saltUniform : ∃ (fin : Fintype Salt) (ne : Nonempty Salt),
    1 < @Fintype.card Salt fin ∧ saltGen.eval = (@ProbComp.uniform Salt fin ne).eval
  /-- Signing procedure producing the signature body for a given target and sampled salt. -/
  signBody : C.SK → C.Target → Salt → ProbComp Body
  /-- Verification predicate on the unpacked target, salt, and signature body. -/
  verifyBody : C.PK → C.Target → Salt → Body → Bool
  /-- Signing has the same distribution as sampling a fresh salt, signing the body, and packing
  the pair. -/
  sign_eq : ∀ sk t, (cfg.mint.sig.sign sk t).eval = (do
    let salt ← saltGen
    return pack (salt, ← signBody sk t salt)).eval
  /-- Signature verification matches `verifyBody` on every packed `(salt, body)` pair. -/
  verify_eq : ∀ pk t salt body,
    cfg.mint.sig.verify pk t (pack (salt, body)) = verifyBody pk t salt body

/-- Privacy uses independent uniform per-Endorsement keys, not the Anchor signing key.
The dummy message is used only after simulating proofs. -/
structure IhatPrivScheme (C : IhatCarriers) [DecidableEq C.PK] [Fintype C.NfKey]
    [Nonempty C.NfKey] extends IhatScheme C where
  /-- Each per-Endorsement nullifier key is distributed uniformly over `C.NfKey`. -/
  uniformKeys : cfg.nfKeyGen.eval = (ProbComp.uniform C.NfKey).eval
  /-- Fixed dummy commitment message substituted for real `(nfKey, ctxIss)` pairs in hiding
  hops. -/
  dummy : IhatComMsg C.NfKey C.Context

variable {C : IhatCarriers} {M R : Type}

/-- The Moderator Protocol's two domain-separated hashes ("Issuance"). `M` represents canonical
origins; `R` represents the exact length-delimited Credential `IssuanceRequest` bytes, not parsed
JSON. `red` includes truncation. Neither function is assumed injective. -/
structure Binding (C : IhatCarriers) (M R : Type) where
  /-- Truncated redemption-context derivation mapping a canonical Moderator origin to `ctx_red`. -/
  red : M → C.Context
  /-- Challenge-digest derivation binding `ctx_red` and exact `IssuanceRequest` bytes. -/
  digest : C.Context → R → C.Challenge

/-- The public context and challenge checked together in `{#presentation-verification}`. -/
def Binding.bind (H : Binding C M R) (x : M × R) : C.Context × C.Challenge :=
  (H.red x.1, H.digest (H.red x.1) x.2)

/-- The ordered policy and late-bound inputs supplied to `FinalizeRedeem` (`{#redemption}`). -/
def Binding.params (H : Binding C M R) (p : EndorsementPolicy C.PK C.Context) (x : M × R) :
    IHAT.RedeemParams (ihatTypes C) :=
  ⟨p.anchorSet, p.issuanceContext, H.red x.1, (H.bind x).2, p.presentationLimit⟩

/-- The 16-bit show-index PRF domain. Policy validation imposes the tighter `index < L ≤ 65535`,
leaving index `65535` outside every valid presentation (used by `Schedule.reserve`). -/
abbrev Domain (C : IhatCarriers) := C.Context × Fin 65536

/-- The public proof statement, including the challenge, limit, and ordered Anchor Set. -/
abbrev Statement (C : IhatCarriers) := IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier

/-- The privately selected Anchor, key, commitment opening, show index and salted signature. -/
abbrev Witness (C : IhatCarriers) := IhatRedeemWit C.NfKey C.Opening C.Sig

/-- A deterministic, stateless, plain-model straight-line extractor, supplied explicitly to the
extraction experiments. It carries no common reference string, trapdoor, random-oracle transcript,
or running-time bound. Fiat-Shamir VOLEitH has no such plain-model extractor and requires a
separate random-oracle-observing or rewinding bridge; instantiating this type with an unbounded
extractor (such as `Classical.choice`) makes computational reductions invoking it vacuous. -/
abbrev Extractor (C : IhatCarriers) := Statement C → C.RedeemProof → Option (Witness C)

/-- Issuance oracle with `N` honest Anchors. Successful grants alone enter the budget. -/
abbrev Issue (C : IhatCarriers) (N : ℕ) := IHAT.OmufSpec (ihatTypes C) N

/-- A batch of redemption attempts for one Moderator, in reverse chronological order. The
Moderator recomputes the digest from each original request, not from a Client-chosen digest. -/
abbrev Attempts (C : IhatCarriers) (R : Type) := List (R × (ihatTypes C).RedeemRequest)

/-- Adaptive proof-free issuance followed by public local redemption attempts. -/
abbrev GrantAdversary (C : IhatCarriers) (N : ℕ) (R : Type) :=
  (Fin N → C.PK) → ProbOracleComp (Issue C N) (Attempts C R)

/-- A well-formed policy has a valid (non-empty, duplicate-free) IHAT Anchor Set. -/
theorem _root_.MoleSpec.EndorsementPolicy.WellFormed.validAnchorSet {PK Ctx : Type}
    [DecidableEq PK] {p : EndorsementPolicy PK Ctx} (h : p.WellFormed) :
    IHAT.validAnchorSet p.anchorSet = true := by
  have hn := List.ne_nil_of_length_pos h.length_anchorSet_pos
  simp [IHAT.validAnchorSet, h.nodup_anchorSet, hn]

/-- Computable decision procedure for `EndorsementPolicy.WellFormed` when Anchor public keys have
decidable equality. -/
scoped instance decidablePolicyWellFormed {PK Ctx : Type} [DecidableEq PK]
    (p : EndorsementPolicy PK Ctx) : Decidable p.WellFormed :=
  decidable_of_iff
    (1 ≤ p.presentationLimit ∧ p.presentationLimit ≤ 65535 ∧
      0 < p.anchors.length ∧ p.anchorSet.Nodup)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, List.ne_nil_of_length_pos h3, h4⟩,
     fun h => ⟨h.one_le_presentationLimit, h.presentationLimit_le,
       List.length_pos_of_ne_nil h.anchors_ne_nil, h.nodup_anchorSet⟩⟩

variable [DecidableEq C.PK]

/-- The per-token finite PRF obtained by restricting `deriveNf` to `Domain C`. -/
def deriveAt (S : IhatScheme C) (k : C.NfKey) (x : Domain C) : C.Nullifier :=
  S.cfg.deriveNf k x.1 x.2.val

/-- All six IHAT operations, with the public library's key generation and grant ledger. -/
abbrev IhatScheme.scheme (S : IhatScheme C) := commitProveIHAT S.cfg

/-- Any issuance context witnesses that `C.IssueProof` is nonempty, because `S.scheme.issueReq`
evaluates to a probability distribution with nonempty support. Together with `emptyProof`,
`C.IssueProof` has a unique value. -/
theorem IhatScheme.issueProof_nonempty (S : IhatScheme C) (ctx : C.Context) :
    Nonempty C.IssueProof :=
  let ⟨x, _⟩ := (S.scheme.issueReq ctx).eval.support_nonempty
  ⟨x.2.proof⟩

/-- Because `C.IssueProof` is a subsingleton (`emptyProof`), `S.scheme.issueReq` has the same
distribution as returning the fixed proof `pf₀` without running `issueProof.prove`. Thus
`req.proof` carries zero information about `(nfKey, r)`. -/
theorem IhatScheme.issueReq_eval (S : IhatScheme C) (ctx : C.Context) (pf₀ : C.IssueProof) :
    (S.scheme.issueReq ctx).eval = (do
      let k ← S.cfg.nfKeyGen
      let r ← S.cfg.mint.com.openSample
      let c := S.cfg.mint.com.eval ⟨k, ctx⟩ r
      return (IhatPendingToken.mk k r c, IhatIssueRequest.mk c pf₀)).eval := by
  simp only [scheme, commitProveIHAT, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
  have h : (fun pf : C.IssueProof =>
      PMF.pure (IhatPendingToken.mk k r (S.cfg.mint.com.eval ⟨k, ctx⟩ r),
        IhatIssueRequest.mk (S.cfg.mint.com.eval ⟨k, ctx⟩ r) pf)) =
      fun _ => PMF.pure (⟨k, r, S.cfg.mint.com.eval ⟨k, ctx⟩ r⟩,
        ⟨S.cfg.mint.com.eval ⟨k, ctx⟩ r, pf₀⟩) :=
    funext fun pf => by rw [S.emptyProof.elim pf pf₀]
  rw [h, PMF.bind_const]

/-- The response is distributed as a salted signature on the tagged commitment. No knowledge of
an opening is requested; `req.proof` is accepted by `acceptIssue`. -/
theorem IhatScheme.issueResp (S : IhatScheme C) (sk : C.SK) (req : (ihatTypes C).IssueRequest)
    (ctx : C.Context) : (S.scheme.issueResp sk req ctx).eval = (do
      let salt ← S.saltGen
      return some (S.pack (salt, ← S.signBody sk (S.cfg.mint.tag req.c ctx) salt))).eval := by
  simp only [scheme, commitProveIHAT, S.acceptIssue, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ProbComp.eval_map, S.sign_eq, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

/-- Sampling `u` independent keys with `S.cfg.nfKeyGen` yields the uniform distribution on
`Fin u → C.NfKey`. -/
theorem IhatPrivScheme.eval_replicateFin_nfKeyGen [Fintype C.NfKey] [Nonempty C.NfKey]
    (S : IhatPrivScheme C) (u : ℕ) :
    ProbComp.eval (OracleComp.replicateFin u S.cfg.nfKeyGen) =
      (ProbComp.uniform (Fin u → C.NfKey)).eval := by
  rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_congr (fun _ => S.uniformKeys),
    ProbComp.eval_pi_uniform, ProbComp.eval_uniform]

/-- No Anchor strictly after position `i` in `anchors` also verifies `(t, s)`. Given that
`anchors[i]` verifies `(t, s)`, this is the exact per-signature condition under which
`commitProveIHAT.redeemReq`'s `findLastMatchIdx?` scan selects `i`. -/
def IhatScheme.NoLaterVerifier (S : IhatScheme C) (anchors : List C.PK)
    (i : Fin anchors.length) (t : C.Target) (s : C.Sig) : Prop :=
  ∀ j : Fin anchors.length, i < j → S.cfg.mint.sig.verify anchors[j] t s = false

/-- Computable check for whether some Anchor strictly after position `i` in `anchors` also
verifies `(t, s)`. -/
def IhatScheme.hasLaterVerifier (S : IhatScheme C) (anchors : List C.PK)
    (i : Fin anchors.length) (t : C.Target) (s : C.Sig) : Bool :=
  decide (∃ j : Fin anchors.length, i < j ∧ S.cfg.mint.sig.verify anchors[j] t s = true)

/-- `hasLaterVerifier` returns `false` precisely when `NoLaterVerifier` holds. -/
theorem IhatScheme.hasLaterVerifier_eq_false_iff (S : IhatScheme C) (anchors : List C.PK)
    (i : Fin anchors.length) (t : C.Target) (s : C.Sig) :
    S.hasLaterVerifier anchors i t s = false ↔ S.NoLaterVerifier anchors i t s := by
  simp [hasLaterVerifier, NoLaterVerifier]

/-- Universal (all-target, all-signature) uniqueness of the verifying Anchor in `anchors`, kept
only for optional corollaries (such as singleton Anchor Sets or schemes whose signatures embed the
public key). For VOLE-IHAT's `uov-Ip` parameters (`n = 119`, `m = 45`, `q = 2^8`; VOLE-IHAT
`{#preliminaries}`), `UniqueVerifier` **fails** whenever `|anchors| ≥ 2`, even on honest keys:
matching two keys is an underdetermined system of `2m = 90` quadratic equations in `n = 119`
variables over `F_256` (and for homogeneous quadratic UOV maps, `s = 0` maps to `0` under both
keys whenever target `0` is in range). None of the core security or privacy theorems assume
`UniqueVerifier`; `bindingTrace` and `realView` follow the draft's stored-`pk` rule directly. -/
def IhatScheme.UniqueVerifier (S : IhatScheme C) (anchors : List C.PK) : Prop :=
  ∀ (i j : Fin anchors.length) (t : C.Target) (s : C.Sig),
    S.cfg.mint.sig.verify anchors[i] t s = true →
    S.cfg.mint.sig.verify anchors[j] t s = true → i = j

/-- Universal `UniqueVerifier` implies `NoLaterVerifier` for every verified `(t, s)`. -/
theorem IhatScheme.UniqueVerifier.noLaterVerifier {S : IhatScheme C} {anchors : List C.PK}
    (huniq : S.UniqueVerifier anchors) {i : Fin anchors.length} {t : C.Target} {s : C.Sig}
    (hsig : S.cfg.mint.sig.verify anchors[i] t s = true) :
    S.NoLaterVerifier anchors i t s := by
  intro j hij
  cases hv : S.cfg.mint.sig.verify anchors[j] t s with
  | false => rfl
  | true => exact absurd (huniq i j t s hsig hv) (ne_of_lt hij)

/-- When no Anchor strictly after `i` in `params.anchors` verifies `(tgt, tok.sig)`,
`S.scheme.redeemReq` selects the stored issuing Anchor index `i`. Otherwise
`commitProveIHAT.redeemReq` (which scans with `Cslib.ForMathlib.List.findLastMatchIdx?`) picks
the *last* verifying key `j > i`, which can differ from the issuing Anchor stored at finalization
(Anchor Protocol `{#vole-ihat-finalization}`) — and thus change the `prove` distribution, though
`j` remains a valid `IhatRedeemRel` witness. Such multi-key-valid signatures can occur not only
for malicious keys, but also for honest keys in `uov-Ip` when `|anchors| ≥ 2` (where universal
`UniqueVerifier` fails); `bindingTrace` and `realView` follow the draft's stored-`pk` rule
directly. -/
theorem IhatScheme.redeemReq_eq (S : IhatScheme C) (tok : IhatToken C.NfKey C.Opening C.Sig)
    (params : IHAT.RedeemParams (ihatTypes C)) (i : Fin params.anchors.length) (showIndex : ℕ)
    (hvalid : IHAT.validAnchorSet params.anchors = true)
    (hcaps : S.cfg.withinCaps params = true) (hlt : showIndex < params.maxShows)
    (hsig : S.cfg.mint.sig.verify params.anchors[i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨tok.nfKey, params.ctxIss⟩ tok.r) params.ctxIss)
      tok.sig = true)
    (hlast : ∀ j : Fin params.anchors.length, i < j →
      S.cfg.mint.sig.verify params.anchors[j]
        (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨tok.nfKey, params.ctxIss⟩ tok.r) params.ctxIss)
        tok.sig = false) :
    S.scheme.redeemReq tok params showIndex =
      (fun pf => some ⟨S.cfg.deriveNf tok.nfKey params.ctxRed showIndex, pf⟩) <$>
        S.cfg.redeemSys.prove
          (IhatRedeemStmt.ofParams params (S.cfg.deriveNf tok.nfKey params.ctxRed showIndex))
          ⟨i.val, tok.nfKey, tok.r, showIndex, tok.sig⟩ := by
  have hfind : Cslib.ForMathlib.List.findLastMatchIdx?
      (fun pk => S.cfg.mint.sig.verify pk
        (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨tok.nfKey, params.ctxIss⟩ tok.r) params.ctxIss)
        tok.sig) params.anchors = some i.val :=
    Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff.mpr
      ⟨i.isLt, hsig, fun j hj hij => hlast ⟨j, hj⟩ hij⟩
  simp only [scheme, commitProveIHAT, hvalid, hcaps, hlt, decide_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind, ← bind_pure_comp]

end MoleSpec.Endorsement
