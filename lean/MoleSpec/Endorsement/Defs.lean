module

public import MoleSpec.Architecture
public import MoleSpec.Games
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Common
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Probability.PMF.Bool

/-!
# Endorsement interfaces

The variant specified here takes the late binding of the Anchor Protocol (`#vole-ihat`,
`#presentation-creation`) and the salted signature option discussed in VOLE-IHAT `#security`.
It uses a tagged commitment and **no issuance proof**. This is not a transcription of the older
proof-bearing `#vole-ihat-response` wire format or the fixed-context `IssueRelation`.
The randomized signature on `tag(c, ctx_iss)` packages the Anchor salt with the signature body.
Only the commitment and issuance context are needed before redemption.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent

/-- A commit-and-prove scheme with proof-free issuance and salted Anchor signatures. The
signature scheme's message is the *unsalted* tag. Its randomized signing algorithm, not the
Client, samples the salt. The signature verifier receives the salt in the response. -/
structure IhatScheme (C : IhatCarriers) [DecidableEq C.PK] where
  cfg : IhatConfig C
  proofFree : cfg.proofFreeIssue = true
  emptyProof : Subsingleton C.IssueProof
  acceptIssue : ∀ stmt pf, cfg.mint.issueProof.verify stmt pf = true
  Salt : Type
  Body : Type
  pack : Salt × Body ≃ C.Sig
  saltGen : ProbComp Salt
  /-- A fresh draw from a nontrivial finite salt space on each signature. -/
  saltUniform : ∃ (fin : Fintype Salt) (ne : Nonempty Salt),
    1 < @Fintype.card Salt fin ∧ saltGen = @ProbComp.uniform Salt fin ne
  signBody : C.SK → C.Target → Salt → ProbComp Body
  verifyBody : C.PK → C.Target → Salt → Body → Bool
  sign_eq : ∀ sk t, cfg.mint.sig.sign sk t = do
    let salt ← saltGen
    return pack (salt, ← signBody sk t salt)
  verify_eq : ∀ pk t salt body,
    cfg.mint.sig.verify pk t (pack (salt, body)) = verifyBody pk t salt body

/-- Privacy uses independent uniform per-Endorsement keys, not the Anchor signing key.
The dummy message is used only after simulating proofs. -/
structure IhatPrivScheme (C : IhatCarriers) [DecidableEq C.PK] [Fintype C.NfKey]
    [Nonempty C.NfKey] extends IhatScheme C where
  uniformKeys : cfg.nfKeyGen = ProbComp.uniform C.NfKey
  dummy : IhatComMsg C.NfKey C.Context

variable {C : IhatCarriers} {M R : Type}

/-- The Moderator Protocol's two domain-separated hashes. `M` represents canonical origins;
`R` represents the exact length-delimited Credential IssuanceRequest bytes, not parsed JSON.
`red` includes truncation. Neither function is assumed injective. -/
structure Binding (C : IhatCarriers) (M R : Type) where
  red : M → C.Context
  digest : C.Context → R → C.Challenge

/-- The public context and challenge checked together in `#presentation-verification`. -/
def Binding.bind (H : Binding C M R) (x : M × R) : C.Context × C.Challenge :=
  (H.red x.1, H.digest (H.red x.1) x.2)

/-- The ordered policy and late-bound inputs supplied to `FinalizeRedeem` (`#redemption`). -/
def Binding.params (H : Binding C M R) (p : EndorsementPolicy C.PK C.Context) (x : M × R) :
    IHAT.RedeemParams (ihatTypes C) :=
  ⟨p.anchorSet, p.issuanceContext, H.red x.1, (H.bind x).2, p.presentationLimit⟩

/-- The public proof statement, including the challenge, limit, and ordered Anchor Set. -/
abbrev Statement (C : IhatCarriers) := IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier

/-- The privately selected Anchor, key, commitment opening, show index and salted signature. -/
abbrev Witness (C : IhatCarriers) := IhatRedeemWit C.NfKey C.Opening C.Sig

/-- A straight-line extractor, supplied explicitly to the extraction experiments. -/
abbrev Extractor (C : IhatCarriers) := Statement C → C.RedeemProof → Option (Witness C)

/-- Issuance oracle with `N` honest Anchors. Successful grants alone enter the budget. -/
abbrev Issue (C : IhatCarriers) (N : ℕ) := IHAT.OmufSpec (ihatTypes C) N

/-- A batch of redemption attempts for one Moderator, in reverse chronological order. The
Moderator recomputes the digest from each original request, not from a Client-chosen digest. -/
abbrev Attempts (C : IhatCarriers) (R : Type) := List (R × (ihatTypes C).RedeemRequest)

/-- Adaptive proof-free issuance followed by public local redemption attempts. -/
abbrev GrantAdversary (C : IhatCarriers) (N : ℕ) (R : Type) :=
  (Fin N → C.PK) → ProbOracleComp (Issue C N) (Attempts C R)

variable [DecidableEq C.PK]

/-- All six IHAT operations, with the public library's key generation and grant ledger. -/
abbrev IhatScheme.scheme (S : IhatScheme C) := commitProveIHAT S.cfg

/-- The response is just a salted signature. No knowledge of an opening is requested. -/
theorem IhatScheme.issueResp (S : IhatScheme C) (sk : C.SK) (req : (ihatTypes C).IssueRequest)
    (ctx : C.Context) : S.scheme.issueResp sk req ctx = (do
      let salt ← S.saltGen
      return some (S.pack (salt, ← S.signBody sk (S.cfg.mint.tag req.c ctx) salt))) := by
  simp [scheme, commitProveIHAT, S.acceptIssue, S.sign_eq, ← bind_pure_comp]

end MoleSpec.Endorsement
