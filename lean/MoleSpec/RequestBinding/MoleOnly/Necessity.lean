module

public import MoleSpec.RequestBinding.MoleOnly.EndorsementBind
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind
import CslibFrontier.Tactic.SuppCases

/-!
# Probability-1 sharpness counterexamples for MOLE-only request binding

Each of the core checks and restrictions ablated below is necessary for `EndorsementBind` and
`CredentialSpendBind`. The attacks are parametric — holding without assuming weakness of the
remaining, non-ablated primitives — and carry explicit `IsQueryBounded` proofs for every oracle
adversary (the `ihatTransplantBinder` attacks are non-oracle `IhatReqBinder`s). Specifically,
`reqFree_*` assume a request-ignoring digest, `colliding_*` assume an explicit collision,
`chalFree_*` assume a challenge-ignoring verifier, `rawIssue_shadows_spend_nf_eq_one` is specific to
`voleAct w .full P`, `polluting_*` require a universally rejected `badPf` and a singleton Anchor
Set, and all four `ihat*` transplant attacks require a total non-aborting verified-signature `sign`.

Checks **not** ablated here include `requireAuthority` (unneeded for Endorsement origin binding in
`moleOnly_ihat_reqBind_origin_ctxRed` given collision-resistant `B.red`), `requireContentType`,
`requireFullCoverage = false` with `requireContentDigest = true`, `expected*`/`now`, `sctx`
omission, `B.red` collision, Endorsement `bodyHash` collision, `s' = s`, `carrier`/envelope checks,
`PairRule.individual`, `SpendPrivDistinctQuery` guards, `CredentialSpendBind` nullifier-pollution
order, and `refund`/`finalize`.

* **Request-free `challenge_digest` and challenge-ignoring verifiers:**
  `reqFree_spend_transplant_eq_one` (3 queries, both `SpendSignMode`s) and
  `reqFree_endorsement_transplant_eq_one`; when the proof verifier itself ignores `chal`,
  `chalFree_spend_transplant_eq_one` gives `actBindAdv = 1` (assuming `B.spendDigest` separates the
  two pairs), while `chalFree_endorsement_transplant_eq_one` gives `ihatReqBindGame`
  `succProbability = 1` (not `actBindAdv = 1` or `ihatMalleateAdv = 1`).
* **Omitted `Content-Digest` in RFC 9421 `SignatureBase`:** `omitted_body_digest_swap_eq_one`
  (Credential spend, 3 queries) and `omitted_body_digest_swap_ihat_eq_one` (Endorsement), when
  `requireContentDigest`, `requireStrictBodyBound`, and `requireFullCoverage` are all `false`: the
  adversary swaps the HTTP body while reusing the exact honest MOLE proof with probability `1`.
* **Colliding digests:** `colliding_digest_transplant_eq_one` (Endorsement),
  `colliding_spend_digest_transplant_eq_one` (Credential spend), and
  `colliding_body_digest_swap_eq_one` (body-hash collision assuming `content-digest` is covered,
  even under `requireFullCoverage = true` or `requireStrictBodyBound = true`).
* **Pre-verification nullifier pollution (DoS):** `polluting_nullifier_dos_eq_one` (3 queries under
  `VerifyOrder.polluting`), paired with `fastPath_no_polluting_dos_eq_zero` and
  `verifyFirst_no_polluting_dos_eq_zero` (both also asserting `accepted.length = 1`) on the exact
  same adversary.
* **VOLE-ACT `rawIssue` nullifier shadowing (necessity of disabling `rawIssue`):**
  `rawIssue_shadows_spend_nf_eq_one` (4 queries in `SpendSignMode.full`). Because a VOLE-ACT Client
  chooses its own `nf` directly inside `Com` (VOLE-ACT `{#issuance}`), an adversary observing an
  in-flight honest spend `(nf, s, c', π)` can mint a *separate* Credential with the same `nf` via
  `rawIssue` and get an arbitrary `req₁ ≠ req₀` accepted under `nf` with probability `1`, even with
  injective hashes, EUF-CMA signatures, and simulation-extractable proofs, while `Ledger.Conserved
  ctx` still holds (in `voleAct`, `c = 0, s = 0` also works without positive quota, unlike
  `{#issuance}` which rejects `T_init = 0`). This shows disabling `rawIssue` is necessary for
  `UnrevealedHonestNf`-based binding; it does **not** show disabling `refund` or `finalize` on
  unmodified honest `spendSign` outputs is necessary.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.MintPresent
open MoleSpec.Credential
open scoped NNReal

/-! ### Credential spend transplant attacks -/

section SpendAttacks

variable {w : ℕ} {T : ActTypes} {SCtx Origin D : Type}

/-- **Three-query spend-proof transplant adversary.** Issues a Credential of balance `c` to honest
Client `0`, asks Client `0` to sign `(sctx₀, req₀, p₀)` spending `s`, and replays the exact
returned presentation `pres` onto `(sctx₁, req₁, p₁)` via `submit`. -/
def spendTransplantAdv (ctx : T.Ctx) (c : Balance w) (s : ℕ)
    (sctx₀ : SCtx) (req₀ : HttpRequest Origin D) (p₀ : SignatureParams)
    (sctx₁ : SCtx) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams) :
    SpendSignAdversary w T SCtx Origin D Unit := fun _ _ => do
  let some _ ← ProbOracleComp.query
      (SpendSignQuery.issue (SCtx := SCtx) (Origin := Origin) (D := D) ctx c) | pure ()
  let some pres ← ProbOracleComp.query
      (SpendSignQuery.spendSign (w := w) (T := T) 0 sctx₀ req₀ p₀ s) | pure ()
  let _ ← ProbOracleComp.query
      (SpendSignQuery.submit (w := w) ctx sctx₁ req₁ p₁ s pres)
  pure ()

/-- `spendTransplantAdv` makes at most `3` oracle queries. -/
theorem isQueryBounded_spendTransplantAdv (ctx : T.Ctx) (c : Balance w) (s : ℕ)
    (sctx₀ : SCtx) (req₀ : HttpRequest Origin D) (p₀ : SignatureParams)
    (sctx₁ : SCtx) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams)
    (pp : T.PP) (pk : T.PK) :
    (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ pp pk).IsQueryBounded 3 := by
  unfold spendTransplantAdv
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure () 2
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₁ => ?_
    cases r₁ with
    | none => exact .pure () 1
    | some _ => exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure () 0

variable [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq Origin] [DecidableEq D]

/-- Helper: assuming `S.Correct Valid`, `s ≤ c.val`, both `(req₀, p₀)` and `(req₁, p₁)` pass
`pol.checkReq`, `S.verify` agrees between `B.spendDigest sctx₁ sb₁` and `B.spendDigest sctx₀ sb₀`
for **all** `pp`, `sk`, and `pres` (`hver`), and `diff` returns `true` on the replayed pair
(`hdiff`), `spendTransplantAdv` reaches a final state satisfying `SignedTransplanted` (in either
`SpendSignMode`, including `.honest`) with probability `1`. -/
theorem spendTransplant_eq_one {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val)
    {sctx₀ sctx₁ : SCtx} {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D}
    (hchk₀ : pol.checkReq B.bodyHash req₀ p₀ = some sb₀)
    (hchk₁ : pol.checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hver : ∀ pp sk pres,
      S.verify pp sk ctx (B.spendDigest sctx₁ sb₁) pres =
        S.verify pp sk ctx (B.spendDigest sctx₀ sb₀) pres)
    (diff : SignedSpend T SCtx Origin D → AcceptedSpend T SCtx Origin D → Bool)
    (hdiff : ∀ (nf : T.Nf) (pres : T.Pres),
      diff ⟨0, ctx, nf, s, sctx₀, req₀, p₀, sb₀, pres⟩
        ⟨ctx, nf, s, sctx₁, req₁, p₁, sb₁, pres, true⟩ = true) :
    Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st diff))
        (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁)] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [spendSignExperiment, OracleGame.run, spendSignGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, hpp, ks, hks, z, hz, rfl⟩
  refine decide_eq_true ?_
  suffices h : ∀ z ∈ (ProbComp.eval (((spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁
      pp ks.1).runState (spendSignOracle S B pol mode pp)).run
        (SpendSignState.empty ks.1 ks.2))).support, SignedTransplanted z.2 diff from h z hz
  unfold spendTransplantAdv
  refine forall_mem_support_runState_bind fun r₀ st₁ h₁ => ?_
  rw [ProbOracleComp.runState_query] at h₁
  simp only [StateT.run, spendSignOracle, SpendSignState.empty] at h₁
  supp_cases h₁ with ⟨ir, hir, o, ho, h₁⟩
  obtain ⟨resp, cred, rfl, hfin, hval, hbal⟩ := hcorr.issue hpp hks hir ho
  simp only [hfin] at h₁
  supp_cases h₁
  dsimp only
  refine forall_mem_support_runState_bind fun r₁ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  have hs' : s ≤ (S.balance cred).val := hbal.symm ▸ hs
  simp only [StateT.run, spendSignOracle, hchk₀, List.nil_append, List.getElem?_cons_zero,
    hs', ↓reduceIte] at h₂
  supp_cases h₂ with ⟨op, hop, h₂⟩
  obtain ⟨ps, pres, rfl, hv₀⟩ := hcorr.present hval hs' hop
  dsimp only at h₂
  supp_cases h₂
  dsimp only
  refine forall_mem_support_runState_bind fun r₂ st₃ h₃ => ?_
  rw [ProbOracleComp.runState_query] at h₃
  have hv₁ : S.verify pp ks.2 ctx (B.spendDigest sctx₁ sb₁) pres = some (S.nullifier cred, s) :=
    (hver pp ks.2 pres).trans hv₀
  simp only [StateT.run, spendSignOracle, hchk₁, hv₁, Ledger.grant, Ledger.empty,
    List.not_mem_nil, not_false_eq_true, and_self, ↓reduceIte] at h₃
  supp_cases h₃
  intro z' hz'
  rw [mem_support_runState_pure hz']
  refine ⟨⟨ctx, S.nullifier cred, s, sctx₁, req₁, p₁, sb₁, pres, true⟩, List.mem_cons_self,
    ⟨⟨_, List.mem_cons_self, rfl, rfl⟩, fun _ _ _ _ => Finset.notMem_empty _⟩,
    ⟨_, List.mem_cons_self, rfl, rfl⟩, fun e he _ _ => ?_⟩
  simp only [List.mem_singleton] at he
  subst he
  exact hdiff (S.nullifier cred) pres

/-- **Request-free spend `challenge_digest` breaks request binding (probability `1`).** Assuming
`S.Correct Valid`, `s ≤ c.val`, both `(req₀, p₀)` and `(req₁, p₁)` pass `pol.checkReq`,
`req₀ ≠ req₁`, and `B.spendDigest` ignores `SignatureBase` (`hfree`), `spendTransplantAdv`
transplants an honest Client's spend proof from `req₀` to `req₁` with probability `1`, in either
`SpendSignMode` (including `.honest`). -/
theorem reqFree_spend_transplant_eq_one {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (hfree : ∀ sctx sb₀ sb₁, B.spendDigest sctx sb₀ = B.spendDigest sctx sb₁)
    (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val) (sctx : SCtx)
    {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D}
    (hchk₀ : pol.checkReq B.bodyHash req₀ p₀ = some sb₀)
    (hchk₁ : pol.checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hne : req₀ ≠ req₁) :
    Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req ≠ a.req)))
        (spendTransplantAdv ctx c s sctx req₀ p₀ sctx req₁ p₁)] = 1 :=
  spendTransplant_eq_one hcorr B pol mode ctx c hs hchk₀ hchk₁
    (fun _ _ _ => by rw [hfree sctx sb₁ sb₀]) _ (fun _ _ => decide_eq_true hne)

/-- **Colliding `spendDigest` breaks Credential spend request binding (probability `1`).** Assuming
`S.Correct Valid`, `s ≤ c.val`, both `(req₀, p₀)` and `(req₁, p₁)` pass `pol.checkReq` yielding
`sb₀, sb₁`, `B.spendDigest sctx₀ sb₀ = B.spendDigest sctx₁ sb₁`, and `req₀ ≠ req₁`,
`spendTransplantAdv` wins `SignedTransplanted` with probability `1` in either `SpendSignMode`. -/
theorem colliding_spend_digest_transplant_eq_one {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val)
    {sctx₀ sctx₁ : SCtx} {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D}
    (hchk₀ : pol.checkReq B.bodyHash req₀ p₀ = some sb₀)
    (hchk₁ : pol.checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hcoll : B.spendDigest sctx₀ sb₀ = B.spendDigest sctx₁ sb₁)
    (hne : req₀ ≠ req₁) :
    Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req ≠ a.req)))
        (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁)] = 1 :=
  spendTransplant_eq_one hcorr B pol mode ctx c hs hchk₀ hchk₁
    (fun _ _ _ => by rw [hcoll]) _ (fun _ _ => decide_eq_true hne)

/-- **Challenge-ignoring `S.verify` gives `actBindAdv = 1`**, assuming `S.Correct Valid`, `S.verify`
ignores `chal` (`hfree`), `s ≤ c.val`, both `(req₀, p₀)` and `(req₁, p₁)` pass `pol.checkReq`, and
`B.spendDigest` separates `(sctx₀, sb₀)` from `(sctx₁, sb₁)` (`hsep`, required premise; holds in
either `SpendSignMode`). -/
theorem chalFree_spend_transplant_eq_one [DecidableEq T.Chal] {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (hfree : ∀ pp sk ctx ch₀ ch₁ pres, S.verify pp sk ctx ch₀ pres = S.verify pp sk ctx ch₁ pres)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val)
    {sctx₀ sctx₁ : SCtx} {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D}
    (hchk₀ : pol.checkReq B.bodyHash req₀ p₀ = some sb₀)
    (hchk₁ : pol.checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hsep : B.spendDigest sctx₀ sb₀ ≠ B.spendDigest sctx₁ sb₁) :
    actBindAdv S B pol mode (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁) = 1 := by
  have h1 := spendTransplant_eq_one hcorr B pol mode ctx c hs hchk₀ hchk₁
    (fun pp sk pres => hfree pp sk ctx _ _ pres)
    (fun e a => decide (B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb))
    (fun _ _ => decide_eq_true hsep)
  have hle : Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st fun e a =>
          decide (B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb)))
        (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁)] ≤
      actBindAdv S B pol mode (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁) := by
    have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) S.setup
      (X := fun pp => (spendSignGame S B pol mode pp fun _ st =>
        decide (SignedTransplanted st fun e a =>
          decide (B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb))).run
          (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ pp))
      (Y := fun _ pp => (spendSignGame S B pol mode pp fun _ st =>
        decide (SpendChanged B st)).run
          (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ pp))
      fun pp _ => by
        simp only [Finset.univ_unique, Finset.sum_singleton]
        exact OracleGame.eval_run_true_le_of_imp
          (spendSignGame S B pol mode pp fun _ _ => false) _ _ _ fun z _ hw => by
            obtain ⟨a, ha, hu, -, hall⟩ := of_decide_eq_true hw
            exact decide_eq_true ⟨a, ha, hu, fun e he hc hn =>
              .inl (of_decide_eq_true (hall e he hc hn))⟩
    exact pr_le_of_eval_le (by simpa [spendSignExperiment, actBindAdv] using hsum)
  have htop : actBindAdv S B pol mode
      (spendTransplantAdv ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁) ≤ 1 := by
    change (ProbComp.eval _ true).toReal ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)
  linarith

/-- **Omitted `Content-Digest` allows HTTP body swapping (probability `1`, Credential spend).**
Assuming `S.Correct Valid`, `s ≤ c.val`, `(req, params)` passes `pol.checkReq`, `params.components`
omits `content-digest` (`hcd`), `req.body ≠ body'`, and `pol` sets `requireContentDigest`,
`requireStrictBodyBound`, and `requireFullCoverage` all to `false`, `spendTransplantAdv` swaps
`req.body` for `body'` (and any `cd'`) while reusing the exact valid MOLE spend proof with
probability `1` in either `SpendSignMode`. -/
theorem omitted_body_digest_swap_eq_one {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hrcd : pol.requireContentDigest = false) (hrsbb : pol.requireStrictBodyBound = false)
    (hrfc : pol.requireFullCoverage = false)
    (mode : SpendSignMode) (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val) (sctx : SCtx)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hcd : ComponentId.contentDigest ∉ params.components)
    (hchk : pol.checkReq B.bodyHash req params = some sb)
    (cd' : Option D) {body' : OctetString} (hne : req.body ≠ body') :
    Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req.body ≠ a.req.body)))
        (spendTransplantAdv ctx c s sctx req params sctx
          { req with contentDigest := cd', body := body' } params)] = 1 := by
  have hchk' : pol.checkReq B.bodyHash { req with contentDigest := cd', body := body' } params =
      some sb :=
    (VerifyPolicy.checkReq_eq_of_not_mem_contentDigest hrcd hrsbb hrfc hcd cd' body').trans hchk
  exact spendTransplant_eq_one hcorr B pol mode ctx c hs hchk hchk'
    (fun _ _ _ => rfl) _ (fun _ _ => decide_eq_true hne)

/-- **Colliding `bodyHash` allows HTTP body swapping (probability `1`)**, assuming
`S.Correct Valid`, `s ≤ c.val`, `content-digest` is covered (`hcd`, required premise),
`(req, params)` passes `pol.checkReq`, `req.body ≠ body'`, and
`B.bodyHash req.body = B.bodyHash body'` — even when `pol.requireFullCoverage = true` or
`pol.requireStrictBodyBound = true` (either `SpendSignMode`). -/
theorem colliding_body_digest_swap_eq_one {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hcorr : S.Correct Valid)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (mode : SpendSignMode)
    (ctx : T.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val) (sctx : SCtx)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hcd : ComponentId.contentDigest ∈ params.components)
    (hchk : pol.checkReq B.bodyHash req params = some sb)
    {body' : OctetString} (hne : req.body ≠ body')
    (hcoll : B.bodyHash req.body = B.bodyHash body') :
    Pr[spendSignExperiment S B pol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req.body ≠ a.req.body)))
        (spendTransplantAdv ctx c s sctx req params sctx { req with body := body' } params)] = 1 :=
  by
  have hsb' : sigBase { req with body := body' } params = sigBase req params := by
    have hres : ∀ x, resolveLine ({ req with body := body' } : HttpRequest Origin D) x =
        resolveLine req x := fun x => by cases x <;> rfl
    simp only [sigBase, funext hres]
  have hok' :
      ({ req with body := body' } : HttpRequest Origin D).ContentDigestOk B.bodyHash params ↔
      req.ContentDigestOk B.bodyHash params := by
    simp only [HttpRequest.ContentDigestOk, hcoll]
  have hsbb' :
      ({ req with body := body' } : HttpRequest Origin D).StrictBodyBound B.bodyHash params ↔
      req.StrictBodyBound B.bodyHash params := by
    simp only [HttpRequest.StrictBodyBound, hcd, true_and, not_true_eq_false, false_and, or_false,
      hcoll]
  have hfc' : ({ req with body := body' } : HttpRequest Origin D).FullyCovered B.bodyHash params ↔
      req.FullyCovered B.bodyHash params := by
    simp only [HttpRequest.FullyCovered, hsbb']
  have hchk' : pol.checkReq B.bodyHash { req with body := body' } params = some sb := by
    have hmeta : pol.acceptsMeta B.bodyHash { req with body := body' } params =
        pol.acceptsMeta B.bodyHash req params := by
      simp only [VerifyPolicy.acceptsMeta, decide_eq_decide.mpr hok', decide_eq_decide.mpr hsbb',
        decide_eq_decide.mpr hfc']
    rw [VerifyPolicy.checkReq, hmeta, hsb', ← VerifyPolicy.checkReq, hchk]
  exact spendTransplant_eq_one hcorr B pol mode ctx c hs hchk hchk'
    (fun _ _ _ => rfl) _ (fun _ _ => decide_eq_true hne)

end SpendAttacks

/-! ### VOLE-ACT `rawIssue` nullifier-shadowing attack (necessity of disabling `rawIssue`) -/

section RawIssueShadow

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt]

/-- **Four-query VOLE-ACT nullifier-shadowing adversary (for `SpendSignMode.full`).** Issues a
Credential of balance `c` to honest Client `0`, intercepts Client `0`'s spend-signed request to
learn its nullifier `nf = pres.1`, calls `rawIssue` on a fresh commitment to `(nf, ctx, 0)` (which
grants a fresh `c` in `ledger`, so after `submit` spends `s ≤ c.val` the ledger has
`spent = s ≤ 2 * c.val` at `ctx`), and signs an arbitrary attacker request `(sctx₁, req₁, p₁)`
under the exact same `nf`. -/
noncomputable def rawIssueShadowAdv (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal)
    (ctx : V.Ctx) (c : Balance w) (s : ℕ)
    (sctx₀ : SCtx) (req₀ : HttpRequest Origin D) (p₀ : SignatureParams)
    (sctx₁ : SCtx) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams)
    (sb₁ : SignatureBase Origin D) :
    SpendSignAdversary w (voleActTypes V) SCtx Origin D Unit := fun pp pk => do
  let some _ ← ProbOracleComp.query
      (SpendSignQuery.issue (SCtx := SCtx) (Origin := Origin) (D := D) ctx c) | pure ()
  let some pres ← ProbOracleComp.query
      (SpendSignQuery.spendSign (w := w) (T := voleActTypes V) 0 sctx₀ req₀ p₀ s) | pure ()
  let nf := pres.1
  let oA ← ProbOracleComp.sample P.com.openGen
  let comA := P.com.com pp.1 (comMsg .full nf ctx ⟨0, Nat.two_pow_pos w⟩) oA
  let some respA ← ProbOracleComp.query
      (SpendSignQuery.rawIssue (SCtx := SCtx) (Origin := Origin) (D := D) ctx c comA) | pure ()
  let credA : VCred V := ⟨nf, 0, oA, comA, respA.1, true, c.val, respA.2⟩
  let some (_, presA) ← ProbOracleComp.sample
      ((voleAct w .full P).present pp pk ctx (B.spendDigest sctx₁ sb₁) credA s) | pure ()
  let _ ← ProbOracleComp.query
      (SpendSignQuery.submit (w := w) ctx sctx₁ req₁ p₁ s presA)
  pure ()

/-- `rawIssueShadowAdv` makes at most `4` oracle queries. -/
theorem isQueryBounded_rawIssueShadowAdv (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal)
    (ctx : V.Ctx) (c : Balance w) (s : ℕ)
    (sctx₀ : SCtx) (req₀ : HttpRequest Origin D) (p₀ : SignatureParams)
    (sctx₁ : SCtx) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams)
    (sb₁ : SignatureBase Origin D) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (rawIssueShadowAdv w P B ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ sb₁ pp pk).IsQueryBounded 4 := by
  unfold rawIssueShadowAdv
  refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure () 3
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r₁ => ?_
    cases r₁ with
    | none => exact .pure () 2
    | some _ =>
      refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₂ => ?_
      cases r₂ with
      | none => exact .pure () 1
      | some _ =>
        refine ProbOracleComp.isCostBounded_sample_bind fun r₃ => ?_
        cases r₃ with
        | none => exact .pure () 1
        | some _ => exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure () 0

/-- **Necessity of disabling `rawIssue`: `rawIssue` shadows an honest VOLE-ACT nullifier with
probability `1`.** For `voleAct w .full P`, assuming `P.sig.Correct`,
`P.nizk.Complete (spendRel w .full P)`, `s ≤ c.val`, both `(req₀, p₀)` and `(req₁, p₁)` pass
`pol.checkReq`, and `req₀ ≠ req₁`, `rawIssueShadowAdv` wins `SignedTransplanted` in
`SpendSignMode.full` with probability `1` while `Ledger.Conserved ctx` holds (checked at `ctx`
only; `spent = s ≤ 2 * c.val`) — even when `P.sig` is EUF-CMA, `P.nizk` is simulation-extractable,
and `B` is injective. Uses `voleAct`'s salted proof-free issuance and also permits `c = 0, s = 0`
(whereas `draft-authors-mole-vole-act.md` `{#issuance}` rejects `T_init = 0`). Shows disabling
`rawIssue` is necessary, not that disabling `refund`/`finalize` on unmodified honest `spendSign`
outputs is necessary. -/
theorem rawIssue_shadows_spend_nf_eq_one [DecidableEq V.Ctx] [DecidableEq V.Nf]
    [DecidableEq Origin] [DecidableEq D] (w : ℕ) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (hzk : P.nizk.Complete (spendRel w .full P))
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ctx : V.Ctx) (c : Balance w) {s : ℕ} (hs : s ≤ c.val)
    {sctx₀ sctx₁ : SCtx} {req₀ req₁ : HttpRequest Origin D} {p₀ p₁ : SignatureParams}
    {sb₀ sb₁ : SignatureBase Origin D}
    (hchk₀ : pol.checkReq B.bodyHash req₀ p₀ = some sb₀)
    (hchk₁ : pol.checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hne : req₀ ≠ req₁) :
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .full
        (fun _ st => decide (SignedTransplanted st (fun e a => decide (e.req ≠ a.req)) ∧
          st.ledger.Conserved ctx))
        (rawIssueShadowAdv w P B ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ sb₁)] = 1 := by
  have hcorr := voleAct_correct w .full hsig hzk
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [spendSignExperiment, OracleGame.run, spendSignGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, hpp, ks, hks, z, hz, rfl⟩
  refine decide_eq_true ?_
  suffices h : ∀ z ∈ (ProbComp.eval
      (((rawIssueShadowAdv w P B ctx c s sctx₀ req₀ p₀ sctx₁ req₁ p₁ sb₁ pp ks.1).runState
        (spendSignOracle (voleAct w .full P).toActScheme B pol .full pp)).run
          (SpendSignState.empty ks.1 ks.2))).support,
      SignedTransplanted z.2 (fun e a => decide (e.req ≠ a.req)) ∧ z.2.ledger.Conserved ctx from
    h z hz
  unfold rawIssueShadowAdv
  refine forall_mem_support_runState_bind fun r₀ st₁ h₁ => ?_
  rw [ProbOracleComp.runState_query] at h₁
  simp only [StateT.run, spendSignOracle, SpendSignState.empty] at h₁
  supp_cases h₁ with ⟨ir, hir, o, ho, h₁⟩
  obtain ⟨resp, cred, rfl, hfin, hval, hbal⟩ := hcorr.issue hpp hks hir ho
  simp only [hfin] at h₁
  supp_cases h₁
  dsimp only
  refine forall_mem_support_runState_bind fun r₁ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  have hs' : s ≤ ((voleAct w .full P).balance cred).val := hbal.symm ▸ hs
  simp only [StateT.run, spendSignOracle, hchk₀, List.nil_append, List.getElem?_cons_zero,
    hs', ↓reduceIte] at h₂
  supp_cases h₂ with ⟨op, hop, h₂⟩
  obtain ⟨ps, pres, rfl, _⟩ := hcorr.present hval hs' hop
  have hpnf : pres.1 = cred.nf := voleAct_present_nf w .full P _ _ _ _ _ _ ps pres hop
  dsimp only at h₂
  supp_cases h₂
  dsimp only
  refine forall_mem_support_runState_bind fun oA st₂' h₂' => ?_
  obtain ⟨-, rfl⟩ := mem_support_runState_sample h₂'
  refine forall_mem_support_runState_bind fun r₂ st₃ h₃ => ?_
  rw [ProbOracleComp.runState_query] at h₃
  simp only [StateT.run, spendSignOracle, voleAct, bind_assoc, pure_bind] at h₃
  supp_cases h₃ with ⟨saltA, σA, hσA, rfl, rfl⟩
  dsimp only
  have hvalA : VoleActValid w .full P pp ks.1 ks.2 ctx
      ⟨pres.1, 0, oA, P.com.com pp.1 (comMsg .full pres.1 ctx ⟨0, Nat.two_pow_pos w⟩) oA,
        saltA, true, c.val, σA⟩ :=
    ⟨hval.crs_mem, hval.sk_fst, hval.keys_mem, by simp, rfl,
      hsig (ks.1, ks.2.2) hval.keys_mem _ σA hσA, fun _ => rfl⟩
  have hbalA : s ≤ ((voleAct w .full P).balance
      (⟨pres.1, 0, oA, P.com.com pp.1 (comMsg .full pres.1 ctx ⟨0, Nat.two_pow_pos w⟩) oA,
        saltA, true, c.val, σA⟩ : VCred V)).val := by
    simpa only [voleAct, Nat.zero_add, c.isLt, ↓reduceDIte] using hs
  refine forall_mem_support_runState_bind fun opA st₃' h₃' => ?_
  obtain ⟨hopA, rfl⟩ := mem_support_runState_sample h₃'
  obtain ⟨psA, presA, rfl, hvA⟩ := hcorr.present hvalA hbalA hopA
  dsimp only
  refine forall_mem_support_runState_bind fun r₃ st₄ h₄ => ?_
  rw [ProbOracleComp.runState_query] at h₄
  simp only [StateT.run, spendSignOracle, hchk₁, hvA, Ledger.grant, Ledger.empty,
    List.not_mem_nil, not_false_eq_true, and_self, ↓reduceIte] at h₄
  supp_cases h₄
  intro z' hz'
  rw [mem_support_runState_pure hz']
  refine ⟨⟨⟨ctx, pres.1, s, sctx₁, req₁, p₁, sb₁, presA, true⟩, List.mem_cons_self,
      ⟨⟨_, List.mem_cons_self, rfl, hpnf.symm⟩, fun _ _ _ _ => Finset.notMem_empty _⟩,
      ⟨_, List.mem_cons_self, rfl, hpnf.symm⟩, fun e he _ _ => ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at he
    subst he
    exact decide_eq_true hne
  · simp only [Ledger.Conserved, Ledger.accept, Function.update_self]
    omega

end RawIssueShadow

/-! ### Endorsement transplant attacks -/

section IhatAttacks

variable {C : IhatCarriers} {Origin D : Type} [DecidableEq C.PK] [DecidableEq Origin]
  [DecidableEq D]

/-- Direct-replay `IhatReqBinder` that lets `sign` complete issuance and forwards the exact honest
proof `pf` onto `(orig₁, req₁, p₁, T.policy)`. -/
def ihatTransplantBinder {S : Endorsement.IhatScheme C} {B : IhatReqBinding C Origin D}
    {pol : VerifyPolicy Origin} (T : IhatReqTarget S B pol)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    (orig₁ : Origin) (req₁ : HttpRequest Origin D) (p₁ : SignatureParams) :
    IhatReqBinder S T Unit where
  issue c := (fun s => ((), some s)) <$> sign c
  finish _ _ pf := pure ⟨orig₁, req₁, p₁, T.policy, pf⟩

/-- Helper: assuming `S.cfg.redeemSys.Complete`, a total non-aborting verified-signature `sign`,
`(req₁, p₁)` passes `(pol.withOrigin orig₁).checkReq`, `verifyRedeem` agrees between `(orig₁, sb₁)`
and `(T.orig, T.sb)` for **all** `nf` and `pf` (`hver`), and `diff` returns `true` for all `pf`
(`hdiff`), `ihatTransplantBinder` wins `ihatReqBindGame` with probability `1`. -/
theorem ihatTransplant_eq_one {S : Endorsement.IhatScheme C}
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (T : IhatReqTarget S B pol)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    {orig₁ : Origin} {req₁ : HttpRequest Origin D} {p₁ : SignatureParams}
    {sb₁ : SignatureBase Origin D}
    (hchk₁ : (pol.withOrigin orig₁).checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hver : ∀ nf pf,
      S.scheme.verifyRedeem (B.toEndorsementBinding.params T.policy (orig₁, sb₁)) ⟨nf, pf⟩ =
        S.scheme.verifyRedeem (B.toEndorsementBinding.params T.policy (T.orig, T.sb)) ⟨nf, pf⟩)
    (diff : IhatReqSubmission C Origin D → SignatureBase Origin D → Bool)
    (hdiff : ∀ pf, diff ⟨orig₁, req₁, p₁, T.policy, pf⟩ sb₁ = true) :
    Experiment.succProbability
      (ihatReqBindGame S B pol T (ihatTransplantBinder T sign orig₁ req₁ p₁) diff) = 1 := by
  apply NNReal.eq
  change Pr[_] = 1
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [ihatReqBindGame, ihatReqBindTrace, Endorsement.prepare, IhatReqBinder.toBinder,
    ihatTransplantBinder, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hb
  obtain ⟨t?, ⟨z, ⟨k, -, r, -, hz⟩, ht⟩, rfl⟩ := hb
  have hz' : z ∈ (ProbComp.eval
      (((fun s => ((), some s)) <$> sign (Endorsement.Target.commit S T.toTarget k r)) >>=
        fun z₀ => pure (z₀.1, z₀.2.map fun s =>
          Endorsement.Target.input S B.toEndorsementBinding T.toTarget k r s.val s.property))
      ).support := hz
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz'
  obtain ⟨z₀, hz₀, hz'⟩ := hz'
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hz₀
  obtain ⟨sig, -, rfl⟩ := hz₀
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
  subst hz'
  simp only [Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
  obtain ⟨pf, hpf, sub, rfl, rfl⟩ := ht
  let q := Endorsement.Target.input S B.toEndorsementBinding T.toTarget k r sig.val sig.property
  have hvp : S.cfg.redeemSys.verify q.val.1 pf = true := hcomp q.val.1 q.val.2 q.property pf hpf
  have hvr₀ : S.scheme.verifyRedeem (B.toEndorsementBinding.params T.policy (T.orig, T.sb))
      ⟨q.val.1.nf, pf⟩ = some q.val.1.nf := by
    simp only [Endorsement.IhatScheme.scheme, commitProveIHAT, Endorsement.Binding.params,
      IhatConfig.withinCaps, T.valid.validAnchorSet, T.showCap, T.anchorCap,
      T.valid.one_le_presentationLimit, decide_true, Bool.and_self, Bool.true_and]
    exact ite_eq_left hvp
  have hvr₁ : (S.scheme.verifyRedeem (B.toEndorsementBinding.params T.policy (orig₁, sb₁))
      ⟨q.val.1.nf, pf⟩).isSome = true := by
    rw [hver, hvr₀]; rfl
  simp [ihatReqBindWin, hchk₁, T.valid, hvr₁, hdiff pf, q]

/-- **Request-free Endorsement `challengeDigest` breaks request binding (probability `1`).**
Assuming `S.cfg.redeemSys.Complete`, constant `B.challengeDigest` (`hfree`), a total non-aborting
verified-signature `sign`, `(req₁, p₁)` passes `(pol.withOrigin T.orig).checkReq`, and
`T.req ≠ req₁`, `ihatTransplantBinder` wins `ihatReqBindGame` with `succProbability = 1`. -/
theorem reqFree_endorsement_transplant_eq_one {S : Endorsement.IhatScheme C}
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (hfree : ∀ sb₀ sb₁, B.challengeDigest sb₀ = B.challengeDigest sb₁)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    {req₁ : HttpRequest Origin D} {p₁ : SignatureParams} {sb₁ : SignatureBase Origin D}
    (hchk₁ : (pol.withOrigin T.orig).checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hne : T.req ≠ req₁) :
    Experiment.succProbability
      (ihatReqBindGame S B pol T (ihatTransplantBinder T sign T.orig req₁ p₁)
        fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  ihatTransplant_eq_one hcomp B pol T sign hchk₁
    (fun _ _ => by
      simp only [Endorsement.Binding.params, Endorsement.Binding.bind,
        IhatReqBinding.toEndorsementBinding, hfree sb₁ T.sb])
    _ (fun _ => decide_eq_true hne)

/-- **Colliding `challengeDigest` breaks Endorsement request binding (probability `1`).** Assuming
`S.cfg.redeemSys.Complete`, a total non-aborting verified-signature `sign`, `(req₁, p₁)` passes
`(pol.withOrigin T.orig).checkReq` yielding `sb₁`, `B.challengeDigest T.sb = B.challengeDigest sb₁`,
and `T.req ≠ req₁`, `ihatTransplantBinder` wins `ihatReqBindGame` with `succProbability = 1`. -/
theorem colliding_digest_transplant_eq_one {S : Endorsement.IhatScheme C}
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    {req₁ : HttpRequest Origin D} {p₁ : SignatureParams} {sb₁ : SignatureBase Origin D}
    (hchk₁ : (pol.withOrigin T.orig).checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hcoll : B.challengeDigest T.sb = B.challengeDigest sb₁)
    (hne : T.req ≠ req₁) :
    Experiment.succProbability
      (ihatReqBindGame S B pol T (ihatTransplantBinder T sign T.orig req₁ p₁)
        fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  ihatTransplant_eq_one hcomp B pol T sign hchk₁
    (fun _ _ => by
      simp only [Endorsement.Binding.params, Endorsement.Binding.bind,
        IhatReqBinding.toEndorsementBinding, hcoll])
    _ (fun _ => decide_eq_true hne)

/-- **Challenge-ignoring Endorsement verifier breaks request binding (`ihatReqBindGame`
`succProbability = 1`)**, assuming `S.cfg.redeemSys.Complete`, `S.cfg.redeemSys.verify` ignores
`st.chal` (`hfree`), a total non-aborting verified-signature `sign`, `(req₁, p₁)` passes
`(pol.withOrigin T.orig).checkReq`, and `T.req ≠ req₁` — even when `B.challengeDigest` is
injective. -/
theorem chalFree_endorsement_transplant_eq_one {S : Endorsement.IhatScheme C}
    (hcomp : S.cfg.redeemSys.Complete)
    (hfree : ∀ (st : Endorsement.Statement C) (ch : C.Challenge) (pf : C.RedeemProof),
      S.cfg.redeemSys.verify { st with chal := ch } pf = S.cfg.redeemSys.verify st pf)
    (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin) (T : IhatReqTarget S B pol)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    {req₁ : HttpRequest Origin D} {p₁ : SignatureParams} {sb₁ : SignatureBase Origin D}
    (hchk₁ : (pol.withOrigin T.orig).checkReq B.bodyHash req₁ p₁ = some sb₁)
    (hne : T.req ≠ req₁) :
    Experiment.succProbability
      (ihatReqBindGame S B pol T (ihatTransplantBinder T sign T.orig req₁ p₁)
        fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  ihatTransplant_eq_one hcomp B pol T sign hchk₁
    (fun nf pf => by
      dsimp only [Endorsement.IhatScheme.scheme, commitProveIHAT, Endorsement.Binding.params,
        IhatConfig.withinCaps, IhatRedeemStmt.ofParams, IhatReqBinding.toEndorsementBinding,
        Endorsement.Binding.bind]
      have h := hfree
        ⟨T.policy.anchorSet, T.policy.issuanceContext, B.red T.orig,
          B.challengeDigest T.sb, T.policy.presentationLimit, nf⟩
        (B.challengeDigest sb₁) pf
      dsimp only at h
      exact if_congr (by rw [h]) rfl rfl)
    _ (fun _ => decide_eq_true hne)

/-- **Omitted `Content-Digest` allows HTTP body swapping (probability `1`, Endorsement).** Assuming
`S.cfg.redeemSys.Complete`, `pol` sets `requireContentDigest`, `requireStrictBodyBound`, and
`requireFullCoverage` all to `false`, `content-digest ∉ T.params.components`, a total non-aborting
verified-signature `sign`, and `T.req.body ≠ body'`, `ihatTransplantBinder` swaps `T.req.body` for
`body'` (and any `cd'`) and wins `ihatReqBindGame` with `succProbability = 1`. -/
theorem omitted_body_digest_swap_ihat_eq_one {S : Endorsement.IhatScheme C}
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D) (pol : VerifyPolicy Origin)
    (hrcd : pol.requireContentDigest = false) (hrsbb : pol.requireStrictBodyBound = false)
    (hrfc : pol.requireFullCoverage = false)
    (T : IhatReqTarget S B pol) (hcd : ComponentId.contentDigest ∉ T.params.components)
    (sign : (c : C.Com) → ProbComp {s : C.Sig // S.cfg.mint.sig.verify
      (T.policy.anchorSet[T.issuer]) (S.cfg.mint.tag c T.policy.issuanceContext) s = true})
    (cd' : Option D) {body' : OctetString} (hne : T.req.body ≠ body') :
    Experiment.succProbability
      (ihatReqBindGame S B pol T
        (ihatTransplantBinder T sign T.orig
          { T.req with contentDigest := cd', body := body' } T.params)
        fun sub _ => decide (T.req.body ≠ sub.req.body)) = 1 := by
  have hchk' : (pol.withOrigin T.orig).checkReq B.bodyHash
      { T.req with contentDigest := cd', body := body' } T.params = some T.sb :=
    (VerifyPolicy.checkReq_eq_of_not_mem_contentDigest (pol := pol.withOrigin T.orig)
      hrcd hrsbb hrfc hcd cd' body').trans T.reqOk
  exact ihatTransplant_eq_one hcomp B pol T sign hchk'
    (fun _ _ => rfl) _ (fun _ => decide_eq_true hne)

/-! ### Pre-verification nullifier-pollution DoS attack -/

/-- **Three-query nullifier-pollution DoS adversary** in `ihatReqGame` (Anchor `anchor` of `N`):
self-issues an honest Endorsement-signed request `⟨nf, pf⟩` (since `ihatReqGame` has no separate
honest-Client signing oracle), front-runs it with a bogus proof `⟨nf, badPf⟩` carrying the same
nullifier, then submits the honest `⟨nf, pf⟩`. Returns `true` iff *both* submissions were rejected
(i.e. the bogus proof denied service to the honest proof). -/
def pollutingDosAdv {N : ℕ} (S : Endorsement.IhatScheme C) (B : IhatReqBinding C Origin D)
    (orig : Origin) (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (anchor : Fin N) (req : HttpRequest Origin D) (params : SignatureParams)
    (sb : SignatureBase Origin D) (badPf : C.RedeemProof) :
    IhatReqAdversary C N Origin D Bool := fun pks => do
  let p := policy pks
  let (pend, ireq) ← ProbOracleComp.sample (S.scheme.issueReq p.issuanceContext)
  let some resp ← ProbOracleComp.query
      (IhatReqQuery.issue (Origin := Origin) (D := D) ⟨anchor, ireq, p.issuanceContext⟩)
    | pure false
  let some tok := S.scheme.finalizeIssue pend (pks anchor) p.issuanceContext resp | pure false
  let some rreq ← ProbOracleComp.sample
      (S.scheme.redeemReq tok (B.toEndorsementBinding.params p (orig, sb)) 0) | pure false
  let rBad ← ProbOracleComp.query (IhatReqQuery.submit req params ⟨rreq.nf, badPf⟩)
  let rGood ← ProbOracleComp.query (IhatReqQuery.submit req params rreq)
  pure (rBad.isNone && rGood.isNone)

omit [DecidableEq Origin] [DecidableEq D] in
/-- `pollutingDosAdv` makes at most `3` oracle queries. -/
theorem isQueryBounded_pollutingDosAdv {N : ℕ} (S : Endorsement.IhatScheme C)
    (B : IhatReqBinding C Origin D) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context)
    (anchor : Fin N) (req : HttpRequest Origin D) (params : SignatureParams)
    (sb : SignatureBase Origin D) (badPf : C.RedeemProof) (pks : Fin N → C.PK) :
    (pollutingDosAdv S B orig policy anchor req params sb badPf pks).IsQueryBounded 3 := by
  unfold pollutingDosAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 2) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure false 2
  | some _ =>
    dsimp only
    split
    · refine ProbOracleComp.isCostBounded_sample_bind fun r₁ => ?_
      cases r₁ with
      | none => exact .pure false 2
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ =>
          ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
    · exact .pure false 2

private theorem pollutingDos_outcome [DecidableEq C.Nullifier] {N : ℕ}
    {S : Endorsement.IhatScheme C} (hsig : S.cfg.mint.sig.Correct)
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (anchor : Fin N)
    (hpol : ∀ pks, (policy pks).WellFormed ∧
      (policy pks).anchorSet = [pks anchor] ∧
      withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true ∧
      withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hchk : (pol.withOrigin orig).checkReq B.bodyHash req params = some sb)
    (badPf : C.RedeemProof)
    (hbad : ∀ pks nf,
      S.scheme.verifyRedeem (B.toEndorsementBinding.params (policy pks) (orig, sb))
        ⟨nf, badPf⟩ = none)
    (order : VerifyOrder) :
    ∀ z ∈ ((ihatReqGame S B pol orig policy order (fun _ _ => false)).law
        (pollutingDosAdv S B orig policy anchor req params sb badPf)).support,
      if order = .polluting then z.1 = true ∧ z.2.rp.accepted = [] ∧ z.2.rp.seen.length = 1
      else z.1 = false ∧ z.2.rp.accepted.length = 1 := by
  intro z hz
  rw [← OracleGame.eval_exec] at hz
  simp only [OracleGame.exec, ihatReqGame, bind_assoc, pure_bind] at hz
  supp_cases hz with ⟨keys, hkeys, hz⟩
  let pks : Fin N → C.PK := fun k => (keys k).pk
  obtain ⟨hwf, haset, hsc, hac⟩ := hpol pks
  obtain ⟨hmeta, hsb⟩ := VerifyPolicy.checkReq_eq_some_iff.mp hchk
  have hka : ((keys anchor).pk, (keys anchor).sk) ∈
      (ProbComp.eval S.cfg.mint.sig.keyGen).support := by
    have hm := (ProbComp.mem_support_pi_iff _ keys).mp hkeys anchor
    simp only [Endorsement.IhatScheme.scheme, commitProveIHAT] at hm
    supp_cases hm with ⟨kp, hkp, he⟩
    rw [← he]; exact hkp
  suffices h : ∀ z ∈ (ProbComp.eval
      (((pollutingDosAdv S B orig policy anchor req params sb badPf pks).runState
        (ihatReqOracle S B pol orig policy order)).run
          ⟨keys, ⟨[]⟩, IhatRpState.empty C Origin D⟩)).support,
      if order = .polluting then z.1 = true ∧ z.2.rp.accepted = [] ∧ z.2.rp.seen.length = 1
      else z.1 = false ∧ z.2.rp.accepted.length = 1 from h z hz
  unfold pollutingDosAdv
  refine forall_mem_support_runState_bind fun pr st₁ h₁ => ?_
  obtain ⟨hpr, rfl⟩ := mem_support_runState_sample h₁
  obtain ⟨pend, ireq⟩ := pr
  have hpend : pend.c = S.cfg.mint.com.eval ⟨pend.nfKey, (policy pks).issuanceContext⟩ pend.r ∧
      ireq.c = pend.c := by
    simp only [Endorsement.IhatScheme.scheme, commitProveIHAT] at hpr
    supp_cases hpr with ⟨_, -, _, -, _, -, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  refine forall_mem_support_runState_bind fun r₀ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  simp only [StateT.run, ihatReqOracle, IHAT.omufOracle, Endorsement.IhatScheme.scheme,
    commitProveIHAT, S.acceptIssue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ← bind_pure_comp, bind_assoc, pure_bind] at h₂
  supp_cases h₂ with ⟨sig, hsigM, rfl, rfl⟩
  have hvs : S.cfg.mint.sig.verify (pks anchor)
      (S.cfg.mint.tag pend.c (policy pks).issuanceContext) sig = true := by
    rw [← hpend.2]; exact hsig ((keys anchor).pk, (keys anchor).sk) hka _ sig hsigM
  have hfin : S.scheme.finalizeIssue pend (pks anchor) (policy pks).issuanceContext sig =
      some ⟨pend.nfKey, pend.r, sig⟩ := by
    change (if S.cfg.mint.sig.verify (pks anchor)
      (S.cfg.mint.tag pend.c (policy pks).issuanceContext) sig = true
      then some (IhatToken.mk pend.nfKey pend.r sig) else none) = _
    exact ite_eq_left hvs
  simp only [hfin]
  refine forall_mem_support_runState_bind fun orr st₃ h₃ => ?_
  obtain ⟨horr, rfl⟩ := mem_support_runState_sample h₃
  let idx0 : Fin (policy pks).anchorSet.length := ⟨0, by simp [haset]⟩
  have hpk0 : (policy pks).anchorSet[idx0] = pks anchor := by simp [idx0, haset]
  have hcaps : S.cfg.withinCaps (B.toEndorsementBinding.params (policy pks) (orig, sb)) = true := by
    simp [IhatConfig.withinCaps, Endorsement.Binding.params, hsc, hac]
  have hvs0 : S.cfg.mint.sig.verify ((policy pks).anchorSet[idx0])
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨pend.nfKey, (policy pks).issuanceContext⟩ pend.r)
        (policy pks).issuanceContext) sig = true := by
    rw [hpk0, ← hpend.1]; exact hvs
  have hlast : S.NoLaterVerifier (policy pks).anchorSet idx0
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨pend.nfKey, (policy pks).issuanceContext⟩ pend.r)
        (policy pks).issuanceContext) sig := by
    intro j hj
    have hjl := j.isLt
    simp only [haset, List.length_singleton] at hjl
    simp only [idx0] at hj
    omega
  have hred := S.redeemReq_eq ⟨pend.nfKey, pend.r, sig⟩
    (B.toEndorsementBinding.params (policy pks) (orig, sb)) idx0 0
    hwf.validAnchorSet hcaps hwf.validShowIndex_zero hvs0 hlast
  rw [hred, ProbComp.eval_map, PMF.mem_support_map_iff] at horr
  obtain ⟨pf, hpf, rfl⟩ := horr
  let nf := S.cfg.deriveNf pend.nfKey (B.red orig) 0
  have hrel : S.cfg.redeemSys.rel
      (IhatRedeemStmt.ofParams (C := C)
        (B.toEndorsementBinding.params (policy pks) (orig, sb)) nf)
      ⟨idx0.val, pend.nfKey, pend.r, 0, sig⟩ :=
    (S.cfg.redeemRel_iff _ _).mpr
      ⟨hwf.validAnchorSet, hsc, hac, idx0.isLt, hwf.validShowIndex_zero, rfl, hvs0⟩
  have hvp := hcomp _ _ hrel pf hpf
  have hgood : S.scheme.verifyRedeem (B.toEndorsementBinding.params (policy pks) (orig, sb))
      ⟨nf, pf⟩ = some nf := by
    simp only [Endorsement.IhatScheme.scheme, commitProveIHAT, hcaps,
      show IHAT.validAnchorSet (B.toEndorsementBinding.params (policy pks) (orig, sb)).anchors =
        true from hwf.validAnchorSet,
      show decide (1 ≤ (B.toEndorsementBinding.params (policy pks) (orig, sb)).maxShows) =
        true from decide_eq_true hwf.one_le_presentationLimit,
      Bool.and_self, Bool.true_and]
    exact ite_eq_left hvp
  dsimp only
  refine forall_mem_support_runState_bind fun rBad st₄ h₄ => ?_
  rw [ProbOracleComp.runState_query] at h₄
  simp only [StateT.run, ihatReqOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h₄
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₄
  refine forall_mem_support_runState_bind fun rGood st₅ h₅ => ?_
  rw [ProbOracleComp.runState_query] at h₅
  simp only [StateT.run, ihatReqOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h₅
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₅
  intro z' hz'
  rw [mem_support_runState_pure hz']
  have hnf : S.cfg.deriveNf pend.nfKey
      (B.toEndorsementBinding.params (policy pks) (orig, sb)).ctxRed 0 = nf := rfl
  have hbad' : ∀ x, S.scheme.verifyRedeem
      (B.toEndorsementBinding.params (policy fun k => (keys k).pk) (orig, sb))
      ⟨x, badPf⟩ = none := hbad pks
  have hgood' : S.scheme.verifyRedeem
      (B.toEndorsementBinding.params (policy fun k => (keys k).pk) (orig, sb))
      ⟨nf, pf⟩ = some nf := hgood
  cases order <;>
    simp [ihatVerifyStep, IhatRpState.empty, parseUnverifiedIhatNf, hmeta, hsb, hnf, hbad', hgood']

/-- **Polluting nullifier store causes probability-`1` DoS.** Under `VerifyOrder.polluting`
(inserting the unverified nullifier into `seen` *before* verifying the proof), assuming
`S.cfg.mint.sig.Correct`, `S.cfg.redeemSys.Complete`, `(req, params)` passes
`(pol.withOrigin orig).checkReq`, `hpol` (for **all** `pks : Fin N → C.PK`: `WellFormed`, singleton
`anchorSet = [pks anchor]`, and both `withinCap` bounds), and a single fixed `badPf` rejected by
`verifyRedeem` for **all** `pks` and **all** `nf` (`hbad`), `pollutingDosAdv` gets the valid proof
rejected (with `accepted = []` and `seen.length = 1`) with probability `1`. -/
theorem polluting_nullifier_dos_eq_one [DecidableEq C.Nullifier] {N : ℕ}
    {S : Endorsement.IhatScheme C} (hsig : S.cfg.mint.sig.Correct)
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (anchor : Fin N)
    (hpol : ∀ pks, (policy pks).WellFormed ∧
      (policy pks).anchorSet = [pks anchor] ∧
      withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true ∧
      withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hchk : (pol.withOrigin orig).checkReq B.bodyHash req params = some sb)
    (badPf : C.RedeemProof)
    (hbad : ∀ pks nf,
      S.scheme.verifyRedeem (B.toEndorsementBinding.params (policy pks) (orig, sb))
        ⟨nf, badPf⟩ = none) :
    Pr[(ihatReqGame S B pol orig policy .polluting
        (fun dos st => dos && decide (st.rp.accepted = [] ∧ st.rp.seen.length = 1))).run
      (pollutingDosAdv S B orig policy anchor req params sb badPf)] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have ho := pollutingDos_outcome hsig hcomp B pol orig policy anchor hpol hchk badPf hbad
    .polluting z hz
  simp only [↓reduceIte] at ho
  simp [ihatReqGame, ho.1, ho.2.1, ho.2.2]

/-- **Matching safety under `VerifyOrder.fastPath`:** under the same premises as
`polluting_nullifier_dos_eq_one` (`hsig`, `hcomp`, `hchk`, `hpol` for **all** `pks` with singleton
`anchorSet = [pks anchor]`, `WellFormed`, and both `withinCap`s, and a single fixed `badPf`
rejected for **all** `pks` and `nf`), the probability that `pollutingDosAdv` reports DoS **or**
leaves `st.rp.accepted.length ≠ 1` is `0` (so the bogus proof is rejected and the valid proof is
accepted). -/
theorem fastPath_no_polluting_dos_eq_zero [DecidableEq C.Nullifier] {N : ℕ}
    {S : Endorsement.IhatScheme C} (hsig : S.cfg.mint.sig.Correct)
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (anchor : Fin N)
    (hpol : ∀ pks, (policy pks).WellFormed ∧
      (policy pks).anchorSet = [pks anchor] ∧
      withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true ∧
      withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hchk : (pol.withOrigin orig).checkReq B.bodyHash req params = some sb)
    (badPf : C.RedeemProof)
    (hbad : ∀ pks nf,
      S.scheme.verifyRedeem (B.toEndorsementBinding.params (policy pks) (orig, sb))
        ⟨nf, badPf⟩ = none) :
    Pr[(ihatReqGame S B pol orig policy .fastPath
        (fun dos st => dos || decide (st.rp.accepted.length ≠ 1))).run
      (pollutingDosAdv S B orig policy anchor req params sb badPf)] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have ho := pollutingDos_outcome hsig hcomp B pol orig policy anchor hpol hchk badPf hbad
    .fastPath z hz
  simp only [reduceCtorEq, ↓reduceIte] at ho
  simp [ihatReqGame, ho.1, ho.2]

/-- **Matching safety under `VerifyOrder.verifyFirst`:** immediate from `fastPath_equiv` and
`fastPath_no_polluting_dos_eq_zero` under the same premises (`hsig`, `hcomp`, `hchk`, `hpol` for
**all** `pks` with singleton `anchorSet = [pks anchor]`, `WellFormed`, and both `withinCap`s, and
a single fixed `badPf` rejected for **all** `pks` and `nf`), proving
`Pr[dos || (accepted.length ≠ 1)] = 0`. -/
theorem verifyFirst_no_polluting_dos_eq_zero [DecidableEq C.Nullifier] {N : ℕ}
    {S : Endorsement.IhatScheme C} (hsig : S.cfg.mint.sig.Correct)
    (hcomp : S.cfg.redeemSys.Complete) (B : IhatReqBinding C Origin D)
    (pol : VerifyPolicy Origin) (orig : Origin)
    (policy : (Fin N → C.PK) → EndorsementPolicy C.PK C.Context) (anchor : Fin N)
    (hpol : ∀ pks, (policy pks).WellFormed ∧
      (policy pks).anchorSet = [pks anchor] ∧
      withinCap S.cfg.maxShowsCap (policy pks).presentationLimit = true ∧
      withinCap S.cfg.maxAnchorsCap (policy pks).anchorSet.length = true)
    {req : HttpRequest Origin D} {params : SignatureParams} {sb : SignatureBase Origin D}
    (hchk : (pol.withOrigin orig).checkReq B.bodyHash req params = some sb)
    (badPf : C.RedeemProof)
    (hbad : ∀ pks nf,
      S.scheme.verifyRedeem (B.toEndorsementBinding.params (policy pks) (orig, sb))
        ⟨nf, badPf⟩ = none) :
    Pr[(ihatReqGame S B pol orig policy .verifyFirst
        (fun dos st => dos || decide (st.rp.accepted.length ≠ 1))).run
      (pollutingDosAdv S B orig policy anchor req params sb badPf)] = 0 := by
  rw [← fastPath_equiv]
  exact fastPath_no_polluting_dos_eq_zero hsig hcomp B pol orig policy anchor hpol hchk badPf hbad

end IhatAttacks

end MoleSpec.RequestBinding.MoleOnly
