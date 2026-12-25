module

public import MoleSpec.RequestBinding.Sender.Instances
public import MoleSpec.RequestBinding.Sender.Hiding
import CslibFrontier.Probability.PMF.Bool

/-!
# Necessity and sharpness counterexamples

Each of the core sender-binding requirements below is necessary. This module gives explicit,
query-bounded adversaries achieving probability (or distinguishing advantage) `1` — or
`1 - sameSaltBindAdv` for compressing commitments — whenever a requirement is dropped, for **any**
complete `AuthScheme` (covering MACs, randomized signatures, and out-of-band lookups — not only
deterministic MACs). (Separate counterexamples for dropping `rp.msch` unforgeability in
`Mode.commit`, `enc` injectivity in `hiding_prf`, a public constant salt `SaltSource.const`, or the
`used` replay check are not included here.)

1. `unbound_resign` (3 queries, `isQueryBounded_resignAttacker`): in `Mode.unbound`, a corrupt
   sender `e` redeems honest sender `j`'s receipt under its own credentials with probability `1`.
   `const_commit_resign` proves the same in `Mode.commit` when the commitment is constant (and
   `colliding_commit_resign` when it collides pointwise on `j` and `e` for every `ck` and salt),
   and `unbound_strip_unauth` (3 queries, `isQueryBounded_stripAttacker`) shows an unauthenticated
   request (`none`) also redeems `j`'s receipt with probability `1` when `allowUnauth = true`.
2. `same_ident_resign` (3 queries): whenever `ident (.honest j) = ident (.corrupt e)` (for
   example, a signer-chosen key identifier, or two authentication methods without a method label,
   `cross_method_resign`), `e` redeems `j`'s receipt with probability `1` in **every** mode
   (both `Mode.keep` and `Mode.commit`).
3. `headers_only_swap` (6 queries, `isQueryBounded_swapAttacker`): for `headersOnlyAuth` (HTTP
   Message Signatures omitting `Content-Digest`, or DPoP), an attacker swaps a different receipt
   body under a seen proof `σ` and breaks `Vouched` (and `VouchedBody`, `headers_only_swap_body`)
   with probability `1`, in every mode. Note that `swapAttacker` submits `σ` to the RP only
   **once** (intercepting `j`'s authenticated POST before delivery), so even an RP that rejects
   repeated `jti` values is vulnerable on the first use; `jti` tracking blocks only reuse after
   `j`'s own POST has arrived.
4. `bearer_swap` (6 queries): for `bearerAuth` (cookies and bearer tokens — and `bearerScheme`
   even under an arbitrary `covers` projection, `bearerScheme_swap_body`), observing one
   authenticated request lets an attacker deliver a different receipt under `j`'s token with
   probability `1`.
5. `unsalted_breaks_hiding` (1 query, `isQueryBounded_unsaltedAttacker`): without a secret salt
   (`H.com` ignores the salt), when `h ck id₀ ≠ h ck id₁` for every `ck` in `H.keyGen`'s support,
   the Moderator distinguishes `id₀` from `id₁` with advantage `1` (and guessing probability `1`,
   `unsalted_breaks_hiding_guess`).
6. `shared_key_breaks_hiding` (1 query, `isQueryBounded_sharedKeyAttacker`): if `k_rp = k`
   (reusing the shared RP–Moderator key), the Moderator recomputes `salt = F k (enc nonce)` and
   distinguishes `id₀` from `id₁` with advantage `1` (and guessing probability `1`,
   `shared_key_breaks_hiding_guess`) under a support-wide non-collision premise `hne` (stronger
   than computational binding, and not guaranteed for compressing hashes such as SHA-256 over
   `2 ^ 256` keys/salts). Assuming only `id₀ ≠ id₁`, `shared_key_breaks_hiding_eq` gives exact
   advantage `1 - sameSaltBindAdv H (sharedKeyCollRed ...)` (and `shared_key_breaks_hiding_ge`
   gives `≥ 1 - Pr[bindingExperiment]`), applying directly to `draftHashCommitment` with SHA-256.
7. `repeated_salt_breaks_hiding` (2 queries, `isQueryBounded_repeatedSaltAttacker`): even if the
   salt is kept secret from the Moderator, reusing one salt across two distinct nonces `n₀ ≠ n₁`
   (`SaltSource.fixed`) gives advantage `1` under a support-wide non-collision premise `hne`
   (again stronger than computational binding and not guaranteed for compressing SHA-256).
   Assuming only `n₀ ≠ n₁` and `id₀ ≠ id₁`, `repeated_salt_breaks_hiding_eq` gives exact advantage
   `1 - sameSaltBindAdv H (repeatedSaltCollRed ...)` (and `repeated_salt_breaks_hiding_ge` gives
   `≥ 1 - Pr[bindingExperiment]`).
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Shared support helper for `SaltSource.Consistent` -/

/-- Two consecutive calls to `computeCom` at the same nonce for optional senders with equal
optional derived identifiers produce the same optional commitment when `rp.salts` is consistent
(covering both authenticated `some _` and unauthenticated `none` requests in every mode). -/
theorem computeCom_same_of_consistent {R : RpTypes} {J E : Type}
    {rp : RpConfig R} {ident : Principal J E → R.SenderId} {ck : R.CK}
    {SInv : R.SaltSt → (ℕ → Option R.Salt) → Prop}
    (hstep : ∀ st tbl n, SInv st tbl → ∀ z ∈ (ProbComp.eval (rp.salts.get n st)).support,
      (∀ r₀, tbl n = some r₀ → z.1 = r₀) ∧ SInv z.2 (Function.update tbl n (some z.1)))
    {ss₀ ss₁ ss₂ : R.SaltSt} {tbl : ℕ → Option R.Salt} (hS : SInv ss₀ tbl)
    {n : ℕ} {who₁ who₂ : Option (Principal J E)} (hid : who₁.map ident = who₂.map ident)
    {c₁ c₂ : Option R.Com} {r₁ r₂ : Option R.Salt}
    (h₁ : (c₁, r₁, ss₁) ∈ (ProbComp.eval (computeCom rp ident ck n who₁ ss₀)).support)
    (h₂ : (c₂, r₂, ss₂) ∈ (ProbComp.eval (computeCom rp ident ck n who₂ ss₁)).support) :
    c₁ = c₂ := by
  unfold computeCom at h₁ h₂
  cases hm : rp.mode with
  | keep | unbound =>
    simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
    exact h₁.1.trans h₂.1.symm
  | commit =>
    simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
    obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := h₁
    obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := h₂
    have hS₁ := (hstep ss₀ tbl n hS (s₁, ss₁) hs₁).2
    have hseq : s₂ = s₁ := (hstep ss₁ _ n hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)
    rw [hseq, hid]
  | commitOmitUnauth =>
    cases who₁ with
    | none =>
      cases who₂ with
      | none =>
        simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
        exact h₁.1.trans h₂.1.symm
      | some _ => simp at hid
    | some p₁ =>
      cases who₂ with
      | none => simp at hid
      | some p₂ =>
        simp only [Option.map_some, Option.some.injEq] at hid
        simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
        obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := h₁
        obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := h₂
        have hS₁ := (hstep ss₀ tbl n hS (s₁, ss₁) hs₁).2
        have hseq : s₂ = s₁ := (hstep ss₁ _ n hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)
        rw [hseq, hid]

/-! ### 1 & 2. Re-signing and unauthenticated-stripping attacks (Property 1) -/

section Resign

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Three-query attacker that triggers a challenge for `orig`, obtains the Moderator's receipt for
`pb`, and posts it as `target` with header `h` and no sender evidence. -/
def postFromAttacker (orig target : Option (Principal J E)) (h : R.Hdr) (pb : PresentationBinding) :
    Adversary R J E PS Ev Unit := fun _ => do
  let (n, c?, sc) ← ProbOracleComp.query (spec := Spec R J E Ev) (.challenge orig)
  let rc? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n c? sc pb)
  match rc? with
  | none => pure ()
  | some rc => do
    let _ ← ProbOracleComp.query (spec := Spec R J E Ev)
      (.post target ⟨h, ⟨n, c?, sc, pb, rc⟩⟩ none)
    pure ()

/-- Three-query attacker that triggers a challenge for honest sender `j`, obtains the Moderator's
receipt for `pb`, and posts it as `target` with no evidence. -/
def postAsAttacker (j : J) (target : Option (Principal J E)) (h : R.Hdr)
    (pb : PresentationBinding) : Adversary R J E PS Ev Unit :=
  postFromAttacker (some (.honest j)) target h pb

/-- The re-signing attacker: posts honest sender `j`'s receipt as corrupt sender `e`. -/
def resignAttacker (j : J) (e : E) (h : R.Hdr) (pb : PresentationBinding) :
    Adversary R J E PS Ev Unit :=
  postAsAttacker j (some (.corrupt e)) h pb

/-- The credential-stripping attacker: posts honest sender `j`'s receipt on an unauthenticated
request (`none`). -/
def stripAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding) :
    Adversary R J E PS Ev Unit :=
  postAsAttacker j none h pb

/-- `postFromAttacker` makes at most `3` queries. -/
theorem isQueryBounded_postFromAttacker (orig target : Option (Principal J E)) (h : R.Hdr)
    (pb : PresentationBinding) (pub : Pub R PS) :
    (postFromAttacker (Ev := Ev) orig target h pb pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rc? => ?_
  cases rc? with
  | none => exact .pure () 1
  | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- `postAsAttacker` makes at most `3` queries. -/
theorem isQueryBounded_postAsAttacker (j : J) (target : Option (Principal J E)) (h : R.Hdr)
    (pb : PresentationBinding) (pub : Pub R PS) :
    (postAsAttacker (Ev := Ev) j target h pb pub).IsQueryBounded 3 :=
  isQueryBounded_postFromAttacker (some (.honest j)) target h pb pub

/-- `resignAttacker` makes at most `3` queries. -/
theorem isQueryBounded_resignAttacker (j : J) (e : E) (h : R.Hdr) (pb : PresentationBinding)
    (pub : Pub R PS) : (resignAttacker (Ev := Ev) j e h pb pub).IsQueryBounded 3 :=
  isQueryBounded_postAsAttacker j (some (.corrupt e)) h pb pub

/-- `stripAttacker` makes at most `3` queries. -/
theorem isQueryBounded_stripAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding)
    (pub : Pub R PS) : (stripAttacker (E := E) (Ev := Ev) j h pb pub).IsQueryBounded 3 :=
  isQueryBounded_postAsAttacker j none h pb pub

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

private theorem postFrom_accepts (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (orig target : Option (Principal J E)) (h : R.Hdr)
    (htarget : ∀ j', target ≠ some (.honest j'))
    (hallow : (rp.allowUnauth || target.isSome) = true)
    (hkeep : rp.mode = .keep → target.map sa.ident = orig.map sa.ident)
    (hcomEq : ∀ ck ss₀, ss₀ ∈ (ProbComp.eval rp.salts.init).support →
      ∀ c₁ r₁ ss₁, (c₁, r₁, ss₁) ∈
        (ProbComp.eval (computeCom rp sa.ident ck 0 orig ss₀)).support →
      ∀ c₂ r₂ ss₂, (c₂, r₂, ss₂) ∈
        (ProbComp.eval (computeCom rp sa.ident ck 0 target ss₁)).support → c₁ = c₂) :
    ∀ z ∈ (law rp sa (postFromAttacker orig target h (rp.computePresBind h))).support,
      ∃ e ∈ z.2.rp.log, e.sender = target ∧
        z.2.rp.chal e.req.body.nonce = some orig := by
  intro z hz
  simp only [law, OracleGame.law, game, initAt, postFromAttacker, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨ps, ⟨ck, -, ak, hak, sk, -, ss₀, hss₀, rfl⟩, ⟨⟨n, c₁, sc⟩, st₁⟩, hq₁,
    ⟨rc?, st₂⟩, hq₂, hq₃⟩ := hz
  -- Step 1: challenge
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨c₁', r₁, ss₁⟩, hc₁, ⟨sc', a₁⟩, hsc, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIssSc, ha₁⟩ := Auth.mem_support_step_issue.mp hsc
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc ha₁
  subst ha₁
  -- Step 2: moderate
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₂
  obtain ⟨⟨okM, a₂⟩, hokM, hq₂⟩ := hq₂
  obtain ⟨hVerM, ha₂⟩ := Auth.mem_support_step_verify.mp hokM
  dsimp only [Auth.Verdict] at hVerM ha₂
  have hokMT : okM = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 c₁) sc hIssSc _ (by simp) okM hVerM
  subst hokMT ha₂
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨rc, a₃⟩, hrc, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc
  dsimp only [Auth.Issues] at hIssRc ha₃
  subst ha₃
  -- Step 3: post
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨okP, st₃⟩, hp, rfl⟩ := hq₃
  simp only [OracleGame.oracleLaw, oracle, postOracle] at hp
  have hguard : ∀ s : RpState R J E, s.used = [] → s.chal 0 = some orig →
      postEarlyReject rp sa.ident s target
        ⟨h, ⟨0, c₁, sc, rp.computePresBind h, rc⟩⟩ = false := by
    intro s hu hc
    rw [postEarlyReject_eq_false_iff]
    refine ⟨by simp [hu], hallow, ?_,
      fun hm => computeCom_commit_isSome hm hc₁, fun _ => rfl⟩
    unfold keepGuard
    cases hm : rp.mode with
    | keep => simp [hc, hkeep hm]
    | commit | commitOmitUnauth | unbound => rfl
  rw [hguard _ rfl (by simp [RpState.afterChallenge]), ite_eq_right (by simp)] at hp
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨c₂, r₂, ss₂⟩, hc₂, hp⟩ := hp
  have hce : c₁ = c₂ := hcomEq ck ss₀ hss₀ c₁ r₁ ss₁ hc₁ c₂ r₂ ss₂ hc₂
  dsimp only at hp
  simp only [hce, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, sA'⟩, hok3, hp⟩ := hp
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init, hce] at hIssRc
  have hok1T : ok1 = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 c₂) sc (hce ▸ hIssSc) _ (by simp) ok1 hVer1
  have hok2T : ok2 = true :=
    hmsch.verify_of_issue ak hak _ () (.receipt 0 c₂ sc (rp.computePresBind h)) rc hIssRc _
      (by simp) ok2 hVer2
  have hok3T : ok3 = true := by
    unfold verifySender at hok3
    cases target with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
      exact hok3.1
    | some p =>
      cases p with
      | honest j' => exact absurd rfl (htarget j')
      | corrupt _ =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
        exact hok3.1
  simp only [hok1T, hok2T, hok3T, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact ⟨⟨target, ⟨h, ⟨0, c₂, sc, rp.computePresBind h, rc⟩⟩⟩, List.mem_cons_self, rfl,
    by simp [RpState.afterChallenge, RpState.afterAccept]⟩

/-- **Necessity 1: without sender binding, another party redeems an honest sender's receipt.**
In `Mode.unbound`, for any complete `rp.msch` and any sender authenticator `sa` (even with
`DistinctIds`, `CoversRequest`, and `checkPresBind = true`), `resignAttacker` breaks `Bound` with
probability `1`. -/
theorem unbound_resign [DecidableEq E] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .unbound) (hmsch : rp.msch.Complete) (j : J) (e : E) (h : R.Hdr) :
    Pr[bindingExp rp sa (resignAttacker j e h (rp.computePresBind h))] = 1 := by
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hb => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j))
    (some (.corrupt e)) h (fun _ => by simp) (by simp)
    (fun hk => by rw [hmode] at hk; cases hk)
    (fun _ _ _ _ _ _ h₁ _ _ _ h₂ => by
      simp only [computeCom, hmode, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm) z hz
  have := hb acc hmem
  rw [hch, hsend] at this
  cases this

/-- In `Mode.commit`, for any complete `rp.msch`, a constant commitment (`com = fun _ _ _ => c₀`,
placing nothing about the sender in the spend context) also lets `resignAttacker` break `Bound`
with probability `1`. -/
theorem const_commit_resign [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (c₀ : R.Com) (hconst : ∀ ck x r, rp.commit.com ck x r = c₀)
    (hmsch : rp.msch.Complete) (j : J) (e : E) (h : R.Hdr) :
    Pr[bindingExp rp sa (resignAttacker j e h (rp.computePresBind h))] = 1 := by
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hb => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j))
    (some (.corrupt e)) h (fun _ => by simp) (by simp)
    (fun hk => by rw [hmode] at hk; cases hk)
    (fun _ _ _ _ _ _ h₁ _ _ _ h₂ => by
      simp only [computeCom, hmode, hconst, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
      obtain ⟨_, -, rfl, -, -⟩ := h₁
      obtain ⟨_, -, rfl, -, -⟩ := h₂
      rfl) z hz
  have := hb acc hmem
  rw [hch, hsend] at this
  cases this

/-- In `Mode.commit`, for any complete `rp.msch` and consistent `rp.salts`, if `rp.commit.com`
collides on `some (sa.ident (.honest j))` and `some (sa.ident (.corrupt e))` for every commitment
key `ck` and salt `r`, `resignAttacker` breaks `Bound` with probability `1`. -/
theorem colliding_commit_resign [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (j : J) (e : E)
    (hcoll : ∀ ck r, rp.commit.com ck (some (sa.ident (.honest j))) r =
      rp.commit.com ck (some (sa.ident (.corrupt e))) r) (h : R.Hdr) :
    Pr[bindingExp rp sa (resignAttacker j e h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hb => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j))
    (some (.corrupt e)) h (fun _ => by simp) (by simp)
    (fun hk => by rw [hmode] at hk; cases hk)
    (fun ck ss₀ hss₀ _ _ ss₁ h₁ _ _ ss₂ h₂ => by
      simp only [computeCom, hmode, Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h₁ h₂
      obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := h₁
      obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := h₂
      have hS₁ := (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (s₁, ss₁) hs₁).2
      have hseq : s₂ = s₁ := (hSstep ss₁ _ 0 hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)
      rw [hseq, hcoll ck s₁]) z hz
  have := hb acc hmem
  rw [hch, hsend] at this
  cases this

/-- **Necessity of reserving `"none"` (authenticated → unauthenticated, `Pr = 1`).** In
`Mode.commit` with `allowUnauth = true`, if `rp.commit.com` fails to separate `some (ident
(.honest j))` from the unauthenticated sentinel `none`, `stripAttacker` redeems `j`'s receipt on an
unauthenticated request with probability `1`. -/
theorem unreserved_sentinel_strip (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hallow : rp.allowUnauth = true) (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent)
    (j : J) (hcoll : ∀ ck r, rp.commit.com ck (some (sa.ident (.honest j))) r =
      rp.commit.com ck none r) (h : R.Hdr) :
    Pr[unauthExp rp sa (stripAttacker j h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hr => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j)) none h
    (fun _ => by simp) (by simp [hallow]) (fun hk => by rw [hmode] at hk; cases hk)
    (fun ck ss₀ hss₀ _ _ ss₁ h₁ _ _ ss₂ h₂ => by
      simp only [computeCom, hmode, Option.map_some, Option.map_none, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h₁ h₂
      obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := h₁
      obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := h₂
      have hS₁ := (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (s₁, ss₁) hs₁).2
      have hseq : s₂ = s₁ := (hSstep ss₁ _ 0 hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)
      rw [hseq, hcoll ck s₁]) z hz
  exact hr acc hmem hsend (.honest j) hch

/-- **Necessity of reserving `"none"` (unauthenticated → authenticated, `Pr = 1`).** In
`Mode.commit`, if `rp.commit.com` fails to separate `none` from `some (ident (.corrupt e))`,
corrupt sender `e` redeems an unauthenticated challenge's receipt under its own credentials with
probability `1` (breaking `RejectsAuthForUnauth`, even when `allowUnauth = false`). -/
theorem unreserved_sentinel_upgrade (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (e : E)
    (hcoll : ∀ ck r, rp.commit.com ck none r =
      rp.commit.com ck (some (sa.ident (.corrupt e))) r) (h : R.Hdr) :
    Pr[authForUnauthExp rp sa
      (postFromAttacker none (some (.corrupt e)) h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hr => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch none (some (.corrupt e)) h
    (fun _ => by simp) (by simp) (fun hk => by rw [hmode] at hk; cases hk)
    (fun ck ss₀ hss₀ _ _ ss₁ h₁ _ _ ss₂ h₂ => by
      simp only [computeCom, hmode, Option.map_some, Option.map_none, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h₁ h₂
      obtain ⟨⟨s₁, _⟩, hs₁, rfl, -, rfl⟩ := h₁
      obtain ⟨⟨s₂, _⟩, hs₂, rfl, -, rfl⟩ := h₂
      have hS₁ := (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (s₁, ss₁) hs₁).2
      have hseq : s₂ = s₁ := (hSstep ss₁ _ 0 hS₁ (s₂, ss₂) hs₂).1 s₁ (by simp)
      rw [hseq, hcoll ck s₁]) z hz
  exact hr acc hmem (.corrupt e) hsend hch

/-- In `Mode.unbound` with `allowUnauth = true`, for any complete `rp.msch`, stripping the sender
credential lets an unauthenticated request (`none`) redeem honest sender `j`'s receipt with
probability `1`. -/
theorem unbound_strip_unauth (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .unbound) (hallow : rp.allowUnauth = true)
    (hmsch : rp.msch.Complete) (j : J) (h : R.Hdr) :
    Pr[unauthExp rp sa (stripAttacker j h (rp.computePresBind h))] = 1 := by
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hr => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j)) none h
    (fun _ => by simp) (by simp [hallow]) (fun hk => by rw [hmode] at hk; cases hk)
    (fun _ _ _ _ _ _ h₁ _ _ _ h₂ => by
      simp only [computeCom, hmode, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm) z hz
  exact hr acc hmem hsend (.honest j) hch

/-- **Necessity 2: colliding sender identifiers break binding in every mode.** Whenever
`sa.ident (.honest j) = sa.ident (.corrupt e)` (for example, a signer-chosen key identifier),
`resignAttacker` breaks `Bound` with probability `1` in every mode (for any complete `rp.msch` and
consistent `rp.salts`). -/
theorem same_ident_resign [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmsch : rp.msch.Complete)
    (hcons : rp.salts.Consistent) (j : J) (e : E)
    (hsame : sa.ident (.honest j) = sa.ident (.corrupt e)) (h : R.Hdr) :
    Pr[bindingExp rp sa (resignAttacker j e h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hb => ?_
  obtain ⟨acc, hmem, hsend, hch⟩ := postFrom_accepts rp sa hmsch (some (.honest j))
    (some (.corrupt e)) h (fun _ => by simp) (by simp) (fun _ => by simp [hsame])
    (fun ck ss₀ hss₀ _ _ _ h₁ _ _ _ h₂ =>
      computeCom_same_of_consistent hSstep (hSinit ss₀ hss₀) (by simp [hsame]) h₁ h₂) z hz
  have := hb acc hmem
  rw [hch, hsend] at this
  cases this

/-- **Cross-method identifier collision.** For any `methodOf` and `rawOf` (in particular, even when
`MethodSeparated`), any complete `rp.msch`, and any consistent `rp.salts`, omitting the method
label and setting `sa.ident = rawOf` lets `e` redeem `j`'s receipt with probability `1` whenever
`rawOf (.honest j) = rawOf (.corrupt e)`. (The unused premise `_hdiff` guards that `j` and `e` use
distinct authentication methods.) -/
theorem cross_method_resign [DecidableEq E] {Method : Type} (rp : RpConfig R)
    (scheme : AuthScheme J SK PS Covered Ev) (covers : Request R.Hdr R.Com R.Tag → Covered)
    (methodOf : Principal J E → Method) (rawOf : Principal J E → R.SenderId)
    (j : J) (e : E)
    (_hdiff : methodOf (.honest j) ≠ methodOf (.corrupt e))
    (hraw : rawOf (.honest j) = rawOf (.corrupt e))
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (h : R.Hdr) :
    Pr[bindingExp rp ⟨scheme, rawOf, covers⟩
      (resignAttacker j e h (rp.computePresBind h))] = 1 :=
  same_ident_resign rp ⟨scheme, rawOf, covers⟩ hmsch hcons j e hraw h

end Resign

/-! ### 3 & 4. Receipt-swap attacks (Property 2) -/

section Swap

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Six-query body-swap attacker against honest sender `j` (both spends reuse the same `pb`,
typically `rp.computePresBind h`, because `pb` is fixed before the receipt exists and cannot cover
`rc`; note that if a fresh per-presentation blind is covered by a headers-only signature, swapping
across *distinct* blinds is blocked by `checkPresBind`, whereas paying a second challenge with the
same `pb` is not):
1. obtain challenge `(n₁, c₁, sc₁)` for `j` and moderate it with `pb` to `rc₁`;
2. have `j` authenticate `⟨h, ⟨n₁, c₁, sc₁, pb, rc₁⟩⟩`, obtaining evidence `σ`;
3. obtain a second challenge `(n₂, c₂, sc₂)` for `j` and moderate it with `pb` to `rc₂`;
4. post `⟨h, ⟨n₂, c₂, sc₂, pb, rc₂⟩⟩` as `j` reusing `σ` (presenting `σ` to the RP only once). -/
def swapAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding) :
    Adversary R J E PS Ev Unit := fun _ => do
  let (n₁, c₁, sc₁) ← ProbOracleComp.query (spec := Spec R J E Ev) (.challenge (some (.honest j)))
  let rc₁? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n₁ c₁ sc₁ pb)
  match rc₁? with
  | none => pure ()
  | some rc₁ => do
    let σ ← ProbOracleComp.query (spec := Spec R J E Ev) (.authn j ⟨h, ⟨n₁, c₁, sc₁, pb, rc₁⟩⟩)
    let (n₂, c₂, sc₂) ← ProbOracleComp.query (spec := Spec R J E Ev)
      (.challenge (some (.honest j)))
    let rc₂? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n₂ c₂ sc₂ pb)
    match rc₂? with
    | none => pure ()
    | some rc₂ => do
      let _ ← ProbOracleComp.query (spec := Spec R J E Ev)
        (.post (some (.honest j)) ⟨h, ⟨n₂, c₂, sc₂, pb, rc₂⟩⟩ (some σ))
      pure ()

/-- `swapAttacker` makes at most `6` queries. -/
theorem isQueryBounded_swapAttacker (j : J) (h : R.Hdr) (pb : PresentationBinding)
    (pub : Pub R PS) : (swapAttacker (E := E) (Ev := Ev) j h pb pub).IsQueryBounded 6 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 5) fun ⟨_, _, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 4) fun rc₁? => ?_
  cases rc₁? with
  | none => exact .pure () 4
  | some _ =>
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun _ => ?_
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _, _⟩ => ?_
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rc₂? => ?_
    cases rc₂? with
    | none => exact .pure () 1
    | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- General body-swap theorem: for any complete `rp.msch` and consistent `rp.salts`, whenever
evidence issued by `sa.scheme` for `⟨h, b₁⟩` also verifies for `⟨h, b₂⟩`, `swapAttacker` breaks
`VouchedBody` with probability `1` in **every** mode (including `Mode.keep` and `Mode.commit`). -/
theorem swap_breaks_vouchedBody (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (j : J) (h : R.Hdr)
    (hreuse : ∀ sk ∈ (ProbComp.eval sa.scheme.keyGen).support,
      ∀ (b₁ b₂ : Body R.Com R.Tag) (σ : Ev),
        σ ∈ (ProbComp.eval (sa.scheme.issue (sk.2 j) [] j (sa.covers ⟨h, b₁⟩))).support →
        ∀ ok ∈ (ProbComp.eval (sa.scheme.verify (sk.2 j) [⟨j, sa.covers ⟨h, b₁⟩, σ⟩]
          j (sa.covers ⟨h, b₂⟩) σ)).support, ok = true) :
    Pr[vouchedBodyExp rp sa (swapAttacker j h (rp.computePresBind h))] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hv => ?_
  simp only [law, OracleGame.law, game, initAt, swapAttacker, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨ps, ⟨ck, -, ak, hak, sk, hsk, ss₀, hss₀, rfl⟩,
    ⟨⟨n₁, c₁, sc₁⟩, st₁⟩, hq₁, ⟨rc₁?, st₂⟩, hq₂, hrest⟩ := hz
  -- 1. challenge 0
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨c₁', r₁, ss₁⟩, hc₁, ⟨sc₁', a₁⟩, hsc₁, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIss₁, ha₁⟩ := Auth.mem_support_step_issue.mp hsc₁
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIss₁ ha₁
  subst ha₁
  have hS₁ : ∃ tbl₁, SInv ss₁ tbl₁ := by
    unfold computeCom at hc₁
    cases hm : rp.mode with
    | keep | unbound =>
      simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₁
      exact ⟨fun _ => none, hc₁.2.2 ▸ hSinit ss₀ hss₀⟩
    | commit | commitOmitUnauth =>
      simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₁
      obtain ⟨⟨s, t⟩, hs, -, -, rfl⟩ := hc₁
      exact ⟨_, (hSstep ss₀ _ 0 (hSinit ss₀ hss₀) (s, ss₁) hs).2⟩
  obtain ⟨tbl₁, hS₁⟩ := hS₁
  -- 2. moderate 0
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₂
  obtain ⟨⟨okM₁, a₂⟩, hokM₁, hq₂⟩ := hq₂
  obtain ⟨hVerM₁, ha₂⟩ := Auth.mem_support_step_verify.mp hokM₁
  have hokM₁T : okM₁ = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 c₁) sc₁ hIss₁ _ (by simp) okM₁ hVerM₁
  dsimp only at ha₂
  subst hokM₁T ha₂
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨rc₁, a₃⟩, hrc₁, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨-, ha₃⟩ := Auth.mem_support_step_issue.mp hrc₁
  dsimp only at ha₃; subst ha₃
  -- 3. authn on body 1
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at hrest
  obtain ⟨⟨σ, st₃⟩, hq₃, ⟨⟨n₂, c₂, sc₂⟩, st₄⟩, hq₄, ⟨rc₂?, st₅⟩, hq₅, hq₆⟩ := hrest
  simp only [OracleGame.oracleLaw, oracle, authnOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨σ', sA₁⟩, hσ, h3⟩ := hq₃
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨hIssσ, hsA₁⟩ := Auth.mem_support_step_issue.mp hσ
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssσ hsA₁
  subst hsA₁
  -- 4. challenge 1
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.afterChallenge, Nat.zero_add,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₄
  obtain ⟨⟨c₂', r₂, ss₂⟩, hc₂, ⟨sc₂', a₄⟩, hsc₂, h4⟩ := hq₄
  simp only [Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h4
  obtain ⟨hIss₂, ha₄⟩ := Auth.mem_support_step_issue.mp hsc₂
  dsimp only [Auth.Issues] at hIss₂ ha₄
  subst ha₄
  -- 5. moderate 1
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₅
  obtain ⟨⟨okM₂, a₅⟩, hokM₂, hq₅⟩ := hq₅
  obtain ⟨hVerM₂, ha₅⟩ := Auth.mem_support_step_verify.mp hokM₂
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init] at hIss₂
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVerM₂
  have hokM₂T : okM₂ = true :=
    hmsch.verify_of_issue ak hak _ () (.spend 1 c₂) sc₂ hIss₂ _ (by simp) okM₂ hVerM₂
  dsimp only at ha₅; subst hokM₂T ha₅
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₅
  obtain ⟨⟨rc₂, a₆⟩, hrc₂, h5⟩ := hq₅
  simp only [Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨hIssRc₂, ha₆⟩ := Auth.mem_support_step_issue.mp hrc₂
  dsimp only [Auth.Issues] at hIssRc₂ ha₆; subst ha₆
  -- 6. post body 2 with σ
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₆
  obtain ⟨⟨okP, st₆⟩, hp, rfl⟩ := hq₆
  simp only [OracleGame.oracleLaw, oracle, postOracle] at hp
  have hguard : ∀ s : RpState R J E, s.used = [] → s.chal 1 = some (some (.honest j)) →
      postEarlyReject rp sa.ident s (some (.honest j))
        ⟨h, ⟨1, c₂, sc₂, rp.computePresBind h, rc₂⟩⟩ = false := by
    intro s hu hc
    rw [postEarlyReject_eq_false_iff]
    refine ⟨by simp [hu], by simp, ?_,
      fun hm => computeCom_commit_isSome hm hc₂, fun _ => rfl⟩
    unfold keepGuard; cases rp.mode <;> simp [hc]
  rw [hguard _ (by simp) (by simp), ite_eq_right (by simp)] at hp
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨c₃, r₃, ss₃⟩, hc₃, hp⟩ := hp
  have hce : c₂ = c₃ := computeCom_same_of_consistent hSstep hS₁ rfl hc₂ hc₃
  dsimp only at hp
  simp only [hce, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨ok1, a₇⟩, hok1, ⟨ok2, a₈⟩, hok2, ⟨ok3, sA₂⟩, hok3, hp⟩ := hp
  obtain ⟨hVer1, ha₇⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₇; subst ha₇
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init, hce] at hIssRc₂
  have hok1T : ok1 = true :=
    hmsch.verify_of_issue ak hak _ () (.spend 1 c₃) sc₂ (hce ▸ hIss₂) _ (by simp) ok1 hVer1
  have hok2T : ok2 = true :=
    hmsch.verify_of_issue ak hak _ () (.receipt 1 c₃ sc₂ (rp.computePresBind h)) rc₂ hIssRc₂ _
      (by simp) ok2 hVer2
  simp only [verifySender] at hok3
  obtain ⟨hVer3, -⟩ := Auth.mem_support_step_verify.mp hok3
  have hok3T : ok3 = true :=
    hreuse sk hsk ⟨0, c₁, sc₁, rp.computePresBind h, rc₁⟩
      ⟨1, c₃, sc₂, rp.computePresBind h, rc₂⟩ σ hIssσ ok3
      (by simpa [Auth.Verdict] using hVer3)
  simp only [hok1T, hok2T, hok3T, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  obtain ⟨req, hsent, hbody⟩ := hv
    ⟨some (.honest j), ⟨h, ⟨1, c₃, sc₂, rp.computePresBind h, rc₂⟩⟩⟩
    List.mem_cons_self j rfl
  simp only [RpState.afterAccept, List.mem_singleton, Prod.mk.injEq] at hsent
  rw [hsent.2] at hbody
  simp only [Body.mk.injEq] at hbody
  exact absurd hbody.1 (by decide)

/-- `Pr[vouchedBodyExp] = 1` implies `Pr[vouchedExp] = 1`. -/
theorem pr_vouchedExp_eq_one_of_body [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) {β : Type} (A : Adversary R J E PS Ev β)
    (h : Pr[vouchedBodyExp rp sa A] = 1) : Pr[vouchedExp rp sa A] = 1 :=
  le_antisymm (Probability.PMF.toReal_apply_le_one _ _)
    (h ▸ pr_exp_mono fun _ _ hw => decide_eq_true fun hv =>
      of_decide_eq_true hw hv.vouchedBody)

/-- **Necessity 3 (body level): headers-only proofs (RFC 9421 without `Content-Digest`, DPoP) fail
`VouchedBody` with probability `1`.** Holds for any complete `rp.msch`, any complete `scheme`
(including randomized signatures), and any consistent `rp.salts`, in every binding mode. -/
theorem headers_only_swap_body [DecidableEq R.Hdr] (rp : RpConfig R)
    (scheme : AuthScheme J SK PS R.Hdr Ev) (ident : Principal J E → R.SenderId)
    (hmsch : rp.msch.Complete) (hsch : scheme.Complete) (hcons : rp.salts.Consistent)
    (j : J) (h : R.Hdr) :
    Pr[vouchedBodyExp rp (headersOnlyAuth scheme ident)
      (swapAttacker j h (rp.computePresBind h))] = 1 :=
  swap_breaks_vouchedBody rp (headersOnlyAuth scheme ident) hmsch hcons j h
    fun sk hsk _ _ σ hσ ok hok =>
      hsch.verify_of_issue sk hsk [] j h σ hσ [⟨j, h, σ⟩] (by simp) ok hok

/-- **Necessity 3: headers-only proofs (RFC 9421 without `Content-Digest`, DPoP) fail `Vouched`
with probability `1`.** Holds for any complete `rp.msch`, any complete `scheme`, and any consistent
`rp.salts`, in every binding mode. -/
theorem headers_only_swap [DecidableEq R.Hdr] (rp : RpConfig R)
    (scheme : AuthScheme J SK PS R.Hdr Ev) (ident : Principal J E → R.SenderId)
    (hmsch : rp.msch.Complete) (hsch : scheme.Complete) (hcons : rp.salts.Consistent)
    (j : J) (h : R.Hdr) :
    Pr[vouchedExp rp (headersOnlyAuth scheme ident)
      (swapAttacker j h (rp.computePresBind h))] = 1 :=
  pr_vouchedExp_eq_one_of_body rp _ _
    (headers_only_swap_body rp scheme ident hmsch hsch hcons j h)

/-- **Necessity 4 (general `covers`): `bearerScheme` fails `VouchedBody` with probability `1`
regardless of `covers`**, for any complete `rp.msch` and consistent `rp.salts`, because a cookie or
bearer token ignores the request completely. -/
theorem bearerScheme_swap_body (rp : RpConfig R) (keyGen : ProbComp (J → Ev))
    (ident : Principal J E → R.SenderId) (covers : Request R.Hdr R.Com R.Tag → Covered)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (j : J) (h : R.Hdr) :
    Pr[vouchedBodyExp rp ⟨bearerScheme keyGen, ident, covers⟩
      (swapAttacker j h (rp.computePresBind h))] = 1 :=
  swap_breaks_vouchedBody rp ⟨bearerScheme keyGen, ident, covers⟩ hmsch hcons j h
    fun sk _ _ _ σ hσ ok hok => by
      simp only [bearerScheme, Deploy.Mac.auth, Deploy.Mac.ofDet, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hσ hok
      simp [hok, hσ]

/-- **Necessity 4 (body level): `bearerAuth` fails `VouchedBody` with probability `1`** for any
complete `rp.msch` and consistent `rp.salts`, in every binding mode. -/
theorem bearer_swap_body (rp : RpConfig R) (keyGen : ProbComp (J → Ev))
    (ident : Principal J E → R.SenderId) (hmsch : rp.msch.Complete)
    (hcons : rp.salts.Consistent) (j : J) (h : R.Hdr) :
    Pr[vouchedBodyExp rp (bearerAuth keyGen ident)
      (swapAttacker j h (rp.computePresBind h))] = 1 :=
  bearerScheme_swap_body rp keyGen ident (fun _ => ()) hmsch hcons j h

/-- **Necessity 4: cookies and bearer tokens (`bearerAuth`) fail `Vouched` with probability `1`.**
Once an attacker observes one authenticated request from `j`, it can swap in a different receipt
under `j`'s token in every binding mode (for any complete `rp.msch` and consistent `rp.salts`). -/
theorem bearer_swap [DecidableEq R.Hdr] (rp : RpConfig R) (keyGen : ProbComp (J → Ev))
    (ident : Principal J E → R.SenderId) (hmsch : rp.msch.Complete)
    (hcons : rp.salts.Consistent) (j : J) (h : R.Hdr) :
    Pr[vouchedExp rp (bearerAuth keyGen ident)
      (swapAttacker j h (rp.computePresBind h))] = 1 :=
  pr_vouchedExp_eq_one_of_body rp _ _ (bearer_swap_body rp keyGen ident hmsch hcons j h)

end Swap

/-! ### 5, 6 & 7. Moderator hiding attacks (Property 3) -/

section HidingAttacks

private theorem adv_eq_one_of_support {e₀ e₁ : Experiment}
    (h0 : ∀ b ∈ (ProbComp.eval e₀).support, b = false)
    (h1 : ∀ b ∈ (ProbComp.eval e₁).support, b = true) :
    Adv[e₀, e₁] = 1 := by
  apply NNReal.eq
  rw [coe_advantage, pr_eq_zero_of_forall_mem_support h0, pr_eq_one_of_forall_mem_support h1]
  norm_num

variable {CK SenderId C Salt SaltSt K PA V T Nonce In : Type}

/-- One-query dictionary/guess attacker against an unsalted commitment `h ck id`: queries
`⟨nonce, id₀, id₁⟩` and checks whether the returned commitment equals `h ck id₁`. -/
def unsaltedAttacker [DecidableEq C] (h : CK → SenderId → C) (nonce : Nonce)
    (id₀ id₁ : SenderId) : HideAdversary CK PA K Nonce SenderId C T := fun (ck, _, _) => do
  let resp ← ProbOracleComp.query (spec := HideSpec Nonce SenderId C T) ⟨nonce, id₀, id₁⟩
  match resp with
  | none => pure false
  | some (c, _) => pure (decide (c = h ck id₁))

/-- `unsaltedAttacker` makes at most `1` query. -/
theorem isQueryBounded_unsaltedAttacker [DecidableEq C] (h : CK → SenderId → C) (nonce : Nonce)
    (id₀ id₁ : SenderId) (pub : HidePub CK PA K) :
    (unsaltedAttacker (T := T) h nonce id₀ id₁ pub).IsQueryBounded 1 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun resp => ?_
  cases resp <;> exact .pure _ 0

private theorem unsalted_support [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt) (h : CK → SenderId → C)
    (hunsalted : ∀ ck x r, H.com ck x r = h ck x)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support, h ck id₀ ≠ h ck id₁) (b : Bool) :
    ∀ g ∈ (ProbComp.eval ((senderHidingGame H msch mkSpend salts b).run
      (unsaltedAttacker h nonce id₀ id₁))).support, g = b := by
  intro g hg
  simp only [OracleGame.run, senderHidingGame, unsaltedAttacker,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hg
  obtain ⟨ps, ⟨ck, hck, ak, -, ss, -, rfl⟩, ⟨g', st'⟩, ⟨⟨resp, st₁⟩, hq, hcont⟩, rfl⟩ := hg
  simp only [StateT.run, senderHidingOracle, List.not_mem_nil, ↓reduceIte, hunsalted,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq
  obtain ⟨⟨r, ss'⟩, -, sc, -, hq⟩ := hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
  rw [hcont.1]
  cases b
  · simp [HideQuery.select, hne ck hck]
  · simp [HideQuery.select]

/-- **Necessity 5: an unsalted commitment breaks hiding with advantage `1`.** If `H.com` ignores
its salt and `h ck id₀ ≠ h ck id₁` for every `ck` in `H.keyGen`'s support (`hne`),
`unsaltedAttacker` distinguishes `id₀` from `id₁` with advantage `1` against *any* salt source
(even fresh uniform salts). (For `CK = Unit`, `hne` is simply `h () id₀ ≠ h () id₁`; for a keyed
compressing family, `hne` is support-wide over `ck` and stronger than computational binding.) -/
theorem unsalted_breaks_hiding [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt) (h : CK → SenderId → C)
    (hunsalted : ∀ ck x r, H.com ck x r = h ck x)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support, h ck id₀ ≠ h ck id₁) :
    senderHidingAdv H msch mkSpend salts (unsaltedAttacker h nonce id₀ id₁) = 1 :=
  adv_eq_one_of_support
    (unsalted_support H h hunsalted msch mkSpend salts nonce id₀ id₁ hne false)
    (unsalted_support H h hunsalted msch mkSpend salts nonce id₀ id₁ hne true)

/-- Guessing-game form of `unsalted_breaks_hiding`: when `H.com` ignores its salt and
`h ck id₀ ≠ h ck id₁` for every `ck` in `H.keyGen`'s support, `unsaltedAttacker` guesses the hidden
bit `b` with probability `1`. -/
theorem unsalted_breaks_hiding_guess [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt) (h : CK → SenderId → C)
    (hunsalted : ∀ ck x r, H.com ck x r = h ck x)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (salts : SaltSource Nonce SaltSt Salt) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support, h ck id₀ ≠ h ck id₁) :
    Pr[guessingExp fun b => (senderHidingGame H msch mkSpend salts b).run
      (unsaltedAttacker h nonce id₀ id₁)] = 1 :=
  pr_guessingExp_eq_one
    (unsalted_support H h hunsalted msch mkSpend salts nonce id₀ id₁ hne false)
    (unsalted_support H h hunsalted msch mkSpend salts nonce id₀ id₁ hne true)

/-- One-query attacker when `k_rp = k`: uses the shared RP–Moderator key `k` to recompute
`salt = F k (enc nonce)` and tests `c = H.com ck id₁ salt`. -/
def sharedKeyAttacker [DecidableEq C] (H : Credential.HashCommitment CK SenderId C Salt)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) (id₀ id₁ : SenderId) :
    HideAdversary CK PA K Nonce SenderId C T := fun (ck, _, k) => do
  let resp ← ProbOracleComp.query (spec := HideSpec Nonce SenderId C T) ⟨nonce, id₀, id₁⟩
  match resp with
  | none => pure false
  | some (c, _) => pure (decide (c = H.com ck id₁ (F k (enc nonce))))

/-- `sharedKeyAttacker` makes at most `1` query. -/
theorem isQueryBounded_sharedKeyAttacker [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt) (F : K → In → Salt) (enc : Nonce → In)
    (nonce : Nonce) (id₀ id₁ : SenderId) (pub : HidePub CK PA K) :
    (sharedKeyAttacker (T := T) H F enc nonce id₀ id₁ pub).IsQueryBounded 1 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun resp => ?_
  cases resp <;> exact .pure _ 0

private theorem sharedKey_support [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ ak ∈ (ProbComp.eval msch.keyGen).support,
        H.com ck id₀ (F (ak.2 ()) (enc nonce)) ≠ H.com ck id₁ (F (ak.2 ()) (enc nonce)))
    (b : Bool) :
    ∀ g ∈ (ProbComp.eval ((sharedKeyHidingGame H msch mkSpend F enc b).run
      (sharedKeyAttacker H F enc nonce id₀ id₁))).support, g = b := by
  intro g hg
  simp only [OracleGame.run, sharedKeyHidingGame, sharedKeyAttacker,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hg
  obtain ⟨ps, ⟨ck, hck, ak, hak, rfl⟩, ⟨g', st'⟩, ⟨⟨resp, st₁⟩, hq, hcont⟩, rfl⟩ := hg
  simp only [StateT.run, senderHidingOracle, List.not_mem_nil, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq
  obtain ⟨⟨r, ss'⟩, hr, sc, -, hq⟩ := hq
  simp only [Prod.mk.injEq] at hr hq
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨rfl, rfl⟩ := hq
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
  rw [hcont.1]
  cases b
  · simp [HideQuery.select, hne ck hck ak hak]
  · simp [HideQuery.select]

/-- **Necessity 6: reusing `k_rp = k` breaks hiding with advantage `1` (under support-wide
non-collision).** Even if `F` is an ideal PRF, `enc` is domain-separated (such as
`senderSaltInput`), and `H` is perfectly hiding, the Moderator holds `k`, recomputes the salt, and
distinguishes `id₀` from `id₁` with advantage `1`, **assuming** the support-wide non-collision
premise `hne` (that `H.com ck id₀ (F k (enc nonce)) ≠ H.com ck id₁ (F k (enc nonce))` for every
`ck` in `H.keyGen`'s support and every `k` in `msch.keyGen`'s support). Note that `hne` is strictly
stronger than computational binding and need not hold for compressing hashes such as SHA-256 over
`2 ^ 256` keys/salts; for the general `1 - sameSaltBindAdv` bound assuming only `id₀ ≠ id₁`, see
`shared_key_breaks_hiding_eq` and `shared_key_breaks_hiding_ge`. -/
theorem shared_key_breaks_hiding [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ ak ∈ (ProbComp.eval msch.keyGen).support,
        H.com ck id₀ (F (ak.2 ()) (enc nonce)) ≠ H.com ck id₁ (F (ak.2 ()) (enc nonce))) :
    sharedKeyHidingAdv H msch mkSpend F enc
      (sharedKeyAttacker H F enc nonce id₀ id₁) = 1 :=
  adv_eq_one_of_support
    (sharedKey_support H msch mkSpend F enc nonce id₀ id₁ hne false)
    (sharedKey_support H msch mkSpend F enc nonce id₀ id₁ hne true)

/-- Guessing-game form of `shared_key_breaks_hiding`: under the same support-wide non-collision
premise `hne` over `H.keyGen` and `msch.keyGen` (stronger than computational binding; see
`shared_key_breaks_hiding`), `sharedKeyAttacker` guesses the hidden bit `b` with probability
`1`. -/
theorem shared_key_breaks_hiding_guess [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ ak ∈ (ProbComp.eval msch.keyGen).support,
        H.com ck id₀ (F (ak.2 ()) (enc nonce)) ≠ H.com ck id₁ (F (ak.2 ()) (enc nonce))) :
    Pr[guessingExp fun b => (sharedKeyHidingGame H msch mkSpend F enc b).run
      (sharedKeyAttacker H F enc nonce id₀ id₁)] = 1 :=
  pr_guessingExp_eq_one
    (sharedKey_support H msch mkSpend F enc nonce id₀ id₁ hne false)
    (sharedKey_support H msch mkSpend F enc nonce id₀ id₁ hne true)

/-- Computable, non-oracle `sameSaltBindExp` adversary backing `shared_key_breaks_hiding_eq`:
samples `ak ← msch.keyGen` and outputs `some (F (ak.2 ()) (enc nonce), id₀, id₁)`. -/
def sharedKeyCollRed (msch : AuthScheme Unit K PA V T) (F : K → In → Salt) (enc : Nonce → In)
    (nonce : Nonce) (id₀ id₁ : SenderId) :
    CK → ProbComp (Option (Salt × SenderId × SenderId)) := fun _ => do
  let ak ← msch.keyGen
  pure (some (F (ak.2 ()) (enc nonce), id₀, id₁))

private theorem eval_sharedKey_run [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) (id₀ id₁ : SenderId) (b : Bool) :
    ProbComp.eval ((sharedKeyHidingGame H msch mkSpend F enc b).run
      (sharedKeyAttacker H F enc nonce id₀ id₁)) =
      (ProbComp.eval H.keyGen).bind fun ck =>
        (ProbComp.eval msch.keyGen).bind fun ak =>
          PMF.pure (decide (H.com ck (if b then id₁ else id₀) (F (ak.2 ()) (enc nonce)) =
            H.com ck id₁ (F (ak.2 ()) (enc nonce)))) := by
  simp only [OracleGame.run, sharedKeyHidingGame, sharedKeyAttacker,
    runState_query_bind_eq, runState_pure_eq, bind_assoc, pure_bind,
    senderHidingOracle, List.not_mem_nil, ↓reduceIte, HideQuery.select,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- **Necessity 6 (general, exact `1 - sameSaltBindAdv` form).** Assuming only `id₀ ≠ id₁` (no
support-wide non-collision premise `hne`, so this applies directly to compressing hashes such as
`draftHashCommitment` with SHA-256), reusing `k_rp = k` gives `sharedKeyAttacker` distinguishing
advantage equal to `1 - sameSaltBindAdv H (sharedKeyCollRed ...)`. -/
theorem shared_key_breaks_hiding_eq [DecidableEq Nonce] [DecidableEq SenderId] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) {id₀ id₁ : SenderId}
    (hid : id₀ ≠ id₁) :
    (sharedKeyHidingAdv H msch mkSpend F enc
      (sharedKeyAttacker H F enc nonce id₀ id₁) : ℝ) =
      1 - sameSaltBindAdv H (sharedKeyCollRed msch F enc nonce id₀ id₁) := by
  have h0 : ProbComp.eval ((sharedKeyHidingGame H msch mkSpend F enc false).run
      (sharedKeyAttacker H F enc nonce id₀ id₁)) =
      ProbComp.eval (sameSaltBindExp H (sharedKeyCollRed msch F enc nonce id₀ id₁)) := by
    rw [eval_sharedKey_run]
    simp only [sameSaltBindExp, sharedKeyCollRed, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hid, ne_eq,
      not_false_eq_true, true_and]
  have h1 : Pr[(sharedKeyHidingGame H msch mkSpend F enc true).run
      (sharedKeyAttacker H F enc nonce id₀ id₁)] = 1 := by
    refine pr_eq_one_of_forall_mem_support fun g hg => ?_
    rw [eval_sharedKey_run] at hg
    simp only [↓reduceIte, decide_true, PMF.bind_const, PMF.mem_support_pure_iff] at hg
    exact hg
  have h0pr : Pr[(sharedKeyHidingGame H msch mkSpend F enc false).run
      (sharedKeyAttacker H F enc nonce id₀ id₁)] =
      sameSaltBindAdv H (sharedKeyCollRed msch F enc nonce id₀ id₁) :=
    congrArg (fun p : PMF Bool => (p true).toReal) h0
  have hle : sameSaltBindAdv H (sharedKeyCollRed msch F enc nonce id₀ id₁) ≤ 1 :=
    Probability.PMF.toReal_apply_le_one _ _
  rw [sharedKeyHidingAdv, coe_advantage, h0pr, h1, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

/-- **Necessity 6 (general, `Commitment.Scheme.bindingExperiment` lower bound).** Assuming only
`id₀ ≠ id₁`, reusing `k_rp = k` gives `sharedKeyAttacker` advantage at least
`1 - Pr[(H.toScheme hId).bindingExperiment (toBindingAdv H id₀ (sharedKeyCollRed ...))]`. Composes
directly with `draftHashCommitment_binding_le_hashColl` (taking `hId = field_nontrivial`). -/
theorem shared_key_breaks_hiding_ge [DecidableEq Nonce] [DecidableEq SenderId] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (F : K → In → Salt) (enc : Nonce → In) (nonce : Nonce) {id₀ id₁ : SenderId}
    (hid : id₀ ≠ id₁) :
    1 - Pr[(H.toScheme hId).bindingExperiment
        (toBindingAdv H id₀ (sharedKeyCollRed msch F enc nonce id₀ id₁))] ≤
      (sharedKeyHidingAdv H msch mkSpend F enc
        (sharedKeyAttacker H F enc nonce id₀ id₁) : ℝ) := by
  rw [shared_key_breaks_hiding_eq H msch mkSpend F enc nonce hid]
  exact sub_le_sub_left (sameSaltBindAdv_le_bindingExperiment H hId id₀ _) 1

/-- Two-query linking attacker against a reused secret salt: queries `⟨n₀, id₀, id₀⟩` and
`⟨n₁, id₀, id₁⟩` on distinct nonces `n₀ ≠ n₁` and outputs `decide (c₀ ≠ c₁)`. -/
def repeatedSaltAttacker [DecidableEq C] (n₀ n₁ : Nonce) (id₀ id₁ : SenderId) :
    HideAdversary CK PA K Nonce SenderId C T := fun _ => do
  let r₀ ← ProbOracleComp.query (spec := HideSpec Nonce SenderId C T) ⟨n₀, id₀, id₀⟩
  let r₁ ← ProbOracleComp.query (spec := HideSpec Nonce SenderId C T) ⟨n₁, id₀, id₁⟩
  match r₀, r₁ with
  | some (c₀, _), some (c₁, _) => pure (decide (c₀ ≠ c₁))
  | _, _ => pure false

/-- `repeatedSaltAttacker` makes at most `2` queries. -/
theorem isQueryBounded_repeatedSaltAttacker [DecidableEq C] (n₀ n₁ : Nonce)
    (id₀ id₁ : SenderId) (pub : HidePub CK PA K) :
    (repeatedSaltAttacker (C := C) (T := T) n₀ n₁ id₀ id₁ pub).IsQueryBounded 2 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun r₀ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r₁ => ?_
  cases r₀ <;> cases r₁ <;> exact .pure _ 0

/-- **Necessity 7: reusing a secret salt across challenges breaks hiding (linkability) with
advantage `1` (under support-wide non-collision).** Even when the salt is sampled secretly and
never revealed to the Moderator, reusing it across `n₀ ≠ n₁` (`SaltSource.fixed`) gives
`repeatedSaltAttacker` advantage `1`, **assuming** the support-wide non-collision premise `hne`
(that `H.com ck id₀ r ≠ H.com ck id₁ r` for every `ck` in `H.keyGen`'s support and every `r` in
`saltGen`'s support). Note that `hne` is strictly stronger than computational binding and need not
hold for compressing hashes such as SHA-256 over `2 ^ 256` salts; for the general
`1 - sameSaltBindAdv` bound assuming only `n₀ ≠ n₁` and `id₀ ≠ id₁`, see
`repeated_salt_breaks_hiding_eq` and `repeated_salt_breaks_hiding_ge`. -/
theorem repeated_salt_breaks_hiding [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (saltGen : ProbComp Salt) {n₀ n₁ : Nonce} (hn : n₀ ≠ n₁) (id₀ id₁ : SenderId)
    (hne : ∀ ck ∈ (ProbComp.eval H.keyGen).support,
      ∀ r ∈ (ProbComp.eval saltGen).support, H.com ck id₀ r ≠ H.com ck id₁ r) :
    senderHidingAdv H msch mkSpend (SaltSource.fixed saltGen)
      (repeatedSaltAttacker n₀ n₁ id₀ id₁) = 1 := by
  have hsup : ∀ b : Bool, ∀ g ∈ (ProbComp.eval
      ((senderHidingGame H msch mkSpend (SaltSource.fixed saltGen) b).run
        (repeatedSaltAttacker n₀ n₁ id₀ id₁))).support, g = b := by
    intro b g hg
    simp only [OracleGame.run, senderHidingGame, repeatedSaltAttacker,
      SaltSource.fixed, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hg
    obtain ⟨ps, ⟨ck, hck, ak, -, r, hr, rfl⟩, ⟨g', st'⟩,
      ⟨⟨resp₀, st₁⟩, hq₀, ⟨resp₁, st₂⟩, hq₁, hcont⟩, rfl⟩ := hg
    simp only [StateT.run, senderHidingOracle, List.not_mem_nil, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₀
    obtain ⟨⟨r₀, s₀⟩, hr₀, sc₀, -, hq₀⟩ := hq₀
    simp only [Prod.mk.injEq] at hr₀ hq₀
    obtain ⟨rfl, rfl⟩ := hr₀
    obtain ⟨rfl, rfl⟩ := hq₀
    simp only [StateT.run, senderHidingOracle, List.mem_singleton, Ne.symm hn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hq₁
    obtain ⟨⟨r₁, s₁⟩, hr₁, sc₁, -, hq₁⟩ := hq₁
    simp only [Prod.mk.injEq] at hr₁ hq₁
    obtain ⟨rfl, rfl⟩ := hr₁
    obtain ⟨rfl, rfl⟩ := hq₁
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
    rw [hcont.1]
    cases b
    · simp [HideQuery.select]
    · simp [HideQuery.select, hne ck hck s₁ hr]
  exact adv_eq_one_of_support (hsup false) (hsup true)

/-- Computable, non-oracle `sameSaltBindExp` adversary backing `repeated_salt_breaks_hiding_eq`:
samples `r ← saltGen` and outputs `some (r, id₀, id₁)`. -/
def repeatedSaltCollRed (saltGen : ProbComp Salt) (id₀ id₁ : SenderId) :
    CK → ProbComp (Option (Salt × SenderId × SenderId)) := fun _ => do
  let r ← saltGen
  pure (some (r, id₀, id₁))

private theorem eval_repeatedSalt_run [DecidableEq Nonce] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (saltGen : ProbComp Salt) {n₀ n₁ : Nonce} (hn : n₀ ≠ n₁) (id₀ id₁ : SenderId) (b : Bool) :
    ProbComp.eval ((senderHidingGame H msch mkSpend (SaltSource.fixed saltGen) b).run
      (repeatedSaltAttacker n₀ n₁ id₀ id₁)) =
      (ProbComp.eval H.keyGen).bind fun ck =>
        (ProbComp.eval saltGen).bind fun r =>
          PMF.pure (decide (H.com ck id₀ r ≠ H.com ck (if b then id₁ else id₀) r)) := by
  simp only [OracleGame.run, senderHidingGame, SaltSource.fixed, repeatedSaltAttacker,
    runState_query_bind_eq, runState_pure_eq, bind_assoc, pure_bind,
    senderHidingOracle, List.not_mem_nil, List.mem_singleton, Ne.symm hn, ↓reduceIte,
    HideQuery.select, ite_self, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- **Necessity 7 (general, exact `1 - sameSaltBindAdv` form).** Assuming only `n₀ ≠ n₁` and
`id₀ ≠ id₁` (no support-wide non-collision premise `hne`, so this applies directly to compressing
hashes such as `draftHashCommitment` with SHA-256), reusing a single secret salt across `n₀` and
`n₁` (`SaltSource.fixed saltGen`) gives `repeatedSaltAttacker` distinguishing advantage equal to
`1 - sameSaltBindAdv H (repeatedSaltCollRed saltGen id₀ id₁)`. -/
theorem repeated_salt_breaks_hiding_eq [DecidableEq Nonce] [DecidableEq SenderId] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (saltGen : ProbComp Salt) {n₀ n₁ : Nonce} (hn : n₀ ≠ n₁) {id₀ id₁ : SenderId}
    (hid : id₀ ≠ id₁) :
    (senderHidingAdv H msch mkSpend (SaltSource.fixed saltGen)
      (repeatedSaltAttacker n₀ n₁ id₀ id₁) : ℝ) =
      1 - sameSaltBindAdv H (repeatedSaltCollRed saltGen id₀ id₁) := by
  have h0 : Pr[(senderHidingGame H msch mkSpend (SaltSource.fixed saltGen) false).run
      (repeatedSaltAttacker n₀ n₁ id₀ id₁)] = 0 := by
    refine pr_eq_zero_of_forall_mem_support fun g hg => ?_
    rw [eval_repeatedSalt_run H msch mkSpend saltGen hn id₀ id₁ false] at hg
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
      PMF.bind_const, PMF.mem_support_pure_iff] at hg
    exact hg
  have h1f : ProbComp.eval ((senderHidingGame H msch mkSpend (SaltSource.fixed saltGen) true).run
      (repeatedSaltAttacker n₀ n₁ id₀ id₁)) false =
      ProbComp.eval (sameSaltBindExp H (repeatedSaltCollRed saltGen id₀ id₁)) true := by
    rw [eval_repeatedSalt_run H msch mkSpend saltGen hn id₀ id₁ true]
    simp only [sameSaltBindExp, repeatedSaltCollRed, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
    refine tsum_congr fun ck => congrArg _ (tsum_congr fun r => congrArg _ ?_)
    by_cases heq : H.com ck id₀ r = H.com ck id₁ r <;> simp [heq, hid]
  have h1 : Pr[(senderHidingGame H msch mkSpend (SaltSource.fixed saltGen) true).run
      (repeatedSaltAttacker n₀ n₁ id₀ id₁)] =
      1 - sameSaltBindAdv H (repeatedSaltCollRed saltGen id₀ id₁) :=
    (Probability.PMF.toReal_true_eq_one_sub _).trans (by rw [h1f]; rfl)
  have hle : sameSaltBindAdv H (repeatedSaltCollRed saltGen id₀ id₁) ≤ 1 :=
    Probability.PMF.toReal_apply_le_one _ _
  rw [senderHidingAdv, coe_advantage, h0, h1, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- **Necessity 7 (general, `Commitment.Scheme.bindingExperiment` lower bound).** Assuming only
`n₀ ≠ n₁` and `id₀ ≠ id₁`, reusing a single secret salt across `n₀` and `n₁` gives
`repeatedSaltAttacker` advantage at least
`1 - Pr[(H.toScheme hId).bindingExperiment (toBindingAdv H id₀ (repeatedSaltCollRed ...))]`.
Composes directly with `draftHashCommitment_binding_le_hashColl` (taking `hId = field_nontrivial`).
-/
theorem repeated_salt_breaks_hiding_ge [DecidableEq Nonce] [DecidableEq SenderId] [DecidableEq C]
    (H : Credential.HashCommitment CK SenderId C Salt)
    (hId : ∃ x₀ x₁ : SenderId, x₀ ≠ x₁)
    (msch : AuthScheme Unit K PA V T) (mkSpend : Nonce → C → V)
    (saltGen : ProbComp Salt) {n₀ n₁ : Nonce} (hn : n₀ ≠ n₁) {id₀ id₁ : SenderId}
    (hid : id₀ ≠ id₁) :
    1 - Pr[(H.toScheme hId).bindingExperiment
        (toBindingAdv H id₀ (repeatedSaltCollRed saltGen id₀ id₁))] ≤
      (senderHidingAdv H msch mkSpend (SaltSource.fixed saltGen)
        (repeatedSaltAttacker n₀ n₁ id₀ id₁) : ℝ) := by
  rw [repeated_salt_breaks_hiding_eq H msch mkSpend saltGen hn hid]
  exact sub_le_sub_left (sameSaltBindAdv_le_bindingExperiment H hId id₀ _) 1

end HidingAttacks

/-! ### 8. Mode 2 presentation-binding necessity attacks -/

/-- Drop `presentation_binding` from `Msg.receipt` (modeling a legacy receipt authenticator that
fails to cover `pb`). -/
def dropReceiptPb {C T : Type} : Msg C T → Msg C T
  | .spend n c => .spend n c
  | .receipt n c sc _ => .receipt n c sc PresentationBinding.zero

section PresBindAttacks

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Three-query presentation-binding transplant attacker: challenges corrupt sender `e`, moderates
with `pb₀`, and delivers the resulting receipt on header `h₁` claiming `pb₁`. -/
def presTransplantAttacker (e : E) (h₁ : R.Hdr) (pb₀ pb₁ : PresentationBinding) :
    Adversary R J E PS Ev Unit := fun _ => do
  let (n, c?, sc) ← ProbOracleComp.query (spec := Spec R J E Ev) (.challenge (some (.corrupt e)))
  let rc? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n c? sc pb₀)
  match rc? with
  | none => pure ()
  | some rc => do
    let _ ← ProbOracleComp.query (spec := Spec R J E Ev)
      (.post (some (.corrupt e)) ⟨h₁, ⟨n, c?, sc, pb₁, rc⟩⟩ none)
    pure ()

/-- `presTransplantAttacker` makes at most `3` queries. -/
theorem isQueryBounded_presTransplantAttacker (e : E) (h₁ : R.Hdr)
    (pb₀ pb₁ : PresentationBinding) (pub : Pub R PS) :
    (presTransplantAttacker (J := J) (Ev := Ev) e h₁ pb₀ pb₁ pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rc? => ?_
  cases rc? with
  | none => exact .pure () 1
  | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

private theorem presTransplant_accepts (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent) (e : E) (h₁ : R.Hdr)
    (pb₀ pb₁ : PresentationBinding)
    (hpbOk : rp.checkPresBind = true → pb₁ = rp.computePresBind h₁)
    (hrcOk : ∀ ak ∈ (ProbComp.eval rp.msch.keyGen).support,
      ∀ (c : Option R.Com) (sc rc : R.Tag)
        (log log' : List (Issued Unit (Msg R.Com R.Tag) R.Tag)),
        rc ∈ (ProbComp.eval (rp.msch.issue (ak.2 ()) log () (.receipt 0 c sc pb₀))).support →
        ⟨(), .receipt 0 c sc pb₀, rc⟩ ∈ log' →
        ∀ ok ∈ (ProbComp.eval (rp.msch.verify (ak.2 ()) log' ()
          (.receipt 0 c sc pb₁) rc)).support, ok = true) :
    ∀ z ∈ (law rp sa (presTransplantAttacker e h₁ pb₀ pb₁)).support,
      ∃ c sc rc, z.2.rp.log = [⟨some (.corrupt e), ⟨h₁, ⟨0, c, sc, pb₁, rc⟩⟩⟩] ∧
        z.2.rp.moderated = [(0, c, sc, pb₀)] := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  intro z hz
  simp only [law, OracleGame.law, game, initAt, presTransplantAttacker, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, ⟨ck, -, ak, hak, sk, -, ss₀, hss₀, rfl⟩,
    ⟨⟨n, c₁, sc⟩, st₁⟩, hq₁, ⟨rc?, st₂⟩, hq₂, hq₃⟩ := hz
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨_, r₁, ss₁⟩, hc₁, ⟨_, a₁⟩, hsc, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIssSc, ha₁⟩ := Auth.mem_support_step_issue.mp hsc
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc ha₁; subst ha₁
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₂
  obtain ⟨⟨okM, a₂⟩, hokM, hq₂⟩ := hq₂
  obtain ⟨hVerM, ha₂⟩ := Auth.mem_support_step_verify.mp hokM
  have hokMT := hmsch.verify_of_issue ak hak [] () (.spend 0 c₁) sc hIssSc _ (by simp) okM hVerM
  dsimp only at ha₂; subst hokMT ha₂
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨rc, a₃⟩, hrc, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc
  dsimp only [Auth.Issues] at hIssRc ha₃; subst ha₃
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨okP, st₃⟩, hp, rfl⟩ := hq₃
  simp only [OracleGame.oracleLaw, oracle, postOracle] at hp
  have hguard : ∀ s : RpState R J E, s.used = [] → s.chal 0 = some (some (.corrupt e)) →
      postEarlyReject rp sa.ident s (some (.corrupt e))
        ⟨h₁, ⟨0, c₁, sc, pb₁, rc⟩⟩ = false := by
    intro s hu hc
    rw [postEarlyReject_eq_false_iff]
    refine ⟨by simp [hu], by simp, ?_,
      fun hm => computeCom_commit_isSome hm hc₁, hpbOk⟩
    unfold keepGuard; cases rp.mode <;> simp [hc]
  rw [hguard _ rfl (by simp [RpState.afterChallenge]),
    ite_eq_right (by simp)] at hp
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨c₂, r₂, ss₂⟩, hc₂, hp⟩ := hp
  have hce : c₁ = c₂ :=
    computeCom_same_of_consistent hSstep (hSinit ss₀ hss₀) rfl hc₁ hc₂
  simp only [hce, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, _⟩, hok3, hp⟩ := hp
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init, hce] at hIssRc
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  have hok1T := hmsch.verify_of_issue ak hak [] () (.spend 0 c₂) sc (hce ▸ hIssSc) _
    (by simp) ok1 hVer1
  have hok2T := hrcOk ak hak c₂ sc rc _ _ hIssRc (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact ⟨c₂, sc, rc, rfl, rfl⟩

/-- **Necessity of the RP checking `presentation_binding` (`Pr = 1`).** When
`rp.checkPresBind = false`, a receipt moderated for `pb₀ ≠ rp.computePresBind h₁` is accepted on
`h₁` with probability `1` in every mode (even with sender binding intact). -/
theorem unchecked_presBind_transplant (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hno : rp.checkPresBind = false) (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent)
    (e : E) (h₁ : R.Hdr) (pb₀ : PresentationBinding) (hne : pb₀ ≠ rp.computePresBind h₁) :
    Pr[presBoundExp rp sa (presTransplantAttacker e h₁ pb₀ pb₀)] = 1 :=
  pr_exp_eq_one fun z hz => decide_eq_true fun hpb => by
    obtain ⟨c, sc, rc, hlog, _⟩ := presTransplant_accepts rp sa hmsch hcons e h₁ pb₀ pb₀
      (fun hc => by rw [hno] at hc; cases hc)
      (fun ak hak c sc rc log log' hi hm ok hv =>
        hmsch.verify_of_issue ak hak log () _ rc hi log' hm ok hv) z hz
    exact hne (hpb ⟨some (.corrupt e), ⟨h₁, ⟨0, c, sc, pb₀, rc⟩⟩⟩ (by simp [hlog])).1

/-- **Necessity of authenticating `presentation_binding` in the receipt (`Pr = 1`).** Even when
`rp.checkPresBind = true`, if `rp.msch = base.comap dropReceiptPb` omits `pb` from the receipt
authenticator, a receipt moderated for `pb₀ ≠ rp.computePresBind h₁` can have its `pb` rewritten to
`rp.computePresBind h₁` and is accepted with probability `1` in every mode. -/
theorem unauth_presBind_transplant (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (base : AuthScheme Unit R.AuthKey R.AuthPub (Msg R.Com R.Tag) R.Tag)
    (hmsch : rp.msch = base.comap dropReceiptPb) (hbase : base.Complete)
    (hcons : rp.salts.Consistent) (e : E) (h₁ : R.Hdr) (pb₀ : PresentationBinding)
    (hne : pb₀ ≠ rp.computePresBind h₁) :
    Pr[presBoundExp rp sa (presTransplantAttacker e h₁ pb₀ (rp.computePresBind h₁))] = 1 := by
  have hcomp : rp.msch.Complete := by
    rw [hmsch]
    refine ⟨fun pk hpk log i v t ht log' hm ok hok => ?_⟩
    exact hbase.verify_of_issue pk hpk (log.map (Issued.map dropReceiptPb)) i
      (dropReceiptPb v) t ht (log'.map (Issued.map dropReceiptPb))
      (List.mem_map_of_mem hm) ok hok
  refine pr_exp_eq_one fun z hz => decide_eq_true fun hpb => ?_
  obtain ⟨c, sc, rc, hlog, hmod⟩ := presTransplant_accepts rp sa hcomp hcons e h₁ pb₀
    (rp.computePresBind h₁) (fun _ => rfl)
    (fun ak hak c sc rc log log' hi hm ok hv => by
      rw [hmsch] at hak hi hv
      exact hbase.verify_of_issue ak hak (log.map (Issued.map dropReceiptPb)) ()
        (.receipt 0 c sc PresentationBinding.zero) rc hi
        (log'.map (Issued.map dropReceiptPb)) (List.mem_map_of_mem hm) ok hv) z hz
  have hmem := (hpb ⟨some (.corrupt e), ⟨h₁, ⟨0, c, sc, rp.computePresBind h₁, rc⟩⟩⟩
    (by simp [hlog])).2
  simp only [hmod, List.mem_singleton, Prod.mk.injEq] at hmem
  exact hne hmem.2.2.2.symm

/-- **Necessity of covering `Signature-Agent` (or any security-relevant header field) in
`presentation_binding` (`Pr = 1`).** Even when `rp.checkPresBind = true` and the receipt
authenticates `pb`, if `rp.computePresBind` ignores a field `proj` so that
`rp.computePresBind h₀ = rp.computePresBind h₁` while `proj h₀ ≠ proj h₁`, a receipt moderated for
`h₀` is accepted on `h₁` with probability `1` (breaking `PresProjBound`). -/
theorem omitted_field_presBind_transplant {α : Type} [DecidableEq α]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent)
    (proj : R.Hdr → α) (e : E) (h₀ h₁ : R.Hdr)
    (hpbEq : rp.computePresBind h₀ = rp.computePresBind h₁) (hdiff : proj h₀ ≠ proj h₁) :
    Pr[presProjExp rp sa proj (fun _ => [h₀])
      (presTransplantAttacker e h₁ (rp.computePresBind h₀) (rp.computePresBind h₁))] = 1 :=
  pr_exp_eq_one fun z hz => decide_eq_true fun hpp => by
    obtain ⟨c, sc, rc, hlog, hmod⟩ := presTransplant_accepts rp sa hmsch hcons e h₁
      (rp.computePresBind h₀) (rp.computePresBind h₁) (fun _ => rfl)
      (fun ak hak c sc rc log log' hi hm ok hv => by
        rw [← hpbEq] at hv
        exact hmsch.verify_of_issue ak hak log () _ rc hi log' hm ok hv) z hz
    obtain ⟨h', hh', hp⟩ :=
      hpp ⟨some (.corrupt e), ⟨h₁, ⟨0, c, sc, rp.computePresBind h₁, rc⟩⟩⟩
        (by simp [hlog]) (fun _ => ⟨h₀, by simp, hpbEq.symm⟩)
    simp only [List.mem_singleton] at hh'
    subst hh'
    exact hdiff hp.symm

/-- Specialization of `omitted_field_presBind_transplant` to a platform-signed `PlatformHdr` whose
`computePresBind` omits `Signature-Agent`. -/
theorem omitted_sigAgent_transplant {R₀ : RpTypes} {Agent ReqParts : Type} {blindLen : ℕ}
    [DecidableEq R₀.SenderId] [DecidableEq R₀.Com] [DecidableEq R₀.Tag] [DecidableEq Agent]
    (rp : RpConfig { R₀ with Hdr := PlatformHdr Agent ReqParts blindLen })
    (sa : ({ R₀ with Hdr := PlatformHdr Agent ReqParts blindLen } : RpTypes).SenderAuth
      J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hcons : rp.salts.Consistent)
    (e : E) (a₀ a₁ : Agent) (reqParts : ReqParts) (blind : Octets blindLen)
    (hignore : rp.computePresBind ⟨⟨a₀, reqParts⟩, blind⟩ =
      rp.computePresBind ⟨⟨a₁, reqParts⟩, blind⟩)
    (hdiff : a₀ ≠ a₁) :
    Pr[presProjExp rp sa (fun h => h.input.signatureAgent)
      (fun _ => [⟨⟨a₀, reqParts⟩, blind⟩])
      (presTransplantAttacker e ⟨⟨a₁, reqParts⟩, blind⟩
        (rp.computePresBind ⟨⟨a₀, reqParts⟩, blind⟩)
        (rp.computePresBind ⟨⟨a₁, reqParts⟩, blind⟩))] = 1 :=
  omitted_field_presBind_transplant rp sa hmsch hcons (fun h => h.input.signatureAgent) e
    ⟨⟨a₀, reqParts⟩, blind⟩ ⟨⟨a₁, reqParts⟩, blind⟩ hignore hdiff

end PresBindAttacks

end MoleSpec.RequestBinding.Sender
