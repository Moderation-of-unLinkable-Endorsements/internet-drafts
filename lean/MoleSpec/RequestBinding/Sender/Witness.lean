module

public import MoleSpec.RequestBinding.Sender.Necessity
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Honest traces and non-vacuous consistency witnesses

This module verifies that the sender-binding game is non-degenerate (honest bound spends succeed
with probability `1` in both `Mode.keep` and `Mode.commit`, and honest unauthenticated spends
succeed when `allowUnauth = true`) and instantiates the core theorems and ten primary necessity
counterexamples listed below on concrete types (`J = Fin 2`, `E = Fin 2`, `SenderId = Fin 4` for
`soundTypes`; `J = E = Unit`, `SenderId = Fin 2` for `xorTypes` in
`xor_binding_std_sameSalt_eq_zero`; and `SenderId = Fin 2` for the hiding witnesses):

* **Honest traces:** `honest_spend_keep` and `honest_spend_commit` (`Pr = 1`, 4 queries), plus
  `honest_unauth_succeeds` (`Pr = 1`, 3 queries, when `allowUnauth = true`), instantiated
  concretely by `honest_spend_keep_eq_one`, `honest_spend_commit_eq_one`, and
  `honest_unauth_succeeds_eq_one`.
* **Binding and connection-vouching witness (`Witness.pairCommit`, `Deploy.lookup`):**
  `pairCommit` outputs `(id, salt)` (perfectly binding: `Pr[bindingExperiment] = 0` for all
  adversaries). Paired with `Deploy.lookup` (`ufAdv = 0`), `binding_std_eq_zero`,
  `binding_keep_eq_zero`, `vouched_connection_eq_zero`, and `bound_and_vouched_connection_eq_zero`
  hold for **every** adversary, while `honest_spend_keep_eq_one` and `honest_spend_commit_eq_one`
  accept with probability `1`.
* **Signature-vouching witness (`Witness.echoSig`):** `echoSig` is correct, message-binding, and
  rejects the `default = none` signature. `vouched_signature_of_scheme` instantiates
  `vouched_signature` for any `Signature.Scheme` with `N = 2` honest signers and `dg = id`
  (`digestAdv = 0`); `vouched_signature_le`, `vouched_signature_zero_query_eq_zero`,
  `binding_signature_eq_zero`, and `honest_spend_signature_eq_one` confirm hypothesis
  satisfiability and non-degeneracy. **Scope disclaimer:** like
  `MoleSpec.Credential.Witness.echoSig` (defined in `MoleSpec.Credential.Attacks` and reused in
  `MoleSpec.Composed.Witness`), `echoSig` is a hypothesis-inhabitation witness, **not**
  EUF-CMA-secure (no correct deterministic public-key verifier over a nonempty message space is
  unforgeable against unbounded adversaries; a 0-query forger outputting `(m, some m)` wins
  `eufCmaExperiment` with probability `1`).
* **Hiding and simultaneous same-salt-binding witness (`Witness.xorCommit`, `Witness.tablePrf`):**
  `xorCommit` sets `com () x r = x + r` in `Fin 2` with uniform `r`. It is perfectly hiding
  (`xorCommit_perfectlyHiding`), and `tablePrf` is a uniform function table (`PRF.advantage = 0`).
  Thus `hiding_fresh_eq_zero`, `hiding_prf_eq_zero`, and `hiding_prf_draft_fixed_eq_zero` (for
  32-octet `FixedBytes 32` nonces and `senderSaltInputFixed 32`) give `senderHidingAdv = 0` for
  every `q`-query Moderator. Moreover, `xorCommit` has `sameSaltBindAdv = 0`, so
  `xor_binding_std_sameSalt_eq_zero` achieves `Pr[bindingExp] = 0` on the *same* commitment
  (whereas `xor_bindingExperiment_eq_one` shows it fails distinct-opening `bindingExperiment`,
  illustrating why `sameSaltBindAdv` is strictly weaker and why no scheme is unconditionally both
  perfectly hiding and perfectly binding under distinct openings).
* **Concrete necessity witnesses (ten primary counterexamples):** `unbound_resign_eq_one`,
  `const_commit_resign_eq_one`, `unbound_strip_unauth_eq_one`, `same_ident_resign_eq_one`,
  `cross_method_resign_eq_one` (with `crossMethod_separated`), `headers_only_swap_eq_one`,
  `bearer_swap_eq_one`, `unsalted_breaks_hiding_eq_one`, `shared_key_breaks_hiding_eq_one` (on the
  *same* `xorCommit` and `tablePrf` as `hiding_prf_eq_zero`, isolating the `k_rp = k` bug), and
  `repeated_salt_breaks_hiding_eq_one`. (Companion variants such as `colliding_commit_resign`,
  `*_body`, `*_guess`, and `*_eq`/`*_ge` are not separately instantiated here.)
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### General honest-trace completeness -/

section HonestTrace

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Four-query honest bound-spend trace for honest sender `j` and headers `h`: request a challenge,
obtain a receipt from the Moderator, authenticate the delivery POST as `j`, and deliver it to
`response_url`, returning the RP's acceptance verdict. -/
def honestSpendAdv (j : J) (h : R.Hdr) : Adversary R J E PS Ev Bool := fun _ => do
  let (n, c?, sc) ← ProbOracleComp.query (spec := Spec R J E Ev) (.challenge (some (.honest j)))
  let rc? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n c? sc)
  match rc? with
  | none => pure false
  | some rc => do
    let req : Request R.Hdr R.Com R.Tag := ⟨h, ⟨n, c?, sc, rc⟩⟩
    let σ ← ProbOracleComp.query (spec := Spec R J E Ev) (.authn j req)
    ProbOracleComp.query (spec := Spec R J E Ev) (.post (some (.honest j)) req (some σ))

/-- `honestSpendAdv` makes at most `4` queries. -/
theorem isQueryBounded_honestSpendAdv (j : J) (h : R.Hdr) (pub : Pub R PS) :
    (honestSpendAdv (E := E) (Ev := Ev) j h pub).IsQueryBounded 4 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun ⟨_, _, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun rc? => ?_
  cases rc? with
  | none => exact .pure false 2
  | some _ =>
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ => ?_
    exact ProbOracleComp.IsQueryBounded.query _

/-- Three-query honest unauthenticated spend trace: request a challenge with `none`, obtain a
receipt, and deliver it with `none`. -/
def honestUnauthAdv (h : R.Hdr) : Adversary R J E PS Ev Bool := fun _ => do
  let (n, c?, sc) ← ProbOracleComp.query (spec := Spec R J E Ev) (.challenge none)
  let rc? ← ProbOracleComp.query (spec := Spec R J E Ev) (.moderate n c? sc)
  match rc? with
  | none => pure false
  | some rc =>
    ProbOracleComp.query (spec := Spec R J E Ev) (.post none ⟨h, ⟨n, c?, sc, rc⟩⟩ none)

/-- `honestUnauthAdv` makes at most `3` queries. -/
theorem isQueryBounded_honestUnauthAdv (h : R.Hdr) (pub : Pub R PS) :
    (honestUnauthAdv (J := J) (E := E) (Ev := Ev) h pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun ⟨_, _, _⟩ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rc? => ?_
  cases rc? with
  | none => exact .pure false 1
  | some _ => exact ProbOracleComp.IsQueryBounded.query _

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Outcome predicate for a successful single honest spend: the RP returned `true`, recorded
exactly one accepted POST, and `Bound`, `Vouched`, and `OnceEach` all hold. -/
def honestOk [DecidableEq E] [DecidableEq R.Hdr] (ok : Bool)
    (st : GameState R J E SK Covered Ev) : Bool :=
  ok && decide (st.rp.log.length = 1 ∧ Bound st.rp ∧ Vouched st.rp ∧ OnceEach st.rp)

private theorem honest_spend_of_comEq [DecidableEq E] [DecidableEq R.Hdr]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmsch : rp.msch.Complete) (hsa : sa.scheme.Complete) (j : J) (h : R.Hdr)
    (hcomEq : ∀ ck ss₀, ss₀ ∈ (ProbComp.eval rp.salts.init).support →
      ∀ c₁ r₁ ss₁, (c₁, r₁, ss₁) ∈
        (ProbComp.eval (computeCom rp sa.ident ck 0 (some (.honest j)) ss₀)).support →
      ∀ c₂ r₂ ss₂, (c₂, r₂, ss₂) ∈
        (ProbComp.eval (computeCom rp sa.ident ck 0 (some (.honest j)) ss₁)).support → c₁ = c₂) :
    Pr[exp rp sa honestOk (honestSpendAdv j h)] = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  simp only [law, OracleGame.law, game, initAt, honestSpendAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨ps, ⟨ck, -, ak, hak, sk, hsk, ss₀, hss₀, rfl⟩,
    ⟨⟨n, c₁, sc⟩, st₁⟩, hq₁, ⟨rc?, st₂⟩, hq₂, hrest⟩ := hz
  -- 1. challenge
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨c₁', r₁, ss₁⟩, hc₁, ⟨sc', a₁⟩, hsc, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIssSc, ha₁⟩ := Auth.mem_support_step_issue.mp hsc
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc ha₁
  subst ha₁
  -- 2. moderate
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₂
  obtain ⟨⟨okM, a₂⟩, hokM, hq₂⟩ := hq₂
  obtain ⟨hVerM, ha₂⟩ := Auth.mem_support_step_verify.mp hokM
  have hokMT : okM = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 c₁) sc hIssSc _ (by simp) okM hVerM
  dsimp only at ha₂; subst hokMT ha₂
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨rc, a₃⟩, hrc, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc
  dsimp only [Auth.Issues] at hIssRc ha₃; subst ha₃
  -- 3. authn
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at hrest
  obtain ⟨⟨σ, st₃⟩, hq₃, hp⟩ := hrest
  simp only [OracleGame.oracleLaw, oracle, authnOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₃
  obtain ⟨⟨σ', sA₁⟩, hσ, h3⟩ := hq₃
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨hIssσ, hsA₁⟩ := Auth.mem_support_step_issue.mp hσ
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssσ hsA₁
  subst hsA₁
  -- 4. post
  simp only [OracleGame.oracleLaw, oracle, postOracle, RpState.afterChallenge, Option.isSome_some,
    Bool.or_true, Bool.not_true, Bool.or_false, List.not_mem_nil, decide_false,
    Bool.false_or] at hp
  have hkg : ∀ s : RpState R J E, s.chal 0 = some (some (.honest j)) →
      keepGuard rp.mode sa.ident s 0 (some (.honest j)) = true := by
    intro s hs; unfold keepGuard; cases rp.mode <;> simp [hs]
  rw [hkg _ (by simp), Bool.not_true, ite_eq_right (by simp)] at hp
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨c₂, r₂, ss₂⟩, hc₂, hp⟩ := hp
  have hce : c₁ = c₂ := hcomEq ck ss₀ hss₀ c₁ r₁ ss₁ hc₁ c₂ r₂ ss₂ hc₂
  dsimp only at hp
  simp only [hce, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, sA₂⟩, hok3, hp⟩ := hp
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init, hce] at hIssRc
  have hok1T : ok1 = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 c₂) sc (hce ▸ hIssSc) _ (by simp) ok1 hVer1
  have hok2T : ok2 = true :=
    hmsch.verify_of_issue ak hak _ () (.receipt 0 c₂ sc) rc hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender] at hok3
  obtain ⟨hVer3, -⟩ := Auth.mem_support_step_verify.mp hok3
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_init] at hVer3
  have hok3T : ok3 = true :=
    hsa.verify_of_issue sk hsk [] j (sa.covers ⟨h, ⟨0, c₂, sc, rc⟩⟩) σ
      (hce ▸ hIssσ) _ (by simp) ok3 hVer3
  simp only [hok1T, hok2T, hok3T, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hp
  subst hp
  simp [honestOk, RpState.afterAccept, Bound, Vouched, OnceEach]

/-- **Honest stateful bound-spend trace (`Mode.keep`).** For any complete `rp.msch` and
`sa.scheme`, `honestSpendAdv` succeeds with probability `1` (no assumption on `rp.salts`). -/
theorem honest_spend_keep [DecidableEq E] [DecidableEq R.Hdr]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (hmsch : rp.msch.Complete) (hsa : sa.scheme.Complete)
    (j : J) (h : R.Hdr) :
    Pr[exp rp sa honestOk (honestSpendAdv j h)] = 1 :=
  honest_spend_of_comEq rp sa hmsch hsa j h fun _ _ _ _ _ _ h₁ _ _ _ h₂ => by
    simp only [computeCom, hmode, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h₁ h₂
    exact h₁.1.trans h₂.1.symm

/-- **Honest stateless bound-spend trace (`Mode.commit`).** For any complete `rp.msch` and
`sa.scheme` and any consistent `rp.salts`, `honestSpendAdv` succeeds with probability `1`. (The
unused premise `_hmode` records the intended `Mode.commit` setting; the proof itself holds in any
mode with consistent `rp.salts`.) -/
theorem honest_spend_commit [DecidableEq E] [DecidableEq R.Hdr]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (_hmode : rp.mode = .commit) (hmsch : rp.msch.Complete) (hsa : sa.scheme.Complete)
    (hcons : rp.salts.Consistent) (j : J) (h : R.Hdr) :
    Pr[exp rp sa honestOk (honestSpendAdv j h)] = 1 := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  exact honest_spend_of_comEq rp sa hmsch hsa j h fun _ ss₀ hss₀ _ _ _ h₁ _ _ _ h₂ =>
    computeCom_same_of_consistent hSstep (hSinit ss₀ hss₀) rfl h₁ h₂

/-- **Honest unauthenticated spend trace.** When `rp.allowUnauth = true` and `rp.msch` is complete,
an unauthenticated challenge followed by an unauthenticated delivery succeeds with probability `1`
in every mode (confirming `allowUnauth = true` is non-vacuous). -/
theorem honest_unauth_succeeds (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hallow : rp.allowUnauth = true) (hmsch : rp.msch.Complete) (h : R.Hdr) :
    Pr[exp rp sa (fun ok st => ok && decide (st.rp.log.length = 1)) (honestUnauthAdv h)] = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  simp only [law, OracleGame.law, game, initAt, honestUnauthAdv, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
  obtain ⟨ps, ⟨ck, -, ak, hak, sk, -, ss₀, -, rfl⟩,
    ⟨⟨n, c₁, sc⟩, st₁⟩, hq₁, ⟨rc?, st₂⟩, hq₂, hp⟩ := hz
  have hcn : ∀ ss, computeCom rp sa.ident ck 0 none ss = pure (none, none, ss) := fun ss => by
    unfold computeCom; cases rp.mode <;> rfl
  simp only [OracleGame.oracleLaw, oracle, challengeOracle, RpState.init, hcn, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq₁
  obtain ⟨⟨c₁', r₁, ss₁⟩, hc₁, ⟨sc', a₁⟩, hsc, h1⟩ := hq₁
  simp only [Prod.mk.injEq] at hc₁ h1
  obtain ⟨rfl, rfl, rfl⟩ := hc₁
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨hIssSc, ha₁⟩ := Auth.mem_support_step_issue.mp hsc
  dsimp only [Auth.Issues, Auth.State.keys_init, Auth.State.log_init] at hIssSc ha₁
  subst ha₁
  simp only [OracleGame.oracleLaw, oracle, moderateOracle, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hq₂
  obtain ⟨⟨okM, a₂⟩, hokM, hq₂⟩ := hq₂
  obtain ⟨hVerM, ha₂⟩ := Auth.mem_support_step_verify.mp hokM
  have hokMT : okM = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 none) sc hIssSc _ (by simp) okM hVerM
  dsimp only at ha₂; subst hokMT ha₂
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq₂
  obtain ⟨⟨rc, a₃⟩, hrc, h2⟩ := hq₂
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hIssRc, ha₃⟩ := Auth.mem_support_step_issue.mp hrc
  dsimp only [Auth.Issues] at hIssRc ha₃; subst ha₃
  simp only [ProbOracleComp.runWith_query, OracleGame.oracleLaw, oracle, postOracle,
    RpState.afterChallenge, hallow, Bool.true_or, Bool.not_true, Bool.or_false, List.not_mem_nil,
    decide_false, Bool.false_or] at hp
  have hkg : ∀ s : RpState R J E, s.chal 0 = some none →
      keepGuard rp.mode sa.ident s 0 none = true := by
    intro s hs; unfold keepGuard; cases rp.mode <;> simp [hs]
  rw [hkg _ (by simp), Bool.not_true, ite_eq_right (by simp), hcn] at hp
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hp
  obtain ⟨⟨c₂, r₂, ss₂⟩, hc₂, hp⟩ := hp
  simp only [Prod.mk.injEq] at hc₂
  obtain ⟨rfl, rfl, rfl⟩ := hc₂
  simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨ok1, a₄⟩, hok1, ⟨ok2, a₅⟩, hok2, ⟨ok3, sA'⟩, hok3, hp⟩ := hp
  obtain ⟨hVer1, ha₄⟩ := Auth.mem_support_step_verify.mp hok1
  obtain ⟨hVer2, -⟩ := Auth.mem_support_step_verify.mp hok2
  dsimp only at ha₄; subst ha₄
  simp only [Auth.Verdict, Auth.State.keys_issued, Auth.State.keys_verified,
    Auth.State.keys_init] at hVer1 hVer2
  simp only [Auth.State.keys_issued, Auth.State.keys_verified, Auth.State.keys_init] at hIssRc
  have hok1T : ok1 = true :=
    hmsch.verify_of_issue ak hak [] () (.spend 0 none) sc hIssSc _ (by simp) ok1 hVer1
  have hok2T : ok2 = true :=
    hmsch.verify_of_issue ak hak _ () (.receipt 0 none sc) rc hIssRc _ (by simp) ok2 hVer2
  simp only [verifySender, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hok3
  simp only [hok1T, hok2T, hok3.1, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hp
  subst hp
  simp [RpState.afterAccept]

end HonestTrace

/-! ### Concrete non-vacuous witnesses -/

namespace Witness

/-- Injective identifier map for two honest and two corrupt senders into `Fin 4`. -/
def ident4 : Principal (Fin 2) (Fin 2) → Fin 4
  | .honest j => ⟨j.val, by omega⟩
  | .corrupt e => ⟨2 + e.val, by omega⟩

/-- `ident4` is injective. -/
theorem ident4_injective : Function.Injective ident4 := by
  intro a b h
  cases a with
  | honest j₁ =>
    cases b with
    | honest j₂ =>
      simp only [ident4, Fin.mk.injEq] at h
      exact congrArg Principal.honest (Fin.ext h)
    | corrupt e₂ =>
      simp only [ident4, Fin.mk.injEq] at h; omega
  | corrupt e₁ =>
    cases b with
    | honest j₂ =>
      simp only [ident4, Fin.mk.injEq] at h; omega
    | corrupt e₂ =>
      simp only [ident4, Fin.mk.injEq] at h
      exact congrArg Principal.corrupt (Fin.ext (by omega))

/-- `Fin 4` is non-trivial. -/
theorem fin4_nontrivial : ∃ x₀ x₁ : Fin 4, x₀ ≠ x₁ := ⟨0, 1, by decide⟩

/-- `Fin 2` is non-trivial. -/
theorem fin2_nontrivial : ∃ x₀ x₁ : Fin 2, x₀ ≠ x₁ := ⟨0, 1, by decide⟩

/-- Perfectly binding (non-hiding) commitment `com () x r = (x, r)` over `Fin 4`. -/
def pairCommit : Credential.HashCommitment Unit (Fin 4) (Fin 4 × Fin 2) (Fin 2) where
  keyGen := pure ()
  com _ x r := (x, r)
  openGen := ProbComp.unifFin 1

/-- `pairCommit` has `bindingExperiment` success probability `0` against every adversary. -/
theorem pairCommit_binding_eq_zero
    (B : Unit → ProbComp (Commitment.BindingCollision (Fin 4) (Fin 4 × Fin 2) (Fin 2))) :
    Pr[(pairCommit.toScheme fin4_nontrivial).bindingExperiment B] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [Commitment.Scheme.bindingExperiment, pairCommit, Credential.HashCommitment.toScheme,
    Commitment.Scheme.isBindingCollision, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨_, -, w, -, rfl⟩ := hb
  by_cases hne : w.msg₀ ≠ w.msg₁
  · by_cases h₀ : (w.msg₀, w.opening₀) = w.commitment
    · have h₁ : (w.msg₁, w.opening₁) ≠ w.commitment := fun h =>
        hne (Prod.mk.inj (h₀.trans h.symm)).1
      simp [h₁]
    · simp [h₀]
  · simp [hne]

/-- Concrete `RpTypes` for the binding and vouching witnesses. -/
abbrev soundTypes : RpTypes where
  SenderId := Fin 4
  Hdr := Bool
  CK := Unit
  Salt := Fin 2
  SaltSt := List (ℕ × Fin 2)
  Com := Fin 4 × Fin 2
  AuthKey := Unit
  AuthPub := Unit
  Tag := ℕ

/-- Concrete `RpConfig` using `Deploy.lookup` (`ufAdv = 0`), `pairCommit` (perfectly binding), and
`SaltSource.fresh`. -/
def soundRp (mode : Mode) (allowUnauth : Bool := false) : RpConfig soundTypes where
  msch := Deploy.lookup Unit (Msg (Fin 4 × Fin 2) ℕ)
  commit := pairCommit
  salts := SaltSource.fresh (ProbComp.unifFin 1)
  mode := mode
  allowUnauth := allowUnauth

/-- Concrete authenticated-connection `SenderAuth` backed by `Deploy.lookup` (`ufAdv = 0`). -/
def soundConn :
    soundTypes.SenderAuth (Fin 2) (Fin 2) Unit Unit (Request Bool (Fin 4 × Fin 2) ℕ) ℕ :=
  connectionAuth (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)) ident4

/-- Honest stateful trace succeeds with probability `1` on `soundRp .keep`. -/
theorem honest_spend_keep_eq_one (j : Fin 2) (h : Bool) :
    Pr[exp (soundRp .keep) soundConn honestOk (honestSpendAdv j h)] = 1 :=
  honest_spend_keep (soundRp .keep) soundConn rfl Deploy.lookup_complete Deploy.lookup_complete j h

/-- Honest stateless trace succeeds with probability `1` on `soundRp .commit`. -/
theorem honest_spend_commit_eq_one (j : Fin 2) (h : Bool) :
    Pr[exp (soundRp .commit) soundConn honestOk (honestSpendAdv j h)] = 1 :=
  honest_spend_commit (soundRp .commit) soundConn rfl Deploy.lookup_complete Deploy.lookup_complete
    (SaltSource.consistent_fresh _) j h

/-- Honest unauthenticated trace succeeds with probability `1` on `soundRp mode true` in every
mode. -/
theorem honest_unauth_succeeds_eq_one (mode : Mode) (h : Bool) :
    Pr[exp (soundRp mode true) soundConn
      (fun ok st => ok && decide (st.rp.log.length = 1)) (honestUnauthAdv h)] = 1 :=
  honest_unauth_succeeds (soundRp mode true) soundConn rfl Deploy.lookup_complete h

/-- `binding_keep` instantiated on `soundRp .keep`: violation probability `0` for all `A`. -/
theorem binding_keep_eq_zero {β : Type} (A : Adversary soundTypes (Fin 2) (Fin 2) Unit ℕ β) :
    Pr[bindingExp (soundRp .keep) soundConn A] = 0 :=
  binding_keep (soundRp .keep) soundConn rfl ident4_injective A

/-- `binding_std` instantiated on `soundRp .commit`: violation probability `0` for all `A`. -/
theorem binding_std_eq_zero {β : Type} (A : Adversary soundTypes (Fin 2) (Fin 2) Unit ℕ β) :
    Pr[bindingExp (soundRp .commit) soundConn A] = 0 := by
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have h := binding_std (soundRp .commit) soundConn rfl ident4_injective fin4_nontrivial 0 A
  simpa only [soundRp, Deploy.lookup_ufAdv, pairCommit_binding_eq_zero, add_zero] using h

/-- `vouched_connection` instantiated on `soundRp` and `soundConn`: violation probability `0` for
all `A` and every `mode`. -/
theorem vouched_connection_eq_zero {β : Type} (mode : Mode)
    (A : Adversary soundTypes (Fin 2) (Fin 2) Unit ℕ β) :
    Pr[vouchedExp (soundRp mode) soundConn A] = 0 := by
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have h := vouched_connection_uf (soundRp mode)
    (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)) ident4 A
  simpa only [soundConn, Deploy.lookup_ufAdv] using h

/-- Joint binding and vouching on `soundRp .commit` and `soundConn`: violation probability `0`. -/
theorem bound_and_vouched_connection_eq_zero {β : Type}
    (A : Adversary soundTypes (Fin 2) (Fin 2) Unit ℕ β) :
    Pr[boundAndVouchedExp (soundRp .commit) soundConn A] = 0 := by
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have h := bound_and_vouched_connection_std (soundRp .commit)
    (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)) ident4 rfl ident4_injective
    fin4_nontrivial 0 A
  have heuf : (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)).eufAdv
      (senderAdv (soundRp .commit) soundConn A) ≤ 0 :=
    (AuthScheme.eufAdv_le_ufAdv _ _).trans_eq (Deploy.lookup_ufAdv _)
  have h' : Pr[boundAndVouchedExp (soundRp .commit) soundConn A] ≤
      (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)).eufAdv
        (senderAdv (soundRp .commit) soundConn A) := by
    simpa only [soundRp, soundConn, Deploy.lookup_ufAdv, pairCommit_binding_eq_zero,
      add_zero] using h
  exact h'.trans heuf

/-! #### Signature-vouching witness -/

/-- Default `Body` value for `soundTypes` (scoped to `Witness`, needed only for `Inhabited` in
`signatureForger`). -/
scoped instance instInhabitedSoundBody : Inhabited (Body (Fin 4 × Fin 2) ℕ) :=
  ⟨⟨0, none, 0, 0⟩⟩

/-- Message-echoing signature scheme (`sign _ m = pure (some m)`, `verify _ m σ = (σ == some m)`).
Correct and rejects `default = none`; **not** EUF-CMA-secure (hypothesis-inhabitation witness
only, mirroring `MoleSpec.Credential.Witness.echoSig` in `MoleSpec.Credential.Attacks`, reused in
`MoleSpec.Composed.Witness`). -/
def echoSig (M : Type) [DecidableEq M] : Signature.Scheme Unit Unit M (Option M) where
  keyGen := pure ((), ())
  sign _ m := pure (some m)
  verify _ m σ := decide (σ = some m)

/-- `echoSig` is correct. -/
theorem echoSig_correct (M : Type) [DecidableEq M] : (echoSig M).Correct := by
  intro _ _ m σ hσ
  simp only [echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  simp [echoSig, hσ]

/-- The identity body digest has `digestAdv = 0` against every adversary. -/
theorem digestAdv_id_eq_zero {C T : Type} [DecidableEq C] [DecidableEq T]
    (B : ProbComp (Option (Body C T × Body C T))) : digestAdv id B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [collExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨out, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some p => simp [id]

/-- Parametric instantiation of `vouched_signature` on `soundRp mode` for any
`Signature.Scheme` with `N = 2` honest signers and `dg = id` (`digestAdv = 0`). -/
theorem vouched_signature_of_scheme {VK SK Ev β : Type} [DecidableEq Ev] [Inhabited Ev]
    (mode : Mode) (S : Signature.Scheme VK SK (Bool × Body (Fin 4 × Fin 2) ℕ) Ev)
    (A : Adversary soundTypes (Fin 2) (Fin 2) (Fin 2 → VK) Ev β) :
    Pr[vouchedExp (soundRp mode) (signatureAuth S 2 ident4 id) A] ≤
      2 * Pr[S.eufCmaExperiment (signatureForger (soundRp mode) S 2 ident4 id A)] := by
  simpa only [Nat.cast_ofNat, digestAdv_id_eq_zero, add_zero] using
    vouched_signature (soundRp mode) S 2 ident4 id A

/-- Message type signed by `echoSig` in the signature-vouching witness (headers paired with the
full body, `dg = id`). -/
abbrev echoSigMsg : Type := Bool × Body (Fin 4 × Fin 2) ℕ

/-- Concrete instantiation of `vouched_signature` with `echoSig` (hypothesis-inhabitation
check; see module docstring for the non-EUF-CMA disclaimer). -/
theorem vouched_signature_le {β : Type} (mode : Mode)
    (A : Adversary soundTypes (Fin 2) (Fin 2) (Fin 2 → Unit) (Option echoSigMsg) β) :
    Pr[vouchedExp (soundRp mode) (signatureAuth (echoSig echoSigMsg) 2 ident4 id) A] ≤
      2 * Pr[(echoSig echoSigMsg).eufCmaExperiment
        (signatureForger (soundRp mode) (echoSig echoSigMsg) 2 ident4 id A)] :=
  vouched_signature_of_scheme mode (echoSig echoSigMsg) A

/-- Against the 0-query adversary `fun _ => pure ()`, `echoSig`'s `eufCmaExperiment` term in
`vouched_signature_le` vanishes (because `signatureForger` outputs `default = none`, which
`echoSig.verify` rejects). -/
theorem vouched_signature_zero_query_eq_zero (mode : Mode) :
    Pr[(echoSig echoSigMsg).eufCmaExperiment
      (signatureForger (soundRp mode) (echoSig echoSigMsg) 2 ident4 id
        (fun _ => pure ()))] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, signatureForger, toEufForger,
    senderAdv, Credential.Reduction.adv, ProbOracleComp.simulateState_pure,
    ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
    StateT.run_bind, StateT.run_pure, StateT.run_lift, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hb
  simp [echoSig, default]

/-- Honest stateless spend trace succeeds with probability `1` under `signatureAuth echoSig`. -/
theorem honest_spend_signature_eq_one (j : Fin 2) (h : Bool) :
    Pr[exp (soundRp .commit) (signatureAuth (echoSig echoSigMsg) 2 ident4 id) honestOk
      (honestSpendAdv j h)] = 1 :=
  honest_spend_commit (soundRp .commit) _ rfl Deploy.lookup_complete
    (signatureAuth_complete (echoSig_correct _) 2 ident4 id) (SaltSource.consistent_fresh _) j h

/-- Stateless binding holds with violation probability `0` for `signatureAuth echoSig` (confirming
Property 1 does not depend on EUF-CMA security of the signature scheme; note `echoSig` has
`VK = Unit`, reflecting that `ident4` is static and key-independent). -/
theorem binding_signature_eq_zero {β : Type}
    (A : Adversary soundTypes (Fin 2) (Fin 2) (Fin 2 → Unit) (Option echoSigMsg) β) :
    Pr[bindingExp (soundRp .commit) (signatureAuth (echoSig echoSigMsg) 2 ident4 id) A] = 0 := by
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have h := binding_signature_std (soundRp .commit) (echoSig echoSigMsg) 2 ident4 id rfl
    ident4_injective fin4_nontrivial 0 A
  simpa only [soundRp, Deploy.lookup_ufAdv, pairCommit_binding_eq_zero, add_zero] using h

/-! #### Hiding and simultaneous same-salt-binding witness -/

/-- One-time-pad commitment over `Fin 2`: `com () x r = x + r` with uniform `r : Fin 2`.
Perfectly hiding and perfectly *same-salt* binding, though not binding under distinct openings. -/
noncomputable def xorCommit : Credential.HashCommitment Unit (Fin 2) (Fin 2) (Fin 2) where
  keyGen := pure ()
  com _ x r := x + r
  openGen := ProbComp.uniform (Fin 2)

/-- `xorCommit.toScheme` is perfectly hiding at `()`. -/
theorem xorCommit_perfectlyHiding :
    (xorCommit.toScheme fin2_nontrivial).PerfectlyHidingAt () := by
  intro m₀ m₁
  ext c
  fin_cases m₀ <;> fin_cases m₁ <;> fin_cases c <;>
    simp [Commitment.Scheme.commitment, Credential.HashCommitment.toScheme, xorCommit, pmf_norm,
      ProbComp.eval_uniform, tsum_fintype, Fin.sum_univ_two, PMF.uniformOfFintype_apply]

/-- `xorCommit` has `hidingExperiment` advantage `0` against every `TwoStage` adversary. -/
theorem xorCommit_hiding_eq_zero {σ : Type}
    (B : TwoStage Unit (MessagePair (Fin 2)) (Fin 2) Bool σ) :
    Adv[(xorCommit.toScheme fin2_nontrivial).hidingExperiment B false,
      (xorCommit.toScheme fin2_nontrivial).hidingExperiment B true] = 0 := by
  have h := Commitment.Scheme.advantage_lrExperiment_eq_zero xorCommit_perfectlyHiding B
  simpa only [Commitment.Scheme.hidingExperiment, Credential.HashCommitment.toScheme, xorCommit,
    Experiment.advantage, pure_bind] using h

/-- `xorCommit` has `sameSaltBindAdv = 0` against every adversary (because `x ↦ x + r` is injective
for each fixed `r : Fin 2`). -/
theorem xorCommit_sameSaltBindAdv_eq_zero
    (B : Unit → ProbComp (Option (Fin 2 × Fin 2 × Fin 2))) :
    sameSaltBindAdv xorCommit B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [sameSaltBindExp, xorCommit, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨_, -, out, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some w =>
    rcases w with ⟨r, m₀, m₁⟩
    exact decide_eq_false fun ⟨hne, heq⟩ => hne (add_right_cancel heq)

/-- `xorCommit` is **not** binding under distinct openings (`0 + 0 = 1 + 1 = 0` in `Fin 2`),
separating `sameSaltBindAdv` from `Commitment.Scheme.bindingExperiment`. -/
theorem xor_bindingExperiment_eq_one :
    Pr[(xorCommit.toScheme fin2_nontrivial).bindingExperiment
      (fun _ => pure ⟨0, 0, 0, 1, 1⟩)] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [Commitment.Scheme.bindingExperiment, Credential.HashCommitment.toScheme, xorCommit,
    Commitment.Scheme.isBindingCollision, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨⟨⟩, -, _, rfl, rfl⟩ := hb
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by decide, by decide⟩, by decide⟩

/-- The ideal function-table PRF `tablePrf f x = f x`. -/
def tablePrf (D R : Type) : (D → R) → D → R := fun f x => f x

/-- `tablePrf` has `PRF.advantage = 0` against every adversary (even unbounded). -/
theorem tablePrf_advantage_eq_zero {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (A : PRF.Adversary D R) :
    PRF.advantage (tablePrf D R) A = 0 :=
  Game.advantage_self _

/-- A simple deterministic MAC authenticator keyed by a function table `D → Fin 2` (so `k` and
`k_rp` share the same key type, enabling direct comparison with `sharedKeyHidingGame`). Its 1-bit
tag is **not** unforgeable; it is used solely in hiding witnesses, where the Moderator already
holds `k`. -/
noncomputable def tableMac (D : Type) [Fintype D] [DecidableEq D] :
    AuthScheme Unit (D → Fin 2) Unit (D × Fin 2) (Fin 2) :=
  (Deploy.Mac.ofDet fun (k : D → Fin 2) (m : D × Fin 2) => k m.1 + m.2).auth
    ((fun k _ => k) <$> ProbComp.uniform (D → Fin 2))

/-- `hiding_fresh` instantiated on `xorCommit` and `tableMac`: advantage `0` for every `q`-query
Moderator. -/
theorem hiding_fresh_eq_zero {q : ℕ}
    (A : HideAdversary Unit Unit (Fin 4 → Fin 2) (Fin 4) (Fin 2) (Fin 2) (Fin 2))
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv xorCommit (tableMac (Fin 4)) Prod.mk
      (SaltSource.fresh xorCommit.openGen) A = 0 := by
  rw [hiding_fresh_eq xorCommit fin2_nontrivial 0 (tableMac (Fin 4)) Prod.mk A hA,
    xorCommit_hiding_eq_zero, mul_zero]

/-- `hiding_prf_finite` (hence `hiding_prf`) instantiated on `xorCommit` and `tablePrf` with
independent `k_rp` and `k`: advantage `0` for every `q`-query Moderator. -/
theorem hiding_prf_eq_zero {q : ℕ}
    (A : HideAdversary Unit Unit (Fin 4 → Fin 2) (Fin 4) (Fin 2) (Fin 2) (Fin 2))
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv xorCommit (tableMac (Fin 4)) Prod.mk
      (SaltSource.prf (ProbComp.uniform (Fin 4 → Fin 2)) (tablePrf (Fin 4) (Fin 2)) id) A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := hiding_prf_finite xorCommit fin2_nontrivial 0 (ProbComp.eval_uniform _)
    (tableMac (Fin 4)) Prod.mk (tablePrf (Fin 4) (Fin 2)) Function.injective_id A hA
  simpa only [tablePrf_advantage_eq_zero, xorCommit_hiding_eq_zero, mul_zero, add_zero] using h

/-- `hiding_prf_draft_fixed` instantiated on `n`-octet nonces (`FixedBytes n`) with the exact
`senderSaltInputFixed n` encoding, `xorCommit`, and `tablePrf`: advantage `0` for every `q`-query
Moderator. -/
theorem hiding_prf_draft_fixed_eq_zero_of_len (n : ℕ) {q : ℕ}
    (A : HideAdversary Unit Unit (FixedBytes (20 + n) → Fin 2) (FixedBytes n)
      (Fin 2) (Fin 2) (Fin 2))
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv xorCommit (tableMac (FixedBytes (20 + n)))
      (fun m c => (senderSaltInputFixed n m, c))
      (SaltSource.prf (ProbComp.uniform (FixedBytes (20 + n) → Fin 2))
        (tablePrf (FixedBytes (20 + n)) (Fin 2)) (senderSaltInputFixed n)) A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := hiding_prf_draft_fixed n xorCommit fin2_nontrivial 0 (ProbComp.eval_uniform _)
    (tableMac (FixedBytes (20 + n))) (fun m c => (senderSaltInputFixed n m, c))
    (tablePrf (FixedBytes (20 + n)) (Fin 2)) A hA
  simpa only [tablePrf_advantage_eq_zero, xorCommit_hiding_eq_zero, mul_zero, add_zero] using h

/-- `hiding_prf_draft_fixed` instantiated on 32-octet nonces (`FixedBytes 32`, giving
`20 + 32 = 52`-octet PRF inputs) with the exact `senderSaltInputFixed 32` encoding, `xorCommit`,
and `tablePrf`: advantage `0` for every `q`-query Moderator. -/
theorem hiding_prf_draft_fixed_eq_zero {q : ℕ}
    (A : HideAdversary Unit Unit (FixedBytes (20 + 32) → Fin 2) (FixedBytes 32)
      (Fin 2) (Fin 2) (Fin 2))
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    senderHidingAdv xorCommit (tableMac (FixedBytes (20 + 32)))
      (fun n c => (senderSaltInputFixed 32 n, c))
      (SaltSource.prf (ProbComp.uniform (FixedBytes (20 + 32) → Fin 2))
        (tablePrf (FixedBytes (20 + 32)) (Fin 2)) (senderSaltInputFixed 32)) A = 0 :=
  hiding_prf_draft_fixed_eq_zero_of_len 32 A hA

/-- Concrete `RpTypes` using `xorCommit` (one honest sender `Unit`, one corrupt sender `Unit`,
`SenderId = Fin 2`). -/
abbrev xorTypes : RpTypes where
  SenderId := Fin 2
  Hdr := Bool
  CK := Unit
  Salt := Fin 2
  SaltSt := List (ℕ × Fin 2)
  Com := Fin 2
  AuthKey := Unit
  AuthPub := Unit
  Tag := ℕ

/-- Injective identifier map for `Principal Unit Unit → Fin 2`. -/
def ident2 : Principal Unit Unit → Fin 2
  | .honest () => 0
  | .corrupt () => 1

/-- `ident2` is injective. -/
theorem ident2_injective : Function.Injective ident2 := by
  intro a b h
  cases a with
  | honest j₁ =>
    cases j₁
    cases b with
    | honest j₂ => cases j₂; rfl
    | corrupt e₂ => cases e₂; exact absurd h (by decide)
  | corrupt e₁ =>
    cases e₁
    cases b with
    | honest j₂ => cases j₂; exact absurd h (by decide)
    | corrupt e₂ => cases e₂; rfl

/-- On `xorCommit` (the *same* perfectly hiding commitment as `hiding_prf_eq_zero`),
`binding_std_sameSalt` gives `Pr[bindingExp] = 0` for every adversary. -/
theorem xor_binding_std_sameSalt_eq_zero {β : Type}
    (A : Adversary xorTypes Unit Unit Unit ℕ β) :
    let rp : RpConfig xorTypes :=
      ⟨Deploy.lookup Unit (Msg (Fin 2) ℕ), xorCommit,
        SaltSource.fresh (ProbComp.uniform (Fin 2)), .commit, false⟩
    let sa := connectionAuth (Deploy.lookup Unit (Request Bool (Fin 2) ℕ)) ident2
    Pr[bindingExp rp sa A] = 0 := by
  intro rp sa
  refine le_antisymm ?_ ENNReal.toReal_nonneg
  have h := binding_std_sameSalt rp sa rfl ident2_injective (SaltSource.consistent_fresh _) A
  have heuf : rp.msch.eufAdv (authAdv rp sa A) ≤ 0 :=
    (AuthScheme.eufAdv_le_ufAdv _ _).trans_eq (Deploy.lookup_ufAdv _)
  have h' : Pr[bindingExp rp sa A] ≤ rp.msch.eufAdv (authAdv rp sa A) := by
    simpa only [rp, xorCommit_sameSaltBindAdv_eq_zero, add_zero] using h
  exact h'.trans heuf

/-! #### Concrete instantiations of the ten primary necessity counterexamples -/

/-- Concrete `unbound_resign` witness on `soundRp .unbound` and `soundConn`. -/
theorem unbound_resign_eq_one :
    Pr[bindingExp (soundRp .unbound) soundConn (resignAttacker 0 0 false)] = 1 :=
  unbound_resign (soundRp .unbound) soundConn rfl Deploy.lookup_complete 0 0 false

/-- Concrete `const_commit_resign` witness in `Mode.commit` with a constant commitment returning
`(0, 0)`. -/
theorem const_commit_resign_eq_one :
    let rp : RpConfig soundTypes :=
      { soundRp .commit with commit := ⟨pure (), fun _ _ _ => (0, 0), ProbComp.unifFin 1⟩ }
    Pr[bindingExp rp soundConn (resignAttacker 0 0 false)] = 1 :=
  const_commit_resign _ soundConn rfl (0, 0) (fun _ _ _ => rfl) Deploy.lookup_complete 0 0 false

/-- Concrete `unbound_strip_unauth` witness on `soundRp .unbound true` and `soundConn`. -/
theorem unbound_strip_unauth_eq_one :
    Pr[unauthExp (soundRp .unbound true) soundConn (stripAttacker 0 false)] = 1 :=
  unbound_strip_unauth (soundRp .unbound true) soundConn rfl rfl Deploy.lookup_complete 0 false

/-- Concrete `same_ident_resign` witness in every mode (`Mode.keep`, `Mode.commit`, and
`Mode.unbound`) when `ident` is constant. -/
theorem same_ident_resign_eq_one (mode : Mode) :
    Pr[bindingExp (soundRp mode)
      (connectionAuth (Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ)) (fun _ => 0))
      (resignAttacker 0 0 false)] = 1 :=
  same_ident_resign (soundRp mode) _ Deploy.lookup_complete (SaltSource.consistent_fresh _)
    0 0 rfl false

/-- Authentication-method assignment for `cross_method_resign_eq_one`: honest senders use
`AuthMethod.httpMsgSig`, corrupt senders use `AuthMethod.dpop`. -/
def crossMethodOf : Principal (Fin 2) (Fin 2) → AuthMethod
  | .honest _ => .httpMsgSig
  | .corrupt _ => .dpop

/-- Raw (unlabeled) identifier assignment for `cross_method_resign_eq_one`: injective within each
method, but overlapping between `.honest j` and `.corrupt j`. -/
def crossRawOf : Principal (Fin 2) (Fin 2) → Fin 4
  | .honest j => ⟨j.val, by omega⟩
  | .corrupt e => ⟨e.val, by omega⟩

/-- `crossMethodOf` and `crossRawOf` are genuinely `MethodSeparated`. -/
theorem crossMethod_separated : MethodSeparated crossMethodOf crossRawOf := by
  refine ⟨fun p₁ p₂ hm hr => ?_⟩
  cases p₁ with
  | honest j₁ =>
    cases p₂ with
    | honest j₂ =>
      simp only [crossRawOf, Fin.mk.injEq] at hr
      exact congrArg Principal.honest (Fin.ext hr)
    | corrupt _ => cases hm
  | corrupt e₁ =>
    cases p₂ with
    | honest _ => cases hm
    | corrupt e₂ =>
      simp only [crossRawOf, Fin.mk.injEq] at hr
      exact congrArg Principal.corrupt (Fin.ext hr)

/-- Concrete `cross_method_resign` witness in every mode on the `MethodSeparated` pair
`(crossMethodOf, crossRawOf)` (see `crossMethod_separated`) when the method label is omitted. -/
theorem cross_method_resign_eq_one (mode : Mode) :
    Pr[bindingExp (soundRp mode)
      ⟨Deploy.lookup (Fin 2) (Request Bool (Fin 4 × Fin 2) ℕ), crossRawOf, connectionCover⟩
      (resignAttacker 0 0 false)] = 1 :=
  cross_method_resign (soundRp mode) _ connectionCover crossMethodOf crossRawOf 0 0
    (by decide) rfl Deploy.lookup_complete (SaltSource.consistent_fresh _) false

/-- Concrete `headers_only_swap` witness with an unforgeable `Deploy.lookup` header authenticator
(so `Vouched` fails purely because the body is uncovered, not because the signature is weak). -/
theorem headers_only_swap_eq_one (mode : Mode) :
    Pr[vouchedExp (soundRp mode)
      (headersOnlyAuth (Deploy.lookup (Fin 2) Bool) ident4) (swapAttacker 0 false)] = 1 :=
  headers_only_swap (soundRp mode) (Deploy.lookup (Fin 2) Bool) ident4
    Deploy.lookup_complete Deploy.lookup_complete (SaltSource.consistent_fresh _) 0 false

/-- Concrete `bearer_swap` witness with distinct deterministic tokens `j ↦ j` in `Fin 2`. -/
theorem bearer_swap_eq_one (mode : Mode) :
    Pr[vouchedExp (soundRp mode)
      (bearerAuth (pure (fun j : Fin 2 => j)) ident4) (swapAttacker 0 false)] = 1 :=
  bearer_swap (soundRp mode) _ ident4 Deploy.lookup_complete (SaltSource.consistent_fresh _)
    0 false

/-- Concrete `unsalted_breaks_hiding` witness (`com _ x _ = x`, ignoring fresh uniform salts). -/
theorem unsalted_breaks_hiding_eq_one :
    let H : Credential.HashCommitment Unit (Fin 2) (Fin 2) (Fin 2) :=
      ⟨pure (), fun _ x _ => x, ProbComp.uniform (Fin 2)⟩
    senderHidingAdv H (tableMac (Fin 4)) Prod.mk (SaltSource.fresh H.openGen)
      (unsaltedAttacker (fun _ x => x) 0 0 1) = 1 :=
  unsalted_breaks_hiding _ (fun _ x => x) (fun _ _ _ => rfl) (tableMac (Fin 4)) Prod.mk _ 0 0 1
    (fun _ _ => by decide)

/-- Concrete `shared_key_breaks_hiding` witness on the **exact same** `xorCommit` and `tablePrf`
that achieve advantage `0` in `hiding_prf_eq_zero`, proving that setting `k_rp = k` jumps the
Moderator's advantage from `0` to `1`. -/
theorem shared_key_breaks_hiding_eq_one :
    sharedKeyHidingAdv xorCommit (tableMac (Fin 4)) Prod.mk (tablePrf (Fin 4) (Fin 2)) id
      (sharedKeyAttacker xorCommit (tablePrf (Fin 4) (Fin 2)) id 0 0 1) = 1 :=
  shared_key_breaks_hiding xorCommit (tableMac (Fin 4)) Prod.mk (tablePrf (Fin 4) (Fin 2)) id 0 0 1
    fun _ _ ak _ h => by
      have := add_right_cancel (show (0 : Fin 2) + ak.2 () 0 = 1 + ak.2 () 0 from h)
      exact absurd this (by decide)

/-- Concrete `repeated_salt_breaks_hiding` witness on `xorCommit` with a single secret uniform
salt reused across nonces `0` and `1`. -/
theorem repeated_salt_breaks_hiding_eq_one :
    senderHidingAdv xorCommit (tableMac (Fin 4)) Prod.mk
      (SaltSource.fixed (ProbComp.uniform (Fin 2)))
      (repeatedSaltAttacker 0 1 0 1) = 1 :=
  repeated_salt_breaks_hiding xorCommit (tableMac (Fin 4)) Prod.mk (ProbComp.uniform (Fin 2))
    (by decide : (0 : Fin 4) ≠ 1) 0 1 fun _ _ r _ h => by
      have := add_right_cancel (show (0 : Fin 2) + r = 1 + r from h)
      exact absurd this (by decide)

end Witness

end MoleSpec.RequestBinding.Sender
