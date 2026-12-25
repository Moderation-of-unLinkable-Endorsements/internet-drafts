module

public import MoleSpec.RequestBinding.Sender.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Property 1: a receipt stays with the challenged sender

This module proves the inductive invariant of the sender-binding game and derives Property 1
(sender binding), the unauthenticated-request rejection rules, single-use-per-nonce, receipt
authenticity, and log-length bounds. None of these results assumes any cryptographic security of
the sender authenticator `sa.scheme`: they hold identically for message signatures, DPoP, client
TLS certificates, TLS exporter values, cookies, and bearer tokens.

## Main results

* **Stateful binding (`Mode.keep`):**
  * `binding_keep_id`: `Pr[bindingIdExp] = 0` unconditionally (zero assumptions on `sa`, `msch`,
    `commit`, or `salts`).
  * `binding_keep`: `Pr[bindingExp] = 0` whenever `sa.DistinctIds` (zero cryptographic
    assumptions).
* **Unauthenticated-request and mismatch rejection (both directions) & mandatory commitment:**
  * `unauth_rejected_keep`, `auth_for_unauth_rejected_keep`, `auth_mismatch_rejected_keep`: in
    `Mode.keep`, both directions of authentication-status mismatch are rejected with violation
    probability `0` unconditionally, even when `rp.allowUnauth = true`.
  * `unauth_rejected_of_not_allowUnauth`, `no_unauth_accepted_of_not_allowUnauth`: in any mode
    (including `Mode.commit`), when `rp.allowUnauth = false`, `Pr[unauthExp] = 0` and in fact no
    unauthenticated POST is accepted at all, unconditionally.
  * `commit_rejects_missing_com`: in `Mode.commit`, every accepted receipt POST carries a
    commitment (`Pr[missingComExp] = 0`).
  * `unauth_rejected_bound_context`: in any mode **other than** `Mode.commit` (`rp.mode ≠ .commit`)
    and for any `allowUnauth`, a receipt carrying a sender commitment (`com = some _`) is never
    accepted on an unauthenticated request (`Pr[unauthBoundCtxExp] = 0`).
  * `unauth_rejected_commit_{sameSalt,euf}`, `unauth_rejected_commit`,
    `auth_for_unauth_rejected_commit_{sameSalt,euf}`,
    `auth_mismatch_rejected_commit_{sameSalt,euf}`: in `Mode.commit`, because unauthenticated
    requests carry a commitment to the reserved sentinel `none : Option R.SenderId`, both directions
    of mismatch reduce to `rp.msch.eufAdv` (or `ufAdv`) plus `sameSaltBindAdv` (resp.
    `Commitment.Scheme.bindingExperiment`), with **no** `sa.DistinctIds` assumption. (For the
    ablated `Mode.commitOmitUnauth`, `unauth_rejected_commitOmitUnauth_euf` needs only
    `rp.msch.eufAdv`, because `some c ≠ none`.) Because `rp.msch` is never corrupted in `game`,
    these `Mode.commit` bounds assume an honest Moderator; see
    `MoleSpec.RequestBinding.Sender.Moderator` for the malicious-Moderator proof where the Moderator
    holds the shared key `k` and cannot compute the secret per-nonce salt. Note also that `sa.ident`
    is static and key-independent (see `Defs.lean`).
* **Stateless binding (`Mode.commit`):**
  * `authRed`, `authAdv`, `isQueryBounded_authAdv`: explicit stateful reduction to `Auth.game`
    making at most `2 * q` queries for a `q`-query adversary.
  * `binding_std_sameSalt`: for any `SaltSource.Consistent` salt source and `sa.DistinctIds`,
    `Pr[bindingExp] ≤ rp.msch.eufAdv (authAdv ...) + sameSaltBindAdv rp.commit (sameSaltRed ...)`.
    Because the RP recomputes the salt itself, colliding requires two distinct `Option SenderId`
    values opening the same commitment under the *same* salt.
  * `binding_std_euf`, `binding_std`: for *any* salt source and `sa.DistinctIds`,
    `Pr[bindingExp]` is bounded by `rp.msch.eufAdv` (resp. `rp.msch.ufAdv`) plus
    `Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed ...)]`, discharging directly to
    `cslib-frontier`'s `Commitment.Scheme.bindingExperiment` (with `none` as fallback message).
  * `binding_std_id`, `binding_std_id_euf`, `binding_std_id_sameSalt`: identifier-level
    counterparts without `sa.DistinctIds`.
* **Presentation binding (Mode 2) and composition with sender binding:**
  * `presBind_matches_eq_zero`: when `rp.checkPresBind = true`, `Pr[presBindMatchExp] = 0`.
  * `pres_bound_le`: when `rp.checkPresBind = true`, `Pr[presBoundExp] ≤ rp.msch.eufAdv`.
  * `bound_and_presBound_keep`, `bound_and_presBound_commit_sameSalt`,
    `bound_and_presBound_commit_euf`: joint `Bound ∧ PresBound` paying only a **single**
    `rp.msch.eufAdv` term (presentation binding says what the spend is for; sender binding limits
    who can deliver the receipt).
  * `presBound_proj_le`, `presBound_intended_le`: if every receipt moderated for an accepted nonce
    used a `presentation_binding` computed from an intended header in `intended n`, the accepted
    request's projected field (e.g. `Signature-Agent`) matches an intended header up to
    `rp.msch.eufAdv` plus a collision of `rp.computePresBind`.
* **Auxiliary guarantees:** `onceEach_game` (`Pr[onceEachExp] = 0`), `receipt_backed_le`
  (`Pr[receiptExp] ≤ rp.msch.eufAdv`), and `length_log_le`, `length_sent_le`, `length_coll_le`
  (each `≤ q` for a `q`-query adversary).
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Helper lemmas for `Auth.State.eufForged` and `recordColl` -/

private theorem eufForged_verified_of_eufForged {I K V T : Type}
    [DecidableEq I] [DecidableEq V] [DecidableEq T]
    {a : Auth.State I K V T} (h : a.eufForged = true) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).eufForged = true := by
  by_contra hne
  have hf : (a.verified x ok).eufForged = false := Bool.eq_false_iff.mpr hne
  exact Bool.false_ne_true ((Auth.State.of_eufForged_verified_eq_false hf).1.symm.trans h)

private theorem mem_support_issueOracle {I K P V T : Type}
    {S : AuthScheme I K P V T} {i : I} {v : V} {a : Auth.State I K V T}
    {z : T × Auth.State I K V T}
    (hz : z ∈ (ProbComp.eval (Auth.issueOracle S i v a)).support) :
    z.2 = a.issued ⟨i, v, z.1⟩ := by
  simp only [Auth.issueOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨t, -, rfl⟩ := hz
  rfl

private theorem mem_support_verifyOracle {I K P V T : Type}
    [DecidableEq I] [DecidableEq V] [DecidableEq T]
    {S : AuthScheme I K P V T} {i : I} {v : V} {t : T} {a : Auth.State I K V T}
    {z : Bool × Auth.State I K V T}
    (hz : z ∈ (ProbComp.eval (Auth.verifyOracle S i v t a)).support) :
    z.2 = a.verified ⟨i, v, t⟩ z.1 :=
  (Auth.mem_support_step_verify (S := S) (i := i) (v := v) (t := t) (a := a) (z := z)).mp hz |>.2

/-- A `BindingCollision` is valid under commitment function `com` and key `ck`. -/
def ValidCollision {CK M C O : Type} (com : CK → M → O → C) (ck : CK)
    (w : Commitment.BindingCollision M C O) : Prop :=
  w.msg₀ ≠ w.msg₁ ∧ com ck w.msg₀ w.opening₀ = w.commitment ∧
    com ck w.msg₁ w.opening₁ = w.commitment

private theorem recordColl_ne_nil {R : RpTypes} {J E : Type}
    [DecidableEq R.SenderId] [DecidableEq R.Com]
    {com : R.CK → Option R.SenderId → R.Salt → R.Com} {ck : R.CK}
    {ident : Principal J E → R.SenderId} {s : RpState R J E}
    {n : ℕ} {who : Option (Principal J E)} {r? : Option R.Salt}
    (h : s.coll ≠ []) : recordColl com ck ident s n who r? ≠ [] := by
  unfold recordColl
  split
  · dsimp only
    split_ifs
    · exact List.cons_ne_nil _ _
    · exact h
  · exact h

private theorem recordColl_valid {R : RpTypes} {J E : Type}
    [DecidableEq R.SenderId] [DecidableEq R.Com]
    {com : R.CK → Option R.SenderId → R.Salt → R.Com} {ck : R.CK}
    {ident : Principal J E → R.SenderId} {s : RpState R J E}
    {n : ℕ} {who : Option (Principal J E)} {r? : Option R.Salt}
    (h : ∀ w ∈ s.coll, ValidCollision com ck w) :
    ∀ w ∈ recordColl com ck ident s n who r?, ValidCollision com ck w := by
  intro w hw
  unfold recordColl at hw
  split at hw
  · dsimp only at hw
    split_ifs at hw with hc
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hc.1, rfl, hc.2.symm⟩
      · exact h w hw
    · exact h w hw
  · exact h w hw

private theorem length_recordColl_le {R : RpTypes} {J E : Type}
    [DecidableEq R.SenderId] [DecidableEq R.Com]
    (com : R.CK → Option R.SenderId → R.Salt → R.Com) (ck : R.CK)
    (ident : Principal J E → R.SenderId) (s : RpState R J E)
    (n : ℕ) (who : Option (Principal J E)) (r? : Option R.Salt) :
    (recordColl com ck ident s n who r?).length ≤ s.coll.length + 1 := by
  unfold recordColl
  split
  · dsimp only; split_ifs <;> simp
  · exact Nat.le_succ _

/-! ### Game invariant -/

section Invariant

variable {R : RpTypes} {J E SK PS Covered Ev : Type}

/-- Unconditional invariants holding in every reachable `GameState`, regardless of forgeries. -/
structure BaseInv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (st : GameState R J E SK Covered Ev) : Prop where
  /-- Nonces at or above `next` have not been challenged. -/
  fresh : ∀ n, st.rp.next ≤ n → st.rp.chal n = none
  /-- Nonces at or above `next` have no recorded challenge salt. -/
  freshSalt : ∀ n, st.rp.next ≤ n → st.rp.chalSalt n = none
  /-- Every entry in `coll` is a genuine commitment collision under `st.ck`. -/
  collValid : ∀ w ∈ st.rp.coll, ValidCollision rp.commit.com st.ck w
  /-- Every accepted nonce is recorded in `used`. -/
  used : ∀ e ∈ st.rp.log, e.req.body.nonce ∈ st.rp.used
  /-- No nonce is accepted twice. -/
  nodup : OnceEach st.rp
  /-- In `Mode.keep`, identifier-level binding holds unconditionally. -/
  kept : rp.mode = .keep → BoundId sa.ident st.rp
  /-- When `allowUnauth = false`, every accepted POST has an authenticated sender. -/
  noUnauth : rp.allowUnauth = false → ∀ e ∈ st.rp.log, e.sender.isSome = true
  /-- Outside `Mode.commit`, no unauthenticated accepted POST carries a sender commitment. -/
  unauthBoundCtx : rp.mode ≠ .commit → RejectsUnauthBoundCtx st.rp
  /-- In `Mode.commit`, every accepted POST carries a sender commitment. -/
  missingCom : rp.mode = .commit → RejectsMissingCom st.rp
  /-- When `checkPresBind = true`, every accepted POST's `pb` matches `rp.computePresBind`. -/
  presMatch : rp.checkPresBind = true → PresBindMatches rp.computePresBind st.rp
  /-- The RP–Moderator authenticator key is never corrupted in this game. -/
  authUncorrupt : st.auth.corrupted = []
  /-- Honest sender authenticator keys are never corrupted in this game. -/
  senderUncorrupt : st.senderAuth.corrupted = []

/-- Invariants holding unless an existential forgery against `rp.msch` was accepted. -/
structure GoodAuth (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (st : GameState R J E SK Covered Ev) : Prop where
  /-- Every issued spend context matches an issued challenge (and, in `Mode.commit` /
  `Mode.commitOmitUnauth`, its recorded salted commitment). -/
  spend : ∀ x ∈ st.auth.log, ∀ n c?, x.value = .spend n c? →
    ∃ orig, st.rp.chal n = some orig ∧
      (rp.mode = .commit → ∃ r, st.rp.chalSalt n = some r ∧
        c? = some (rp.commit.com st.ck (orig.map sa.ident) r)) ∧
      (rp.mode = .commitOmitUnauth → match orig with
        | none => c? = none
        | some p => ∃ r, st.rp.chalSalt n = some r ∧
            c? = some (rp.commit.com st.ck (some (sa.ident p)) r))
  /-- Every issued receipt corresponds to a `(nonce, com, sc, pb)` recorded in `moderated`. -/
  receipt : ∀ x ∈ st.auth.log, ∀ n c? sc pb, x.value = .receipt n c? sc pb →
    (n, c?, sc, pb) ∈ st.rp.moderated
  /-- In `Mode.commit`, every accepted POST matches the challenged optional sender identifier unless
  a commitment collision has been recorded. -/
  boundId : rp.mode = .commit → ∀ e ∈ st.rp.log,
    (st.rp.chal e.req.body.nonce).map (Option.map sa.ident) = some (e.sender.map sa.ident) ∨
      st.rp.coll ≠ []
  /-- In the ablated `Mode.commitOmitUnauth`, every unauthenticated accepted POST answered an
  unauthenticated challenge (assuming no `rp.msch` forgery). -/
  unauthOmit : rp.mode = .commitOmitUnauth → ∀ e ∈ st.rp.log, e.sender = none →
    st.rp.chal e.req.body.nonce = some none
  /-- Every accepted POST carries `(nonce, com, sc, pb)` for which the Moderator issued a receipt
  (payload-level, not tag-exact `rc`, matching `eufAdv`). -/
  backed : ReceiptBacked st.rp

/-- Invariants holding unless an existential forgery against `sa.scheme` was accepted. -/
structure GoodSender (sa : R.SenderAuth J E SK PS Covered Ev)
    (st : GameState R J E SK Covered Ev) : Prop where
  /-- Every issued sender-evidence record covers a request in `sent`. -/
  sig : ∀ x ∈ st.senderAuth.log, ∃ req, (x.key, req) ∈ st.rp.sent ∧ x.value = sa.covers req
  /-- Every POST accepted for an honest sender shares its covered projection with some request that
  sender authenticated. -/
  vouch : ∀ e ∈ st.rp.log, ∀ j, e.sender = some (.honest j) →
    ∃ req, (j, req) ∈ st.rp.sent ∧ sa.covers e.req = sa.covers req

/-- The combined inductive invariant of the sender-binding game. -/
def Inv [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq J] [DecidableEq Covered]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (st : GameState R J E SK Covered Ev) : Prop :=
  BaseInv rp sa st ∧
    (st.auth.eufForged = true ∨ GoodAuth rp sa st) ∧
    (st.senderAuth.eufForged = true ∨ GoodSender sa st)

private theorem mem_support_computeCom {rp : RpConfig R} {ident : Principal J E → R.SenderId}
    {ck : R.CK} {n : ℕ} {who : Option (Principal J E)} {saltSt : R.SaltSt}
    {c? : Option R.Com} {r? : Option R.Salt} {saltSt' : R.SaltSt}
    (h : (c?, r?, saltSt') ∈ (ProbComp.eval (computeCom rp ident ck n who saltSt)).support) :
    (rp.mode ≠ .commit → who = none → c? = none ∧ r? = none ∧ saltSt' = saltSt) ∧
    (rp.mode = .commit →
      ∃ r, (r, saltSt') ∈ (ProbComp.eval (rp.salts.get n saltSt)).support ∧
        r? = some r ∧ c? = some (rp.commit.com ck (who.map ident) r)) ∧
    (rp.mode = .commitOmitUnauth → ∀ p, who = some p →
      ∃ r, (r, saltSt') ∈ (ProbComp.eval (rp.salts.get n saltSt)).support ∧
        r? = some r ∧ c? = some (rp.commit.com ck (some (ident p)) r)) := by
  unfold computeCom at h
  cases hm : rp.mode with
  | keep | unbound =>
    simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    exact ⟨fun _ _ => h, fun hc => (nomatch hc), fun hc => (nomatch hc)⟩
  | commit =>
    simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨⟨r, ss⟩, hr, rfl, rfl, rfl⟩ := h
    exact ⟨fun hne => absurd rfl hne, fun _ => ⟨r, hr, rfl, rfl⟩, fun hc => by cases hc⟩
  | commitOmitUnauth =>
    cases who with
    | none =>
      simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      exact ⟨fun _ _ => h, fun hc => (nomatch hc), fun _ _ hp => (nomatch hp)⟩
    | some p =>
      simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      obtain ⟨⟨r, ss⟩, hr, rfl, rfl, rfl⟩ := h
      refine ⟨fun _ hn => (nomatch hn), fun hc => (nomatch hc), fun _ p' hp => ?_⟩
      cases hp
      exact ⟨r, hr, rfl, rfl⟩

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

omit [DecidableEq R.SenderId] [DecidableEq Ev] in
private theorem inv_initAt (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK) :
    ∀ ps ∈ (ProbComp.eval (initAt rp sa ck)).support, Inv rp sa ps.2 ∧ ps.2.ck = ck := by
  intro ps hps
  simp only [initAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hps
  obtain ⟨ak, -, sk, -, ss, -, rfl⟩ := hps
  refine ⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, by simp [RpState.init], by simp [RpState.init],
    by simp [OnceEach, RpState.init], fun _ _ h => by simp [RpState.init] at h,
    fun _ _ h => by simp [RpState.init] at h, fun _ _ h => by simp [RpState.init] at h,
    fun _ _ h => by simp [RpState.init] at h, fun _ _ h => by simp [RpState.init] at h,
    rfl, rfl⟩,
    Or.inr ⟨by simp, by simp, fun _ _ h => by simp [RpState.init] at h,
      fun _ _ h => by simp [RpState.init] at h, fun _ h => by simp [RpState.init] at h⟩,
    Or.inr ⟨by simp, fun _ h => by simp [RpState.init] at h⟩⟩, rfl⟩

omit [DecidableEq R.SenderId] [DecidableEq Ev] in
private theorem inv_challenge (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (who : Option (Principal J E)) (st : GameState R J E SK Covered Ev) (h : Inv rp sa st)
    (z : (ℕ × Option R.Com × R.Tag) × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (challengeOracle rp sa who st)).support) :
    Inv rp sa z.2 ∧ z.2.ck = st.ck := by
  simp only [challengeOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨⟨c?, r?, ss'⟩, hc, ⟨sc, auth'⟩, hsc, rfl⟩ := hz
  have hauth' : auth' = st.auth.issued ⟨(), .spend st.rp.next c?, sc⟩ :=
    mem_support_issueOracle hsc
  subst hauth'
  obtain ⟨hcNone, hcCom, hcOmit⟩ := mem_support_computeCom hc
  obtain ⟨hB, hA, hS⟩ := h
  have hfr : st.rp.chal st.rp.next = none := hB.fresh _ le_rfl
  refine ⟨⟨⟨?_, ?_, hB.collValid, hB.used, hB.nodup, ?_, hB.noUnauth, hB.unauthBoundCtx,
    hB.missingCom, hB.presMatch, by simpa using hB.authUncorrupt, hB.senderUncorrupt⟩, ?_, ?_⟩,
    rfl⟩
  · intro n hn
    dsimp only [RpState.afterChallenge] at hn ⊢
    rw [Function.update_of_ne (by omega : n ≠ st.rp.next)]
    exact hB.fresh n (by omega)
  · intro n hn
    dsimp only [RpState.afterChallenge] at hn ⊢
    rw [Function.update_of_ne (by omega : n ≠ st.rp.next)]
    exact hB.freshSalt n (by omega)
  · intro hk e he
    have hb := hB.kept hk e he
    have hne : e.req.body.nonce ≠ st.rp.next := fun heq => by
      rw [heq, hfr] at hb; simp at hb
    dsimp only [RpState.afterChallenge]
    rwa [Function.update_of_ne hne]
  · rcases hA with hf | g
    · exact Or.inl (by simpa using hf)
    · right
      refine ⟨?_, ?_, ?_, ?_, g.backed⟩
      · intro x hx n c?' hval
        simp only [Auth.State.log_issued, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · obtain ⟨orig, hch, hcm, hom⟩ := g.spend x hx n c?' hval
          have hne : n ≠ st.rp.next := fun heq => by rw [heq, hfr] at hch; cases hch
          refine ⟨orig, ?_, fun hm => ?_, fun hm => ?_⟩
          · dsimp only [RpState.afterChallenge]; rwa [Function.update_of_ne hne]
          · obtain ⟨r, hr, hceq⟩ := hcm hm
            exact ⟨r, by dsimp only [RpState.afterChallenge]; rwa [Function.update_of_ne hne],
              hceq⟩
          · have hom' := hom hm
            cases orig with
            | none => exact hom'
            | some p =>
              obtain ⟨r, hr, hceq⟩ := hom'
              exact ⟨r, by dsimp only [RpState.afterChallenge]; rwa [Function.update_of_ne hne],
                hceq⟩
        · simp only [Msg.spend.injEq] at hval
          obtain ⟨rfl, rfl⟩ := hval
          refine ⟨who, by simp [RpState.afterChallenge], fun hm => ?_, fun hm => ?_⟩
          · obtain ⟨r, -, hr?, hc?⟩ := hcCom hm
            exact ⟨r, by simp [RpState.afterChallenge, hr?], hc?⟩
          · cases who with
            | none => exact (hcNone (by rw [hm]; decide) rfl).1
            | some p =>
              obtain ⟨r, -, hr?, hc?⟩ := hcOmit hm p rfl
              exact ⟨r, by simp [RpState.afterChallenge, hr?], hc?⟩
      · intro x hx n c?' sc' pb' hval
        simp only [Auth.State.log_issued, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact g.receipt x hx n c?' sc' pb' hval
        · cases hval
      · intro hm e he
        rcases g.boundId hm e he with hb | hcol
        · left
          have hne : e.req.body.nonce ≠ st.rp.next := fun heq => by
            rw [heq, hfr] at hb; simp at hb
          dsimp only [RpState.afterChallenge]
          rwa [Function.update_of_ne hne]
        · exact Or.inr hcol
      · intro hm e he hnone
        have hu := g.unauthOmit hm e he hnone
        have hne : e.req.body.nonce ≠ st.rp.next := fun heq => by
          rw [heq, hfr] at hu; cases hu
        dsimp only [RpState.afterChallenge]
        rwa [Function.update_of_ne hne]
  · exact hS.imp_right fun g => ⟨g.sig, g.vouch⟩

omit [DecidableEq R.SenderId] [DecidableEq Ev] in
private theorem inv_moderate (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (n : ℕ) (c? : Option R.Com) (sc : R.Tag) (pb : PresentationBinding)
    (st : GameState R J E SK Covered Ev)
    (h : Inv rp sa st) (z : Option R.Tag × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (moderateOracle rp n c? sc pb st)).support) :
    Inv rp sa z.2 ∧ z.2.ck = st.ck := by
  simp only [moderateOracle, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨ok, auth₁⟩, hok, hz⟩ := hz
  have ha₁ : auth₁ = st.auth.verified ⟨(), .spend n c?, sc⟩ ok := mem_support_verifyOracle hok
  subst ha₁
  obtain ⟨hB, hA, hS⟩ := h
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨⟨⟨hB.fresh, hB.freshSalt, hB.collValid, hB.used, hB.nodup, hB.kept, hB.noUnauth,
      hB.unauthBoundCtx, hB.missingCom, hB.presMatch, by simpa using hB.authUncorrupt,
      hB.senderUncorrupt⟩, by simpa using hA, hS⟩, rfl⟩
  | true =>
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨rc, auth₂⟩, hrc, rfl⟩ := hz
    have ha₂ : auth₂ = (st.auth.verified ⟨(), .spend n c?, sc⟩ true).issued
        ⟨(), .receipt n c? sc pb, rc⟩ := mem_support_issueOracle hrc
    subst ha₂
    refine ⟨⟨⟨hB.fresh, hB.freshSalt, hB.collValid, hB.used, hB.nodup, hB.kept, hB.noUnauth,
      hB.unauthBoundCtx, hB.missingCom, hB.presMatch, by simpa using hB.authUncorrupt,
      hB.senderUncorrupt⟩, ?_, hS.imp_right fun g => ⟨g.sig, g.vouch⟩⟩, rfl⟩
    rcases hA with hf | g
    · exact Or.inl (by
        rw [Auth.State.eufForged_issued]
        exact eufForged_verified_of_eufForged hf _ _)
    · right
      refine ⟨?_, ?_, g.boundId, g.unauthOmit, fun e he => List.mem_cons_of_mem _ (g.backed e he)⟩
      · intro x hx n' c?' hval
        simp only [Auth.State.log_issued, Auth.State.log_verified, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact g.spend x hx n' c?' hval
        · cases hval
      · intro x hx n' c?' sc' pb' hval
        simp only [Auth.State.log_issued, Auth.State.log_verified, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact List.mem_cons_of_mem _ (g.receipt x hx n' c?' sc' pb' hval)
        · simp only [Msg.receipt.injEq] at hval
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hval
          exact List.mem_cons_self

omit [DecidableEq R.SenderId] [DecidableEq Ev] in
private theorem inv_authn (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (j : J) (req : Request R.Hdr R.Com R.Tag) (st : GameState R J E SK Covered Ev)
    (h : Inv rp sa st) (z : Ev × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (authnOracle sa j req st)).support) :
    Inv rp sa z.2 ∧ z.2.ck = st.ck := by
  simp only [authnOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨⟨σ, sAuth'⟩, hσ, rfl⟩ := hz
  have hs' : sAuth' = st.senderAuth.issued ⟨j, sa.covers req, σ⟩ := mem_support_issueOracle hσ
  subst hs'
  obtain ⟨hB, hA, hS⟩ := h
  refine ⟨⟨⟨hB.fresh, hB.freshSalt, hB.collValid, hB.used, hB.nodup, hB.kept, hB.noUnauth,
    hB.unauthBoundCtx, hB.missingCom, hB.presMatch, hB.authUncorrupt,
    by simpa using hB.senderUncorrupt⟩,
    hA.imp_right fun g => ⟨g.spend, g.receipt, g.boundId, g.unauthOmit, g.backed⟩, ?_⟩, rfl⟩
  rcases hS with hf | g
  · exact Or.inl (by simpa using hf)
  · right
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Auth.State.log_issued, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨r', hm, heq⟩ := g.sig x hx
        exact ⟨r', List.mem_cons_of_mem _ hm, heq⟩
      · exact ⟨req, List.mem_cons_self, rfl⟩
    · intro e he j' hj'
      obtain ⟨r', hm, heq⟩ := g.vouch e he j' hj'
      exact ⟨r', List.mem_cons_of_mem _ hm, heq⟩

private theorem mem_support_verifySender {scheme : AuthScheme J SK PS Covered Ev}
    {who : Option (Principal J E)} {m : Covered} {ev : Option Ev}
    {sAuth sAuth' : Auth.State J SK Covered Ev} {ok : Bool}
    (h : (ok, sAuth') ∈ (ProbComp.eval (verifySender scheme who m ev sAuth)).support) :
    sAuth'.log = sAuth.log ∧ sAuth'.corrupted = sAuth.corrupted ∧
      (sAuth.eufForged = true → sAuth'.eufForged = true) ∧
      (sAuth'.eufForged = false → sAuth.eufForged = false ∧
        (ok = true → ∀ j, who = some (.honest j) → j ∉ sAuth.corrupted →
          ∃ y ∈ sAuth.log, y.key = j ∧ y.value = m)) := by
  unfold verifySender at h
  cases who with
  | none =>
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, id, fun hf => ⟨hf, fun _ _ hj => by cases hj⟩⟩
  | some p =>
    cases p with
    | corrupt _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, id, fun hf => ⟨hf, fun _ _ hj => by cases hj⟩⟩
    | honest j =>
      cases ev with
      | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, id, fun hf => ⟨hf, fun hok => by cases hok⟩⟩
      | some σ =>
        have hs' : sAuth' = sAuth.verified ⟨j, m, σ⟩ ok := mem_support_verifyOracle h
        subst hs'
        refine ⟨by simp, by simp, fun hf => eufForged_verified_of_eufForged hf _ _, fun hf => ?_⟩
        obtain ⟨hf₀, hmem⟩ := Auth.State.of_eufForged_verified_eq_false hf
        refine ⟨hf₀, fun hok j' hj' hnc => ?_⟩
        cases hj'
        exact hmem hok hnc

omit [DecidableEq R.Tag] [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev] in
private theorem goodAuth_afterAccept {rp : RpConfig R} {sa : R.SenderAuth J E SK PS Covered Ev}
    {st : GameState R J E SK Covered Ev} {who : Option (Principal J E)}
    {req : Request R.Hdr R.Com R.Tag} {ec : Option R.Com} {r? : Option R.Salt}
    {ss' : R.SaltSt} {a₂ : Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag}
    {sAuth' : Auth.State J SK Covered Ev}
    (g : GoodAuth rp sa st) (ha₂Log : a₂.log = st.auth.log)
    (hcom : req.body.com = ec)
    (hcNone : rp.mode ≠ .commit → who = none → ec = none)
    (hcCom : rp.mode = .commit →
      ∃ r, r? = some r ∧ ec = some (rp.commit.com st.ck (who.map sa.ident) r))
    (hsp : ∃ y₁ ∈ st.auth.log, y₁.value = .spend req.body.nonce req.body.com)
    (hrec : ∃ y₂ ∈ st.auth.log,
      y₂.value = .receipt req.body.nonce req.body.com req.body.sc req.body.pb) :
    GoodAuth rp sa { st with
      saltSt := ss'
      rp := st.rp.afterAccept rp.commit.com st.ck sa.ident who req r?
      auth := a₂
      senderAuth := sAuth' } := by
  obtain ⟨y₁, hy₁, hy₁v⟩ := hsp
  obtain ⟨y₂, hy₂, hy₂v⟩ := hrec
  obtain ⟨orig, hch, hcm, hom⟩ := g.spend y₁ hy₁ _ _ hy₁v
  refine ⟨fun x hx => g.spend x (ha₂Log ▸ hx), fun x hx => g.receipt x (ha₂Log ▸ hx), ?_, ?_, ?_⟩
  · intro hm e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨r₀, hr₀, hce⟩ := hcm hm
      obtain ⟨r₁, hr₁, hec⟩ := hcCom hm
      have hbp : req.body.com = some (rp.commit.com st.ck (who.map sa.ident) r₁) := hcom.trans hec
      have hceq : rp.commit.com st.ck (orig.map sa.ident) r₀ =
          rp.commit.com st.ck (who.map sa.ident) r₁ :=
        (Option.some.inj (hbp.symm.trans hce)).symm
      by_cases hid : orig.map sa.ident = who.map sa.ident
      · exact Or.inl (by simp [RpState.afterAccept, hch, hid])
      · right
        simp only [RpState.afterAccept, recordColl, hch, hr₀, hr₁, hid, hceq,
          ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact List.cons_ne_nil _ _
    · rcases g.boundId hm e he with hb | hcol
      · exact Or.inl hb
      · exact Or.inr (recordColl_ne_nil hcol)
  · intro hm e he hnone
    rcases List.mem_cons.mp he with rfl | he
    · have hbn : req.body.com = none := hcom.trans (hcNone (by rw [hm]; decide) hnone)
      have hom' := hom hm
      cases orig with
      | none => exact hch
      | some p₀ =>
        obtain ⟨r₀, -, hce⟩ := hom'
        rw [hbn] at hce; cases hce
    · exact g.unauthOmit hm e he hnone
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact g.receipt y₂ hy₂ _ _ _ _ hy₂v
    · exact g.backed e he

private theorem inv_post (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (who : Option (Principal J E)) (req : Request R.Hdr R.Com R.Tag) (ev : Option Ev)
    (st : GameState R J E SK Covered Ev) (h : Inv rp sa st)
    (z : Bool × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (postOracle rp sa who req ev st)).support) :
    Inv rp sa z.2 ∧ z.2.ck = st.ck := by
  unfold postOracle at hz
  dsimp only at hz
  split_ifs at hz with hguard
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact ⟨h, rfl⟩
  obtain ⟨hnotUsed, hallow, hkeep, hcomSome, hpbEq⟩ :=
    (postEarlyReject_eq_false_iff rp sa.ident st.rp who req).mp (Bool.eq_false_iff.mpr hguard)
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨ec, r?, ss'⟩, hc, hz⟩ := hz
  obtain ⟨hcNone, hcCom, -⟩ := mem_support_computeCom hc
  obtain ⟨hB, hA, hS⟩ := h
  dsimp only at hz
  split_ifs at hz with hcom
  · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨ok1, a₁⟩, h1, ⟨ok2, a₂⟩, h2, ⟨ok3, sAuth'⟩, h3, hz⟩ := hz
    have ha₁ : a₁ = st.auth.verified ⟨(), .spend req.body.nonce req.body.com, req.body.sc⟩ ok1 :=
      mem_support_verifyOracle h1
    have ha₂ : a₂ = a₁.verified
        ⟨(), .receipt req.body.nonce req.body.com req.body.sc req.body.pb, req.body.rc⟩ ok2 :=
      mem_support_verifyOracle h2
    obtain ⟨hsLog, hsCor, hsMono, hsNoForge⟩ := mem_support_verifySender h3
    have ha₂Log : a₂.log = st.auth.log := by simp [ha₂, ha₁]
    have ha₂Cor : a₂.corrupted = [] := by simp [ha₂, ha₁, hB.authUncorrupt]
    have ha₂Mono : st.auth.eufForged = true → a₂.eufForged = true := fun hf => by
      rw [ha₂, ha₁]
      exact eufForged_verified_of_eufForged (eufForged_verified_of_eufForged hf _ _) _ _
    dsimp only at hz
    split_ifs at hz with hok
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hok1, hok2⟩, hok3⟩ := hok
      refine ⟨⟨⟨hB.fresh, hB.freshSalt, recordColl_valid hB.collValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ha₂Cor, hsCor.trans hB.senderUncorrupt⟩, ?_, ?_⟩, rfl⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hB.used e he)
      · simp only [OnceEach, RpState.afterAccept, List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨e, he, hn⟩ => hnotUsed (hn ▸ hB.used e he), hB.nodup⟩
      · intro hm e he
        rcases List.mem_cons.mp he with rfl | he
        · simp only [keepGuard, hm] at hkeep
          cases hch : st.rp.chal req.body.nonce with
          | none => simp [hch] at hkeep
          | some orig =>
            simp only [hch, decide_eq_true_eq] at hkeep
            simp [RpState.afterAccept, hch, hkeep]
        · exact hB.kept hm e he
      · intro hna e he
        rcases List.mem_cons.mp he with rfl | he
        · simpa [hna] using hallow
        · exact hB.noUnauth hna e he
      · intro hnc e he hnone
        rcases List.mem_cons.mp he with rfl | he
        · exact hcom.trans (hcNone hnc hnone).1
        · exact hB.unauthBoundCtx hnc e he hnone
      · intro hm e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hcomSome hm
        · exact hB.missingCom hm e he
      · intro hcp e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hpbEq hcp
        · exact hB.presMatch hcp e he
      · by_cases hf₂ : a₂.eufForged = true
        · exact Or.inl hf₂
        · right
          have hf₂' : a₂.eufForged = false := Bool.eq_false_iff.mpr hf₂
          rw [ha₂] at hf₂'
          obtain ⟨hf₁, hrec⟩ := Auth.State.of_eufForged_verified_eq_false hf₂'
          rw [ha₁] at hf₁
          obtain ⟨hf₀, hsp⟩ := Auth.State.of_eufForged_verified_eq_false hf₁
          have g := hA.resolve_left (by simp [hf₀])
          have hnc₀ : () ∉ st.auth.corrupted := by simp [hB.authUncorrupt]
          have hnc₁ : () ∉ a₁.corrupted := by simp [ha₁, hB.authUncorrupt]
          obtain ⟨y₁, hy₁, -, hy₁v⟩ := hsp hok1 hnc₀
          obtain ⟨y₂, hy₂, -, hy₂v⟩ := hrec hok2 hnc₁
          rw [ha₁, Auth.State.log_verified] at hy₂
          exact goodAuth_afterAccept g ha₂Log hcom (fun hnc hn => (hcNone hnc hn).1)
            (fun hm => let ⟨r₁, _, hr₁, hec⟩ := hcCom hm; ⟨r₁, hr₁, hec⟩)
            ⟨y₁, hy₁, hy₁v⟩ ⟨y₂, hy₂, hy₂v⟩
      · by_cases hfs : sAuth'.eufForged = true
        · exact Or.inl hfs
        · right
          obtain ⟨hf₀, hmem⟩ := hsNoForge (Bool.eq_false_iff.mpr hfs)
          have g := hS.resolve_left (by simp [hf₀])
          refine ⟨fun x hx => g.sig x (hsLog ▸ hx), fun e he j hj => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨y, hy, hyk, hyv⟩ := hmem hok3 j hj (by simp [hB.senderUncorrupt])
            obtain ⟨req', hsent, hcov⟩ := g.sig y hy
            exact ⟨req', hyk ▸ hsent, hyv.symm.trans hcov⟩
          · exact g.vouch e he j hj
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      refine ⟨⟨⟨hB.fresh, hB.freshSalt, hB.collValid, hB.used, hB.nodup, hB.kept, hB.noUnauth,
        hB.unauthBoundCtx, hB.missingCom, hB.presMatch, ha₂Cor,
        hsCor.trans hB.senderUncorrupt⟩, ?_, ?_⟩, rfl⟩
      · exact hA.imp ha₂Mono fun g =>
          ⟨fun x hx => g.spend x (ha₂Log ▸ hx), fun x hx => g.receipt x (ha₂Log ▸ hx),
            g.boundId, g.unauthOmit, g.backed⟩
      · exact hS.imp hsMono fun g => ⟨fun x hx => g.sig x (hsLog ▸ hx), g.vouch⟩
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨⟨⟨hB.fresh, hB.freshSalt, hB.collValid, hB.used, hB.nodup, hB.kept, hB.noUnauth,
      hB.unauthBoundCtx, hB.missingCom, hB.presMatch, hB.authUncorrupt, hB.senderUncorrupt⟩,
      hA.imp_right fun g => ⟨g.spend, g.receipt, g.boundId, g.unauthOmit, g.backed⟩,
      hS.imp_right fun g => ⟨g.sig, g.vouch⟩⟩, rfl⟩

private theorem inv_step (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (q : Query R J E Ev) (st : GameState R J E SK Covered Ev) (h : Inv rp sa st)
    (z : q.Resp R Ev × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (oracle rp sa q st)).support) :
    Inv rp sa z.2 ∧ z.2.ck = st.ck := by
  cases q with
  | challenge who => exact inv_challenge rp sa who st h z hz
  | moderate n c sc pb => exact inv_moderate rp sa n c sc pb st h z hz
  | authn j req => exact inv_authn rp sa j req st h z hz
  | post who req ev => exact inv_post rp sa who req ev st h z hz

/-- Every reachable final state of `gameAt rp sa ck` satisfies `Inv` and retains commitment key
`ck`. -/
theorem inv_of_mem_support_gameAt {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (ck : R.CK)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    ∀ z ∈ ((gameAt rp sa ck win).law A).support, Inv rp sa z.2 ∧ z.2.ck = ck :=
  OracleGame.forall_mem_support_law (gameAt rp sa ck win)
    (fun st => Inv rp sa st ∧ st.ck = ck)
    (inv_initAt rp sa ck)
    (fun q st ⟨hi, hck⟩ z hz =>
      let ⟨hi', hck'⟩ := inv_step rp sa q st hi z hz
      ⟨hi', hck'.trans hck⟩) A

/-- Every reachable final state of the sender-binding game satisfies `Inv`. -/
theorem inv_of_mem_support {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) :
    ∀ z ∈ (law rp sa A).support, Inv rp sa z.2 := by
  refine OracleGame.forall_mem_support_law (game rp sa fun _ _ => false) (Inv rp sa) ?_
    (fun q st hi z hz => (inv_step rp sa q st hi z hz).1) A
  intro ps hps
  simp only [game, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hps
  obtain ⟨ck, -, hps⟩ := hps
  exact (inv_initAt rp sa ck ps hps).1

/-- When `rp.salts` is consistent, every collision recorded in `coll` of `gameAt` uses the exact
same salt for both openings. -/
theorem coll_sameSalt_of_consistent {β : Type} (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hcons : rp.salts.Consistent) (ck : R.CK)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    ∀ z ∈ ((gameAt rp sa ck win).law A).support,
      ∀ w ∈ z.2.rp.coll, w.opening₀ = w.opening₁ := by
  obtain ⟨SInv, hSinit, hSstep⟩ := hcons
  let P : GameState R J E SK Covered Ev → Prop := fun st =>
    (∃ tbl, SInv st.saltSt tbl ∧ ∀ n r, st.rp.chalSalt n = some r → tbl n = some r) ∧
      ∀ w ∈ st.rp.coll, w.opening₀ = w.opening₁
  have hcomp : ∀ (st : GameState R J E SK Covered Ev) (tbl : ℕ → Option R.Salt)
      (n : ℕ) (who : Option (Principal J E)) (c? : Option R.Com) (r? : Option R.Salt)
      (ss' : R.SaltSt),
      SInv st.saltSt tbl →
      (c?, r?, ss') ∈ (ProbComp.eval (computeCom rp sa.ident st.ck n who st.saltSt)).support →
      ∃ tbl', SInv ss' tbl' ∧ (∀ m r, tbl m = some r → tbl' m = some r) ∧
        (∀ r₁, r? = some r₁ → tbl' n = some r₁ ∧ ∀ r₀, tbl n = some r₀ → r₁ = r₀) := by
    intro st tbl n who c? r? ss' hS hc
    unfold computeCom at hc
    cases hm : rp.mode with
    | keep | unbound =>
      simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc
      obtain ⟨-, rfl, rfl⟩ := hc
      exact ⟨tbl, hS, fun _ _ h => h, fun _ h => by cases h⟩
    | commit =>
      simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hc
      obtain ⟨⟨r, ss⟩, hr, -, rfl, rfl⟩ := hc
      obtain ⟨heq, hS'⟩ := hSstep st.saltSt tbl n hS (r, ss') hr
      refine ⟨Function.update tbl n (some r), hS', fun m r' hmr => ?_, fun r₁ hr₁ => ?_⟩
      · by_cases hmn : m = n
        · subst hmn; rw [Function.update_self]; exact congrArg some (heq r' hmr)
        · rwa [Function.update_of_ne hmn]
      · cases hr₁; exact ⟨by simp, heq⟩
    | commitOmitUnauth =>
      cases who with
      | none =>
        simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc
        obtain ⟨-, rfl, rfl⟩ := hc
        exact ⟨tbl, hS, fun _ _ h => h, fun _ h => by cases h⟩
      | some p =>
        simp only [hm, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hc
        obtain ⟨⟨r, ss⟩, hr, -, rfl, rfl⟩ := hc
        obtain ⟨heq, hS'⟩ := hSstep st.saltSt tbl n hS (r, ss') hr
        refine ⟨Function.update tbl n (some r), hS', fun m r' hmr => ?_, fun r₁ hr₁ => ?_⟩
        · by_cases hmn : m = n
          · subst hmn; rw [Function.update_self]; exact congrArg some (heq r' hmr)
          · rwa [Function.update_of_ne hmn]
        · cases hr₁; exact ⟨by simp, heq⟩
  intro z hz
  refine (OracleGame.forall_mem_support_law (gameAt rp sa ck win) P ?_ ?_ A z hz).2
  · intro ps hps
    simp only [gameAt, initAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hps
    obtain ⟨-, -, -, -, ss, hss, rfl⟩ := hps
    exact ⟨⟨fun _ => none, hSinit ss hss, fun _ _ h => by cases h⟩, by simp [RpState.init]⟩
  · intro q st ⟨⟨tbl, hS, htbl⟩, hcol⟩ z' hz'
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, gameAt, oracle, challengeOracle, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz'
      obtain ⟨⟨c?, r?, ss'⟩, hc, ⟨sc, a'⟩, -, rfl⟩ := hz'
      obtain ⟨tbl', hS', hmono, hr'⟩ := hcomp st tbl st.rp.next who c? r? ss' hS hc
      refine ⟨⟨tbl', hS', fun m r hm => ?_⟩, hcol⟩
      dsimp only [RpState.afterChallenge] at hm
      by_cases hmn : m = st.rp.next
      · subst hmn; rw [Function.update_self] at hm; exact (hr' r hm).1
      · rw [Function.update_of_ne hmn] at hm; exact hmono m r (htbl m r hm)
    | moderate n c? sc pb =>
      simp only [OracleGame.oracleLaw, gameAt, oracle, moderateOracle, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hz'
      obtain ⟨⟨ok, a₁⟩, -, hz'⟩ := hz'
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hz'
        subst hz'; exact ⟨⟨tbl, hS, htbl⟩, hcol⟩
      | true =>
        simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz'
        obtain ⟨⟨_, _⟩, -, rfl⟩ := hz'
        exact ⟨⟨tbl, hS, htbl⟩, hcol⟩
    | authn j req =>
      simp only [OracleGame.oracleLaw, gameAt, oracle, authnOracle, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz'
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz'
      exact ⟨⟨tbl, hS, htbl⟩, hcol⟩
    | post who req ev =>
      simp only [OracleGame.oracleLaw, gameAt, oracle, postOracle] at hz'
      split_ifs at hz'
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
        subst hz'; exact ⟨⟨tbl, hS, htbl⟩, hcol⟩
      · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz'
        obtain ⟨⟨ec, r?, ss'⟩, hc, hz'⟩ := hz'
        obtain ⟨tbl', hS', hmono, hr'⟩ := hcomp st tbl req.body.nonce who ec r? ss' hS hc
        have htbl' : ∀ m r, st.rp.chalSalt m = some r → tbl' m = some r :=
          fun m r hm => hmono m r (htbl m r hm)
        dsimp only at hz'
        split_ifs at hz'
        · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz'
          obtain ⟨⟨ok1, _⟩, -, ⟨ok2, _⟩, -, ⟨ok3, _⟩, -, hz'⟩ := hz'
          dsimp only at hz'
          split_ifs at hz'
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
            subst hz'
            refine ⟨⟨tbl', hS', htbl'⟩, fun w hw => ?_⟩
            dsimp only [RpState.afterAccept, recordColl] at hw
            cases hch : st.rp.chal req.body.nonce with
            | none => rw [hch] at hw; exact hcol w hw
            | some orig =>
              cases hcs : st.rp.chalSalt req.body.nonce with
              | none => rw [hch, hcs] at hw; exact hcol w hw
              | some r₀ =>
                cases r? with
                | none => rw [hch, hcs] at hw; exact hcol w hw
                | some r₁ =>
                  rw [hch, hcs] at hw
                  dsimp only at hw
                  split_ifs at hw
                  · rcases List.mem_cons.mp hw with rfl | hw
                    · exact ((hr' r₁ rfl).2 r₀ (htbl _ r₀ hcs)).symm
                    · exact hcol w hw
                  · exact hcol w hw
          · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
            subst hz'; exact ⟨⟨tbl', hS', htbl'⟩, hcol⟩
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
          subst hz'; exact ⟨⟨tbl', hS', htbl'⟩, hcol⟩

end Invariant

/-! ### Unconditional bounds: `Mode.keep`, single-use, and unauthenticated rejection -/

section Unconditional

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- **Single use per nonce.** Every spend-challenge nonce is accepted at most once, with
probability-`0` violation in every mode and under no cryptographic assumptions. -/
theorem onceEach_game (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Pr[onceEachExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [(inv_of_mem_support rp sa A z hz).1.nodup]

/-- **Stateful binding, identifier level (`Mode.keep`).** When the RP stores the challenged sender
identifier with the nonce, a receipt is never accepted for a different optional sender identifier:
violation probability is `0` with zero assumptions on `sa`, `msch`, `commit`, or `salts`. -/
theorem binding_keep_id (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (A : Adversary R J E PS Ev β) :
    Pr[bindingIdExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [(inv_of_mem_support rp sa A z hz).1.kept hmode]

/-- **Stateful binding (`Mode.keep`).** When the RP stores the challenged sender identifier with
the nonce and distinct senders have distinct identifiers (`sa.DistinctIds`), a receipt is accepted
only for (attributed to) the sender that was challenged: violation probability is `0`, with zero
cryptographic assumptions on the sender authenticator, RP–Moderator authenticator, or commitment.
(Preventing another party from impersonating an honest sender is Property 2, `Vouched`.) -/
theorem binding_keep [DecidableEq E] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (hid : sa.DistinctIds) (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [((inv_of_mem_support rp sa A z hz).1.kept hmode).bound hid]

/-- **Unauthenticated rejection in `Mode.keep`.** If a challenged request had a sender identifier,
a receipt arriving on an unauthenticated request (`none`) is rejected with probability `1`
(violation probability `0`), even when `rp.allowUnauth = true` and with zero assumptions on
`sa.ident` or any cryptographic primitive. -/
theorem unauth_rejected_keep (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (A : Adversary R J E PS Ev β) :
    Pr[unauthExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [((inv_of_mem_support rp sa A z hz).1.kept hmode).rejectsUnauth]

/-- **Strict unauthenticated rejection (`allowUnauth = false`).** On a `response_url` that refuses
unauthenticated receipt deliveries, `RejectsUnauth` holds with violation probability `0` (no
receipt for an authenticated challenge is accepted on `none`) in every mode, including
`Mode.commit`, with zero cryptographic assumptions. For the stronger statement that *no*
unauthenticated POST is accepted at all, see `no_unauth_accepted_of_not_allowUnauth` (and
`BaseInv.noUnauth`). -/
theorem unauth_rejected_of_not_allowUnauth (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hno : rp.allowUnauth = false)
    (A : Adversary R J E PS Ev β) : Pr[unauthExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    have h := (inv_of_mem_support rp sa A z hz).1.noUnauth hno
    have hr : RejectsUnauth z.2.rp := fun e he hnone _ _ => by
      have hs := h e he
      simp [hnone] at hs
    simp [hr]

/-- **No unauthenticated POST accepted (`allowUnauth = false`).** Stronger form of
`unauth_rejected_of_not_allowUnauth`: when `rp.allowUnauth = false`, no receipt POST with
`sender = none` is ever accepted (even for an unauthenticated challenge), in every mode and with
zero cryptographic assumptions. -/
theorem no_unauth_accepted_of_not_allowUnauth (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hno : rp.allowUnauth = false)
    (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => st.rp.log.any fun e => e.sender.isNone) A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    have h := (inv_of_mem_support rp sa A z hz).1.noUnauth hno
    simp only [List.any_eq_false, Option.isNone_iff_eq_none]
    intro e he hnone
    have hs := h e he
    simp [hnone] at hs

/-- **Reverse-direction rejection in `Mode.keep`.** A receipt for an unauthenticated challenge
(`none`) is never accepted on an authenticated request (`some p`), unconditionally. -/
theorem auth_for_unauth_rejected_keep (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (A : Adversary R J E PS Ev β) :
    Pr[authForUnauthExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [((inv_of_mem_support rp sa A z hz).1.kept hmode).rejectsAuthForUnauth]

/-- **Two-way authentication-status mismatch rejection in `Mode.keep`.** Neither direction of
authenticated-versus-unauthenticated mismatch is ever accepted (`Pr = 0`). -/
theorem auth_mismatch_rejected_keep (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .keep) (A : Adversary R J E PS Ev β) :
    Pr[authMismatchExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [((inv_of_mem_support rp sa A z hz).1.kept hmode).rejectsAuthMismatch]

/-- **Mandatory commitment in `Mode.commit`.** No spend context lacking a commitment (`com = none`)
is ever accepted in `Mode.commit`, with zero cryptographic assumptions. -/
theorem commit_rejects_missing_com (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (A : Adversary R J E PS Ev β) :
    Pr[missingComExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [(inv_of_mem_support rp sa A z hz).1.missingCom hmode]

/-- **Local `presentation_binding` check.** When `rp.checkPresBind = true`, every accepted receipt
POST carries `pb = rp.computePresBind req.hdr`, with zero cryptographic assumptions. -/
theorem presBind_matches_eq_zero (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hchk : rp.checkPresBind = true) (A : Adversary R J E PS Ev β) :
    Pr[presBindMatchExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [(inv_of_mem_support rp sa A z hz).1.presMatch hchk]

/-- **Unauthenticated rejection of commitment-carrying receipts (outside `Mode.commit`).** In
`Mode.keep`, `Mode.commitOmitUnauth`, and `Mode.unbound` (even when `rp.allowUnauth = true`), a
receipt whose spend context carries a sender commitment (`com = some _`) is never accepted on an
unauthenticated request (`none`). (In `Mode.commit`, unauthenticated requests carry a commitment to
the reserved sentinel `none`; see `commit_rejects_missing_com`.) -/
theorem unauth_rejected_bound_context (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode ≠ .commit) (A : Adversary R J E PS Ev β) :
    Pr[unauthBoundCtxExp rp sa A] = 0 :=
  pr_exp_eq_zero fun z hz => by
    simp [(inv_of_mem_support rp sa A z hz).1.unauthBoundCtx hmode]

private theorem log_measure_step (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (q : Query R J E Ev) (st : GameState R J E SK Covered Ev)
    (z : q.Resp R Ev × GameState R J E SK Covered Ev)
    (hz : z ∈ (ProbComp.eval (oracle rp sa q st)).support) :
    z.2.rp.log.length ≤ st.rp.log.length + 1 ∧
      z.2.rp.sent.length ≤ st.rp.sent.length + 1 ∧
      z.2.rp.coll.length ≤ st.rp.coll.length + 1 := by
  cases q with
  | challenge who =>
    simp only [oracle, challengeOracle, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨_, _, _⟩, -, ⟨_, _⟩, -, rfl⟩ := hz
    simp [RpState.afterChallenge]
  | moderate n c? sc pb =>
    simp only [oracle, moderateOracle, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨⟨ok, _⟩, -, hz⟩ := hz
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz; simp
    | true =>
      simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; simp
  | authn j req =>
    simp only [oracle, authnOracle, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨_, _⟩, -, rfl⟩ := hz; simp
  | post who req ev =>
    simp only [oracle, postOracle] at hz
    split_ifs at hz
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; simp
    · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨_, r?, _⟩, -, hz⟩ := hz
      dsimp only at hz
      split_ifs at hz
      · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨⟨_, _⟩, -, ⟨_, _⟩, -, ⟨_, _⟩, -, hz⟩ := hz
        dsimp only at hz
        split_ifs at hz
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
          exact ⟨by simp [RpState.afterAccept], by simp [RpState.afterAccept],
            length_recordColl_le _ _ _ _ _ _ _⟩
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; simp
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; simp

/-- Against a `q`-query adversary, at most `q` receipt POSTs are accepted. -/
theorem length_log_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : Adversary R J E PS Ev β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) :
    ∀ z ∈ (law rp sa A).support, z.2.rp.log.length ≤ q := by
  intro z hz
  simpa only [Nat.zero_add] using OracleGame.measure_le_of_queryBounded
    (game rp sa fun _ _ => false) (fun st => st.rp.log.length) 0
    (fun ps hps => by
      simp only [game, initAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hps; simp [RpState.init])
    (fun qr st z' hz' => (log_measure_step rp sa qr st z' hz').1) hA z hz

/-- Against a `q`-query adversary, honest senders authenticate at most `q` requests. -/
theorem length_sent_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : Adversary R J E PS Ev β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) :
    ∀ z ∈ (law rp sa A).support, z.2.rp.sent.length ≤ q := by
  intro z hz
  simpa only [Nat.zero_add] using OracleGame.measure_le_of_queryBounded
    (game rp sa fun _ _ => false) (fun st => st.rp.sent.length) 0
    (fun ps hps => by
      simp only [game, initAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hps; simp [RpState.init])
    (fun qr st z' hz' => (log_measure_step rp sa qr st z' hz').2.1) hA z hz

/-- Against a `q`-query adversary, at most `q` commitment collisions are logged. -/
theorem length_coll_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : Adversary R J E PS Ev β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) :
    ∀ z ∈ (law rp sa A).support, z.2.rp.coll.length ≤ q := by
  intro z hz
  simpa only [Nat.zero_add] using OracleGame.measure_le_of_queryBounded
    (game rp sa fun _ _ => false) (fun st => st.rp.coll.length) 0
    (fun ps hps => by
      simp only [game, initAt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hps; simp [RpState.init])
    (fun qr st z' hz' => (log_measure_step rp sa qr st z' hz').2.2) hA z hz

end Unconditional

/-! ### Reduction to the RP–Moderator authenticator `rp.msch` -/

/-- Local simulation state of `authRed`: everything in `GameState` except `auth`. -/
structure AuthSimState (R : RpTypes) (J E SK Covered Ev : Type) where
  /-- Locally sampled commitment key. -/
  ck : R.CK
  /-- Locally maintained salt-source state. -/
  saltSt : R.SaltSt
  /-- Locally maintained RP bookkeeping and ghost logs. -/
  rp : RpState R J E
  /-- Locally simulated honest-sender authenticator state. -/
  senderAuth : Auth.State J SK Covered Ev

/-- Split a `GameState` into `AuthSimState` and the `Auth.game` challenger state. -/
def splitAuth {R : RpTypes} {J E SK Covered Ev : Type} (st : GameState R J E SK Covered Ev) :
    AuthSimState R J E SK Covered Ev × Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag :=
  (⟨st.ck, st.saltSt, st.rp, st.senderAuth⟩, st.auth)

section AuthReduction

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Explicit stateful reduction from the sender-binding game to `Auth.game rp.msch`. It samples
`ck`, the sender-authenticator keys, and the salt source locally, and forwards spend-context and
receipt `issue`/`verify` calls (never calling `corrupt`). -/
def authRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) :
    Credential.Reduction (Spec R J E Ev)
      (Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag)
      (AuthSimState R J E SK Covered Ev) (Pub R PS) R.AuthPub β Unit where
  init apub := do
    let ck ← rp.commit.keyGen
    let sk ← sa.scheme.keyGen
    let saltSt ← rp.salts.init
    pure ((ck, apub, sk.1), ⟨ck, saltSt, RpState.init R J E, Auth.State.init sk.2⟩)
  handler
    | .challenge who => fun ρ => do
      let n := ρ.rp.next
      let (c?, r?, ss') ← ProbOracleComp.sample (computeCom rp sa.ident ρ.ck n who ρ.saltSt)
      let sc ← ProbOracleComp.query
        (spec := Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag) (.issue () (.spend n c?))
      pure ((n, c?, sc), { ρ with saltSt := ss', rp := ρ.rp.afterChallenge who r? })
    | .moderate n c? sc pb => fun ρ => do
      let ok ← ProbOracleComp.query
        (spec := Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag) (.verify () (.spend n c?) sc)
      if ok then do
        let rc ← ProbOracleComp.query
          (spec := Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag)
          (.issue () (.receipt n c? sc pb))
        pure (some rc,
          { ρ with rp := { ρ.rp with moderated := (n, c?, sc, pb) :: ρ.rp.moderated } })
      else
        pure (none, ρ)
    | .authn j req => fun ρ => do
      let (σ, sAuth') ← ProbOracleComp.sample
        (Auth.issueOracle sa.scheme j (sa.covers req) ρ.senderAuth)
      pure (σ, { ρ with rp := { ρ.rp with sent := (j, req) :: ρ.rp.sent }, senderAuth := sAuth' })
    | .post who req ev => fun ρ =>
      let b := req.body
      if postEarlyReject rp sa.ident ρ.rp who req then
        pure (false, ρ)
      else do
        let (ec, r?, ss') ← ProbOracleComp.sample
          (computeCom rp sa.ident ρ.ck b.nonce who ρ.saltSt)
        if b.com = ec then do
          let ok1 ← ProbOracleComp.query
            (spec := Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag)
            (.verify () (.spend b.nonce b.com) b.sc)
          let ok2 ← ProbOracleComp.query
            (spec := Auth.Spec Unit R.AuthKey (Msg R.Com R.Tag) R.Tag)
            (.verify () (.receipt b.nonce b.com b.sc b.pb) b.rc)
          let (ok3, sAuth') ← ProbOracleComp.sample
            (verifySender sa.scheme who (sa.covers req) ev ρ.senderAuth)
          if ok1 && ok2 && ok3 then
            pure (true, { ρ with
              saltSt := ss'
              rp := ρ.rp.afterAccept rp.commit.com ρ.ck sa.ident who req r?
              senderAuth := sAuth' })
          else
            pure (false, { ρ with saltSt := ss', senderAuth := sAuth' })
        else
          pure (false, { ρ with saltSt := ss' })
  out _ _ := ()

/-- The `Auth.Adversary` against `rp.msch` produced by `authRed`. -/
def authAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Auth.Adversary Unit R.AuthKey R.AuthPub (Msg R.Com R.Tag) R.Tag Unit :=
  (authRed rp sa).adv A

omit [DecidableEq R.Tag] in
/-- `authAdv` makes at most `2 * q` queries to `rp.msch` (`challenge` makes `1`, `moderate` and
`post` make at most `2`, `authn` makes `0`, and `corrupt` is never called). -/
theorem isQueryBounded_authAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : Adversary R J E PS Ev β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apub : R.AuthPub) : (authAdv rp sa A apub).IsQueryBounded (2 * q) := by
  refine (authRed rp sa).isQueryBounded_adv (k := 2) (fun qr ρ => ?_) hA apub
  cases qr with
  | challenge who =>
    refine ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _, _⟩ => ?_
    exact ((ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega)
  | moderate n c? sc pb =>
    refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun ok => ?_
    cases ok with
    | false => exact .pure _ 1
    | true => exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
  | authn j req =>
    exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 2
  | post who req ev =>
    dsimp only [authRed]
    split_ifs
    · exact .pure _ 2
    · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ec, r?, ss'⟩ => ?_
      dsimp only
      split_ifs
      · refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun ok1 => ?_
        refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun ok2 => ?_
        refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ok3, _⟩ => ?_
        dsimp only; split_ifs <;> exact .pure _ 0
      · exact .pure _ 2

/-- Exact distributional equality between `exp` and `Auth.exp rp.msch` on `authAdv`, for every
predicate `win` of the RP–Moderator authenticator state. -/
theorem eval_auth_eq (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag → Bool)
    (A : Adversary R J E PS Ev β) :
    ProbComp.eval (exp rp sa (fun _ st => win st.auth) A) =
      ProbComp.eval (Auth.exp rp.msch (fun _ a => win a) (authAdv rp sa A)) := by
  rw [exp, Auth.exp, authAdv, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _ splitAuth ?_ ?_ (fun _ _ => rfl) A
  · simp only [game, initAt, Credential.Reduction.game, authRed, Auth.game,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq,
      splitAuth]
    exact PMF.bind_comm _ _ _
  · intro q st
    rw [red_oracleLaw_eq]
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, game, oracle, challengeOracle, authRed, Auth.game,
        Auth.oracle, splitAuth, runState_sample_bind_eq, runState_query_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        Prod.map_apply, id_eq]
    | moderate n c? sc pb =>
      simp only [OracleGame.oracleLaw, game, oracle, moderateOracle, authRed, Auth.game,
        Auth.oracle, splitAuth, runState_query_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
      cases ok with
      | false =>
        simp [PMF.pure_map, splitAuth]
      | true =>
        simp only [↓reduceIte, runState_query_bind_eq, runState_pure_eq, Auth.oracle, map_bind,
          map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          Prod.map_apply, id_eq, splitAuth]
    | authn j req =>
      simp only [OracleGame.oracleLaw, game, oracle, authnOracle, authRed, splitAuth,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | post who req ev =>
      simp only [OracleGame.oracleLaw, game, oracle, postOracle, authRed, Auth.game, splitAuth]
      split_ifs
      · simp [PMF.pure_map, splitAuth]
      · simp only [runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ec, r?, ss'⟩ => ?_)
        dsimp only
        split_ifs
        · simp only [runState_query_bind_eq, runState_sample_bind_eq, Auth.oracle, map_bind,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun ⟨ok1, a₁⟩ => congrArg _ (funext fun ⟨ok2, a₂⟩ =>
            congrArg _ (funext fun ⟨ok3, sAuth'⟩ => ?_)))
          dsimp only
          split_ifs <;> simp [PMF.pure_map, splitAuth]
        · simp [PMF.pure_map, splitAuth]

/-- The probability of an existential forgery on `rp.msch` in the sender-binding game equals
`rp.msch.eufAdv (authAdv rp sa A)`. -/
theorem pr_authEufForged_eq (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => st.auth.eufForged) A] = rp.msch.eufAdv (authAdv rp sa A) := by
  rw [AuthScheme.eufAdv, AuthScheme.eufExp, eval_auth_eq rp sa (fun a => a.eufForged) A]

/-- **Receipt authenticity.** Every accepted receipt POST carries a spend context for which the
Moderator issued a receipt, except with probability at most `rp.msch.eufAdv (authAdv rp sa A)`. -/
theorem receipt_backed_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Pr[receiptExp rp sa A] ≤ rp.msch.eufAdv (authAdv rp sa A) := by
  rw [← pr_authEufForged_eq]
  refine pr_exp_mono fun z hz hw => ?_
  have hnot : ¬ ReceiptBacked z.2.rp := of_decide_eq_true hw
  rcases (inv_of_mem_support rp sa A z hz).2.1 with hf | g
  · exact hf
  · exact absurd g.backed hnot

/-- **Mode 2 presentation binding.** When `rp.checkPresBind = true`, every accepted receipt POST
matches the RP's recomputed `rp.computePresBind req.hdr` and was moderated for that exact
`presentation_binding`, except with probability at most `rp.msch.eufAdv (authAdv rp sa A)`. -/
theorem pres_bound_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hchk : rp.checkPresBind = true) (A : Adversary R J E PS Ev β) :
    Pr[presBoundExp rp sa A] ≤ rp.msch.eufAdv (authAdv rp sa A) := by
  rw [← pr_authEufForged_eq]
  refine pr_exp_mono fun z hz hw => ?_
  have hnot : ¬ PresBound rp.computePresBind z.2.rp := of_decide_eq_true hw
  have hinv := inv_of_mem_support rp sa A z hz
  rcases hinv.2.1 with hf | g
  · exact hf
  · refine absurd (fun e he => ?_) hnot
    have hm := hinv.1.presMatch hchk e he
    exact ⟨hm, hm ▸ g.backed e he⟩

/-- **Joint sender binding and presentation binding in `Mode.keep`.** Under `sa.DistinctIds` and
`rp.checkPresBind = true`, `Bound ∧ PresBound` fails with probability at most `rp.msch.eufAdv`. -/
theorem bound_and_presBound_keep [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep)
    (hchk : rp.checkPresBind = true) (hid : sa.DistinctIds) (A : Adversary R J E PS Ev β) :
    Pr[boundAndPresBoundExp rp sa A] ≤ rp.msch.eufAdv (authAdv rp sa A) := by
  rw [← pr_authEufForged_eq]
  refine pr_exp_mono fun z hz hw => ?_
  have hnot := of_decide_eq_true hw
  have hinv := inv_of_mem_support rp sa A z hz
  rcases hinv.2.1 with hf | g
  · exact hf
  · refine absurd ⟨(hinv.1.kept hmode).bound hid, fun e he => ?_⟩ hnot
    have hm := hinv.1.presMatch hchk e he
    exact ⟨hm, hm ▸ g.backed e he⟩

/-- **Unauthenticated rejection in the ablated `Mode.commitOmitUnauth` (honest Moderator only).**
Because `Mode.commitOmitUnauth` emits `none` for unauthenticated challenges and `some c` for
authenticated ones, `Pr[unauthExp]` is bounded by `rp.msch.eufAdv` alone when the Moderator is
honest. However, this mode leaks authentication status (`omission_leaks_computeCom`) and falls to a
malicious Moderator holding `k` (`malMod_strip_omitUnauth` in `Moderator.lean`). -/
theorem unauth_rejected_commitOmitUnauth_euf (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commitOmitUnauth)
    (A : Adversary R J E PS Ev β) :
    Pr[unauthExp rp sa A] ≤ rp.msch.eufAdv (authAdv rp sa A) := by
  rw [← pr_authEufForged_eq]
  refine pr_exp_mono fun z hz hw => ?_
  have hnot : ¬ RejectsUnauth z.2.rp := of_decide_eq_true hw
  rcases (inv_of_mem_support rp sa A z hz).2.1 with hf | g
  · exact hf
  · refine absurd (fun e he hnone p hc => ?_) hnot
    have hu := g.unauthOmit hmode e he hnone
    rw [hu] at hc
    cases hc

end AuthReduction

/-! ### Reductions to commitment binding -/

/-- Same-salt binding experiment for a `HashCommitment`: the adversary receives `ck` and outputs an
optional `(salt, msg₀, msg₁)`, winning when `msg₀ ≠ msg₁` and both commit to the same value under
the *same* `salt`. This is weaker than (implied by) `Commitment.Scheme.bindingExperiment`, which
permits distinct openings. -/
def sameSaltBindExp {CK M C O : Type} [DecidableEq M] [DecidableEq C]
    (H : Credential.HashCommitment CK M C O) (B : CK → ProbComp (Option (O × M × M))) :
    Experiment := do
  let ck ← H.keyGen
  let out ← B ck
  pure <| match out with
    | none => false
    | some (r, m₀, m₁) => decide (m₀ ≠ m₁ ∧ H.com ck m₀ r = H.com ck m₁ r)

/-- Same-salt binding advantage of `B` against `H`. -/
noncomputable def sameSaltBindAdv {CK M C O : Type} [DecidableEq M] [DecidableEq C]
    (H : Credential.HashCommitment CK M C O) (B : CK → ProbComp (Option (O × M × M))) : ℝ :=
  Pr[sameSaltBindExp H B]

/-- Lift a same-salt collision finder into a `Commitment.Scheme.bindingExperiment` adversary,
sampling a fallback opening from `H.openGen` and using `defaultMsg` when `B` outputs `none`. -/
def toBindingAdv {CK M C O : Type} (H : Credential.HashCommitment CK M C O) (defaultMsg : M)
    (B : CK → ProbComp (Option (O × M × M))) :
    CK → ProbComp (Commitment.BindingCollision M C O) := fun ck => do
  let out ← B ck
  match out with
  | some (r, m₀, m₁) => pure ⟨H.com ck m₀ r, m₀, r, m₁, r⟩
  | none => do
    let r ← H.openGen
    pure ⟨H.com ck defaultMsg r, defaultMsg, r, defaultMsg, r⟩

/-- Same-salt binding advantage is at most the `cslib-frontier`
`Commitment.Scheme.bindingExperiment` success probability of `toBindingAdv`. -/
theorem sameSaltBindAdv_le_bindingExperiment {CK M C O : Type} [DecidableEq M] [DecidableEq C]
    (H : Credential.HashCommitment CK M C O) (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) (defaultMsg : M)
    (B : CK → ProbComp (Option (O × M × M))) :
    sameSaltBindAdv H B ≤ Pr[(H.toScheme hM).bindingExperiment (toBindingAdv H defaultMsg B)] := by
  refine pr_le_of_eval_le ?_
  simp only [sameSaltBindExp, Commitment.Scheme.bindingExperiment, toBindingAdv,
    Credential.HashCommitment.toScheme, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases out with
  | none =>
    simp [ProbComp.eval_pure, PMF.pure_apply]
  | some w =>
    rcases w with ⟨r, m₀, m₁⟩
    simp only [ProbComp.eval_pure, PMF.pure_bind, Commitment.Scheme.isBindingCollision]
    by_cases hc : m₀ ≠ m₁ ∧ H.com ck m₀ r = H.com ck m₁ r
    · simp [hc.1, hc.2]
    · simp [hc, PMF.pure_apply]

section BindingBounds

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Computable reduction to `Commitment.Scheme.bindingExperiment`: given `ck`, run `gameAt` locally
and output the most recently recorded collision (`coll.head?`, since `recordColl` prepends), or a
trivial fallback using `none` and a fresh draw from `rp.commit.openGen` if `coll` is empty. -/
def bindRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    R.CK → ProbComp (Commitment.BindingCollision (Option R.SenderId) R.Com R.Salt) := fun ck => do
  let z ← (gameAt rp sa ck fun _ _ => false).exec A
  match z.2.rp.coll.head? with
  | some w => pure w
  | none => do
    let r ← rp.commit.openGen
    pure ⟨rp.commit.com ck none r, none, r, none, r⟩

/-- Computable reduction to `sameSaltBindExp`: given `ck`, run `gameAt` locally and output
`(opening₀, msg₀, msg₁)` of the most recently recorded collision (`coll.head?`, since `recordColl`
prepends), if any. -/
def sameSaltRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    R.CK → ProbComp (Option (R.Salt × Option R.SenderId × Option R.SenderId)) := fun ck => do
  let z ← (gameAt rp sa ck fun _ _ => false).exec A
  pure (z.2.rp.coll.head?.map fun w => (w.opening₀, w.msg₀, w.msg₁))

private theorem eval_exp_eq_bind_gameAt (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : β → GameState R J E SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    ProbComp.eval (exp rp sa win A) =
      (ProbComp.eval rp.commit.keyGen).bind fun ck =>
        ((gameAt rp sa ck fun _ _ => false).law A).bind fun z => PMF.pure (win z.1 z.2) := by
  simp only [exp, OracleGame.run, game, gameAt, OracleGame.law, bind_assoc, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, PMF.bind_bind]
  rfl

/-- The probability that `coll` is non-empty is at most the `Commitment.Scheme.bindingExperiment`
success probability of `bindRed` (for any salt source, even without `SaltSource.Consistent`). -/
theorem pr_coll_le_bindingExperiment (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁) (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => !st.rp.coll.isEmpty) A] ≤
      Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] := by
  refine pr_le_of_eval_le ?_
  rw [eval_exp_eq_bind_gameAt]
  simp only [Commitment.Scheme.bindingExperiment, bindRed, Credential.HashCommitment.toScheme,
    ProbComp.eval_bind, PMF.bind_bind, OracleGame.eval_exec]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun z hz => ?_
  cases hcol : z.2.rp.coll with
  | nil => simp [PMF.pure_apply]
  | cons w ws =>
    obtain ⟨hinv, hck⟩ := inv_of_mem_support_gameAt rp sa ck (fun _ _ => false) A z hz
    obtain ⟨hne, h₀, h₁⟩ := hinv.1.collValid w (by simp [hcol])
    rw [hck] at h₀ h₁
    simp [ProbComp.eval_pure, PMF.pure_bind, Commitment.Scheme.isBindingCollision, hne, h₀, h₁]

/-- When `rp.salts` is consistent, the probability that `coll` is non-empty is at most
`sameSaltBindAdv rp.commit (sameSaltRed rp sa A)`. -/
theorem pr_coll_le_sameSaltBindAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => !st.rp.coll.isEmpty) A] ≤
      sameSaltBindAdv rp.commit (sameSaltRed rp sa A) := by
  refine pr_le_of_eval_le ?_
  rw [eval_exp_eq_bind_gameAt]
  simp only [sameSaltBindExp, sameSaltRed, ProbComp.eval_bind, PMF.bind_bind, OracleGame.eval_exec]
  refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
    PMF.bind_apply_mono_on_support _ true fun z hz => ?_
  cases hcol : z.2.rp.coll with
  | nil => simp [ProbComp.eval_pure, PMF.pure_apply]
  | cons w ws =>
    obtain ⟨hinv, hck⟩ := inv_of_mem_support_gameAt rp sa ck (fun _ _ => false) A z hz
    obtain ⟨hne, h₀, h₁⟩ := hinv.1.collValid w (by simp [hcol])
    have hsame := coll_sameSalt_of_consistent rp sa hcons ck (fun _ _ => false) A z hz w
      (by simp [hcol])
    rw [hck] at h₀ h₁
    rw [← hsame] at h₁
    simp [ProbComp.eval_pure, PMF.pure_bind, hne, h₀.trans h₁.symm]

/-- In `Mode.commit`, any violation of `BoundId` implies either an existential forgery on
`rp.msch` or a recorded commitment collision. -/
theorem bindingId_le_forged_add_coll (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (A : Adversary R J E PS Ev β) :
    Pr[bindingIdExp rp sa A] ≤
      Pr[exp rp sa (fun _ st => st.auth.eufForged) A] +
        Pr[exp rp sa (fun _ st => !st.rp.coll.isEmpty) A] := by
  refine pr_exp_le_add fun z hz hw => ?_
  have hnot : ¬ BoundId sa.ident z.2.rp := of_decide_eq_true hw
  rcases (inv_of_mem_support rp sa A z hz).2.1 with hf | g
  · exact Or.inl hf
  · right
    by_contra hemp
    have hnil : z.2.rp.coll = [] := by simpa using hemp
    refine hnot fun e he => (g.boundId hmode e he).resolve_right (by simp [hnil])

/-- **Stateless binding, identifier level, same-salt form (`Mode.commit`).** -/
theorem binding_std_id_sameSalt (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[bindingIdExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) + sameSaltBindAdv rp.commit (sameSaltRed rp sa A) :=
  (bindingId_le_forged_add_coll rp sa hmode A).trans
    (add_le_add (pr_authEufForged_eq rp sa A).le (pr_coll_le_sameSaltBindAdv rp sa hcons A))

/-- **Stateless binding, identifier level, `eufAdv` form (`Mode.commit`).** -/
theorem binding_std_id_euf (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingIdExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (bindingId_le_forged_add_coll rp sa hmode A).trans
    (add_le_add (pr_authEufForged_eq rp sa A).le (pr_coll_le_bindingExperiment rp sa hId A))

/-- **Stateless binding, identifier level (`Mode.commit`).** Without assuming `sa.DistinctIds` or
any security of `sa.scheme`, violation of `BoundId` is bounded by `rp.msch.ufAdv` plus
`Commitment.Scheme.bindingExperiment`. -/
theorem binding_std_id (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingIdExp rp sa A] ≤
      rp.msch.ufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (binding_std_id_euf rp sa hmode hId A).trans (add_le_add (AuthScheme.eufAdv_le_ufAdv _ _) le_rfl)

/-- **Unauthenticated rejection in `Mode.commit` (same-salt form, no `DistinctIds`).** Because
unauthenticated requests carry a commitment to the reserved sentinel `none`, redeeming an
authenticated challenge on an unauthenticated request requires either forging `rp.msch` or
colliding `rp.commit` between `some id` and `none` under the same salt. -/
theorem unauth_rejected_commit_sameSalt (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[unauthExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) + sameSaltBindAdv rp.commit (sameSaltRed rp sa A) := by
  have hle : Pr[unauthExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsUnauth
  exact hle.trans (binding_std_id_sameSalt rp sa hmode hcons A)

/-- **Unauthenticated rejection in `Mode.commit` (`eufAdv` + `bindingExperiment`, no
`DistinctIds`).** Holds even when `rp.allowUnauth = true` (assuming an honest Moderator; see
`Moderator.lean` for the malicious-Moderator bound). -/
theorem unauth_rejected_commit_euf (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[unauthExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] := by
  have hle : Pr[unauthExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsUnauth
  exact hle.trans (binding_std_id_euf rp sa hmode hId A)

/-- **Unauthenticated rejection in `Mode.commit` (`ufAdv` + `bindingExperiment`, no
`DistinctIds`).** -/
theorem unauth_rejected_commit (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hmode : rp.mode = .commit) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[unauthExp rp sa A] ≤
      rp.msch.ufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (unauth_rejected_commit_euf rp sa hmode hId A).trans
    (add_le_add (AuthScheme.eufAdv_le_ufAdv _ _) le_rfl)

/-- **Reverse-direction rejection in `Mode.commit` (same-salt form, no `DistinctIds`).** An
unauthenticated challenge's receipt cannot be delivered on an authenticated request except by
forging `rp.msch` or colliding `rp.commit` under the same salt. -/
theorem auth_for_unauth_rejected_commit_sameSalt (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[authForUnauthExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) + sameSaltBindAdv rp.commit (sameSaltRed rp sa A) := by
  have hle : Pr[authForUnauthExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsAuthForUnauth
  exact hle.trans (binding_std_id_sameSalt rp sa hmode hcons A)

/-- **Reverse-direction rejection in `Mode.commit` (`eufAdv` + `bindingExperiment`, no
`DistinctIds`).** -/
theorem auth_for_unauth_rejected_commit_euf (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁) (A : Adversary R J E PS Ev β) :
    Pr[authForUnauthExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] := by
  have hle : Pr[authForUnauthExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsAuthForUnauth
  exact hle.trans (binding_std_id_euf rp sa hmode hId A)

/-- **Two-way authentication-status mismatch rejection in `Mode.commit` (same-salt form, no
`DistinctIds`).** -/
theorem auth_mismatch_rejected_commit_sameSalt (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[authMismatchExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) + sameSaltBindAdv rp.commit (sameSaltRed rp sa A) := by
  have hle : Pr[authMismatchExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsAuthMismatch
  exact hle.trans (binding_std_id_sameSalt rp sa hmode hcons A)

/-- **Two-way authentication-status mismatch rejection in `Mode.commit` (`eufAdv` +
`bindingExperiment`, no `DistinctIds`).** -/
theorem auth_mismatch_rejected_commit_euf (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁) (A : Adversary R J E PS Ev β) :
    Pr[authMismatchExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] := by
  have hle : Pr[authMismatchExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
    pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw hb.rejectsAuthMismatch
  exact hle.trans (binding_std_id_euf rp sa hmode hId A)

/-- When `sa.DistinctIds` holds, `bindingExp` is at most as likely as `bindingIdExp`. -/
theorem pr_bindingExp_le_bindingIdExp [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hid : sa.DistinctIds)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp sa A] ≤ Pr[bindingIdExp rp sa A] :=
  pr_exp_mono fun _ _ hw => decide_eq_true fun hb => of_decide_eq_true hw (hb.bound hid)

/-- **Stateless binding, same-salt and existential-unforgeability form (`Mode.commit`).** For any
consistent salt source (such as `SaltSource.prf` or `SaltSource.fresh`) and any sender
authenticator with `sa.DistinctIds`, `Pr[bindingExp]` is bounded by `rp.msch.eufAdv` plus
`sameSaltBindAdv`, with zero cryptographic assumptions on `sa.scheme`. -/
theorem binding_std_sameSalt [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hid : sa.DistinctIds) (hcons : rp.salts.Consistent) (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        sameSaltBindAdv rp.commit (sameSaltRed rp sa A) := by
  refine (pr_bindingExp_le_bindingIdExp rp sa hid A).trans
    ((bindingId_le_forged_add_coll rp sa hmode A).trans (add_le_add ?_ ?_))
  · exact (pr_authEufForged_eq rp sa A).le
  · exact pr_coll_le_sameSaltBindAdv rp sa hcons A

/-- **Stateless binding, existential-unforgeability form (`Mode.commit`).** Tighter variant of
`binding_std` using `rp.msch.eufAdv` instead of `rp.msch.ufAdv` (spend-context tag malleability
does not break sender binding), discharged to `Commitment.Scheme.bindingExperiment`. -/
theorem binding_std_euf [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hid : sa.DistinctIds) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (pr_bindingExp_le_bindingIdExp rp sa hid A).trans (binding_std_id_euf rp sa hmode hId A)

/-- **Stateless binding (`Mode.commit`).** For any sender authenticator with distinct derived
identifiers (`sa.DistinctIds`) and any salt source, the probability that a receipt is accepted for
a sender other than the one challenged is at most `rp.msch.ufAdv (authAdv rp sa A)` plus the
`cslib-frontier` `Commitment.Scheme.bindingExperiment` advantage of `bindRed`. Zero cryptographic
assumptions are placed on how senders are recognized (`sa.scheme`). -/
theorem binding_std [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hid : sa.DistinctIds) (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁)
    (A : Adversary R J E PS Ev β) :
    Pr[bindingExp rp sa A] ≤
      rp.msch.ufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (pr_bindingExp_le_bindingIdExp rp sa hid A).trans (binding_std_id rp sa hmode hId A)

private theorem boundAndPresBound_le_forged_add_coll [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hchk : rp.checkPresBind = true) (hid : sa.DistinctIds) (A : Adversary R J E PS Ev β) :
    Pr[boundAndPresBoundExp rp sa A] ≤
      Pr[exp rp sa (fun _ st => st.auth.eufForged) A] +
        Pr[exp rp sa (fun _ st => !st.rp.coll.isEmpty) A] := by
  refine pr_exp_le_add fun z hz hw => ?_
  have hnot := of_decide_eq_true hw
  have hinv := inv_of_mem_support rp sa A z hz
  rcases hinv.2.1 with hf | g
  · exact Or.inl hf
  · right
    by_contra hemp
    have hnil : z.2.rp.coll = [] := by simpa using hemp
    have hbid : BoundId sa.ident z.2.rp :=
      fun e he => (g.boundId hmode e he).resolve_right (by simp [hnil])
    refine hnot ⟨hbid.bound hid, fun e he => ?_⟩
    have hm := hinv.1.presMatch hchk e he
    exact ⟨hm, hm ▸ g.backed e he⟩

/-- **Joint sender binding and presentation binding in `Mode.commit` (same-salt form, single
`eufAdv`).** Composes sender binding (who can deliver the receipt) with presentation binding (what
the spend is for) for a single `rp.msch.eufAdv` term plus `sameSaltBindAdv`. -/
theorem bound_and_presBound_commit_sameSalt [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hchk : rp.checkPresBind = true) (hid : sa.DistinctIds) (hcons : rp.salts.Consistent)
    (A : Adversary R J E PS Ev β) :
    Pr[boundAndPresBoundExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) + sameSaltBindAdv rp.commit (sameSaltRed rp sa A) :=
  (boundAndPresBound_le_forged_add_coll rp sa hmode hchk hid A).trans
    (add_le_add (pr_authEufForged_eq rp sa A).le (pr_coll_le_sameSaltBindAdv rp sa hcons A))

/-- **Joint sender binding and presentation binding in `Mode.commit` (`eufAdv` +
`bindingExperiment`, single `eufAdv`).** -/
theorem bound_and_presBound_commit_euf [DecidableEq E] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hchk : rp.checkPresBind = true) (hid : sa.DistinctIds)
    (hId : ∃ x₀ x₁ : Option R.SenderId, x₀ ≠ x₁) (A : Adversary R J E PS Ev β) :
    Pr[boundAndPresBoundExp rp sa A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa A)] :=
  (boundAndPresBound_le_forged_add_coll rp sa hmode hchk hid A).trans
    (add_le_add (pr_authEufForged_eq rp sa A).le (pr_coll_le_bindingExperiment rp sa hId A))

end BindingBounds

/-! ### Collision experiment and intended-request presentation binding -/

/-- Collision experiment for a function `f : α → γ`: the adversary outputs an optional pair
`(x, y)` and wins when `x ≠ y` and `f x = f y`. -/
def collExp {α γ : Type} [DecidableEq α] [DecidableEq γ] (f : α → γ)
    (B : ProbComp (Option (α × α))) : Experiment := do
  let out ← B
  pure <| match out with
    | none => false
    | some (x, y) => decide (x ≠ y ∧ f x = f y)

section PresIntended

variable {R : RpTypes} {J E SK PS Covered Ev α β : Type}

/-- Intended-request projection binding: for every accepted POST `e`, if every moderated receipt for
`e`'s `(nonce, com, sc, pb)` carried a `presentation_binding` computed from some header in
`intended e.req.body.nonce`, then `proj e.req.hdr` matches `proj h₀` for some
`h₀ ∈ intended e.req.body.nonce` (for example, `proj` extracts `Signature-Agent`, or `proj = id`
for the full non-receipt header). -/
def PresProjBound (proj : R.Hdr → α) (computePb : R.Hdr → PresentationBinding)
    (intended : ℕ → List R.Hdr) (s : RpState R J E) : Prop :=
  ∀ e ∈ s.log,
    ((e.req.body.nonce, e.req.body.com, e.req.body.sc, e.req.body.pb) ∈ s.moderated →
      ∃ h₀ ∈ intended e.req.body.nonce, e.req.body.pb = computePb h₀) →
    ∃ h₀ ∈ intended e.req.body.nonce, proj e.req.hdr = proj h₀

/-- Computable decision procedure for `PresProjBound`. -/
instance instDecidablePresProjBound [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq α]
    (proj : R.Hdr → α) (computePb : R.Hdr → PresentationBinding)
    (intended : ℕ → List R.Hdr) (s : RpState R J E) :
    Decidable (PresProjBound proj computePb intended s) :=
  inferInstanceAs (Decidable (∀ e ∈ s.log,
    ((e.req.body.nonce, e.req.body.com, e.req.body.sc, e.req.body.pb) ∈ s.moderated →
      ∃ h₀ ∈ intended e.req.body.nonce, e.req.body.pb = computePb h₀) →
    ∃ h₀ ∈ intended e.req.body.nonce, proj e.req.hdr = proj h₀))

/-- Computably scan `s.log` and `intended e.req.body.nonce` for a pair of distinct headers with the
same `computePb` value. -/
def findPresColl [DecidableEq R.Hdr] (computePb : R.Hdr → PresentationBinding)
    (intended : ℕ → List R.Hdr) (s : RpState R J E) : Option (R.Hdr × R.Hdr) :=
  s.log.findSome? fun e =>
    (intended e.req.body.nonce).findSome? fun h₀ =>
      if e.req.hdr ≠ h₀ ∧ computePb e.req.hdr = computePb h₀ then some (e.req.hdr, h₀) else none

/-- Every pair returned by `findPresColl` is a genuine collision of `computePb`. -/
theorem findPresColl_spec [DecidableEq R.Hdr] {computePb : R.Hdr → PresentationBinding}
    {intended : ℕ → List R.Hdr} {s : RpState R J E} {p : R.Hdr × R.Hdr}
    (h : findPresColl computePb intended s = some p) :
    p.1 ≠ p.2 ∧ computePb p.1 = computePb p.2 := by
  obtain ⟨_, -, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, -, ho⟩ := List.exists_of_findSome?_eq_some he
  split_ifs at ho with hc
  cases ho
  exact hc

variable [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Computable collision-finding reduction against `rp.computePresBind` over `intended`. -/
def presCollRed [DecidableEq R.Hdr] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (intended : ℕ → List R.Hdr) (A : Adversary R J E PS Ev β) :
    ProbComp (Option (R.Hdr × R.Hdr)) :=
  (fun z => findPresColl rp.computePresBind intended z.2.rp) <$>
    (game rp sa fun _ _ => false).exec A

/-- Experiment measuring violation of `PresProjBound`. -/
def presProjExp [DecidableEq α] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (proj : R.Hdr → α) (intended : ℕ → List R.Hdr) (A : Adversary R J E PS Ev β) : Experiment :=
  exp rp sa (fun _ st => decide (¬ PresProjBound proj rp.computePresBind intended st.rp)) A

/-- **Field-projection presentation binding (e.g. `Signature-Agent`).** When
`rp.checkPresBind = true`, violating `PresProjBound` requires either existentially forging
`rp.msch` or finding a collision of `rp.computePresBind`. -/
theorem presBound_proj_le [DecidableEq R.Hdr] [DecidableEq α] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hchk : rp.checkPresBind = true)
    (proj : R.Hdr → α) (intended : ℕ → List R.Hdr) (A : Adversary R J E PS Ev β) :
    Pr[presProjExp rp sa proj intended A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[collExp rp.computePresBind (presCollRed rp sa intended A)] := by
  have hsplit : Pr[presProjExp rp sa proj intended A] ≤
      Pr[exp rp sa (fun _ st => st.auth.eufForged) A] +
        Pr[exp rp sa (fun _ st => (findPresColl rp.computePresBind intended st.rp).isSome) A] := by
    refine pr_exp_le_add fun z hz hw => ?_
    have hnot : ¬ PresProjBound proj rp.computePresBind intended z.2.rp := of_decide_eq_true hw
    have hinv := inv_of_mem_support rp sa A z hz
    rcases hinv.2.1 with hf | g
    · exact Or.inl hf
    · right
      simp only [PresProjBound, not_forall, not_exists, not_and] at hnot
      obtain ⟨e, he, hmod, hno⟩ := hnot
      obtain ⟨h₀, hh₀, hpb₀⟩ := hmod (g.backed e he)
      have hm := hinv.1.presMatch hchk e he
      have hne : e.req.hdr ≠ h₀ := fun h => hno h₀ hh₀ (congrArg proj h)
      have heq : rp.computePresBind e.req.hdr = rp.computePresBind h₀ := hm.symm.trans hpb₀
      rw [findPresColl, List.findSome?_isSome_iff]
      exact ⟨e, he, List.findSome?_isSome_iff.mpr ⟨h₀, hh₀, by simp [hne, heq]⟩⟩
  refine hsplit.trans (add_le_add (pr_authEufForged_eq rp sa A).le ?_)
  refine pr_le_of_eval_le ?_
  rw [exp, OracleGame.eval_run]
  simp only [collExp, presCollRed, ProbComp.eval_bind, ProbComp.eval_map, OracleGame.eval_exec,
    PMF.bind_map, Function.comp_def]
  change ((law rp sa A).bind fun z =>
    PMF.pure (findPresColl rp.computePresBind intended z.2.rp).isSome) true ≤ _
  refine PMF.bind_apply_mono_on_support _ true fun z _ => ?_
  cases hf : findPresColl rp.computePresBind intended z.2.rp with
  | none => simp [ProbComp.eval_pure]
  | some p =>
    obtain ⟨hne, heq⟩ := findPresColl_spec hf
    simp [ProbComp.eval_pure, hne, heq]

/-- **Full-header intended-request presentation binding** (`proj = id`). -/
theorem presBound_intended_le [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hchk : rp.checkPresBind = true)
    (intended : ℕ → List R.Hdr) (A : Adversary R J E PS Ev β) :
    Pr[presProjExp rp sa id intended A] ≤
      rp.msch.eufAdv (authAdv rp sa A) +
        Pr[collExp rp.computePresBind (presCollRed rp sa intended A)] :=
  presBound_proj_le rp sa hchk id intended A

end PresIntended

end MoleSpec.RequestBinding.Sender
