module

public import MoleSpec.RequestBinding.Sender.Binding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Property 2: an honest sender vouches for the receipt

When a receipt POST is accepted for an honest sender `j`, did `j` actually present that request (or
that receipt body)? This module proves Property 2 from the invariant of `Binding.lean`, with an
explicit `q`-query reduction `senderAdv` to `sa.scheme.eufAdv` (existential unforgeability suffices
— mauling a signature on an already-authenticated request does not break vouching) and explicit,
**computable** collision-finding reductions (`coverRed`, `bodyCoverRed`, `digestRed`) over the
`log` and `sent` lists (each of length at most `q`).

## Main definitions

* `CoversBody`, `CoversRequest`, `CoversBodyDigest`, `CoversRequestDigest`: coverage predicates on
  `SenderAuth.covers`.
* `senderRed`, `senderAdv`: explicit stateful reduction to `Auth.game sa.scheme` (at most `q`
  queries for a `q`-query adversary, `isQueryBounded_senderAdv`).
* `findCover`, `coverAdv`, `coverRed`: computable full-request coverage-collision finder and
  advantage.
* `findBodyCover`, `bodyCoverAdv`, `bodyCoverRed`: computable body-coverage-collision finder and
  advantage.
* `digestAdv`, `digestRed`: collision advantage and reduction for a body digest such as RFC 9530
  `Content-Digest`.

## Main results

* `vouched_std`, `vouched_std_uf`: in any mode, `Pr[vouchedExp]` is bounded by
  `sa.scheme.eufAdv (senderAdv ...)` (resp. `ufAdv`) plus `coverAdv`.
* `vouched_keep`: in `Mode.keep`, bounds joint `Pr[boundAndVouchedExp]` by
  `sa.scheme.eufAdv + coverAdv` with zero `msch` or commitment cost (for `Pr[vouchedExp]` alone,
  `vouched_std` already applies in every mode).
* `vouched_and_bound_std`, `vouched_and_bound_std_euf`: in `Mode.commit`, joint binding and
  vouching `Pr[boundAndVouchedExp]` is bounded by `sa.scheme.eufAdv + coverAdv` plus the
  `binding_std` (resp. `binding_std_euf`) bound.
* `vouched_of_coversRequest`, `vouched_of_coversRequestDigest`: eliminate `coverAdv` when
  `CoversRequest` holds, or reduce it to `digestAdv` when `CoversRequestDigest` holds.
* `vouchedBody_std`, `vouchedBody_of_coversBody`, `vouchedBody_of_coversBodyDigest`: body-level
  vouching (`VouchedBody`) when `covers` covers the body (directly or via a digest), even if some
  headers are left uncovered.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.Sender

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Coverage predicates -/

section Coverage

variable {Hdr C T Covered D : Type}

/-- A coverage projection covers the request body directly when equal covered values imply equal
receipt bodies. -/
def CoversBody (covers : Request Hdr C T → Covered) : Prop :=
  ∀ r₁ r₂, covers r₁ = covers r₂ → r₁.body = r₂.body

/-- A coverage projection covers the entire request (headers and body) when it is injective. -/
def CoversRequest (covers : Request Hdr C T → Covered) : Prop :=
  Function.Injective covers

/-- A coverage projection covers the request body through a digest `dg` (such as RFC 9530
`Content-Digest`) when equal covered values imply equal body digests. -/
def CoversBodyDigest (covers : Request Hdr C T → Covered) (dg : Body C T → D) : Prop :=
  ∀ r₁ r₂, covers r₁ = covers r₂ → dg r₁.body = dg r₂.body

/-- A coverage projection covers the headers and a body digest `dg` when equal covered values imply
equal headers and equal body digests. -/
def CoversRequestDigest (covers : Request Hdr C T → Covered) (dg : Body C T → D) : Prop :=
  ∀ r₁ r₂, covers r₁ = covers r₂ → r₁.hdr = r₂.hdr ∧ dg r₁.body = dg r₂.body

/-- Covering the full request implies covering the body. -/
theorem CoversRequest.coversBody {covers : Request Hdr C T → Covered}
    (h : CoversRequest covers) : CoversBody covers :=
  fun _ _ heq => congrArg Request.body (h heq)

/-- Covering the body directly is `CoversBodyDigest` with the identity digest. -/
theorem CoversBody.coversBodyDigest_id {covers : Request Hdr C T → Covered}
    (h : CoversBody covers) : CoversBodyDigest covers id := h

/-- Covering headers and a body digest implies `CoversBodyDigest`. -/
theorem CoversRequestDigest.coversBodyDigest {covers : Request Hdr C T → Covered}
    {dg : Body C T → D} (h : CoversRequestDigest covers dg) : CoversBodyDigest covers dg :=
  fun r₁ r₂ heq => (h r₁ r₂ heq).2

/-- Collision experiment for a function `f : α → γ`: the adversary outputs an optional pair
`(x, y)` and wins when `x ≠ y` and `f x = f y`. -/
def collExp {α γ : Type} [DecidableEq α] [DecidableEq γ] (f : α → γ)
    (B : ProbComp (Option (α × α))) : Experiment := do
  let out ← B
  pure <| match out with
    | none => false
    | some (x, y) => decide (x ≠ y ∧ f x = f y)

/-- Collision advantage of `B` against `covers` (two distinct requests with the same covered
value). -/
noncomputable def coverAdv [DecidableEq Hdr] [DecidableEq C] [DecidableEq T] [DecidableEq Covered]
    (covers : Request Hdr C T → Covered)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) : ℝ :=
  Pr[collExp covers B]

/-- Body-collision experiment for `covers`: two requests with distinct bodies and the same covered
value. -/
def bodyCollExp [DecidableEq C] [DecidableEq T] [DecidableEq Covered]
    (covers : Request Hdr C T → Covered)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) : Experiment := do
  let out ← B
  pure <| match out with
    | none => false
    | some (r₁, r₂) => decide (r₁.body ≠ r₂.body ∧ covers r₁ = covers r₂)

/-- Body-collision advantage of `B` against `covers`. -/
noncomputable def bodyCoverAdv [DecidableEq C] [DecidableEq T] [DecidableEq Covered]
    (covers : Request Hdr C T → Covered)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) : ℝ :=
  Pr[bodyCollExp covers B]

/-- Collision advantage of `B` against a body digest `dg` (such as SHA-256 in `Content-Digest`).
As with any unkeyed compressing function, this bound is meaningful against the explicit reduction
`B` (an unbounded adversary can hardcode a collision of a fixed compressing hash). -/
noncomputable def digestAdv [DecidableEq C] [DecidableEq T] [DecidableEq D]
    (dg : Body C T → D) (B : ProbComp (Option (Body C T × Body C T))) : ℝ :=
  Pr[collExp dg B]

/-- When `covers` satisfies `CoversRequest`, `coverAdv` is identically `0`. -/
theorem coverAdv_eq_zero_of_coversRequest [DecidableEq Hdr] [DecidableEq C] [DecidableEq T]
    [DecidableEq Covered] {covers : Request Hdr C T → Covered} (h : CoversRequest covers)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) : coverAdv covers B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [collExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨out, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some p =>
    rcases p with ⟨r₁, r₂⟩
    simp only [decide_eq_false_iff_not, not_and]
    exact fun hne heq => hne (h heq)

/-- When `covers` satisfies `CoversBody`, `bodyCoverAdv` is identically `0`. -/
theorem bodyCoverAdv_eq_zero_of_coversBody [DecidableEq C] [DecidableEq T] [DecidableEq Covered]
    {covers : Request Hdr C T → Covered} (h : CoversBody covers)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) : bodyCoverAdv covers B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [bodyCollExp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  obtain ⟨out, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some p =>
    rcases p with ⟨r₁, r₂⟩
    simp only [decide_eq_false_iff_not, not_and]
    exact fun hne heq => hne (h r₁ r₂ heq)

/-- Project an optional colliding request pair to its pair of bodies. -/
def toBodyPair (out : Option (Request Hdr C T × Request Hdr C T)) :
    Option (Body C T × Body C T) :=
  out.map fun p => (p.1.body, p.2.body)

/-- Under `CoversRequestDigest covers dg`, `coverAdv` is bounded by `digestAdv dg`. -/
theorem coverAdv_le_digestAdv [DecidableEq Hdr] [DecidableEq C] [DecidableEq T]
    [DecidableEq Covered] [DecidableEq D] {covers : Request Hdr C T → Covered}
    {dg : Body C T → D} (h : CoversRequestDigest covers dg)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) :
    coverAdv covers B ≤ digestAdv dg (toBodyPair <$> B) := by
  refine pr_le_of_eval_le ?_
  simp only [collExp, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases out with
  | none => simp [toBodyPair]
  | some p =>
    rcases p with ⟨r₁, r₂⟩
    simp only [toBodyPair, Option.map_some, ProbComp.eval_pure]
    by_cases hc : r₁ ≠ r₂ ∧ covers r₁ = covers r₂
    · obtain ⟨hhdr, hdg⟩ := h r₁ r₂ hc.2
      have hbne : r₁.body ≠ r₂.body := fun hb =>
        hc.1 (by cases r₁; cases r₂; simp_all)
      simp [hc, hbne, hdg]
    · simp [hc, PMF.pure_apply]

/-- Under `CoversBodyDigest covers dg`, `bodyCoverAdv` is bounded by `digestAdv dg`. -/
theorem bodyCoverAdv_le_digestAdv [DecidableEq C] [DecidableEq T] [DecidableEq Covered]
    [DecidableEq D] {covers : Request Hdr C T → Covered} {dg : Body C T → D}
    (h : CoversBodyDigest covers dg)
    (B : ProbComp (Option (Request Hdr C T × Request Hdr C T))) :
    bodyCoverAdv covers B ≤ digestAdv dg (toBodyPair <$> B) := by
  refine pr_le_of_eval_le ?_
  simp only [bodyCollExp, collExp, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases out with
  | none => simp [toBodyPair]
  | some p =>
    rcases p with ⟨r₁, r₂⟩
    simp only [toBodyPair, Option.map_some, ProbComp.eval_pure]
    by_cases hc : r₁.body ≠ r₂.body ∧ covers r₁ = covers r₂
    · simp [hc, h r₁ r₂ hc.2]
    · simp [hc, PMF.pure_apply]

end Coverage

/-! ### Computable collision search over `log` and `sent` -/

section FindCover

variable {R : RpTypes} {J E Covered : Type}

/-- Computably scan `s.log` and `s.sent` for a pair of distinct requests sharing the same covered
value (at most `s.log.length * s.sent.length` comparisons). -/
def findCover [DecidableEq R.Hdr] [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq Covered]
    (covers : Request R.Hdr R.Com R.Tag → Covered) (s : RpState R J E) :
    Option (Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag) :=
  s.log.findSome? fun e =>
    s.sent.findSome? fun o =>
      if e.req ≠ o.2 ∧ covers e.req = covers o.2 then some (e.req, o.2) else none

/-- Computably scan `s.log` and `s.sent` for a pair of requests with distinct bodies sharing the
same covered value. -/
def findBodyCover [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq Covered]
    (covers : Request R.Hdr R.Com R.Tag → Covered) (s : RpState R J E) :
    Option (Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag) :=
  s.log.findSome? fun e =>
    s.sent.findSome? fun o =>
      if e.req.body ≠ o.2.body ∧ covers e.req = covers o.2 then some (e.req, o.2) else none

/-- Every pair returned by `findCover` is a genuine coverage collision. -/
theorem findCover_spec [DecidableEq R.Hdr] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq Covered] {covers : Request R.Hdr R.Com R.Tag → Covered} {s : RpState R J E}
    {p : Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag}
    (h : findCover covers s = some p) : p.1 ≠ p.2 ∧ covers p.1 = covers p.2 := by
  obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨o, -, ho⟩ := List.exists_of_findSome?_eq_some he
  split_ifs at ho with hc
  cases ho
  exact hc

/-- `findCover` returns `some _` whenever a coverage collision exists between `s.log` and
`s.sent`. -/
theorem findCover_isSome [DecidableEq R.Hdr] [DecidableEq R.Com] [DecidableEq R.Tag]
    [DecidableEq Covered] {covers : Request R.Hdr R.Com R.Tag → Covered} {s : RpState R J E}
    {e : Accepted R J E} {o : J × Request R.Hdr R.Com R.Tag}
    (he : e ∈ s.log) (ho : o ∈ s.sent) (hne : e.req ≠ o.2)
    (heq : covers e.req = covers o.2) : (findCover covers s).isSome = true := by
  rw [findCover, List.findSome?_isSome_iff]
  refine ⟨e, he, ?_⟩
  rw [List.findSome?_isSome_iff]
  exact ⟨o, ho, by simp [hne, heq]⟩

/-- Every pair returned by `findBodyCover` is a genuine body-level coverage collision. -/
theorem findBodyCover_spec [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq Covered]
    {covers : Request R.Hdr R.Com R.Tag → Covered} {s : RpState R J E}
    {p : Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag}
    (h : findBodyCover covers s = some p) : p.1.body ≠ p.2.body ∧ covers p.1 = covers p.2 := by
  obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨o, -, ho⟩ := List.exists_of_findSome?_eq_some he
  split_ifs at ho with hc
  cases ho
  exact hc

/-- `findBodyCover` returns `some _` whenever a body-level coverage collision exists between
`s.log` and `s.sent`. -/
theorem findBodyCover_isSome [DecidableEq R.Com] [DecidableEq R.Tag] [DecidableEq Covered]
    {covers : Request R.Hdr R.Com R.Tag → Covered} {s : RpState R J E}
    {e : Accepted R J E} {o : J × Request R.Hdr R.Com R.Tag}
    (he : e ∈ s.log) (ho : o ∈ s.sent) (hne : e.req.body ≠ o.2.body)
    (heq : covers e.req = covers o.2) : (findBodyCover covers s).isSome = true := by
  rw [findBodyCover, List.findSome?_isSome_iff]
  refine ⟨e, he, ?_⟩
  rw [List.findSome?_isSome_iff]
  exact ⟨o, ho, by simp [hne, heq]⟩

end FindCover

/-! ### Reduction to the sender authenticator `sa.scheme` -/

/-- Local simulation state of `senderRed`: everything in `GameState` except `senderAuth`. -/
structure SenderSimState (R : RpTypes) (J E : Type) where
  /-- Locally sampled commitment key. -/
  ck : R.CK
  /-- Locally maintained salt-source state. -/
  saltSt : R.SaltSt
  /-- Locally maintained RP bookkeeping and ghost logs. -/
  rp : RpState R J E
  /-- Locally simulated RP–Moderator authenticator state. -/
  auth : Auth.State Unit R.AuthKey (Msg R.Com R.Tag) R.Tag

/-- Split a `GameState` into `SenderSimState` and the sender authenticator's `Auth.State`. -/
def splitSender {R : RpTypes} {J E SK Covered Ev : Type} (st : GameState R J E SK Covered Ev) :
    SenderSimState R J E × Auth.State J SK Covered Ev :=
  (⟨st.ck, st.saltSt, st.rp, st.auth⟩, st.senderAuth)

section SenderReduction

variable {R : RpTypes} {J E SK PS Covered Ev β : Type}
  [DecidableEq R.SenderId] [DecidableEq R.Com] [DecidableEq R.Tag]
  [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev]

/-- Forward a sender-evidence check to the `Auth.Spec` oracle for honest senders with `some σ`. -/
def verifySenderQuery (who : Option (Principal J E)) (m : Covered) (ev : Option Ev) :
    ProbOracleComp (Auth.Spec J SK Covered Ev) Bool :=
  match who with
  | some (.honest j) =>
    match ev with
    | some σ => ProbOracleComp.query (spec := Auth.Spec J SK Covered Ev) (.verify j m σ)
    | none => pure false
  | some (.corrupt _) | none => pure true

/-- Explicit stateful reduction from the sender-binding game to `Auth.game sa.scheme`. It samples
`ck`, `rp.msch`'s key, and the salt source locally, and forwards honest-sender `authn` and `post`
evidence checks (never calling `corrupt`). -/
def senderRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev) :
    Credential.Reduction (Spec R J E Ev) (Auth.Spec J SK Covered Ev)
      (SenderSimState R J E) (Pub R PS) PS β Unit where
  init spub := do
    let ck ← rp.commit.keyGen
    let ak ← rp.msch.keyGen
    let saltSt ← rp.salts.init
    pure ((ck, ak.1, spub), ⟨ck, saltSt, RpState.init R J E, Auth.State.init ak.2⟩)
  handler
    | .challenge who => fun ρ => do
      let n := ρ.rp.next
      let (c?, r?, ss') ← ProbOracleComp.sample (computeCom rp sa.ident ρ.ck n who ρ.saltSt)
      let (sc, auth') ← ProbOracleComp.sample
        (Auth.issueOracle rp.msch () (.spend n c?) ρ.auth)
      pure ((n, c?, sc),
        { ρ with saltSt := ss', rp := ρ.rp.afterChallenge who r?, auth := auth' })
    | .moderate n c? sc => fun ρ => do
      let (ok, auth₁) ← ProbOracleComp.sample
        (Auth.verifyOracle rp.msch () (.spend n c?) sc ρ.auth)
      if ok then do
        let (rc, auth₂) ← ProbOracleComp.sample
          (Auth.issueOracle rp.msch () (.receipt n c? sc) auth₁)
        pure (some rc,
          { ρ with rp := { ρ.rp with moderated := (n, c?, sc) :: ρ.rp.moderated }, auth := auth₂ })
      else
        pure (none, { ρ with auth := auth₁ })
    | .authn j req => fun ρ => do
      let σ ← ProbOracleComp.query (spec := Auth.Spec J SK Covered Ev)
        (.issue j (sa.covers req))
      pure (σ, { ρ with rp := { ρ.rp with sent := (j, req) :: ρ.rp.sent } })
    | .post who req ev => fun ρ =>
      let b := req.body
      if b.nonce ∈ ρ.rp.used || !(rp.allowUnauth || who.isSome) ||
          !keepGuard rp.mode sa.ident ρ.rp b.nonce who then
        pure (false, ρ)
      else do
        let (ec, r?, ss') ← ProbOracleComp.sample
          (computeCom rp sa.ident ρ.ck b.nonce who ρ.saltSt)
        if b.com = ec then do
          let (ok1, auth₁) ← ProbOracleComp.sample
            (Auth.verifyOracle rp.msch () (.spend b.nonce b.com) b.sc ρ.auth)
          let (ok2, auth₂) ← ProbOracleComp.sample
            (Auth.verifyOracle rp.msch () (.receipt b.nonce b.com b.sc) b.rc auth₁)
          let ok3 ← verifySenderQuery who (sa.covers req) ev
          if ok1 && ok2 && ok3 then
            pure (true, { ρ with
              saltSt := ss'
              rp := ρ.rp.afterAccept rp.commit.com ρ.ck sa.ident who req r?
              auth := auth₂ })
          else
            pure (false, { ρ with saltSt := ss', auth := auth₂ })
        else
          pure (false, { ρ with saltSt := ss' })
  out _ _ := ()

/-- The `Auth.Adversary` against `sa.scheme` produced by `senderRed`. -/
def senderAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) : Auth.Adversary J SK PS Covered Ev Unit :=
  (senderRed rp sa).adv A

omit [DecidableEq J] [DecidableEq Covered] [DecidableEq Ev] in
/-- `senderAdv` makes at most `q` queries to `sa.scheme` (`authn` makes `1`, `post` makes at most
`1`, `challenge` and `moderate` make `0`, and `corrupt` is never called). -/
theorem isQueryBounded_senderAdv (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    {A : Adversary R J E PS Ev β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) (spub : PS) :
    (senderAdv rp sa A spub).IsQueryBounded q := by
  unfold senderAdv
  simpa only [Nat.one_mul] using
    (senderRed rp sa).isQueryBounded_adv (k := 1) (fun qr ρ => by
      cases qr with
      | challenge who =>
        exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _, _⟩ =>
          ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | moderate n c? sc =>
        refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => exact .pure _ 1
        | true => exact ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => .pure _ 1
      | authn j req =>
        exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      | post who req ev =>
        dsimp only [senderRed]
        split_ifs
        · exact .pure _ 1
        · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ec, r?, ss'⟩ => ?_
          dsimp only
          split_ifs
          · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ok1, _⟩ =>
              ProbOracleComp.isCostBounded_sample_bind fun ⟨ok2, _⟩ => ?_
            have hvq : (verifySenderQuery (SK := SK) who (sa.covers req) ev).IsQueryBounded 1 := by
              unfold verifySenderQuery
              cases who with
              | none => exact .pure _ 1
              | some p =>
                cases p with
                | corrupt _ => exact .pure _ 1
                | honest j =>
                  cases ev with
                  | none => exact .pure _ 1
                  | some σ => exact ProbOracleComp.IsQueryBounded.query _
            refine (hvq.bind (m := 0) fun ok3 => ?_)
            dsimp only; split_ifs <;> exact .pure _ 0
          · exact .pure _ 1) hA spub

private theorem runState_verifySenderQuery (scheme : AuthScheme J SK PS Covered Ev)
    (who : Option (Principal J E)) (m : Covered) (ev : Option Ev)
    (sAuth : Auth.State J SK Covered Ev) :
    ((verifySenderQuery who m ev).runState (Auth.oracle scheme)).run sAuth =
      verifySender scheme who m ev sAuth := by
  unfold verifySenderQuery verifySender
  cases who with
  | none => rfl
  | some p =>
    cases p with
    | corrupt _ => rfl
    | honest j =>
      cases ev with
      | none => rfl
      | some σ => simp only [ProbOracleComp.runState_query]; rfl

private theorem runState_sample_bind_eq {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α)
    (f : α → ProbOracleComp spec γ) (s : σ) :
    ((ProbOracleComp.sample p >>= f).runState O).run s =
      p >>= fun a => ((f a).runState O).run s := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind]

private theorem runState_query_bind_eq {Q σ γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec γ) (s : σ) :
    ((ProbOracleComp.query q >>= f).runState O).run s =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

private theorem runState_pure_eq {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    ((pure a : ProbOracleComp spec α).runState O).run s = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

private theorem red_oracleLaw_eq {Q Q' ρ σ Pub' Pub'' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (red : Credential.Reduction spec spec' ρ Pub' Pub'' Out Out')
    (P : OracleGame spec' σ Pub'' Out') (q : Q) (rs : ρ × σ) :
    (red.game P).oracleLaw q rs =
      ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
        ((red.handler q rs.1).runState P.oracle).run rs.2) := rfl

/-- Exact distributional equality between `exp` and `Auth.exp sa.scheme` on `senderAdv`, for every
predicate `win` of the sender authenticator's state. -/
theorem eval_sender_eq (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (win : Auth.State J SK Covered Ev → Bool) (A : Adversary R J E PS Ev β) :
    ProbComp.eval (exp rp sa (fun _ st => win st.senderAuth) A) =
      ProbComp.eval (Auth.exp sa.scheme (fun _ a => win a) (senderAdv rp sa A)) := by
  rw [exp, Auth.exp, senderAdv, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _ splitSender ?_ ?_ (fun _ _ => rfl) A
  · simp only [game, initAt, Credential.Reduction.game, senderRed, Auth.game,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq,
      splitSender]
    calc _ = (ProbComp.eval rp.commit.keyGen).bind fun ck =>
            (ProbComp.eval sa.scheme.keyGen).bind fun sk =>
            (ProbComp.eval rp.msch.keyGen).bind fun ak => _ :=
          congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
      _ = _ := PMF.bind_comm _ _ _
  · intro q st
    rw [red_oracleLaw_eq]
    cases q with
    | challenge who =>
      simp only [OracleGame.oracleLaw, game, oracle, challengeOracle, senderRed, splitSender,
        runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | moderate n c? sc =>
      simp only [OracleGame.oracleLaw, game, oracle, moderateOracle, senderRed, splitSender,
        runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
      cases ok with
      | false => simp [PMF.pure_map, splitSender]
      | true =>
        simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply,
          id_eq, splitSender]
    | authn j req =>
      simp only [OracleGame.oracleLaw, game, oracle, authnOracle, senderRed, Auth.game,
        Auth.oracle, splitSender, runState_query_bind_eq, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    | post who req ev =>
      simp only [OracleGame.oracleLaw, game, oracle, postOracle, senderRed, Auth.game, splitSender]
      split_ifs
      · simp [PMF.pure_map, splitSender]
      · simp only [runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ec, r?, ss'⟩ => ?_)
        dsimp only
        split_ifs
        · simp only [runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun ⟨ok1, a₁⟩ => congrArg _ (funext fun ⟨ok2, a₂⟩ => ?_))
          simp only [ProbOracleComp.runState_bind, StateT.run_bind, runState_verifySenderQuery,
            map_bind, ProbComp.eval_bind]
          refine congrArg _ (funext fun ⟨ok3, sAuth'⟩ => ?_)
          dsimp only
          split_ifs <;> simp [PMF.pure_map, splitSender]
        · simp [PMF.pure_map, splitSender]

/-- The probability of an existential forgery on `sa.scheme` in the sender-binding game equals
`sa.scheme.eufAdv (senderAdv rp sa A)`. -/
theorem pr_senderEufForged_eq (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => st.senderAuth.eufForged) A] =
      sa.scheme.eufAdv (senderAdv rp sa A) := by
  rw [AuthScheme.eufAdv, AuthScheme.eufExp, eval_sender_eq rp sa (fun a => a.eufForged) A]

/-! ### Vouching theorems -/

/-- Computable reduction to `coverAdv`: run the sender-binding game locally and scan `log` and
`sent` with `findCover`. -/
def coverRed [DecidableEq R.Hdr] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    ProbComp (Option (Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag)) :=
  (fun z => findCover sa.covers z.2.rp) <$> (game rp sa fun _ _ => false).exec A

/-- Computable reduction to `bodyCoverAdv`: run the sender-binding game locally and scan `log` and
`sent` with `findBodyCover`. -/
def bodyCoverRed (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    ProbComp (Option (Request R.Hdr R.Com R.Tag × Request R.Hdr R.Com R.Tag)) :=
  (fun z => findBodyCover sa.covers z.2.rp) <$> (game rp sa fun _ _ => false).exec A

/-- Computable reduction to `digestAdv`: project `coverRed` to the colliding pair of bodies. -/
def digestRed [DecidableEq R.Hdr] (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    ProbComp (Option (Body R.Com R.Tag × Body R.Com R.Tag)) :=
  toBodyPair <$> coverRed rp sa A

/-- The probability that `findCover` finds a collision is at most `coverAdv` of `coverRed`. -/
theorem pr_findCover_le [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => (findCover sa.covers st.rp).isSome) A] ≤
      coverAdv sa.covers (coverRed rp sa A) := by
  refine pr_le_of_eval_le ?_
  rw [exp, OracleGame.eval_run]
  simp only [collExp, coverRed, ProbComp.eval_bind, ProbComp.eval_map, OracleGame.eval_exec,
    PMF.bind_map, Function.comp_def]
  change ((law rp sa A).bind fun z => PMF.pure (findCover sa.covers z.2.rp).isSome) true ≤ _
  refine PMF.bind_apply_mono_on_support _ true fun z _ => ?_
  cases hf : findCover sa.covers z.2.rp with
  | none => simp [ProbComp.eval_pure]
  | some p =>
    obtain ⟨hne, heq⟩ := findCover_spec hf
    simp [ProbComp.eval_pure, hne, heq]

/-- The probability that `findBodyCover` finds a collision is at most `bodyCoverAdv` of
`bodyCoverRed`. -/
theorem pr_findBodyCover_le (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Pr[exp rp sa (fun _ st => (findBodyCover sa.covers st.rp).isSome) A] ≤
      bodyCoverAdv sa.covers (bodyCoverRed rp sa A) := by
  refine pr_le_of_eval_le ?_
  rw [exp, OracleGame.eval_run]
  simp only [bodyCollExp, bodyCoverRed, ProbComp.eval_bind, ProbComp.eval_map, OracleGame.eval_exec,
    PMF.bind_map, Function.comp_def]
  change ((law rp sa A).bind fun z => PMF.pure (findBodyCover sa.covers z.2.rp).isSome) true ≤ _
  refine PMF.bind_apply_mono_on_support _ true fun z _ => ?_
  cases hf : findBodyCover sa.covers z.2.rp with
  | none => simp [ProbComp.eval_pure]
  | some p =>
    obtain ⟨hne, heq⟩ := findBodyCover_spec hf
    simp [ProbComp.eval_pure, hne, heq]

/-- **Property 2 (vouching, general / stateless).** In every mode (including `Mode.commit`), a
receipt POST accepted for an honest sender is one that sender authenticated (headers and body),
except with probability at most `sa.scheme.eufAdv (senderAdv rp sa A)` plus the coverage-collision
advantage `coverAdv sa.covers (coverRed rp sa A)`. No assumption on `rp.msch` or `rp.commit` is
needed for `Vouched` alone; see `vouched_and_bound_std` for joint `Bound ∧ Vouched`. -/
theorem vouched_std [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp sa A] ≤
      sa.scheme.eufAdv (senderAdv rp sa A) + coverAdv sa.covers (coverRed rp sa A) := by
  have hsplit : Pr[vouchedExp rp sa A] ≤
      Pr[exp rp sa (fun _ st => st.senderAuth.eufForged) A] +
        Pr[exp rp sa (fun _ st => (findCover sa.covers st.rp).isSome) A] := by
    refine pr_exp_le_add fun z hz hw => ?_
    have hnot : ¬ Vouched z.2.rp := of_decide_eq_true hw
    rcases (inv_of_mem_support rp sa A z hz).2.2 with hf | g
    · exact Or.inl hf
    · right
      simp only [Vouched, not_forall] at hnot
      obtain ⟨e, he, j, hj, hns⟩ := hnot
      obtain ⟨req', hsent, hcov⟩ := g.vouch e he j hj
      have hne : e.req ≠ req' := fun h => hns (h ▸ hsent)
      exact findCover_isSome he hsent hne hcov
  exact hsplit.trans (add_le_add (pr_senderEufForged_eq rp sa A).le (pr_findCover_le rp sa A))

/-- `vouched_std` stated with strong unforgeability `AuthScheme.ufAdv`. -/
theorem vouched_std_uf [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp sa A] ≤
      sa.scheme.ufAdv (senderAdv rp sa A) + coverAdv sa.covers (coverRed rp sa A) :=
  (vouched_std rp sa A).trans (add_le_add (AuthScheme.eufAdv_le_ufAdv _ _) le_rfl)

/-- **Property 2 (vouching, stateful `Mode.keep`).** In `Mode.keep`, a receipt POST accepted for
an honest sender was both challenged to that sender (under `sa.DistinctIds`) and authenticated by
that sender, except with probability at most `sa.scheme.eufAdv` plus `coverAdv` — with zero
`rp.msch` or commitment-binding cost. -/
theorem vouched_keep [DecidableEq E] [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .keep)
    (hid : sa.DistinctIds) (A : Adversary R J E PS Ev β) :
    Pr[boundAndVouchedExp rp sa A] ≤
      sa.scheme.eufAdv (senderAdv rp sa A) + coverAdv sa.covers (coverRed rp sa A) := by
  have hle : Pr[boundAndVouchedExp rp sa A] ≤ Pr[bindingExp rp sa A] + Pr[vouchedExp rp sa A] :=
    pr_exp_le_add fun z _ hw => by
      have h := of_decide_eq_true hw
      by_cases hb : Bound z.2.rp
      · exact Or.inr (decide_eq_true fun hv => h ⟨hb, hv⟩)
      · exact Or.inl (decide_eq_true hb)
  rw [binding_keep rp sa hmode hid A, zero_add] at hle
  exact hle.trans (vouched_std rp sa A)

/-- **Joint binding and vouching in `Mode.commit` (`eufAdv`).** Every accepted receipt was
challenged to its delivering sender and every receipt accepted for an honest sender was presented
by that sender, up to sender-auth `eufAdv`, `coverAdv`, spend-context `eufAdv`, and commitment
binding. -/
theorem vouched_and_bound_std_euf [DecidableEq E] [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hid : sa.DistinctIds) (hId : ∃ x₀ x₁ : R.SenderId, x₀ ≠ x₁) (defaultId : R.SenderId)
    (A : Adversary R J E PS Ev β) :
    Pr[boundAndVouchedExp rp sa A] ≤
      (sa.scheme.eufAdv (senderAdv rp sa A) + coverAdv sa.covers (coverRed rp sa A)) +
        (rp.msch.eufAdv (authAdv rp sa A) +
          Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa defaultId A)]) := by
  have hle : Pr[boundAndVouchedExp rp sa A] ≤ Pr[vouchedExp rp sa A] + Pr[bindingExp rp sa A] :=
    pr_exp_le_add fun z _ hw => by
      have h := of_decide_eq_true hw
      by_cases hv : Vouched z.2.rp
      · exact Or.inr (decide_eq_true fun hb => h ⟨hb, hv⟩)
      · exact Or.inl (decide_eq_true hv)
  exact hle.trans (add_le_add (vouched_std rp sa A)
    (binding_std_euf rp sa hmode hid hId defaultId A))

/-- **Joint binding and vouching in `Mode.commit` (`ufAdv`).** As `vouched_and_bound_std_euf`,
using `rp.msch.ufAdv`. -/
theorem vouched_and_bound_std [DecidableEq E] [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hmode : rp.mode = .commit)
    (hid : sa.DistinctIds) (hId : ∃ x₀ x₁ : R.SenderId, x₀ ≠ x₁) (defaultId : R.SenderId)
    (A : Adversary R J E PS Ev β) :
    Pr[boundAndVouchedExp rp sa A] ≤
      (sa.scheme.eufAdv (senderAdv rp sa A) + coverAdv sa.covers (coverRed rp sa A)) +
        (rp.msch.ufAdv (authAdv rp sa A) +
          Pr[(rp.commit.toScheme hId).bindingExperiment (bindRed rp sa defaultId A)]) :=
  (vouched_and_bound_std_euf rp sa hmode hid hId defaultId A).trans
    (add_le_add le_rfl (add_le_add (AuthScheme.eufAdv_le_ufAdv _ _) le_rfl))

/-- When `sa.covers` satisfies `CoversRequest`, `Pr[vouchedExp]` is bounded purely by
`sa.scheme.eufAdv (senderAdv rp sa A)`. -/
theorem vouched_of_coversRequest [DecidableEq R.Hdr] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (hcov : CoversRequest sa.covers)
    (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp sa A] ≤ sa.scheme.eufAdv (senderAdv rp sa A) := by
  simpa only [coverAdv_eq_zero_of_coversRequest hcov, add_zero] using vouched_std rp sa A

/-- When `sa.covers` satisfies `CoversRequestDigest sa.covers dg`, `Pr[vouchedExp]` is bounded by
`sa.scheme.eufAdv` plus `digestAdv dg (digestRed rp sa A)`. -/
theorem vouched_of_coversRequestDigest {D : Type} [DecidableEq R.Hdr] [DecidableEq D]
    (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (dg : Body R.Com R.Tag → D) (hcov : CoversRequestDigest sa.covers dg)
    (A : Adversary R J E PS Ev β) :
    Pr[vouchedExp rp sa A] ≤
      sa.scheme.eufAdv (senderAdv rp sa A) + digestAdv dg (digestRed rp sa A) :=
  (vouched_std rp sa A).trans (add_le_add le_rfl (coverAdv_le_digestAdv hcov _))

/-- **Body-level vouching.** Every receipt body accepted for an honest sender was authenticated by
that sender, except with probability at most `sa.scheme.eufAdv` plus `bodyCoverAdv`. -/
theorem vouchedBody_std (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (A : Adversary R J E PS Ev β) :
    Pr[vouchedBodyExp rp sa A] ≤
      sa.scheme.eufAdv (senderAdv rp sa A) + bodyCoverAdv sa.covers (bodyCoverRed rp sa A) := by
  have hsplit : Pr[vouchedBodyExp rp sa A] ≤
      Pr[exp rp sa (fun _ st => st.senderAuth.eufForged) A] +
        Pr[exp rp sa (fun _ st => (findBodyCover sa.covers st.rp).isSome) A] := by
    refine pr_exp_le_add fun z hz hw => ?_
    have hnot : ¬ VouchedBody z.2.rp := of_decide_eq_true hw
    rcases (inv_of_mem_support rp sa A z hz).2.2 with hf | g
    · exact Or.inl hf
    · right
      simp only [VouchedBody, not_forall, not_exists, not_and] at hnot
      obtain ⟨e, he, j, hj, hns⟩ := hnot
      obtain ⟨req', hsent, hcov⟩ := g.vouch e he j hj
      have hne : e.req.body ≠ req'.body := fun h => hns req' hsent h.symm
      exact findBodyCover_isSome he hsent hne hcov
  exact hsplit.trans (add_le_add (pr_senderEufForged_eq rp sa A).le (pr_findBodyCover_le rp sa A))

/-- When `sa.covers` satisfies `CoversBody`, `Pr[vouchedBodyExp]` is bounded purely by
`sa.scheme.eufAdv (senderAdv rp sa A)`. -/
theorem vouchedBody_of_coversBody (rp : RpConfig R) (sa : R.SenderAuth J E SK PS Covered Ev)
    (hcov : CoversBody sa.covers) (A : Adversary R J E PS Ev β) :
    Pr[vouchedBodyExp rp sa A] ≤ sa.scheme.eufAdv (senderAdv rp sa A) := by
  simpa only [bodyCoverAdv_eq_zero_of_coversBody hcov, add_zero] using vouchedBody_std rp sa A

/-- When `sa.covers` satisfies `CoversBodyDigest sa.covers dg`, `Pr[vouchedBodyExp]` is bounded by
`sa.scheme.eufAdv` plus `digestAdv dg`. -/
theorem vouchedBody_of_coversBodyDigest {D : Type} [DecidableEq D] (rp : RpConfig R)
    (sa : R.SenderAuth J E SK PS Covered Ev) (dg : Body R.Com R.Tag → D)
    (hcov : CoversBodyDigest sa.covers dg) (A : Adversary R J E PS Ev β) :
    Pr[vouchedBodyExp rp sa A] ≤
      sa.scheme.eufAdv (senderAdv rp sa A) + digestAdv dg (toBodyPair <$> bodyCoverRed rp sa A) :=
  (vouchedBody_std rp sa A).trans (add_le_add le_rfl (bodyCoverAdv_le_digestAdv hcov _))

end SenderReduction

end MoleSpec.RequestBinding.Sender
