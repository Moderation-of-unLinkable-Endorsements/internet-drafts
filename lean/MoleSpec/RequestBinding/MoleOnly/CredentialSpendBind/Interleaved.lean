module

public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Discharge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Interleaved honest-mode MOLE-only Credential spend binding

This module adds an additive interleaved honest-mode game `interleavedSpendSignGame` alongside
`spendSignGame ... .honest` (preserving `SpendSignMode`, `spendSignGame`, and all existing theorems
in `CredentialSpendBind.Game` and `CredentialSpendBind.Discharge` untouched).

In `spendSignGame ... .honest`, disabling `refund` and `finalize` makes `spendSign` terminal per
slot: calling `spendSign i` leaves slot `i` in `.pending` permanently. Here, `rawIssue` remains
disabled (proven necessary by `rawIssue_shadows_spend_nf_eq_one`), while `spendSign`, `submit`,
honest-output `refund`, and `finalize` interleave arbitrarily across continuing Client chains:

* `spendSign i` allocates a fresh creation identifier `id'` for the change commitment `com'`,
  records `(ctx, pres)` in `honestSpends`, and moves slot `i` to `.pending id' ctx ps`.
* `refund sh r` signs a replacement update for an accepted `submit` handle `sh` whenever its
  `(ctx, pres)` matches an unmodified honest `spendSign` output (blocking attacker-chosen `com'`
  shadowing while allowing full continuation of honest `spendSign` chains).
* `finalize i u` runs `S.finalizeUpdate` on a `.pending id' ctx ps` slot (for any update `u`,
  honest or adversary-supplied), transitioning slot `i` back to `.live id' ctx cred'` and recording
  the new `TrackedNote` under `id'`.

## Main results

* **Single-use (`S5`), conservation (`S4`), and unforgeability (`H2`):**
  `interleavedSpendSignGame_inv`, `moleOnly_act_interleaved_S5` (`Pr = 0`),
  `moleOnly_act_interleaved_S4`, `moleOnly_act_interleaved_H2`.
* **Abstract request binding:** `actBindInterleavedAdv`, `actBindComInterleavedAdv`,
  `actBindPresInterleavedAdv`, `moleOnly_act_interleaved_reqBind`,
  `moleOnly_act_interleaved_reqBind_com`, `moleOnly_act_interleaved_reqBind_pres`.
* **VOLE-ACT primitive discharge:** `actBindInterleavedAdv_voleAct_le`,
  `actBindComInterleavedAdv_voleAct_le`, `actBindComInterleavedAdv_voleAct_le_hiding` (all under
  fresh-statement weak `crsSimExtractAdv`), `actBindPresInterleavedAdv_voleAct_le`,
  `actBindPresInterleavedAdv_voleAct_le_hiding` (under explicit strong `strongCrsSimExtractAdv`),
  and end-to-end `moleOnly_act_interleaved_reqBind_com_voleAct` and
  `moleOnly_act_interleaved_reqBind_pres_voleAct`.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open MoleSpec.Credential
open scoped NNReal ENNReal

/-! ### Interleaved honest-mode state and oracle game -/

/-- Local state of one honest Client slot in `interleavedSpendSignGame`. -/
inductive InterleavedSlot (T : ActTypes) where
  /-- No active Credential (failed issuance/spend or rejected finalization). -/
  | empty
  /-- Holding a live Credential with unique creation identifier `id` in context `ctx`. -/
  | live (id : ℕ) (ctx : T.Ctx) (cred : T.Cred)
  /-- Waiting for `finalize` after `spendSign`, tagged with the change commitment's `id'`. -/
  | pending (id' : ℕ) (ctx : T.Ctx) (ps : T.PresState)

/-- Challenger state of `interleavedSpendSignGame`. -/
structure InterleavedState (T : ActTypes) (SCtx Origin D : Type) where
  /-- Moderator's public key. -/
  pk : T.PK
  /-- Moderator's secret key. -/
  sk : T.SK
  /-- Moderator's quota and nullifier ledger. -/
  ledger : Ledger T
  /-- Mapping from `submit`-returned handles to indices in `ledger.pending`. -/
  subHandles : List ℕ
  /-- Honest Client slots, in order of `issue`. -/
  clients : List (InterleavedSlot T)
  /-- Every Credential ever held by an honest Client, newest first. -/
  notes : List (TrackedNote T)
  /-- Monotonic counter of honest commitment-creation identifiers. -/
  nextId : ℕ
  /-- Creation identifiers of Credentials leaked via `corruptClient`. -/
  revealed : Finset ℕ
  /-- All honest spend-signed requests emitted by `spendSign` or `present`, newest first. -/
  signed : List (SignedSpend T SCtx Origin D)
  /-- All spend-signed requests accepted by `present` or `submit`, newest first. -/
  accepted : List (AcceptedSpend T SCtx Origin D)
  /-- Unmodified `(ctx, pres)` outputs emitted by honest `spendSign`, newest first. -/
  honestSpends : List (T.Ctx × T.Pres)

/-- Initial `InterleavedState` for a fresh Moderator key pair. -/
def InterleavedState.empty {T : ActTypes} {SCtx Origin D : Type} (pk : T.PK) (sk : T.SK) :
    InterleavedState T SCtx Origin D :=
  ⟨pk, sk, Ledger.empty, [], [], [], 0, ∅, [], [], []⟩

/-- Project `InterleavedState` onto `SpendSignState` (preserving all transcript/ledger fields so
existing predicates `UnrevealedHonestNf`, `SpendChanged*`, and `FieldTransplanted` apply directly).
-/
def InterleavedState.toSignState {T : ActTypes} {SCtx Origin D : Type}
    (st : InterleavedState T SCtx Origin D) : SpendSignState T SCtx Origin D :=
  ⟨st.pk, st.sk, st.ledger, st.subHandles, [], st.notes, st.nextId, st.revealed,
    st.signed, st.accepted⟩

/-- Total spend value across `st.accepted` in credential context `ctx`. -/
def InterleavedState.acceptedSpendSum {T : ActTypes} {SCtx Origin D : Type} [DecidableEq T.Ctx]
    (st : InterleavedState T SCtx Origin D) (ctx : T.Ctx) : ℕ :=
  (st.accepted.map fun a => if a.ctx = ctx then a.s else 0).sum

section InterleavedGame

variable {w : ℕ} {T : ActTypes} {SCtx Origin D : Type}
  [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Pres]
  [DecidableEq Origin] [DecidableEq D]

/-- Interleaved honest-mode oracle handler reusing `SpendSignQuery`. Disables `rawIssue`, while
allowing arbitrary interleaving of `issue`, `spendSign`, `present`, `submit`, honest-output
`refund`, `finalize`, and adaptive `corruptClient` on `.live` slots. -/
def interleavedSpendSignOracle (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) :
    (q : SpendSignQuery w T SCtx Origin D) →
      StateT (InterleavedState T SCtx Origin D) ProbComp q.Reply
  | .issue ctx c => fun st => do
    let id := st.nextId
    let st := { st with nextId := id + 1 }
    let (ist, ireq) ← S.issueReq pp st.pk ctx c
    match ← S.issue pp st.sk ctx c ireq with
    | none => pure (none, st)
    | some resp =>
      let st := { st with ledger := st.ledger.grant ctx c.val }
      match S.finalizeIssue pp st.pk ctx c ist resp with
      | none => pure (some (ireq, resp), { st with clients := st.clients ++ [.empty] })
      | some cred =>
        pure (some (ireq, resp), { st with
          clients := st.clients ++ [.live id ctx cred]
          notes := ⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ :: st.notes })
  | .rawIssue .. => fun st => pure (none, st)
  | .spendSign i sctx req params s => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if s ≤ (S.balance cred).val then do
          let id' := st.nextId
          let st := { st with nextId := id' + 1 }
          let chal := B.spendDigest sctx sb
          match ← S.present pp st.pk ctx chal cred s with
          | none => pure (none, { st with clients := st.clients.set i .empty })
          | some (ps, pres) =>
            pure (some pres, { st with
              clients := st.clients.set i (.pending id' ctx ps)
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed
              honestSpends := (ctx, pres) :: st.honestSpends })
        else pure (none, st)
      | _ => pure (none, st)
  | .present i sctx req params s r => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if ((S.balance cred).update s r).isSome then do
          let id' := st.nextId
          let st := { st with clients := st.clients.set i .empty, nextId := id' + 1 }
          let chal := B.spendDigest sctx sb
          match ← S.present pp st.pk ctx chal cred s with
          | none => pure (none, st)
          | some (ps, pres) =>
            let st := { st with
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed }
            match S.verify pp st.sk ctx chal pres with
            | none => pure (some (pres, none), st)
            | some (nf, s') =>
              if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then do
                let h := st.ledger.pending.length
                let st := { st with
                  ledger := st.ledger.accept ctx nf s pres
                  accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, false⟩ :: st.accepted }
                match ← S.update pp st.sk ctx pres r with
                | none => pure (some (pres, none), st)
                | some u =>
                  let st := { st with ledger := st.ledger.refund h ctx r }
                  match S.finalizeUpdate pp st.pk ctx ps u with
                  | none => pure (some (pres, some u), st)
                  | some cred' =>
                    pure (some (pres, some u), { st with
                      clients := st.clients.set i (.live id' ctx cred')
                      notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes })
              else pure (some (pres, none), st)
        else pure (none, st)
      | _ => pure (none, st)
  | .submit ctx sctx req params s pres => fun st =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      let chal := B.spendDigest sctx sb
      match S.verify pp st.sk ctx chal pres with
      | none => pure (none, st)
      | some (nf, s') =>
        if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then
          let h := st.ledger.pending.length
          let sh := st.subHandles.length
          pure (some (nf, sh), { st with
            ledger := st.ledger.accept ctx nf s pres
            subHandles := st.subHandles ++ [h]
            accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, true⟩ :: st.accepted })
        else pure (none, st)
  | .refund sh r => fun st =>
    match st.subHandles[sh]? with
    | none => pure (none, st)
    | some h =>
      match st.ledger.pending[h]? with
      | some (some (ctx, pres)) =>
        if (ctx, pres) ∈ st.honestSpends then do
          match ← S.update pp st.sk ctx pres r with
          | none => pure (none, st)
          | some u => pure (some u, { st with ledger := st.ledger.refund h ctx r })
        else pure (none, st)
      | _ => pure (none, st)
  | .finalize i u => fun st =>
    match st.clients[i]? with
    | some (.pending id' ctx ps) =>
      match S.finalizeUpdate pp st.pk ctx ps u with
      | none => pure (false, { st with clients := st.clients.set i .empty })
      | some cred' =>
        pure (true, { st with
          clients := st.clients.set i (.live id' ctx cred')
          notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes })
    | _ => pure (false, st)
  | .corruptClient i => fun st =>
    match st.clients[i]? with
    | some (.live id _ cred) =>
      pure (some cred, { st with revealed := insert id st.revealed })
    | _ => pure (none, st)

/-- **Interleaved honest-mode Credential spend-signing game** at one Moderator for fixed `pp`. -/
def interleavedSpendSignGame {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (finish : Out → InterleavedState T SCtx Origin D → Bool) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (InterleavedState T SCtx Origin D) T.PK Out where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, InterleavedState.empty pk sk)
  oracle := interleavedSpendSignOracle S B pol pp
  finish := finish

/-- Run `interleavedSpendSignGame` after sampling honest public parameters from `S.setup`. -/
def interleavedSpendSignExperiment {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (finish : Out → InterleavedState T SCtx Origin D → Bool)
    (A : SpendSignAdversary w T SCtx Origin D Out) : Experiment :=
  S.setup >>= fun pp => (interleavedSpendSignGame S B pol pp finish).run (A pp)

/-! ### State invariant and `S5`, `S4`, `H2` in the interleaved game -/

/-- Structural invariant of `InterleavedState` holding on every run of `interleavedSpendSignGame`.
-/
structure InterleavedInv (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) (st : InterleavedState T SCtx Origin D) : Prop where
  /-- The Moderator's ledger is well formed (no duplicate `(ctx, nf)` in `seen`). -/
  ledger_wf : st.ledger.WellFormed
  /-- `ledger.seen` equals the exact `(ctx, nf)` list of accepted requests. -/
  seen_eq : st.ledger.seen = st.accepted.map fun a => (a.ctx, a.nf)
  /-- `ledger.spent ctx` equals the sum of `a.s` over all accepted requests in `ctx`. -/
  spent_eq : ∀ ctx, st.ledger.spent ctx = st.acceptedSpendSum ctx
  /-- Every `submit` handle points to a valid index of `ledger.pending`. -/
  subHandles_lt : ∀ h ∈ st.subHandles, h < st.ledger.pending.length
  /-- Every recorded honest `SignedSpend` passed `pol.checkReq`. -/
  signed_ok : ∀ e ∈ st.signed, pol.checkReq B.bodyHash e.req e.params = some e.sb
  /-- Every recorded `AcceptedSpend` passed `pol.checkReq` and `S.verify`. -/
  accepted_ok : ∀ a ∈ st.accepted,
    pol.checkReq B.bodyHash a.req a.params = some a.sb ∧
      S.verify pp st.sk a.ctx (B.spendDigest a.sctx a.sb) a.pres = some (a.nf, a.s)

omit [DecidableEq T.Nf] [DecidableEq T.Pres] [DecidableEq Origin] [DecidableEq D] in
private theorem ispent_eq_accept (st : InterleavedState T SCtx Origin D)
    (hspent : ∀ c, st.ledger.spent c = st.acceptedSpendSum c)
    (a : AcceptedSpend T SCtx Origin D) (c : T.Ctx) :
    (st.ledger.accept a.ctx a.nf a.s a.pres).spent c =
      ({ st with accepted := a :: st.accepted } : InterleavedState T SCtx Origin D).acceptedSpendSum
        c := by
  simp only [Ledger.accept, InterleavedState.acceptedSpendSum, List.map_cons, List.sum_cons]
  by_cases hc : c = a.ctx
  · subst hc; rw [Function.update_self, hspent, ite_eq_left rfl, Nat.add_comm]; rfl
  · rw [Function.update_of_ne hc, hspent, ite_eq_right (Ne.symm hc), Nat.zero_add]; rfl

private theorem interleavedInv_step_present (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s r : ℕ)
    {st : InterleavedState T SCtx Origin D} (h : InterleavedInv S B pol pp st) :
    ∀ z ∈ (ProbComp.eval
      (interleavedSpendSignOracle S B pol pp (.present i sctx req params s r) st)).support,
      InterleavedInv S B pol pp z.2 := by
  intro z hz
  simp only [interleavedSpendSignOracle] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; exact h
  | some sb =>
    simp only [hchk] at hz
    split at hz
    next id ctx cred _ =>
      split_ifs at hz with hupd
      · supp_cases hz with ⟨op, -, hz⟩
        cases op with
        | none =>
          supp_cases hz
          exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok⟩
        | some psp =>
          obtain ⟨ps, pres⟩ := psp
          have hsig' : ∀ e ∈ (⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ ::
              st.signed), pol.checkReq B.bodyHash e.req e.params = some e.sb := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hchk
            · exact h.signed_ok e he
          dsimp only at hz
          cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
          | none =>
            simp only [hv] at hz; supp_cases hz
            exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, hsig', h.accepted_ok⟩
          | some ns =>
            obtain ⟨nf, s'⟩ := ns
            simp only [hv] at hz
            split_ifs at hz with hc
            · obtain ⟨rfl, hfresh⟩ := hc
              let a : AcceptedSpend T SCtx Origin D :=
                ⟨ctx, nf, s', sctx, req, params, sb, pres, false⟩
              have hwf' : (st.ledger.accept ctx nf s' pres).WellFormed :=
                ⟨List.nodup_cons.mpr ⟨hfresh, h.ledger_wf.nodup_seen⟩, by
                  simp [Ledger.accept, h.ledger_wf.length_seen]⟩
              have hseen' : (st.ledger.accept ctx nf s' pres).seen =
                  (a :: st.accepted).map fun x => (x.ctx, x.nf) :=
                congrArg (List.cons (ctx, nf)) h.seen_eq
              have hsp' := ispent_eq_accept st h.spent_eq a
              have hsh' : ∀ k ∈ st.subHandles,
                  k < (st.ledger.accept ctx nf s' pres).pending.length := fun k hk => by
                simpa [Ledger.accept] using Nat.lt_succ_of_lt (h.subHandles_lt k hk)
              have hacc' : ∀ x ∈ a :: st.accepted,
                  pol.checkReq B.bodyHash x.req x.params = some x.sb ∧
                    S.verify pp st.sk x.ctx (B.spendDigest x.sctx x.sb) x.pres =
                      some (x.nf, x.s) := by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨hchk, hv⟩
                · exact h.accepted_ok x hx
              supp_cases hz with ⟨ou, -, hz⟩
              cases ou with
              | none => supp_cases hz; exact ⟨hwf', hseen', hsp', hsh', hsig', hacc'⟩
              | some u =>
                have hwf'' : ((st.ledger.accept ctx nf s' pres).refund
                    st.ledger.pending.length ctx r).WellFormed :=
                  ⟨hwf'.nodup_seen, by simp [Ledger.refund, hwf'.length_seen]⟩
                have hsh'' : ∀ k ∈ st.subHandles,
                    k < ((st.ledger.accept ctx nf s' pres).refund
                      st.ledger.pending.length ctx r).pending.length := fun k hk => by
                  simpa [Ledger.refund] using hsh' k hk
                dsimp only at hz
                cases hfu : S.finalizeUpdate pp st.pk ctx ps u with
                | none =>
                  simp only [hfu] at hz; supp_cases hz
                  exact ⟨hwf'', hseen', hsp', hsh'', hsig', hacc'⟩
                | some cred' =>
                  simp only [hfu] at hz; supp_cases hz
                  exact ⟨hwf'', hseen', hsp', hsh'', hsig', hacc'⟩
            · supp_cases hz
              exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, hsig', h.accepted_ok⟩
      · supp_cases hz; exact h
    next => supp_cases hz; exact h

/-- Every oracle query of `interleavedSpendSignOracle` preserves `InterleavedInv`. -/
theorem interleavedInv_step (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) (q : SpendSignQuery w T SCtx Origin D)
    {st : InterleavedState T SCtx Origin D} (h : InterleavedInv S B pol pp st) :
    ∀ z ∈ (ProbComp.eval (interleavedSpendSignOracle S B pol pp q st)).support,
      InterleavedInv S B pol pp z.2 := by
  cases q with
  | issue ctx c =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    supp_cases hz with ⟨ir, -, o, -, hz⟩
    cases o with
    | none =>
      supp_cases hz
      exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok⟩
    | some resp =>
      dsimp only at hz
      cases hfi : S.finalizeIssue pp st.pk ctx c ir.1 resp <;>
        (simp only [hfi] at hz; supp_cases hz;
         exact ⟨⟨h.ledger_wf.nodup_seen, h.ledger_wf.length_seen⟩, h.seen_eq, h.spent_eq,
           h.subHandles_lt, h.signed_ok, h.accepted_ok⟩)
  | rawIssue => intro z hz; simp only [interleavedSpendSignOracle] at hz; supp_cases hz; exact h
  | spendSign i sctx req params s =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      split at hz
      next id ctx cred _ =>
        split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩
          cases op with
          | none =>
            supp_cases hz
            exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, h.signed_ok, h.accepted_ok⟩
          | some psp =>
            supp_cases hz
            refine ⟨h.ledger_wf, h.seen_eq, h.spent_eq, h.subHandles_lt, fun e he => ?_,
              h.accepted_ok⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact hchk
            · exact h.signed_ok e he
        · supp_cases hz; exact h
      next => supp_cases hz; exact h
  | present i sctx req params s r =>
    exact interleavedInv_step_present S B pol pp i sctx req params s r h
  | submit ctx sctx req params s pres =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
      | none => simp only [hv] at hz; supp_cases hz; exact h
      | some ns =>
        obtain ⟨nf, s'⟩ := ns; simp only [hv] at hz
        split_ifs at hz with hc
        · obtain ⟨rfl, hfresh⟩ := hc; supp_cases hz
          let a : AcceptedSpend T SCtx Origin D := ⟨ctx, nf, s', sctx, req, params, sb, pres, true⟩
          refine ⟨⟨List.nodup_cons.mpr ⟨hfresh, h.ledger_wf.nodup_seen⟩,
              by simp [Ledger.accept, h.ledger_wf.length_seen]⟩,
            congrArg (List.cons (ctx, nf)) h.seen_eq, ispent_eq_accept st h.spent_eq a,
            fun k hk => ?_, h.signed_ok, fun x hx => ?_⟩
          · rcases List.mem_append.mp hk with hk | hk
            · simpa [Ledger.accept] using Nat.lt_succ_of_lt (h.subHandles_lt k hk)
            · simp only [List.mem_singleton] at hk; subst hk; simp [Ledger.accept]
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hchk, hv⟩
            · exact h.accepted_ok x hx
        · supp_cases hz; exact h
  | refund sh r =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    cases hsh : st.subHandles[sh]? with
    | none => simp only [hsh] at hz; supp_cases hz; exact h
    | some idx =>
      simp only [hsh] at hz
      cases hp : st.ledger.pending[idx]? with
      | none => simp only [hp] at hz; supp_cases hz; exact h
      | some opt =>
        cases opt with
        | none => simp only [hp] at hz; supp_cases hz; exact h
        | some cp =>
          simp only [hp] at hz
          split_ifs at hz
          · supp_cases hz with ⟨ou, -, hz⟩
            cases ou with
            | none => supp_cases hz; exact h
            | some _ =>
              supp_cases hz
              exact ⟨⟨h.ledger_wf.nodup_seen, by simp [Ledger.refund, h.ledger_wf.length_seen]⟩,
                h.seen_eq, h.spent_eq,
                fun k hk => by simpa [Ledger.refund] using h.subHandles_lt k hk,
                h.signed_ok, h.accepted_ok⟩
          · supp_cases hz; exact h
  | finalize i u =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    split at hz
    next =>
      split at hz <;> (supp_cases hz; exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq,
        h.subHandles_lt, h.signed_ok, h.accepted_ok⟩)
    next => supp_cases hz; exact h
  | corruptClient i =>
    intro z hz; simp only [interleavedSpendSignOracle] at hz
    split at hz <;> (supp_cases hz; exact ⟨h.ledger_wf, h.seen_eq, h.spent_eq,
      h.subHandles_lt, h.signed_ok, h.accepted_ok⟩)

/-- Every final state in the support of `interleavedSpendSignGame` satisfies `InterleavedInv`. -/
theorem interleavedSpendSignGame_inv {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (finish : Out → InterleavedState T SCtx Origin D → Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) Out) :
    ∀ z ∈ ((interleavedSpendSignGame S B pol pp finish).law A).support,
      InterleavedInv S B pol pp z.2 :=
  OracleGame.forall_mem_support_law _ (InterleavedInv S B pol pp)
    (fun ps hps => by
      simp only [interleavedSpendSignGame, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, rfl⟩ := hps
      exact ⟨Ledger.wellFormed_empty, rfl, fun _ => rfl, by simp [InterleavedState.empty],
        by simp [InterleavedState.empty], by simp [InterleavedState.empty]⟩)
    (fun q _ h z hz => by
      simp only [OracleGame.oracleLaw, interleavedSpendSignGame] at hz
      exact interleavedInv_step S B pol pp q h z hz) A

/-- **Single-use (`S5`, interleaved honest mode):** duplicate `(ctx, nf)` acceptance has
probability `0` under arbitrary interleaving of `spendSign`, `submit`, `refund`, and `finalize`. -/
theorem moleOnly_act_interleaved_S5 {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        !decide (st.accepted.map fun a => (a.ctx, a.nf)).Nodup) A] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [interleavedSpendSignExperiment, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨pp, -, hb⟩ := hb
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have hinv := interleavedSpendSignGame_inv S B pol pp _ (A pp) z hz
  have hnd : (z.2.accepted.map fun a => (a.ctx, a.nf)).Nodup :=
    hinv.seen_eq ▸ hinv.ledger_wf.nodup_seen
  simp [interleavedSpendSignGame, hnd]

/-! ### Quota conservation (`S4`) and unissued-context unforgeability (`H2`) -/

/-- Local state of the reduction from `interleavedSpendSignGame` to `Credential.ModQuery`. -/
structure InterleavedConsState (T : ActTypes) (SCtx Origin D : Type) where
  pk : T.PK
  subHandles : List ℕ
  clients : List (InterleavedSlot T)
  notes : List (TrackedNote T)
  nextId : ℕ
  revealed : Finset ℕ
  signed : List (SignedSpend T SCtx Origin D)
  accepted : List (AcceptedSpend T SCtx Origin D)
  honestSpends : List (T.Ctx × T.Pres)
  pendingCopy : List (Option (T.Ctx × T.Pres))

/-- Stateful reduction from `interleavedSpendSignGame` to `Credential.ModQuery` (at most `2`
`ModQuery` calls per adversary query). -/
def interleavedConsRed {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (pp : T.PP) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D))
      (ModQuery.Reply (w := w) (T := T))
      (InterleavedConsState T SCtx Origin D) T.PK T.PK Out Out where
  init pk := pure (pk, ⟨pk, [], [], [], 0, ∅, [], [], [], []⟩)
  handler
    | .issue ctx c => fun ρ => do
      let id := ρ.nextId
      let ρ := { ρ with nextId := id + 1 }
      let (ist, ireq) ← ProbOracleComp.sample (S.issueReq pp ρ.pk ctx c)
      match ← ProbOracleComp.query (ModQuery.issue ctx c ireq) with
      | none => pure (none, ρ)
      | some resp =>
        match S.finalizeIssue pp ρ.pk ctx c ist resp with
        | none => pure (some (ireq, resp), { ρ with clients := ρ.clients ++ [.empty] })
        | some cred =>
          pure (some (ireq, resp), { ρ with
            clients := ρ.clients ++ [.live id ctx cred]
            notes := ⟨id, ctx, S.nullifier cred, (S.balance cred).val⟩ :: ρ.notes })
    | .rawIssue .. => fun ρ => pure (none, ρ)
    | .spendSign i sctx req params s => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        match ρ.clients[i]? with
        | some (.live id ctx cred) =>
          if s ≤ (S.balance cred).val then do
            let id' := ρ.nextId
            let ρ := { ρ with nextId := id' + 1 }
            match ← ProbOracleComp.sample
                (S.present pp ρ.pk ctx (B.spendDigest sctx sb) cred s) with
            | none => pure (none, { ρ with clients := ρ.clients.set i .empty })
            | some (ps, pres) =>
              pure (some pres, { ρ with
                clients := ρ.clients.set i (.pending id' ctx ps)
                signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: ρ.signed
                honestSpends := (ctx, pres) :: ρ.honestSpends })
          else pure (none, ρ)
        | _ => pure (none, ρ)
    | .present i sctx req params s r => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb =>
        match ρ.clients[i]? with
        | some (.live id ctx cred) =>
          if ((S.balance cred).update s r).isSome then do
            let id' := ρ.nextId
            let ρ := { ρ with clients := ρ.clients.set i .empty, nextId := id' + 1 }
            let chal := B.spendDigest sctx sb
            match ← ProbOracleComp.sample (S.present pp ρ.pk ctx chal cred s) with
            | none => pure (none, ρ)
            | some (ps, pres) =>
              let ρ := { ρ with
                signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: ρ.signed }
              match ← ProbOracleComp.query (ModQuery.spend (w := w) ctx chal s pres) with
              | none => pure (some (pres, none), ρ)
              | some (nf, h) =>
                let ρ := { ρ with
                  accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, false⟩ :: ρ.accepted
                  pendingCopy := ρ.pendingCopy ++ [some (ctx, pres)] }
                match ← ProbOracleComp.query (ModQuery.refund (w := w) (T := T) h r) with
                | none => pure (some (pres, none), ρ)
                | some u =>
                  let ρ := { ρ with pendingCopy := ρ.pendingCopy.set h none }
                  match S.finalizeUpdate pp ρ.pk ctx ps u with
                  | none => pure (some (pres, some u), ρ)
                  | some cred' =>
                    pure (some (pres, some u), { ρ with
                      clients := ρ.clients.set i (.live id' ctx cred')
                      notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: ρ.notes })
          else pure (none, ρ)
        | _ => pure (none, ρ)
    | .submit ctx sctx req params s pres => fun ρ =>
      match pol.checkReq B.bodyHash req params with
      | none => pure (none, ρ)
      | some sb => do
        match ← ProbOracleComp.query
            (ModQuery.spend (w := w) ctx (B.spendDigest sctx sb) s pres) with
        | none => pure (none, ρ)
        | some (nf, h) =>
          let sh := ρ.subHandles.length
          pure (some (nf, sh), { ρ with
            subHandles := ρ.subHandles ++ [h]
            accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, true⟩ :: ρ.accepted
            pendingCopy := ρ.pendingCopy ++ [some (ctx, pres)] })
    | .refund sh r => fun ρ =>
      match ρ.subHandles[sh]? with
      | none => pure (none, ρ)
      | some h =>
        match ρ.pendingCopy[h]? with
        | some (some (ctx, pres)) =>
          if (ctx, pres) ∈ ρ.honestSpends then do
            match ← ProbOracleComp.query (ModQuery.refund (w := w) (T := T) h r) with
            | none => pure (none, ρ)
            | some u => pure (some u, { ρ with pendingCopy := ρ.pendingCopy.set h none })
          else pure (none, ρ)
        | _ => pure (none, ρ)
    | .finalize i u => fun ρ =>
      match ρ.clients[i]? with
      | some (.pending id' ctx ps) =>
        match S.finalizeUpdate pp ρ.pk ctx ps u with
        | none => pure (false, { ρ with clients := ρ.clients.set i .empty })
        | some cred' =>
          pure (true, { ρ with
            clients := ρ.clients.set i (.live id' ctx cred')
            notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: ρ.notes })
      | _ => pure (false, ρ)
    | .corruptClient i => fun ρ =>
      match ρ.clients[i]? with
      | some (.live id _ cred) =>
        pure (some cred, { ρ with revealed := insert id ρ.revealed })
      | _ => pure (none, ρ)
  out o _ := o

/-- Induced `ConsAdversary` for `interleavedSpendSignGame`. -/
def interleavedConsAdv (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (A : SpendSignAdversary w T SCtx Origin D T.Ctx) :
    ConsAdversary w T :=
  fun pp => (interleavedConsRed S B pol pp).adv (A pp)

omit [DecidableEq T.Nf] in
/-- `interleavedConsAdv` makes at most `2 * q` Moderator queries when `A` makes at most `q`. -/
theorem isQueryBounded_interleavedConsAdv (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w T SCtx Origin D T.Ctx} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (interleavedConsAdv S B pol A pp pk).IsQueryBounded (2 * q) :=
  (interleavedConsRed S B pol pp).isQueryBounded_adv (k := 2) (fun qry ρ => by
    cases qry with
    | issue ctx c =>
      refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.isCostBounded_query_bind (n := 0) fun o => by
          cases o with
          | none => exact .pure _ 0
          | some _ => dsimp only; split <;> exact .pure _ 0).mono (by omega)
    | rawIssue => exact .pure _ 2
    | spendSign =>
      simp only [interleavedConsRed]
      split
      · exact .pure _ 2
      · split
        · split
          · exact ProbOracleComp.isCostBounded_sample_bind fun o => by cases o <;> exact .pure _ 2
          · exact .pure _ 2
        · exact .pure _ 2
    | present =>
      simp only [interleavedConsRed]
      split
      · exact .pure _ 2
      · split
        · split
          · refine ProbOracleComp.isCostBounded_sample_bind fun o => ?_
            cases o with
            | none => exact .pure _ 2
            | some _ =>
              refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun o' => ?_
              cases o' with
              | none => exact .pure _ 1
              | some _ =>
                refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun ou => ?_
                cases ou with
                | none => exact .pure _ 0
                | some _ => dsimp only; split <;> exact .pure _ 0
          · exact .pure _ 2
        · exact .pure _ 2
    | submit =>
      simp only [interleavedConsRed]
      split
      · exact .pure _ 2
      · exact (ProbOracleComp.isCostBounded_query_bind (n := 0) fun o => by
          cases o <;> exact .pure _ 0).mono (by omega)
    | refund =>
      simp only [interleavedConsRed]
      split
      · exact .pure _ 2
      · split
        · split
          · exact (ProbOracleComp.isCostBounded_query_bind (n := 0) fun o => by
              cases o <;> exact .pure _ 0).mono (by omega)
          · exact .pure _ 2
        · exact .pure _ 2
    | finalize =>
      simp only [interleavedConsRed]
      split
      · split <;> exact .pure _ 2
      · exact .pure _ 2
    | corruptClient =>
      simp only [interleavedConsRed]; split <;> exact .pure _ 2) (hA pp) pk

private def iconsRep (st : InterleavedState T SCtx Origin D) :
    InterleavedConsState T SCtx Origin D × ModState T :=
  (⟨st.pk, st.subHandles, st.clients, st.notes, st.nextId, st.revealed, st.signed, st.accepted,
    st.honestSpends, st.ledger.pending⟩, ⟨st.sk, st.ledger⟩)

private theorem law_map_iconsRep (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin) (pp : T.PP)
    (fin₁ : T.Ctx → InterleavedState T SCtx Origin D → Bool)
    (fin₂ : T.Ctx → ModState T → Bool)
    (A : T.PK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := T) (SCtx := SCtx) (Origin := Origin) (D := D)) T.Ctx) :
    ((interleavedSpendSignGame S B pol pp fin₁).law A).map (Prod.map id iconsRep) =
      ((interleavedConsRed S B pol pp).game ((consGame S pp).withFinish fin₂)).law A := by
  have hred : ∀ q st,
      ((interleavedConsRed (Out := T.Ctx) S B pol pp).game ((consGame S pp).withFinish fin₂)).oracle
        q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((interleavedConsRed (Out := T.Ctx) S B pol pp).handler q st.1).runState
          (modOracle S pp)).run st.2 := fun _ _ => rfl
  have hmod : ∀ q s, (modOracle S pp q).run s = modOracle S pp q s := fun _ _ => rfl
  refine OracleGame.law_map_of_represent _ _ iconsRep ?_ ?_ A
  · simp [interleavedSpendSignGame, Reduction.game, interleavedConsRed, consGame,
      OracleGame.withFinish, InterleavedState.empty,
      PMF.map_comp]
    rfl
  · intro q st
    simp only [OracleGame.oracleLaw, interleavedSpendSignGame, hred]
    cases q with
    | issue ctx c =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
        StateT.run_lift, hmod, iconsRep]
      simp only [modOracle, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨ist, ireq⟩ => congrArg _ (funext fun o => ?_))
      cases o with
      | none => simp [PMF.pure_map, iconsRep]
      | some resp =>
        dsimp only
        cases hfi : S.finalizeIssue pp st.pk ctx c ist resp <;>
          simp [hfi, PMF.pure_map, iconsRep, Ledger.grant]
    | rawIssue => simp [interleavedSpendSignOracle, interleavedConsRed, PMF.pure_map, iconsRep]
    | spendSign i sctx req params s =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, iconsRep]
      | some sb =>
        dsimp only
        cases st.clients[i]? with
        | none => simp [PMF.pure_map, iconsRep]
        | some sl =>
          cases sl with
          | empty => simp [PMF.pure_map, iconsRep]
          | pending _ _ _ => simp [PMF.pure_map, iconsRep]
          | live id ctx cred =>
            dsimp only
            by_cases hs : s ≤ (S.balance cred).val
            · simp only [ite_eq_left hs, ProbOracleComp.runState_bind,
                ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift,
                bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun o => ?_)
              cases o <;> simp [PMF.pure_map, iconsRep]
            · simp [ite_eq_right hs, PMF.pure_map, iconsRep]
    | present i sctx req params s r =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, iconsRep]
      | some sb =>
        dsimp only
        cases st.clients[i]? with
        | none => simp [PMF.pure_map, iconsRep]
        | some sl =>
          cases sl with
          | empty => simp [PMF.pure_map, iconsRep]
          | pending _ _ _ => simp [PMF.pure_map, iconsRep]
          | live id ctx cred =>
            dsimp only
            by_cases hu : ((S.balance cred).update s r).isSome = true
            · simp only [ite_eq_left hu, ProbOracleComp.runState_bind,
                ProbOracleComp.runState_sample, StateT.run_bind,
                StateT.run_lift]
              simp only [bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
                PMF.map_bind]
              refine congrArg _ (funext fun op => ?_)
              cases op with
              | none => simp [PMF.pure_map, iconsRep]
              | some psp =>
                simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
                  StateT.run_bind, hmod]
                simp only [modOracle, map_bind, ProbComp.eval_bind]
                cases hv : S.verify pp st.sk ctx (B.spendDigest sctx sb) psp.2 with
                | none => simp [PMF.pure_map, iconsRep]
                | some ns =>
                  dsimp only
                  by_cases hc : ns.2 = s ∧ (ctx, ns.1) ∉ st.ledger.seen
                  · have hpend :
                        (st.ledger.accept ctx ns.1 s psp.2).pending[st.ledger.pending.length]? =
                          some (some (ctx, psp.2)) := by simp [Ledger.accept]
                    simp only [ite_eq_left hc, ProbComp.eval_pure, PMF.pure_bind,
                      ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
                      StateT.run_bind, hmod]
                    simp only [modOracle, hpend, bind_assoc, map_bind, ProbComp.eval_bind,
                      PMF.map_bind]
                    refine congrArg _ (funext fun ou => ?_)
                    cases ou with
                    | none => simp [PMF.pure_map, iconsRep, Ledger.accept]
                    | some u =>
                      dsimp only
                      cases hfu : S.finalizeUpdate pp st.pk ctx psp.1 u <;>
                        simp [hfu, PMF.pure_map, iconsRep, Ledger.accept, Ledger.refund]
                  · simp [ite_eq_right hc, PMF.pure_map, iconsRep]
            · simp [ite_eq_right hu, PMF.pure_map, iconsRep]
    | submit ctx sctx req params s pres =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, iconsRep]
      | some sb =>
        simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          hmod]
        simp only [modOracle, map_bind, ProbComp.eval_bind]
        cases S.verify pp st.sk ctx (B.spendDigest sctx sb) pres with
        | none => simp [PMF.pure_map, iconsRep]
        | some ns =>
          dsimp only
          by_cases hc : ns.2 = s ∧ (ctx, ns.1) ∉ st.ledger.seen
          · simp [ite_eq_left hc, PMF.pure_map, iconsRep, Ledger.accept]
          · simp [ite_eq_right hc, PMF.pure_map, iconsRep]
    | refund sh r =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases st.subHandles[sh]? with
      | none => simp [PMF.pure_map, iconsRep]
      | some h =>
        dsimp only
        cases hp : st.ledger.pending[h]? with
        | none => simp [PMF.pure_map, iconsRep]
        | some opt =>
          cases opt with
          | none => simp [PMF.pure_map, iconsRep]
          | some cp =>
            dsimp only
            by_cases hm : cp ∈ st.honestSpends
            · simp only [ite_eq_left hm, ProbOracleComp.runState_bind,
                ProbOracleComp.runState_query, StateT.run_bind, hmod]
              simp only [modOracle, hp, bind_assoc, map_bind, ProbComp.eval_bind,
                PMF.map_bind]
              refine congrArg _ (funext fun ou => ?_)
              cases ou <;> simp [PMF.pure_map, iconsRep, Ledger.refund]
            · simp [ite_eq_right hm, PMF.pure_map, iconsRep]
    | finalize i u =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases st.clients[i]? with
      | none => simp [PMF.pure_map, iconsRep]
      | some sl =>
        cases sl with
        | empty | live _ _ _ => simp [PMF.pure_map, iconsRep]
        | pending id' ctx ps =>
          dsimp only
          cases S.finalizeUpdate pp st.pk ctx ps u <;> simp [PMF.pure_map, iconsRep]
    | corruptClient i =>
      simp only [interleavedSpendSignOracle, interleavedConsRed, iconsRep]
      cases st.clients[i]? with
      | none => simp [PMF.pure_map, iconsRep]
      | some sl => cases sl <;> simp [PMF.pure_map, iconsRep]

/-- **Quota conservation (`S4`, interleaved honest mode):** accepted spend value in context `ctx`
cannot exceed `granted + refunded`, up to `actConservationAdv` of `interleavedConsAdv`. -/
theorem moleOnly_act_interleaved_S4 (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (A : SpendSignAdversary w T SCtx Origin D T.Ctx) :
    Pr[interleavedSpendSignExperiment S B pol (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      actConservationAdv S (interleavedConsAdv S B pol A) := by
  refine le_of_eq ?_
  have heval : ProbComp.eval (interleavedSpendSignExperiment S B pol (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A) =
      ProbComp.eval (consExperiment S (interleavedConsAdv S B pol A)) := by
    refine eval_bind_congr_of_support S.setup fun pp _ => ?_
    rw [interleavedConsAdv, ← Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
    have hlaw := law_map_iconsRep S B pol pp
      (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx))
      (consGame S pp).finish (A pp)
    rw [OracleGame.withFinish_finish] at hlaw
    rw [← hlaw, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, st⟩ hz => ?_
    have hsp := (interleavedSpendSignGame_inv S B pol pp _ (A pp) (ctx, st) hz).spent_eq ctx
    dsimp only at hsp
    simp only [Function.comp_apply, Prod.map_apply, id_eq, interleavedSpendSignGame,
      Reduction.game, interleavedConsRed, consGame, iconsRep, Ledger.Conserved, hsp]
  rw [actConservationAdv, heval]

/-- **Unissued-context unforgeability (`H2`, interleaved honest mode):** accepting any spend in an
unissued context `ctx` is bounded by `actForgeAdv` of `interleavedConsAdv`. -/
theorem moleOnly_act_interleaved_H2 (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (A : SpendSignAdversary w T SCtx Origin D T.Ctx) :
    Pr[interleavedSpendSignExperiment S B pol (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A] ≤
      actForgeAdv S (interleavedConsAdv S B pol A) := by
  refine le_of_eq ?_
  have heval : ProbComp.eval (interleavedSpendSignExperiment S B pol (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A) =
      ProbComp.eval (forgeExperiment S (interleavedConsAdv S B pol A)) := by
    refine eval_bind_congr_of_support S.setup fun pp _ => ?_
    rw [interleavedConsAdv, ← Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
    have hlaw := law_map_iconsRep S B pol pp
      (fun ctx st => decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx))
      (forgeGame S pp).finish (A pp)
    change _ = ((interleavedConsRed S B pol pp).game (forgeGame S pp)).law (A pp) at hlaw
    rw [← hlaw, PMF.map_comp]
    rfl
  rw [actForgeAdv, heval]

/-! ### Abstract request-binding advantages and reductions in the interleaved game -/

/-- Interleaved honest-mode `(chal, s)` spend-binding advantage. -/
noncomputable def actBindInterleavedAdv [DecidableEq T.Chal] {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[interleavedSpendSignExperiment S B pol
    (fun _ st => decide (SpendChanged B st.toSignState)) A]

/-- Interleaved honest-mode `(chal, s, presCom pres)` spend-binding advantage. -/
noncomputable def actBindComInterleavedAdv {Com : Type} [DecidableEq Com] [DecidableEq T.Chal]
    {Out : Type} (S : ActScheme w T) (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[interleavedSpendSignExperiment S B pol
    (fun _ st => decide (SpendChangedCom presCom B st.toSignState)) A]

/-- Interleaved honest-mode full-presentation (`e.pres ≠ a.pres`) spend-binding advantage. -/
noncomputable def actBindPresInterleavedAdv [DecidableEq T.Chal] {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) : ℝ :=
  Pr[interleavedSpendSignExperiment S B pol
    (fun _ st => decide (SpendChangedPres B st.toSignState)) A]

/-- Collision finder for `B.pairDigest` extracted from an interleaved run. -/
def interleavedDigestCollFinder [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (A : SpendSignAdversary w T SCtx Origin D Out) :
    ProbComp ((SCtx × SignatureBase Origin D) × (SCtx × SignatureBase Origin D)) :=
  S.setup >>= fun pp =>
    (interleavedSpendSignGame S B pol pp (fun _ _ => false)).exec (A pp) >>= fun z =>
      pure (findSpendDigestColl B z.2.toSignState)

/-- Collision finder for `B.bodyHash` extracted from an interleaved run. -/
def interleavedBodyCollFinder {Out : Type} (S : ActScheme w T)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    ProbComp (OctetString × OctetString) :=
  S.setup >>= fun pp =>
    (interleavedSpendSignGame S B pol pp (fun _ _ => false)).exec (A pp) >>= fun z =>
      pure (findSpendBodyColl B z.2.toSignState)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Pres] in
private theorem ifindSpendDigestColl_wins [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    (B : SpendReqBinding SCtx Origin D T.Chal) {st : SpendSignState T SCtx Origin D}
    {e : SignedSpend T SCtx Origin D} {a : AcceptedSpend T SCtx Origin D}
    (he : e ∈ st.signed) (ha : a ∈ st.accepted)
    (hne : (e.sctx, e.sb) ≠ (a.sctx, a.sb))
    (heq : B.spendDigest e.sctx e.sb = B.spendDigest a.sctx a.sb) :
    let p := findSpendDigestColl B st
    p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2 := by
  dsimp only [findSpendDigestColl]
  cases hf : (st.signed.product st.accepted).find? fun ea =>
      decide ((ea.1.sctx, ea.1.sb) ≠ (ea.2.sctx, ea.2.sb) ∧
        B.spendDigest ea.1.sctx ea.1.sb = B.spendDigest ea.2.sctx ea.2.sb) with
  | none =>
    have h := List.find?_eq_none.mp hf (e, a) (List.mem_product.mpr ⟨he, ha⟩)
    simp [hne, heq] at h
  | some ea =>
    have h := List.find?_some hf
    exact of_decide_eq_true h

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Pres] [DecidableEq Origin] in
private theorem ifindSpendBodyColl_wins (B : SpendReqBinding SCtx Origin D T.Chal)
    {st : SpendSignState T SCtx Origin D}
    {e : SignedSpend T SCtx Origin D} {a : AcceptedSpend T SCtx Origin D}
    (he : e ∈ st.signed) (ha : a ∈ st.accepted)
    (hne : e.req.body ≠ a.req.body) (heq : B.bodyHash e.req.body = B.bodyHash a.req.body) :
    let p := findSpendBodyColl B st
    p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2 := by
  dsimp only [findSpendBodyColl]
  cases hf : (st.signed.product st.accepted).find? fun ea =>
      decide (ea.1.req.body ≠ ea.2.req.body ∧
        B.bodyHash ea.1.req.body = B.bodyHash ea.2.req.body) with
  | none =>
    have h := List.find?_eq_none.mp hf (e, a) (List.mem_product.mpr ⟨he, ha⟩)
    simp [hne, heq] at h
  | some ea =>
    have h := List.find?_some hf
    exact of_decide_eq_true h

/-- **Interleaved honest-mode request + `sctx` + `sb` + `s` + `presCom` binding.** Under
`pol.requireFullCoverage`, altering `req`, `sctx`, `sb`, `s`, or `presCom pres` is bounded by
`actBindComInterleavedAdv` plus two `digestCollAdv` terms. -/
theorem moleOnly_act_interleaved_reqBind_com {Com : Type} [DecidableEq Com] [DecidableEq SCtx]
    [DecidableEq T.Chal] [Inhabited SCtx] {Out : Type} (S : ActScheme w T) (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal) (pol : VerifyPolicy Origin)
    (hfc : pol.requireFullCoverage = true) (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        decide (FieldTransplanted st.toSignState fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            presCom e.pres ≠ presCom a.pres))) A] ≤
      actBindComInterleavedAdv S presCom B pol A +
        (digestCollAdv B.pairDigest (interleavedDigestCollFinder S B pol A) : ℝ) +
        (digestCollAdv B.bodyHash (interleavedBodyCollFinder S B pol A) : ℝ) := by
  let G (pp : T.PP) := interleavedSpendSignGame S B pol pp (fun (_ : Out) _ => false)
  let g₀ : Out → InterleavedState T SCtx Origin D → Bool := fun _ st =>
    decide (SpendChangedCom presCom B st.toSignState)
  let g₁ : Out → InterleavedState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendDigestColl B st.toSignState
    decide (p.1 ≠ p.2 ∧ B.pairDigest p.1 = B.pairDigest p.2)
  let g₂ : Out → InterleavedState T SCtx Origin D → Bool := fun _ st =>
    let p := findSpendBodyColl B st.toSignState
    decide (p.1 ≠ p.2 ∧ B.bodyHash p.1 = B.bodyHash p.2)
  have hthree := pr_bind_le_three S.setup
    (X := fun pp => ((G pp).withFinish fun _ st =>
      decide (FieldTransplanted st.toSignState fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          presCom e.pres ≠ presCom a.pres))).run (A pp))
    (Y₀ := fun pp => ((G pp).withFinish g₀).run (A pp))
    (Y₁ := fun pp => ((G pp).withFinish g₁).run (A pp))
    (Y₂ := fun pp => ((G pp).withFinish g₂).run (A pp))
    fun pp => eval_run_true_le_three (G pp) _ g₀ g₁ g₂ (A pp) fun z hz hw => by
      have hinv := interleavedSpendSignGame_inv S B pol pp _ (A pp) z hz
      obtain ⟨a, ha, hu, hall⟩ := of_decide_eq_true hw
      by_cases hch : SpendChangedComAt presCom B z.2.toSignState a
      · exact .inl (decide_eq_true ⟨a, ha, hch⟩)
      · simp only [SpendChangedComAt, hu, true_and, not_forall, not_or, not_not] at hch
        obtain ⟨e, he, hctx, hnf, hdeq, hseq, hceq⟩ := hch
        by_cases hp : (e.sctx, e.sb) = (a.sctx, a.sb)
        · obtain ⟨hsc, hsb⟩ := Prod.mk.inj hp
          rcases eq_or_body_coll_of_sigBase_eq
              (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.signed_ok e he)).2
              (hsb ▸ (VerifyPolicy.checkReq_eq_some_iff.mp (hinv.accepted_ok a ha).1).2)
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.signed_ok e he))
              (VerifyPolicy.fullyCovered_of_checkReq hfc (hinv.accepted_ok a ha).1) with
              hreq | hcol
          · rcases of_decide_eq_true (hall e he hctx hnf) with h | h | h | h | h
            · exact absurd hreq h
            · exact absurd hsc h
            · exact absurd hsb h
            · exact absurd hseq h
            · exact absurd hceq h
          · exact .inr (.inr (decide_eq_true (ifindSpendBodyColl_wins B he ha hcol.1 hcol.2)))
        · exact .inr (.inl (decide_eq_true (ifindSpendDigestColl_wins B he ha hp hdeq)))
  have hc₁ : (S.setup >>= fun pp => ((G pp).withFinish g₁).run (A pp)) =
      collExperiment B.pairDigest (interleavedDigestCollFinder S B pol A) := by
    simp only [collExperiment, interleavedDigestCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  have hc₂ : (S.setup >>= fun pp => ((G pp).withFinish g₂).run (A pp)) =
      collExperiment B.bodyHash (interleavedBodyCollFinder S B pol A) := by
    simp only [collExperiment, interleavedBodyCollFinder, ← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => OracleGame.run_eq_exec _ _
  rw [hc₁, hc₂] at hthree
  exact hthree

/-- **Interleaved honest-mode full-presentation (`e.pres ≠ a.pres`) request binding.** Under
`pol.requireFullCoverage`, altering `req`, `sctx`, `sb`, `s`, or any part of `pres` is bounded by
`actBindPresInterleavedAdv` plus two `digestCollAdv` terms. -/
theorem moleOnly_act_interleaved_reqBind_pres [DecidableEq SCtx] [DecidableEq T.Chal]
    [Inhabited SCtx] {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        decide (FieldTransplanted st.toSignState fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            e.pres ≠ a.pres))) A] ≤
      actBindPresInterleavedAdv S B pol A +
        (digestCollAdv B.pairDigest (interleavedDigestCollFinder S B pol A) : ℝ) +
        (digestCollAdv B.bodyHash (interleavedBodyCollFinder S B pol A) : ℝ) := by
  have h := moleOnly_act_interleaved_reqBind_com S id B pol hfc A
  have h1 : (fun (_ : Out) (st : InterleavedState T SCtx Origin D) =>
      decide (FieldTransplanted st.toSignState fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          id e.pres ≠ id a.pres))) =
    (fun (_ : Out) (st : InterleavedState T SCtx Origin D) =>
      decide (FieldTransplanted st.toSignState fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          e.pres ≠ a.pres))) := rfl
  have h2 : actBindComInterleavedAdv S id B pol A = actBindPresInterleavedAdv S B pol A := by
    rfl
  rw [h1, h2] at h
  exact h

/-- **Interleaved honest-mode request + `sctx` + `sb` + `s` binding.** Specialization of
`moleOnly_act_interleaved_reqBind_com` with trivial commitment projection `fun _ => ()`. -/
theorem moleOnly_act_interleaved_reqBind [DecidableEq SCtx] [DecidableEq T.Chal] [Inhabited SCtx]
    {Out : Type} (S : ActScheme w T) (B : SpendReqBinding SCtx Origin D T.Chal)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    (A : SpendSignAdversary w T SCtx Origin D Out) :
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        decide (FieldTransplanted st.toSignState fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindInterleavedAdv S B pol A +
        (digestCollAdv B.pairDigest (interleavedDigestCollFinder S B pol A) : ℝ) +
        (digestCollAdv B.bodyHash (interleavedBodyCollFinder S B pol A) : ℝ) := by
  have h := moleOnly_act_interleaved_reqBind_com S (fun _ : T.Pres => ()) B pol hfc A
  have h1 : (fun (_ : Out) (st : InterleavedState T SCtx Origin D) =>
      decide (FieldTransplanted st.toSignState fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
          (() : Unit) ≠ ()))) =
    (fun (_ : Out) (st : InterleavedState T SCtx Origin D) =>
      decide (FieldTransplanted st.toSignState fun e a =>
        decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) := by
    funext _ st
    refine decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun e => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => by simp)
  have h2 : actBindComInterleavedAdv S (fun _ : T.Pres => ()) B pol A =
      actBindInterleavedAdv S B pol A := by
    unfold actBindComInterleavedAdv actBindInterleavedAdv
    refine congrArg (fun f => Pr[interleavedSpendSignExperiment S B pol f A]) ?_
    funext _ st
    refine decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun e => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => by simp)
  rw [h1, h2] at h
  exact h

end InterleavedGame


/-! ### Private utility helpers for the VOLE-ACT interleaved discharge -/

private theorem isimulateState_isQueryBounded_once {Q Q' ρ α : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (h : (q : Q) → StateT ρ (ProbOracleComp spec') (spec q))
    (done : ρ → Prop) [DecidablePred done]
    (hstep : ∀ (q : Q) (r : ρ) {β : Type} (k : spec q × ρ → ProbOracleComp spec' β),
      (∀ x, (k x).IsQueryBounded (if done x.2 then 0 else 1)) →
      (h q r >>= k).IsQueryBounded (if done r then 0 else 1))
    (p : ProbOracleComp spec α) (r : ρ) :
    ((ProbOracleComp.simulateState h p).run r).IsQueryBounded (if done r then 0 else 1) := by
  induction p using ProbOracleComp.induction generalizing r with
  | pure a =>
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure]
    exact .pure _ _
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact ProbOracleComp.isCostBounded_sample_bind fun i => ih i r
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
      StateT.run_bind]
    exact hstep q r _ fun x => ih x.1 x.2

private theorem ipr_bind_le_four {α : Type} (setup : ProbComp α)
    {X Y₀ Y₁ Y₂ Y₃ : α → Experiment}
    (h : ∀ a, ProbComp.eval (X a) true ≤
      ProbComp.eval (Y₀ a) true + ProbComp.eval (Y₁ a) true +
        ProbComp.eval (Y₂ a) true + ProbComp.eval (Y₃ a) true) :
    Pr[setup >>= X] ≤
      Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] + Pr[setup >>= Y₃] := by
  let Y : Fin 4 → α → Experiment := fun | 0 => Y₀ | 1 => Y₁ | 2 => Y₂ | 3 => Y₃
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 4))
    (eval_bind_true_le_sum Finset.univ setup (X := X) (Y := Y) fun a _ => by
      simpa only [Fin.sum_univ_four, Y] using h a)
  simpa only [Fin.sum_univ_four, Y] using hsum

private theorem ipr_le_adv_add (e₀ e₁ : Experiment) :
    Pr[e₀] ≤ (Adv[e₀, e₁] : ℝ) + Pr[e₁] := by
  rw [Experiment.coe_advantage]
  linarith [le_abs_self (Pr[e₀] - Pr[e₁])]

private theorem irun_simulateState_eq {Q Q' ρ α : Type} {spec : Q → Type} {spec' : Q' → Type}
    (h : (q : Q) → StateT ρ (ProbOracleComp spec') (spec q))
    (impl : (q : Q') → ProbComp (spec' q))
    (O : (q : Q) → StateT ρ ProbComp (spec q))
    (hO : ∀ q r, (h q r).run impl = O q r)
    (p : ProbOracleComp spec α) (r : ρ) :
    ((ProbOracleComp.simulateState h p).run r).run impl = (p.runState O).run r := by
  rw [ProbOracleComp.run_simulateState]
  congr 2
  funext q s
  exact hO q s

/-! ### Step 1: Zero-knowledge hop for `interleavedSpendSignGame` -/

section InterleavedZkHop

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq V.Chal] [DecidableEq V.Pi] [DecidableEq Origin] [DecidableEq D]

/-- `voleAct` with `present` using `P.nizk.simProve` instead of `P.nizk.prove`. -/
private noncomputable def interleavedVoleActSim (w : ℕ) (P : VoleActPrims w V) (td : V.Trap) :
    ActScheme w (voleActTypes V) :=
  { (voleAct w .full P).toActScheme with
    present := fun pp pk ctx chal cred s =>
      if h : spendOk w .full P pp.1 pk ctx cred s then
        ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
          let c' := P.com.com pp.1 (comMsg .full nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o'
          P.nizk.simProve pp.2 td (spendStmt pp.1 pk ctx chal cred s c') >>= fun π =>
            pure (some (⟨nf', cred.t + cred.x - s, o', c', (cred.nf, s, c', π)⟩,
              (cred.nf, s, c', π)))
      else pure none }

/-- Stateful ZK-hop handler for `interleavedSpendSignGame`, forwarding `spendSign` and `present`
proofs to the `TrueStatement` proving oracle. -/
noncomputable def interleavedZkHandler (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) :
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (InterleavedState (voleActTypes V) SCtx Origin D)
        (ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi)) q.Reply
  | .spendSign i sctx req params s => fun st =>
    let S := (voleAct w .full P).toActScheme
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if s ≤ (S.balance cred).val then do
          let id' := st.nextId
          let st := { st with nextId := id' + 1 }
          match ← zkPresent w P ck st.pk ctx (B.spendDigest sctx sb) cred s with
          | none => pure (none, { st with clients := st.clients.set i .empty })
          | some (ps, pres) =>
            pure (some pres, { st with
              clients := st.clients.set i (.pending id' ctx ps)
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed
              honestSpends := (ctx, pres) :: st.honestSpends })
        else pure (none, st)
      | _ => pure (none, st)
  | .present i sctx req params s r => fun st =>
    let S := (voleAct w .full P).toActScheme
    let pp := (ck, crs)
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if ((S.balance cred).update s r).isSome then do
          let id' := st.nextId
          let st := { st with clients := st.clients.set i .empty, nextId := id' + 1 }
          let chal := B.spendDigest sctx sb
          match ← zkPresent w P ck st.pk ctx chal cred s with
          | none => pure (none, st)
          | some (ps, pres) =>
            let st := { st with
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed }
            match S.verify pp st.sk ctx chal pres with
            | none => pure (some (pres, none), st)
            | some (nf, s') =>
              if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then do
                let h := st.ledger.pending.length
                let st := { st with
                  ledger := st.ledger.accept ctx nf s pres
                  accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, false⟩ :: st.accepted }
                match ← ProbOracleComp.sample (S.update pp st.sk ctx pres r) with
                | none => pure (some (pres, none), st)
                | some u =>
                  let st := { st with ledger := st.ledger.refund h ctx r }
                  match S.finalizeUpdate pp st.pk ctx ps u with
                  | none => pure (some (pres, some u), st)
                  | some cred' =>
                    pure (some (pres, some u), { st with
                      clients := st.clients.set i (.live id' ctx cred')
                      notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes })
              else pure (some (pres, none), st)
        else pure (none, st)
      | _ => pure (none, st)
  | q => fun st =>
    ProbOracleComp.sample
      (interleavedSpendSignOracle (voleAct w .full P).toActScheme B pol (ck, crs) q st)

/-- Generic zero-knowledge reduction for `interleavedSpendSignGame`. -/
noncomputable def interleavedZkReductionWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : InterleavedState (voleActTypes V) SCtx Origin D → Bool)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  fun crs => do
    let ck ← ProbOracleComp.sample P.com.keyGen
    let ks ← ProbOracleComp.sample ((voleAct w .full P).keyGen (ck, crs))
    let z ← (ProbOracleComp.simulateState (interleavedZkHandler w P B pol ck crs)
      (A (ck, crs) ks.1)).run (InterleavedState.empty ks.1 ks.2)
    pure (fin z.2)

/-- **Zero-knowledge reduction for `actBindInterleavedAdv_voleAct_le`.** Makes at most `q` queries;
does not invoke `E`, `td`, or `etd`. -/
noncomputable def interleavedBindZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  interleavedZkReductionWith w P B pol (fun st => spendChangedBool B st.toSignState) A

/-- **Zero-knowledge reduction for `actBindComInterleavedAdv_voleAct_le`.** Makes at most `q`
queries; does not invoke `E`, `td`, or `etd`. -/
noncomputable def interleavedBindComZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  interleavedZkReductionWith w P B pol (fun st => spendChangedComBool B st.toSignState) A

/-- **Zero-knowledge reduction for `actBindPresInterleavedAdv_voleAct_le`.** Makes at most `q`
queries; does not invoke `E`, `td`, or `etd`. -/
noncomputable def interleavedBindPresZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  interleavedZkReductionWith w P B pol (fun st => spendChangedPresBool B st.toSignState) A

omit [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
    [DecidableEq V.Chal] [DecidableEq V.Pi] in
private theorem iisQueryBounded_zkPresent (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (pk : V.SPK)
    (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    (zkPresent w P ck pk ctx chal cred s).IsQueryBounded 1 := by
  unfold zkPresent
  split_ifs
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
  · exact .pure _ 1

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_interleavedZkReductionWith {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : InterleavedState (voleActTypes V) SCtx Origin D → Bool)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (interleavedZkReductionWith w P B pol fin A crs).IsQueryBounded q := by
  unfold interleavedZkReductionWith
  refine ProbOracleComp.isCostBounded_sample_bind fun ck =>
    ProbOracleComp.isCostBounded_sample_bind fun ks => ?_
  have hh : ∀ qry st, (interleavedZkHandler w P B pol ck crs qry st).IsQueryBounded 1 := by
    intro qry st
    cases qry with
    | spendSign =>
      simp only [interleavedZkHandler]
      split
      · exact .pure _ 1
      · split
        · split
          · refine OracleComp.IsCostBounded.mono ?_ (le_of_eq (Nat.add_zero 1))
            exact (iisQueryBounded_zkPresent w P ck _ _ _ _ _).bind fun op => by
              cases op <;> exact .pure _ 0
          · exact .pure _ 1
        · exact .pure _ 1
    | present =>
      simp only [interleavedZkHandler]
      split
      · exact .pure _ 1
      · split
        · split
          · refine OracleComp.IsCostBounded.mono ?_ (le_of_eq (Nat.add_zero 1))
            refine (iisQueryBounded_zkPresent w P ck _ _ _ _ _).bind fun op => ?_
            cases op with
            | none => exact .pure _ 0
            | some _ =>
              dsimp only; split
              · exact .pure _ 0
              · split
                · refine ProbOracleComp.isCostBounded_sample_bind fun ou => ?_
                  cases ou with
                  | none => exact .pure _ 0
                  | some _ => dsimp only; split <;> exact .pure _ 0
                · exact .pure _ 0
          · exact .pure _ 1
        · exact .pure _ 1
    | _ => exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  have hs := ProbOracleComp.simulateState_isQueryBounded (interleavedZkHandler w P B pol ck crs) hh
    (hA (ck, crs) ks.1) (InterleavedState.empty ks.1 ks.2)
  rw [Nat.one_mul] at hs
  have hb := hs.bind fun z => OracleComp.IsCostBounded.pure (fin z.2) 0
  rwa [Nat.add_zero] at hb

/-- `interleavedBindZkReduction` makes at most `q` proving queries when `A` makes at most `q`. -/
theorem isQueryBounded_interleavedBindZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (interleavedBindZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_interleavedZkReductionWith w P B pol _ hA crs

/-- `interleavedBindComZkReduction` makes at most `q` proving queries when `A` makes at most `q`. -/
theorem isQueryBounded_interleavedBindComZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (interleavedBindComZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_interleavedZkReductionWith w P B pol _ hA crs

/-- `interleavedBindPresZkReduction` makes at most `q` proving queries when `A` makes at most `q`.
-/
theorem isQueryBounded_interleavedBindPresZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (interleavedBindPresZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_interleavedZkReductionWith w P B pol _ hA crs

omit [DecidableEq V.Chal] in
private theorem run_interleavedZkHandler (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (S' : ActScheme w (voleActTypes V))
    (impl : TrueStatement (spendRel w .full P) → ProbComp V.Pi)
    (hpres : ∀ pk ctx chal cred s,
      (zkPresent w P ck pk ctx chal cred s).run impl = S'.present (ck, crs) pk ctx chal cred s)
    (hother : S'.issueReq = (voleAct w .full P).issueReq ∧
      S'.issue = (voleAct w .full P).issue ∧
      S'.finalizeIssue = (voleAct w .full P).finalizeIssue ∧
      S'.verify = (voleAct w .full P).verify ∧
      S'.update = (voleAct w .full P).update ∧
      S'.finalizeUpdate = (voleAct w .full P).finalizeUpdate ∧
      S'.nullifier = (voleAct w .full P).nullifier ∧
      S'.balance = (voleAct w .full P).balance)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    (st : InterleavedState (voleActTypes V) SCtx Origin D) :
    (interleavedZkHandler w P B pol ck crs q st).run impl =
      interleavedSpendSignOracle S' B pol (ck, crs) q st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hother
  cases q with
  | spendSign i sctx req params s =>
    simp only [interleavedZkHandler, interleavedSpendSignOracle, h7, h8]
    cases pol.checkReq B.bodyHash req params with
    | none => rfl
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
      dsimp only
      split_ifs
      · simp only [ProbOracleComp.run_bind, hpres]
        refine bind_congr fun op => ?_
        cases op <;> rfl
      · rfl
  | present i sctx req params s r =>
    simp only [interleavedZkHandler, interleavedSpendSignOracle, h4, h5, h6, h7, h8]
    cases pol.checkReq B.bodyHash req params with
    | none => rfl
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
      dsimp only
      split_ifs
      · simp only [ProbOracleComp.run_bind, hpres]
        refine bind_congr fun op => ?_
        cases op with
        | none => rfl
        | some psp =>
          dsimp only
          cases (voleAct w .full P).verify (ck, crs) st.sk ctx (B.spendDigest sctx sb) psp.2 with
          | none => rfl
          | some ns =>
            dsimp only
            split_ifs
            · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample]
              refine bind_congr fun ou => ?_
              cases ou with
              | none => rfl
              | some u =>
                dsimp only
                cases (voleAct w .full P).finalizeUpdate (ck, crs) st.pk ctx psp.1 u <;> rfl
            · rfl
      · rfl
  | issue | rawIssue | submit | refund | finalize | corruptClient =>
    simp only [interleavedZkHandler, ProbOracleComp.run_sample, interleavedSpendSignOracle,
      h1, h2, h3, h4, h5, h6, h7, h8]

omit [DecidableEq V.Chal] in
private theorem interleaved_le_zk_add_sim {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : InterleavedState (voleActTypes V) SCtx Origin D → Bool)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Pr[interleavedSpendSignExperiment (voleAct w .full P).toActScheme B pol (fun _ st => fin st)
        A] ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedZkReductionWith w P B pol fin A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (interleavedSpendSignGame (interleavedVoleActSim w P ct.2) B pol (ck, ct.1)
            (fun _ st => fin st)).run (A (ck, ct.1))] := by
  let R := interleavedZkReductionWith w P B pol fin A
  have hreal : ProbComp.eval (interleavedSpendSignExperiment (voleAct w .full P).toActScheme B pol
        (fun _ st => fin st) A) =
      ProbComp.eval ((zkRealGame P.nizk (spendRel w .full P)).run R) := by
    rw [OracleGame.run_of_readOnly (zkRealGame P.nizk (spendRel w .full P))
      (fun crs q => P.nizk.prove crs q.val.1 q.val.2) (fun _ _ => bind_pure_comp _ _)]
    simp only [interleavedSpendSignExperiment, voleAct, zkRealGame, R, interleavedZkReductionWith,
      OracleGame.run, interleavedSpendSignGame, bind_assoc, pure_bind, bind_pure,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun crs => congrArg _ (funext fun ck =>
      congrArg _ (funext fun ks => ?_)))
    have hr := irun_simulateState_eq (interleavedZkHandler w P B pol ck crs)
      (fun q => P.nizk.prove crs q.val.1 q.val.2)
      (interleavedSpendSignOracle (voleAct w .full P).toActScheme B pol (ck, crs))
      (run_interleavedZkHandler w P B pol ck crs _ _
        (fun pk ctx chal cred s => by
          simp only [zkPresent, voleAct]
          split_ifs
          · simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query]
          · rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (A (ck, crs) ks.1) (InterleavedState.empty ks.1 (ks.1, ks.2))
    rw [hr]
    simp only [voleAct]
  have hsim : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (interleavedSpendSignGame (interleavedVoleActSim w P ct.2) B pol (ck, ct.1)
          (fun _ st => fin st)).run (A (ck, ct.1))) =
      ProbComp.eval ((zkSimGame P.nizk (spendRel w .full P)).run R) := by
    rw [OracleGame.run_of_readOnly (zkSimGame P.nizk (spendRel w .full P))
      (fun ct q => P.nizk.simProve ct.1 ct.2 q.val.1) (fun _ _ => bind_pure_comp _ _)]
    simp only [zkSimGame, R, interleavedZkReductionWith, OracleGame.run, interleavedSpendSignGame,
      interleavedVoleActSim, voleAct, bind_assoc, pure_bind, bind_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => congrArg _ (funext fun ck =>
      congrArg _ (funext fun ks => ?_)))
    have hr := irun_simulateState_eq (interleavedZkHandler w P B pol ck ct.1)
      (fun q => P.nizk.simProve ct.1 ct.2 q.val.1)
      (interleavedSpendSignOracle (interleavedVoleActSim w P ct.2) B pol (ck, ct.1))
      (run_interleavedZkHandler w P B pol ck ct.1 _ _
        (fun pk ctx chal cred s => by
          simp only [zkPresent, interleavedVoleActSim]
          split_ifs
          · simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query]
          · rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (A (ck, ct.1) ks.1) (InterleavedState.empty ks.1 (ks.1, ks.2))
    rw [hr]
    simp only [interleavedVoleActSim, voleAct]
  unfold zkAdv
  change Pr[interleavedSpendSignExperiment (voleAct w .full P).toActScheme B pol
      (fun _ st => fin st) A] ≤
    (Adv[(zkRealGame P.nizk (spendRel w .full P)).run R,
      (zkSimGame P.nizk (spendRel w .full P)).run R] : ℝ) + _
  rw [hreal, hsim]
  exact ipr_le_adv_add _ _

end InterleavedZkHop

/-! ### Step 2: Unified simulated interleaved honest-mode oracle (`ibindOracleM`) -/

/-- Record of an honest `spendSign` output carrying the creation identifier, committed change
message, and stored opening needed when a later `refund` signs its update tag. -/
structure IBindHonest (w : ℕ) (V : VoleActTypes) where
  /-- Creation identifier allocated for the change commitment `com'`. -/
  id : ℕ
  /-- Credential context. -/
  ctx : V.Ctx
  /-- Unmodified presentation returned by `spendSign`. -/
  pres : VPres V
  /-- Committed change message `(nf', ctx, t')`. -/
  msg : ComMsg w V
  /-- Stored opening (erased to `default` at the planted index in the hiding hop). -/
  opn : V.Opn

/-- Transcript state of the simulated interleaved honest-mode game (contains no `SSK`, `Trap`, or
`ExtTrap`, so every post-ZK reduction can hold it directly). -/
structure IBindState (w : ℕ) (V : VoleActTypes) (SCtx Origin D : Type) where
  /-- Moderator's public signature key. -/
  pk : V.SPK
  /-- Accepted `(ctx, nf)` pairs. -/
  seen : List (V.Ctx × V.Nf)
  /-- Pending refund handles (mirrors `ledger.pending`). -/
  pending : List (Option (V.Ctx × VPres V))
  /-- Mapping from `submit`-returned handles to indices in `pending`. -/
  subHandles : List ℕ
  /-- Honest Client slots (`.empty`, `.live`, or `.pending`). -/
  clients : List (InterleavedSlot (voleActTypes V))
  /-- All honest Credentials ever held, with creation identifiers. -/
  notes : List (TrackedNote (voleActTypes V))
  /-- Monotonic creation-identifier counter. -/
  nextId : ℕ
  /-- Identifiers of Credentials leaked via `corruptClient`. -/
  revealed : Finset ℕ
  /-- All honest spend-signed requests emitted. -/
  signed : List (SignedSpend (voleActTypes V) SCtx Origin D)
  /-- All accepted spend-signed requests. -/
  accepted : List (AcceptedSpend (voleActTypes V) SCtx Origin D)
  /-- Honest `spendSign` outputs with creation identifiers and change openings. -/
  honestSpends : List (IBindHonest w V)
  /-- All tags signed by the Moderator, newest first. -/
  certs : List (BindCert w V)
  /-- All statements passed to `simProve`, newest first. -/
  simLog : List (SpendStmt V)
  /-- Recorded `(msg, com)` at the planted creation index, if reached. -/
  planted : Option (ComMsg w V × V.Com)
  /-- Saved opening of the planted commitment (used only by `ibindOpenCollReductionWith`). -/
  plantedOpn : V.Opn

/-- Initial `IBindState` for public key `pk`. -/
def IBindState.empty {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type} [Inhabited V.Opn]
    (pk : V.SPK) : IBindState w V SCtx Origin D :=
  ⟨pk, [], [], [], [], [], 0, ∅, [], [], [], [], [], none, default⟩

/-- Update `planted` and `plantedOpn` when `plantId = some id`. -/
def IBindState.recordPlant {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (plantId : Option ℕ) (id : ℕ)
    (msg : ComMsg w V) (com : V.Com) (oSave : V.Opn) : IBindState w V SCtx Origin D :=
  if plantId = some id then { ρ with planted := some (msg, com), plantedOpn := oSave } else ρ

private theorem irecordPlant_nextId {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).nextId = ρ.nextId := by
  unfold IBindState.recordPlant; split_ifs <;> rfl

private theorem irecordPlant_certs {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).certs = ρ.certs := by
  unfold IBindState.recordPlant; split_ifs <;> rfl

private theorem irecordPlant_honestSpends {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).honestSpends = ρ.honestSpends := by
  unfold IBindState.recordPlant; split_ifs <;> rfl

private theorem irecordPlant_revealed {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).revealed = ρ.revealed := by
  unfold IBindState.recordPlant; split_ifs <;> rfl

private theorem irecordPlant_clients {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : IBindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).clients = ρ.clients := by
  unfold IBindState.recordPlant; split_ifs <;> rfl

private theorem ivcredBal_fold {V : VoleActTypes} (w : ℕ) (cred : VCred V) :
    (if h : cred.t + cred.x < 2 ^ w then (⟨cred.t + cred.x, h⟩ : Balance w)
      else ⟨0, Nat.two_pow_pos w⟩) = vcredBal w cred := rfl

private theorem ivcredBal_with_opn {V : VoleActTypes} (w : ℕ) (cred : VCred V) (o : V.Opn) :
    vcredBal w { cred with opn := o } = vcredBal w cred := rfl

private theorem icredOk_with_opn {V : VoleActTypes} [Inhabited V.Ctx] (w : ℕ)
    (P : VoleActPrims w V) (pk : V.SPK) (ctx : V.Ctx) (cred : VCred V) (o : V.Opn) (s : ℕ) :
    credOk w .full P pk ctx { cred with opn := o } s ↔ credOk w .full P pk ctx cred s := Iff.rfl

private theorem ispendStmt_with_opn {V : VoleActTypes} (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (o : V.Opn) (s : ℕ) (c' : V.Com) :
    spendStmt ck pk ctx chal { cred with opn := o } s c' =
      spendStmt ck pk ctx chal cred s c' := rfl

section IBindOracle

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn]
  [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Pi]
  [DecidableEq Origin] [DecidableEq D]

/-- Unified monadic simulated interleaved honest-mode oracle for `voleAct w .full P`.
Instantiating `ops` yields the simulated interleaved game and all five post-ZK reductions. -/
noncomputable def ibindOracleM {m : Type → Type} [Monad m] (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (kn : BindKnobs) (ops : BindOps w V m) :
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (IBindState w V SCtx Origin D) m q.Reply
  | .issue ctx c => fun ρ => do
    let id := ρ.nextId
    let ρ := { ρ with nextId := id + 1 }
    let nf ← ops.lift (ProbComp.uniform V.Nf)
    let msg : ComMsg w V := (nf, ctx, ⟨0, Nat.two_pow_pos w⟩)
    let (com, o, oSave) ← ops.commitAt id msg
    let ρ := ρ.recordPlant kn.plantId id msg com oSave
    let salt ← ops.lift (ProbComp.uniform V.Salt)
    let τ : TagMsg w V := (com, salt, true, ctx, c)
    let σ ← ops.sign τ
    let ρ := { ρ with certs := ⟨id, τ, msg, o⟩ :: ρ.certs }
    if P.sig.verify ρ.pk τ σ then
      let cred : VCred V := ⟨nf, 0, o, com, salt, true, c.val, σ⟩
      pure (some (com, (salt, σ)), { ρ with
        clients := ρ.clients ++ [.live id ctx cred]
        notes := ⟨id, ctx, nf, (vcredBal w cred).val⟩ :: ρ.notes })
    else
      pure (some (com, (salt, σ)), { ρ with clients := ρ.clients ++ [.empty] })
  | .rawIssue .. => fun ρ => pure (none, ρ)
  | .spendSign i sctx req params s => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      match ρ.clients[i]? with
      | some (.live id ctx cred) =>
        if s ≤ (vcredBal w cred).val then
          let id' := ρ.nextId
          let ρ := { ρ with nextId := id' + 1 }
          if hok : (kn.checkOpens = true → credOpens w .full P ck ctx cred) ∧
              credOk w .full P ρ.pk ctx cred s then do
            let nf' ← ops.lift (ProbComp.uniform V.Nf)
            let msg' : ComMsg w V := (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
            let (c', o', oSave) ← ops.commitAt id' msg'
            let ρ := ρ.recordPlant kn.plantId id' msg' c' oSave
            let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
            let π ← ops.simProve stmt
            let pres : VPres V := (cred.nf, s, c', π)
            let ps : VPresState V := ⟨nf', cred.t + cred.x - s, o', c', pres⟩
            pure (some pres, { ρ with
              clients := ρ.clients.set i (.pending id' ctx ps)
              simLog := stmt :: ρ.simLog
              signed := ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩ :: ρ.signed
              honestSpends := ⟨id', ctx, pres, msg', o'⟩ :: ρ.honestSpends })
          else pure (none, { ρ with clients := ρ.clients.set i .empty })
        else pure (none, ρ)
      | _ => pure (none, ρ)
  | .present i sctx req params s r => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      match ρ.clients[i]? with
      | some (.live id ctx cred) =>
        if ((vcredBal w cred).update s r).isSome then
          let id' := ρ.nextId
          let ρ := { ρ with clients := ρ.clients.set i .empty, nextId := id' + 1 }
          if hok : (kn.checkOpens = true → credOpens w .full P ck ctx cred) ∧
              credOk w .full P ρ.pk ctx cred s then do
            let nf' ← ops.lift (ProbComp.uniform V.Nf)
            let msg' : ComMsg w V := (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
            let (c', o', oSave) ← ops.commitAt id' msg'
            let ρ := ρ.recordPlant kn.plantId id' msg' c' oSave
            let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
            let π ← ops.simProve stmt
            let pres : VPres V := (cred.nf, s, c', π)
            let ρ := { ρ with
              simLog := stmt :: ρ.simLog
              signed := ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩ :: ρ.signed }
            if s < 2 ^ w ∧ P.nizk.verify crs stmt π = true then
              if (ctx, cred.nf) ∉ ρ.seen then
                let h := ρ.pending.length
                let ρ := { ρ with
                  seen := (ctx, cred.nf) :: ρ.seen
                  pending := ρ.pending ++ [some (ctx, pres)]
                  accepted := ⟨ctx, cred.nf, s, sctx, req, params, sb, pres, false⟩ :: ρ.accepted }
                if hr : r < 2 ^ w then do
                  let salt ← ops.lift (ProbComp.uniform V.Salt)
                  let τ : TagMsg w V := (c', salt, false, ctx, ⟨r, hr⟩)
                  let σ ← ops.sign τ
                  let ρ := { ρ with
                    pending := ρ.pending.set h none
                    certs := ⟨id', τ, msg', o'⟩ :: ρ.certs }
                  if cred.t + cred.x - s + r < 2 ^ w then
                    if P.sig.verify ρ.pk τ σ = true then
                      let cred' : VCred V :=
                        ⟨nf', cred.t + cred.x - s, o', c', salt, false, r, σ⟩
                      pure (some (pres, some (r, salt, σ)), { ρ with
                        clients := ρ.clients.set i (.live id' ctx cred')
                        notes := ⟨id', ctx, nf', (vcredBal w cred').val⟩ :: ρ.notes })
                    else pure (some (pres, some (r, salt, σ)), ρ)
                  else pure (some (pres, some (r, salt, σ)), ρ)
                else pure (some (pres, none), ρ)
              else pure (some (pres, none), ρ)
            else pure (some (pres, none), ρ)
          else pure (none, ρ)
        else pure (none, ρ)
      | _ => pure (none, ρ)
  | .submit ctx sctx req params s pres => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      if pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, ρ.pk, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true then
        if pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.seen then
          let h := ρ.pending.length
          let sh := ρ.subHandles.length
          pure (some (pres.1, sh), { ρ with
            seen := (ctx, pres.1) :: ρ.seen
            pending := ρ.pending ++ [some (ctx, pres)]
            subHandles := ρ.subHandles ++ [h]
            accepted := ⟨ctx, pres.1, s, sctx, req, params, sb, pres, true⟩ :: ρ.accepted })
        else pure (none, ρ)
      else pure (none, ρ)
  | .refund sh r => fun ρ =>
    match ρ.subHandles[sh]? with
    | none => pure (none, ρ)
    | some h =>
      match ρ.pending[h]? with
      | some (some (ctx, pres)) =>
        match ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => pure (none, ρ)
        | some hp =>
          if hr : r < 2 ^ w then do
            let salt ← ops.lift (ProbComp.uniform V.Salt)
            let τ : TagMsg w V := (pres.2.2.1, salt, false, ctx, ⟨r, hr⟩)
            let σ ← ops.sign τ
            pure (some (r, salt, σ), { ρ with
              pending := ρ.pending.set h none
              certs := ⟨hp.id, τ, hp.msg, hp.opn⟩ :: ρ.certs })
          else pure (none, ρ)
      | _ => pure (none, ρ)
  | .finalize i u => fun ρ =>
    match ρ.clients[i]? with
    | some (.pending id' ctx ps) =>
      if h : ps.t' + u.1 < 2 ^ w then
        if P.sig.verify ρ.pk
            (ps.com', u.2.1, false, ctx, ⟨u.1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩)
            u.2.2 = true then
          let cred' : VCred V := ⟨ps.nf', ps.t', ps.opn', ps.com', u.2.1, false, u.1, u.2.2⟩
          pure (true, { ρ with
            clients := ρ.clients.set i (.live id' ctx cred')
            notes := ⟨id', ctx, ps.nf', (vcredBal w cred').val⟩ :: ρ.notes })
        else pure (false, { ρ with clients := ρ.clients.set i .empty })
      else pure (false, { ρ with clients := ρ.clients.set i .empty })
    | _ => pure (false, ρ)
  | .corruptClient i => fun ρ =>
    match ρ.clients[i]? with
    | some (.live id _ cred) =>
      let out := if kn.maskId = some id then { cred with opn := default } else cred
      pure (some out, { ρ with revealed := insert id ρ.revealed })
    | _ => pure (none, ρ)

/-- Simulated interleaved honest-mode `OracleGame` for fixed `(ck, crs, td, keys)` and knobs. -/
noncomputable def simIBindGame {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (kn : BindKnobs) (forgetPlant : Bool) (altMsg : Option (ComMsg w V → ComMsg w V))
    (finish : Out → IBindState w V SCtx Origin D → Bool) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (IBindState w V SCtx Origin D) V.SPK Out where
  init := pure (keys.1, IBindState.empty keys.1)
  oracle :=
    ibindOracleM w P B pol ck crs kn (simOps P ck crs td keys.2 kn.plantId forgetPlant altMsg)
  finish := finish

/-- Quotient view shared by `InterleavedState` and `IBindState`. -/
private structure ISimView (V : VoleActTypes) (SCtx Origin D : Type) where
  pk : V.SPK
  seen : List (V.Ctx × V.Nf)
  pending : List (Option (V.Ctx × VPres V))
  subHandles : List ℕ
  clients : List (InterleavedSlot (voleActTypes V))
  notes : List (TrackedNote (voleActTypes V))
  nextId : ℕ
  revealed : Finset ℕ
  signed : List (SignedSpend (voleActTypes V) SCtx Origin D)
  accepted : List (AcceptedSpend (voleActTypes V) SCtx Origin D)
  honestSpends : List (V.Ctx × VPres V)

private def isimViewOfInterleaved (st : InterleavedState (voleActTypes V) SCtx Origin D) :
    ISimView V SCtx Origin D :=
  ⟨st.pk, st.ledger.seen, st.ledger.pending, st.subHandles, st.clients, st.notes, st.nextId,
    st.revealed, st.signed, st.accepted, st.honestSpends⟩

private def isimViewOfBind {w : ℕ} (ρ : IBindState w V SCtx Origin D) :
    ISimView V SCtx Origin D :=
  ⟨ρ.pk, ρ.seen, ρ.pending, ρ.subHandles, ρ.clients, ρ.notes, ρ.nextId, ρ.revealed, ρ.signed,
    ρ.accepted, ρ.honestSpends.map fun hp => (hp.ctx, hp.pres)⟩

private def isimViewToBind {w : ℕ} (v : ISimView V SCtx Origin D) :
    IBindState w V SCtx Origin D :=
  ⟨v.pk, v.seen, v.pending, v.subHandles, v.clients, v.notes, v.nextId, v.revealed, v.signed,
    v.accepted, v.honestSpends.map fun cp => ⟨0, cp.1, cp.2, dummyMsg w V, default⟩, [], [], none,
    default⟩

private noncomputable def isimViewGame {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (ISimView V SCtx Origin D) V.SPK Out where
  init := pure (keys.1, ⟨keys.1, [], [], [], [], [], 0, ∅, [], [], []⟩)
  oracle q := fun v =>
    Prod.map id isimViewOfBind <$>
      ibindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td keys.2 none false none) q (isimViewToBind v)
  finish _ _ := false

omit [Inhabited V.Ctx] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    [Inhabited V.Opn] in
private theorem find_honestSpends_isSome_iff {w : ℕ} (hs : List (IBindHonest w V))
    (ctx : V.Ctx) (pres : VPres V) :
    (hs.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)).isSome ↔
      (ctx, pres) ∈ hs.map fun hp => (hp.ctx, hp.pres) := by
  simp only [List.find?_isSome, decide_eq_true_eq, List.mem_map, Prod.mk.injEq]

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Pi] in
private theorem hs_id {w : ℕ} :
    (fun hp : IBindHonest w V => (hp.ctx, hp.pres)) ∘
      (fun cp : V.Ctx × VPres V =>
        (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)) = id := rfl

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Pi] in
private theorem hs_id3 {w : ℕ} :
    (fun hp : IBindHonest w V => (hp.ctx, hp.pres)) ∘
      (fun cp : V.Ctx × VPres V =>
        (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)) ∘
      (fun hp : IBindHonest w V => (hp.ctx, hp.pres)) =
      (fun hp : IBindHonest w V => (hp.ctx, hp.pres)) := rfl

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Pi] in
private theorem map_honestSpends_idem {w : ℕ} (hs : List (V.Ctx × VPres V)) :
    (hs.map fun cp => (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).map
        (fun hp => (hp.ctx, hp.pres)) = hs := by
  rw [List.map_map, hs_id, List.map_id]

private theorem map_isimViewOfBind_present (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK) (ρ : IBindState w V SCtx Origin D)
    (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s r : ℕ) :
    (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td ssk none false none) (.present i sctx req params s r) ρ)).map
        (Prod.map id isimViewOfBind) =
      (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td ssk none false none) (.present i sctx req params s r)
        (isimViewToBind (isimViewOfBind ρ)))).map (Prod.map id isimViewOfBind) := by
  simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind,
    isimViewOfBind, true_implies, reduceCtorEq, ↓reduceIte]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    swap
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    dsimp only
    by_cases hupd : ((vcredBal w cred).update s r).isSome = true
    · simp only [hupd, ↓reduceIte]
      by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P ρ.pk ctx cred s
      · simp only [hok.1, hok.2, and_self, ↓reduceDIte, bind_assoc, pure_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π => ?_)))
        by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
            (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
              (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o')) π = true
        · simp only [hv.1, hv.2, and_self, ↓reduceIte]
          by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
          · simp only [hfr, not_true_eq_false, ↓reduceIte]
            simp [PMF.pure_map, isimViewOfBind, hs_id3]
          · simp only [hfr, not_false_eq_true, ↓reduceIte]
            by_cases hr : r < 2 ^ w
            · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
              by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
              · by_cases hvs : P.sig.verify ρ.pk
                    (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                      salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                  (simp only [hlt, hvs, ↓reduceIte];
                   simp [PMF.pure_map, isimViewOfBind, hs_id3])
              · simp only [hlt, ↓reduceIte]
                simp [PMF.pure_map, isimViewOfBind, hs_id3]
            · simp only [hr, ↓reduceDIte]
              simp [PMF.pure_map, isimViewOfBind, hs_id3]
        · simp only [hv, ↓reduceIte]; simp [PMF.pure_map, isimViewOfBind, hs_id3]
      · simp only [hok, ↓reduceDIte]; simp [PMF.pure_map, isimViewOfBind, hs_id3]
    · simp only [hupd]; simp [PMF.pure_map, isimViewOfBind, hs_id3]

private theorem map_isimViewOfBind_oracle (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) (ρ : IBindState w V SCtx Origin D) :
    (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td ssk none false none) q ρ)).map (Prod.map id isimViewOfBind) =
      ProbComp.eval (Prod.map id isimViewOfBind <$>
        ibindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td ssk none false none) q (isimViewToBind (isimViewOfBind ρ))) := by
  rw [ProbComp.eval_map]
  cases q with
  | issue ctx c =>
    simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind,
      isimViewOfBind, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
      PMF.map_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
    split_ifs <;> simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | rawIssue =>
    simp [ibindOracleM, isimViewToBind, isimViewOfBind, PMF.pure_map,
      hs_id3]
  | spendSign i sctx req params s =>
    simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind,
      isimViewOfBind, true_implies, reduceCtorEq, ↓reduceIte]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, isimViewOfBind, hs_id3]
    | some sb =>
      dsimp only
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
      · simp [PMF.pure_map, isimViewOfBind, hs_id3]
      · simp [PMF.pure_map, isimViewOfBind, hs_id3]
      swap
      · simp [PMF.pure_map, isimViewOfBind, hs_id3]
      dsimp only
      by_cases hs : s ≤ (vcredBal w cred).val
      · simp only [hs, ↓reduceIte]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P ρ.pk ctx cred s
        · simp only [hok.1, hok.2, and_self, ↓reduceDIte, bind_assoc, pure_bind,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by
              simp [PMF.pure_map, isimViewOfBind, hs_id3])))
        · simp only [hok, ↓reduceDIte]; simp [PMF.pure_map, isimViewOfBind, hs_id3]
      · simp only [hs, ↓reduceIte]; simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | present i sctx req params s r =>
    exact map_isimViewOfBind_present w P B pol ck crs td ssk ρ i sctx req params s r
  | submit ctx sctx req params s pres =>
    simp only [ibindOracleM, isimViewToBind, isimViewOfBind]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, isimViewOfBind, hs_id3]
    | some sb =>
      dsimp only
      by_cases hv : pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, ρ.pk, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true
      · simp only [hv.1, hv.2, and_self, ↓reduceIte]
        by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.seen
        · simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
          simp [PMF.pure_map, isimViewOfBind, hs_id3]
        · simp only [hc, ↓reduceIte]
          simp [PMF.pure_map, isimViewOfBind, hs_id3]
      · simp only [hv, ↓reduceIte]
        simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | refund sh r =>
    simp only [ibindOracleM, simOps, id_eq, isimViewToBind, isimViewOfBind]
    cases ρ.subHandles[sh]? with
    | none => simp [PMF.pure_map, isimViewOfBind, hs_id3]
    | some h =>
      dsimp only
      rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
      · simp [PMF.pure_map, isimViewOfBind, hs_id3]
      · simp [PMF.pure_map, isimViewOfBind, hs_id3]
      dsimp only
      have hiff : (ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)).isSome =
          (((ρ.honestSpends.map fun hp => (hp.ctx, hp.pres)).map
              fun cp => (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).find?
            fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)).isSome := by
        rw [Bool.eq_iff_iff, find_honestSpends_isSome_iff, find_honestSpends_isSome_iff,
          map_honestSpends_idem]
      cases hf₁ : ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
      | none =>
        have hf₂ : (((ρ.honestSpends.map fun hp => (hp.ctx, hp.pres)).map
            fun cp => (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).find?
            fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)) = none := by
          rw [hf₁] at hiff
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hiff.symm)
        simp only [hf₂]
        simp [PMF.pure_map, isimViewOfBind, hs_id3]
      | some hp₁ =>
        have hs₂ : (((ρ.honestSpends.map fun hp => (hp.ctx, hp.pres)).map
            fun cp => (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).find?
            fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)).isSome = true := by
          rw [hf₁] at hiff; exact hiff.symm
        obtain ⟨hp₂, hf₂⟩ := Option.isSome_iff_exists.mp hs₂
        simp only [hf₂]
        by_cases hr : r < 2 ^ w
        · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by
            simp [PMF.pure_map, isimViewOfBind, hs_id3]))
        · simp only [hr, ↓reduceDIte]; simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | finalize i u =>
    simp only [ibindOracleM, isimViewToBind, isimViewOfBind]
    rcases ρ.clients[i]? with _ | _ | _ | ⟨id', ctx, ps⟩
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    · simp [PMF.pure_map, isimViewOfBind, hs_id3]
    dsimp only
    by_cases hlt : ps.t' + u.1 < 2 ^ w
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hvs : P.sig.verify ρ.pk
          (ps.com', u.2.1, false, ctx, ⟨u.1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt⟩)
          u.2.2 = true <;>
        (simp only [hvs, ↓reduceIte];
         simp [PMF.pure_map, isimViewOfBind, hs_id3])
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      simp [PMF.pure_map, isimViewOfBind, hs_id3]
  | corruptClient i =>
    simp only [ibindOracleM, isimViewToBind, isimViewOfBind]
    rcases ρ.clients[i]? with _ | _ | _ | _ <;>
      simp [PMF.pure_map, isimViewOfBind, hs_id3]

private theorem map_isimViewOfInterleaved_present (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (st : InterleavedState (voleActTypes V) SCtx Origin D) (hpk : st.pk = keys.1)
    (hsk : st.sk = keys) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (s r : ℕ) :
    (ProbComp.eval (interleavedSpendSignOracle (interleavedVoleActSim w P td) B pol (ck, crs)
        (.present i sctx req params s r) st)).map (Prod.map id isimViewOfInterleaved) =
      (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td keys.2 none false none) (.present i sctx req params s r)
        (isimViewToBind (isimViewOfInterleaved st)))).map (Prod.map id isimViewOfBind) := by
  simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM, simOps,
    simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind, isimViewOfInterleaved, hpk, hsk,
    ivcredBal_fold, spendOk, true_implies, reduceCtorEq, ↓reduceIte]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
  | some sb =>
    dsimp only
    rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    swap
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    dsimp only
    by_cases hupd : ((vcredBal w cred).update s r).isSome = true
    · rw [ite_eq_left hupd, ite_eq_left hupd]
      by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P keys.1 ctx cred s
      · rw [dite_eq_left hok, dite_eq_left hok]
        simp only [comMsg_full, tagMsg_full, spendStmt, bind_assoc, pure_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π => ?_)))
        by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
            ⟨ck, keys.1, ctx, B.spendDigest sctx sb, cred.nf, s,
              P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'⟩ π = true
        · rw [ite_eq_left hv, ite_eq_left hv]
          dsimp only
          by_cases hfr : (ctx, cred.nf) ∉ st.ledger.seen
          · rw [ite_eq_left ⟨rfl, hfr⟩, ite_eq_left hfr]
            by_cases hr : r < 2 ^ w
            · rw [dite_eq_left hr, dite_eq_left hr]
              simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
              by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
              · by_cases hvs : P.sig.verify keys.1
                    (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                      salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                  (simp only [hlt, hvs, ↓reduceDIte, ↓reduceIte];
                   simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
                     Ledger.accept, Ledger.refund, vcredBal])
              · simp only [hlt, ↓reduceDIte, ↓reduceIte]
                simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
                  Ledger.accept, Ledger.refund]
            · rw [dite_eq_right hr, dite_eq_right hr]
              simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
                Ledger.accept]
          · rw [ite_eq_right (fun h => hfr h.2), ite_eq_right hfr]
            simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id]
        · rw [ite_eq_right hv, ite_eq_right hv]
          simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id]
      · rw [dite_eq_right hok, dite_eq_right hok]
        simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id]
    · rw [ite_eq_right hupd, ite_eq_right hupd]
      simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]

private theorem map_isimViewOfInterleaved_oracle (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    (st : InterleavedState (voleActTypes V) SCtx Origin D)
    (hsk : st.pk = keys.1 ∧ st.sk = keys) :
    (ProbComp.eval (interleavedSpendSignOracle (interleavedVoleActSim w P td) B pol (ck, crs) q
        st)).map (Prod.map id isimViewOfInterleaved) =
      ProbComp.eval (Prod.map id isimViewOfBind <$>
        ibindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td keys.2 none false none) q
          (isimViewToBind (isimViewOfInterleaved st))) := by
  rw [ProbComp.eval_map]
  obtain ⟨hpk, hsk⟩ := hsk
  cases q with
  | issue ctx c =>
    simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM, simOps,
      simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind, isimViewOfInterleaved, hpk, hsk,
      comMsg_full, tagMsg_full, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun nf => congrArg _ (funext fun o =>
      congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))))
    by_cases hv : P.sig.verify keys.1
        (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true <;>
      (simp only [hv, ↓reduceIte];
       simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
         Ledger.grant, vcredBal])
  | rawIssue =>
    simp [interleavedSpendSignOracle, ibindOracleM, isimViewToBind, isimViewOfInterleaved,
      isimViewOfBind, hs_id, hpk, PMF.pure_map]
  | spendSign i sctx req params s =>
    simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM, simOps,
      simCommitAt, id_eq, IBindState.recordPlant, isimViewToBind, isimViewOfInterleaved, hpk,
      ivcredBal_fold, spendOk, true_implies, reduceCtorEq, ↓reduceIte]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
      · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      swap
      · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      dsimp only
      by_cases hs : s ≤ (vcredBal w cred).val
      · rw [ite_eq_left hs, ite_eq_left hs]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P keys.1 ctx cred s
        · rw [dite_eq_left hok, dite_eq_left hok]
          simp only [comMsg_full, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by
              simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id])))
        · rw [dite_eq_right hok, dite_eq_right hok]
          simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id]
      · rw [ite_eq_right hs, ite_eq_right hs]
        simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
  | present i sctx req params s r =>
    exact map_isimViewOfInterleaved_present w P B pol ck crs td keys st hpk hsk i sctx req params
      s r
  | submit ctx sctx req params s pres =>
    simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM,
      isimViewToBind, isimViewOfInterleaved, hpk, hsk]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    | some sb =>
      dsimp only
      by_cases hv : pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, keys.1, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        dsimp only
        split_ifs <;>
          simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
            hpk, Ledger.accept]
      · rw [ite_eq_right hv, ite_eq_right hv]
        simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
  | refund sh r =>
    simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM, simOps,
      id_eq, isimViewToBind, isimViewOfInterleaved, hpk, hsk, tagMsg_full]
    cases st.subHandles[sh]? with
    | none => simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    | some h =>
      dsimp only
      rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
      · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      dsimp only
      have hiff : ((st.honestSpends.map fun cp =>
            (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).find?
          fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)).isSome ↔
            (ctx, pres) ∈ st.honestSpends := by
        rw [find_honestSpends_isSome_iff, map_honestSpends_idem]
      by_cases hm : (ctx, pres) ∈ st.honestSpends
      · obtain ⟨hp, hfp⟩ := Option.isSome_iff_exists.mp (hiff.mpr hm)
        rw [ite_eq_left hm, hfp]
        dsimp only
        by_cases hr : r < 2 ^ w
        · rw [dite_eq_left hr, dite_eq_left hr]
          simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by
            simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
              Ledger.refund]))
        · rw [dite_eq_right hr, dite_eq_right hr]
          simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
      · have hfn : ((st.honestSpends.map fun cp =>
            (⟨0, cp.1, cp.2, dummyMsg w V, default⟩ : IBindHonest w V)).find?
            fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)) = none := by
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
            (by rw [Bool.eq_false_iff]; exact mt hiff.mp hm))
        rw [ite_eq_right hm, hfn]
        simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
  | finalize i u =>
    simp only [interleavedSpendSignOracle, interleavedVoleActSim, voleAct, ibindOracleM,
      isimViewToBind, isimViewOfInterleaved, hpk, tagMsg_full]
    rcases st.clients[i]? with _ | _ | _ | ⟨id', ctx, ps⟩
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    · simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]
    dsimp only
    by_cases hlt : ps.t' + u.1 < 2 ^ w
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hvs : P.sig.verify keys.1
          (ps.com', u.2.1, false, ctx, ⟨u.1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt⟩)
          u.2.2 = true <;>
        (simp only [hvs, ↓reduceIte];
         simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id,
           vcredBal])
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id]
  | corruptClient i =>
    simp only [interleavedSpendSignOracle, ibindOracleM, isimViewToBind, isimViewOfInterleaved,
      hpk, reduceCtorEq, ↓reduceIte]
    rcases st.clients[i]? with _ | _ | _ | _ <;>
      simp [PMF.pure_map, isimViewOfInterleaved, isimViewOfBind, hs_id, hpk]

omit [Inhabited V.Ctx] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] in
private theorem interleavedOracle_preserves_keys {w : ℕ} (S : ActScheme w (voleActTypes V))
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pp : V.CK × V.CRS) (keys : V.SPK × V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    {st : InterleavedState (voleActTypes V) SCtx Origin D}
    (h : st.pk = keys.1 ∧ st.sk = keys) :
    ∀ z ∈ (ProbComp.eval (interleavedSpendSignOracle S B pol pp q st)).support,
      z.2.pk = keys.1 ∧ z.2.sk = keys := by
  intro z hz
  cases q with
  | issue =>
    simp only [interleavedSpendSignOracle] at hz
    supp_cases hz with ⟨_, -, o, -, hz⟩
    cases o with
    | none => supp_cases hz; exact h
    | some _ => dsimp only at hz; split at hz <;> supp_cases hz <;> exact h
  | rawIssue => simp only [interleavedSpendSignOracle] at hz; supp_cases hz; exact h
  | spendSign =>
    simp only [interleavedSpendSignOracle] at hz
    split at hz
    · supp_cases hz; exact h
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩; cases op <;> supp_cases hz <;> exact h
        · supp_cases hz; exact h
      · supp_cases hz; exact h
  | present =>
    simp only [interleavedSpendSignOracle] at hz
    split at hz
    · supp_cases hz; exact h
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩
          cases op with
          | none => supp_cases hz; exact h
          | some _ =>
            dsimp only at hz; split at hz
            · supp_cases hz; exact h
            · split_ifs at hz
              · supp_cases hz with ⟨ou, -, hz⟩
                cases ou with
                | none => supp_cases hz; exact h
                | some _ => dsimp only at hz; split at hz <;> supp_cases hz <;> exact h
              · supp_cases hz; exact h
        · supp_cases hz; exact h
      · supp_cases hz; exact h
  | submit =>
    simp only [interleavedSpendSignOracle] at hz
    repeat' split at hz
    all_goals (supp_cases hz; exact h)
  | refund =>
    simp only [interleavedSpendSignOracle] at hz
    split at hz
    · supp_cases hz; exact h
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨ou, -, hz⟩; cases ou <;> supp_cases hz <;> exact h
        · supp_cases hz; exact h
      · supp_cases hz; exact h
  | finalize =>
    simp only [interleavedSpendSignOracle] at hz
    split at hz
    · split at hz <;> supp_cases hz <;> exact h
    · supp_cases hz; exact h
  | corruptClient _ =>
    simp only [interleavedSpendSignOracle] at hz
    split at hz <;> supp_cases hz <;> exact h

/-- `interleavedSpendSignGame (interleavedVoleActSim w P td)` equals `simIBindGame` (averaged over
`P.sig.keyGen`) on any predicate factoring through `ISimView`. -/
private theorem eval_interleavedSim_eq_simIBindGame_with {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap)
    (finV : ISimView V SCtx Origin D → Bool)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((interleavedSpendSignGame (interleavedVoleActSim w P td) B pol (ck, crs)
        (fun _ st => finV (isimViewOfInterleaved st))).run A) =
      ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ => finV (isimViewOfBind ρ))).run A) := by
  simp only [OracleGame.run, interleavedSpendSignGame, simIBindGame, interleavedVoleActSim,
    voleAct, bind_assoc, pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun keys => ?_)
  let G₀ : OracleGame _ (InterleavedState (voleActTypes V) SCtx Origin D) V.SPK Out :=
    { init := pure (keys.1, InterleavedState.empty keys.1 (keys.1, keys.2))
      oracle := interleavedSpendSignOracle (interleavedVoleActSim w P td) B pol (ck, crs)
      finish := fun _ st => finV (isimViewOfInterleaved st) }
  let G₁ := simIBindGame (Out := Out) w P B pol ck crs td keys ⟨true, none, none⟩ false none
    (fun _ ρ => finV (isimViewOfBind ρ))
  have hl₀ := OracleGame.law_map_of_represent_of_invariant G₀
    (isimViewGame w P B pol ck crs td keys) isimViewOfInterleaved
    (fun st => st.pk = keys.1 ∧ st.sk = keys)
    (by simp [G₀, isimViewGame, InterleavedState.empty, Ledger.empty, isimViewOfInterleaved,
      PMF.pure_map])
    (fun ps hps => by
      simp only [G₀, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; exact ⟨rfl, rfl⟩)
    (fun q st hs => ⟨map_isimViewOfInterleaved_oracle w P B pol ck crs td keys q st hs,
      interleavedOracle_preserves_keys _ B pol (ck, crs) keys q hs⟩) A
  have hl₁ := OracleGame.law_map_of_represent G₁
    (isimViewGame w P B pol ck crs td keys) isimViewOfBind
    (by simp [G₁, simIBindGame, isimViewGame, IBindState.empty, isimViewOfBind, PMF.pure_map])
    (fun q ρ => map_isimViewOfBind_oracle w P B pol ck crs td keys.2 q ρ) A
  have hfin : (G₀.law A).map (fun z => G₀.finish z.1 z.2) =
      (G₁.law A).map (fun z => G₁.finish z.1 z.2) := by
    let fv : Out × ISimView V SCtx Origin D → Bool := fun z => finV z.2
    calc (G₀.law A).map (fun z => G₀.finish z.1 z.2)
        = ((G₀.law A).map (Prod.map id isimViewOfInterleaved)).map fv := by
          rw [PMF.map_comp]; rfl
      _ = ((G₁.law A).map (Prod.map id isimViewOfBind)).map fv := by rw [hl₀, hl₁]
      _ = (G₁.law A).map (fun z => G₁.finish z.1 z.2) := by
          rw [PMF.map_comp]; rfl
  have he₀ := OracleGame.eval_run G₀ A
  have he₁ := OracleGame.eval_run G₁ A
  simp only [OracleGame.run, G₀, pure_bind, ProbComp.eval_bind] at he₀
  simp only [OracleGame.run, G₁, simIBindGame, pure_bind, ProbComp.eval_bind] at he₁
  exact he₀.trans (hfin.trans he₁.symm)

/-! ### Step 3: Structural invariant of `simIBindGame` and four-way decomposition -/

/-- `(id, ctx, nf)` tag carried by a live or pending `InterleavedSlot`. -/
private def slotInfo : InterleavedSlot (voleActTypes V) → Option (ℕ × V.Ctx × V.Nf)
  | .empty => none
  | .live id ctx cred => some (id, ctx, cred.nf)
  | .pending id' ctx ps => some (id', ctx, ps.nf')

/-- Structural invariant of `IBindState` maintained throughout `simIBindGame`. -/
private structure IBindInv (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (ck : V.CK) (crs : V.CRS) (pk : V.SPK)
    (ρ : IBindState w V SCtx Origin D) : Prop where
  pk_eq : ρ.pk = pk
  revealed_lt : ∀ id ∈ ρ.revealed, id < ρ.nextId
  slots_id_lt : ∀ sl ∈ ρ.clients, ∀ id ctx nf, slotInfo sl = some (id, ctx, nf) → id < ρ.nextId
  live_ok : ∀ id ctx cred, .live id ctx cred ∈ ρ.clients →
    cred.t + cred.x < 2 ^ w ∧ credOpens w .full P ck ctx cred ∧
      ∃ n ∈ ρ.notes, n.id = id ∧ n.ctx = ctx ∧ n.nf = cred.nf
  pending_ok : ∀ id' ctx ps, .pending id' ctx ps ∈ ρ.clients →
    ∃ ht : ps.t' < 2 ^ w, ps.com' = P.com.com ck (ps.nf', ctx, ⟨ps.t', ht⟩) ps.opn'
  honestSpends_ok : ∀ hp ∈ ρ.honestSpends,
    hp.id < ρ.nextId ∧ P.com.com ck hp.msg hp.opn = hp.pres.2.2.1 ∧
      (hp.id ∈ ρ.revealed → ∃ n ∈ ρ.notes, n.id = hp.id ∧ n.ctx = hp.msg.2.1 ∧ n.nf = hp.msg.1)
  certs_ok : ∀ c ∈ ρ.certs,
    c.id < ρ.nextId ∧ P.com.com ck c.msg c.opn = c.tag.1 ∧
      (c.id ∈ ρ.revealed → ∃ n ∈ ρ.notes, n.id = c.id ∧ n.ctx = c.msg.2.1 ∧ n.nf = c.msg.1)
  honestSpends_consistent : ∀ hp ∈ ρ.honestSpends, ∀ sl ∈ ρ.clients, ∀ id ctx nf,
    slotInfo sl = some (id, ctx, nf) → hp.id = id → hp.msg.2.1 = ctx ∧ hp.msg.1 = nf
  certs_consistent : ∀ c ∈ ρ.certs, ∀ sl ∈ ρ.clients, ∀ id ctx nf,
    slotInfo sl = some (id, ctx, nf) → c.id = id → c.msg.2.1 = ctx ∧ c.msg.1 = nf
  simLog_ok : ∀ x ∈ ρ.simLog, ∃ e ∈ ρ.signed,
    x.ctx = e.ctx ∧ x.nf = e.nf ∧ x.chal = B.spendDigest e.sctx e.sb ∧
      x.s = e.s ∧ x.com' = e.pres.2.2.1
  acc_ok : ∀ a ∈ ρ.accepted, P.nizk.verify crs (acceptedStmt ck pk B a) a.pres.2.2.2 = true
  signed_pres_ok : ∀ e ∈ ρ.signed, e.pres.1 = e.nf ∧ e.pres.2.1 = e.s
  acc_pres_ok : ∀ a ∈ ρ.accepted, a.pres.1 = a.nf ∧ a.pres.2.1 = a.s

private theorem ibindInv_step_issue {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) (ctx : V.Ctx) (c : Balance w)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.issue ctx c) ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, reduceCtorEq,
    ↓reduceIte, bind_assoc, pure_bind] at hz
  supp_cases hz with ⟨nf, o, -, salt, σ, hσ, hz⟩
  have hvsig : P.sig.verify ρ.pk
      (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true := by
    rw [h.pk_eq]; exact hsig keys hkeys _ σ hσ
  simp only [hvsig, ↓reduceIte] at hz
  supp_cases hz
  refine ⟨h.pk_eq, fun id' hid' => Nat.lt_succ_of_lt (h.revealed_lt id' hid'), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, h.simLog_ok, h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
  · intro sl hsl id' ctx' nf' hsi
    rcases List.mem_append.mp hsl with hsl | hsl
    · exact Nat.lt_succ_of_lt (h.slots_id_lt sl hsl id' ctx' nf' hsi)
    · simp only [List.mem_singleton] at hsl; subst hsl
      simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
      obtain ⟨rfl, rfl, rfl⟩ := hsi; exact Nat.lt_succ_self _
  · intro id' ctx' cred' hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hb, hop, n, hn, hrest⟩ := h.live_ok id' ctx' cred' hm
      exact ⟨hb, hop, n, List.mem_cons_of_mem _ hn, hrest⟩
    · simp only [List.mem_singleton, InterleavedSlot.live.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨by simp, ⟨Nat.two_pow_pos w, rfl⟩, _, List.mem_cons_self, rfl, rfl, rfl⟩
  · intro id' ctx' ps hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h.pending_ok id' ctx' ps hm
    · simp at hm
  · intro hp hhp
    obtain ⟨hlt, hcom, hrev⟩ := h.honestSpends_ok hp hhp
    exact ⟨Nat.lt_succ_of_lt hlt, hcom, fun hr =>
      let ⟨n, hn, hrest⟩ := hrev hr; ⟨n, List.mem_cons_of_mem _ hn, hrest⟩⟩
  · intro ct hct
    rcases List.mem_cons.mp hct with rfl | hct
    · exact ⟨Nat.lt_succ_self _, rfl, fun _ => ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩⟩
    · obtain ⟨hlt, hcom, hrev⟩ := h.certs_ok ct hct
      exact ⟨Nat.lt_succ_of_lt hlt, hcom, fun hr =>
        let ⟨n, hn, hrest⟩ := hrev hr; ⟨n, List.mem_cons_of_mem _ hn, hrest⟩⟩
  · intro hp hhp sl hsl id' ctx' nf' hsi hid
    rcases List.mem_append.mp hsl with hsl | hsl
    · exact h.honestSpends_consistent hp hhp sl hsl id' ctx' nf' hsi hid
    · simp only [List.mem_singleton] at hsl; subst hsl
      simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
      obtain ⟨rfl, _, _⟩ := hsi
      exact absurd hid (Nat.ne_of_lt (h.honestSpends_ok hp hhp).1)
  · intro ct hct sl hsl id' ctx' nf' hsi hid
    rcases List.mem_cons.mp hct with rfl | hct <;> rcases List.mem_append.mp hsl with hsl | hsl
    · exact absurd hid.symm (Nat.ne_of_lt (h.slots_id_lt sl hsl id' ctx' nf' hsi))
    · simp only [List.mem_singleton] at hsl; subst hsl
      simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
      obtain ⟨_, rfl, rfl⟩ := hsi; exact ⟨rfl, rfl⟩
    · exact h.certs_consistent ct hct sl hsl id' ctx' nf' hsi hid
    · simp only [List.mem_singleton] at hsl; subst hsl
      simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
      obtain ⟨rfl, _, _⟩ := hsi
      exact absurd hid (Nat.ne_of_lt (h.certs_ok ct hct).1)

private theorem ibindInv_step_spendSign {w : ℕ} {P : VoleActPrims w V}
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s : ℕ)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.spendSign i sctx req params s) ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, reduceCtorEq,
    ↓reduceIte] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; exact h
  | some sb =>
    simp only [hchk] at hz
    rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp only [hci] at hz; supp_cases hz; exact h
    · simp only [hci] at hz; supp_cases hz; exact h
    swap
    · simp only [hci] at hz; supp_cases hz; exact h
    simp only [hci] at hz
    split_ifs at hz with hs hok
    · simp only [bind_assoc, pure_bind] at hz
      supp_cases hz with ⟨nf', o', -, π, -, rfl⟩
      refine ⟨h.pk_eq, fun id' hid' => Nat.lt_succ_of_lt (h.revealed_lt id' hid'), ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, h.acc_ok, ?_, h.acc_pres_ok⟩
      · intro sl hsl id' ctx' nf'' hsi
        rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact Nat.lt_succ_of_lt (h.slots_id_lt sl hsl id' ctx' nf'' hsi)
        · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
          obtain ⟨rfl, _, _⟩ := hsi; exact Nat.lt_succ_self _
      · intro id' ctx' cred' hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact h.live_ok id' ctx' cred' hm
        · cases he
      · intro id' ctx' ps hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact h.pending_ok id' ctx' ps hm
        · cases he; exact ⟨hok.2.change_lt, rfl⟩
      · intro hp hhp
        rcases List.mem_cons.mp hhp with rfl | hhp
        · exact ⟨Nat.lt_succ_self _, rfl, fun hrev =>
            absurd (h.revealed_lt _ hrev) (Nat.lt_irrefl _)⟩
        · obtain ⟨hlt, hcom, hrev⟩ := h.honestSpends_ok hp hhp
          exact ⟨Nat.lt_succ_of_lt hlt, hcom, hrev⟩
      · intro ct hct
        obtain ⟨hlt, hcom, hrev⟩ := h.certs_ok ct hct
        exact ⟨Nat.lt_succ_of_lt hlt, hcom, hrev⟩
      · intro hp hhp sl hsl id' ctx' nf'' hsi hid
        rcases List.mem_cons.mp hhp with rfl | hhp <;>
          rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact absurd hid.symm (Nat.ne_of_lt (h.slots_id_lt sl hsl id' ctx' nf'' hsi))
        · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
          obtain ⟨_, rfl, rfl⟩ := hsi; exact ⟨rfl, rfl⟩
        · exact h.honestSpends_consistent hp hhp sl hsl id' ctx' nf'' hsi hid
        · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
          obtain ⟨rfl, _, _⟩ := hsi
          exact absurd hid (Nat.ne_of_lt (h.honestSpends_ok hp hhp).1)
      · intro ct hct sl hsl id' ctx' nf'' hsi hid
        rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact h.certs_consistent ct hct sl hsl id' ctx' nf'' hsi hid
        · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
          obtain ⟨rfl, _, _⟩ := hsi
          exact absurd hid (Nat.ne_of_lt (h.certs_ok ct hct).1)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨e', he', hx'⟩ := h.simLog_ok x hx
          exact ⟨e', List.mem_cons_of_mem _ he', hx'⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact h.signed_pres_ok e' he'
    · supp_cases hz
      refine ⟨h.pk_eq, fun id' hid' => Nat.lt_succ_of_lt (h.revealed_lt id' hid'), ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, h.simLog_ok, h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
      · intro sl hsl id' ctx' nf'' hsi
        rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact Nat.lt_succ_of_lt (h.slots_id_lt sl hsl id' ctx' nf'' hsi)
        · simp [slotInfo] at hsi
      · intro id' ctx' cred' hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact h.live_ok id' ctx' cred' hm
        · cases he
      · intro id' ctx' ps hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact h.pending_ok id' ctx' ps hm
        · cases he
      · intro hp hhp
        obtain ⟨hlt, hcom, hrev⟩ := h.honestSpends_ok hp hhp
        exact ⟨Nat.lt_succ_of_lt hlt, hcom, hrev⟩
      · intro ct hct
        obtain ⟨hlt, hcom, hrev⟩ := h.certs_ok ct hct
        exact ⟨Nat.lt_succ_of_lt hlt, hcom, hrev⟩
      · intro hp hhp sl hsl id' ctx' nf'' hsi hid
        rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact h.honestSpends_consistent hp hhp sl hsl id' ctx' nf'' hsi hid
        · simp [slotInfo] at hsi
      · intro ct hct sl hsl id' ctx' nf'' hsi hid
        rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
        · exact h.certs_consistent ct hct sl hsl id' ctx' nf'' hsi hid
        · simp [slotInfo] at hsi
    · supp_cases hz; exact h

private theorem ibindInv_step_present {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s r : ℕ)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.present i sctx req params s r) ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [ibindOracleM, simOps, simCommitAt, id_eq, IBindState.recordPlant, reduceCtorEq,
    ↓reduceIte] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; exact h
  | some sb =>
    simp only [hchk] at hz
    rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp only [hci] at hz; supp_cases hz; exact h
    · simp only [hci] at hz; supp_cases hz; exact h
    swap
    · simp only [hci] at hz; supp_cases hz; exact h
    simp only [hci] at hz
    have ⟨hbal, _, _⟩ := h.live_ok id ctx cred (List.mem_of_getElem? hci)
    have hrev0 : ∀ id' ∈ ρ.revealed, id' < ρ.nextId + 1 := fun id' hid' =>
      Nat.lt_succ_of_lt (h.revealed_lt id' hid')
    have hslots0 : ∀ sl ∈ ρ.clients.set i .empty, ∀ id' c' nf'',
        slotInfo sl = some (id', c', nf'') → id' < ρ.nextId + 1 := by
      intro sl hsl id' c' nf'' hsi
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact Nat.lt_succ_of_lt (h.slots_id_lt sl hsl id' c' nf'' hsi)
      · simp [slotInfo] at hsi
    have hlive0 : ∀ id' c' cr', .live id' c' cr' ∈ ρ.clients.set i .empty →
        cr'.t + cr'.x < 2 ^ w ∧ credOpens w .full P ck c' cr' ∧
          ∃ n ∈ ρ.notes, n.id = id' ∧ n.ctx = c' ∧ n.nf = cr'.nf := by
      intro id' c' cr' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.live_ok id' c' cr' hm
      · cases he
    have hpend0 : ∀ id' c' ps', .pending id' c' ps' ∈ ρ.clients.set i .empty →
        ∃ ht : ps'.t' < 2 ^ w, ps'.com' = P.com.com ck (ps'.nf', c', ⟨ps'.t', ht⟩) ps'.opn' := by
      intro id' c' ps' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.pending_ok id' c' ps' hm
      · cases he
    have hhs0 : ∀ hp ∈ ρ.honestSpends, hp.id < ρ.nextId + 1 ∧
        P.com.com ck hp.msg hp.opn = hp.pres.2.2.1 ∧
        (hp.id ∈ ρ.revealed → ∃ n ∈ ρ.notes, n.id = hp.id ∧ n.ctx = hp.msg.2.1 ∧ n.nf = hp.msg.1) :=
      fun hp hhp => let ⟨h1, h2, h3⟩ := h.honestSpends_ok hp hhp; ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    have hcerts0 : ∀ c ∈ ρ.certs, c.id < ρ.nextId + 1 ∧ P.com.com ck c.msg c.opn = c.tag.1 ∧
        (c.id ∈ ρ.revealed → ∃ n ∈ ρ.notes, n.id = c.id ∧ n.ctx = c.msg.2.1 ∧ n.nf = c.msg.1) :=
      fun c hc => let ⟨h1, h2, h3⟩ := h.certs_ok c hc; ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    have hhsc0 : ∀ hp ∈ ρ.honestSpends, ∀ sl ∈ ρ.clients.set i .empty, ∀ id' c' nf'',
        slotInfo sl = some (id', c', nf'') → hp.id = id' → hp.msg.2.1 = c' ∧ hp.msg.1 = nf'' := by
      intro hp hhp sl hsl id' c' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.honestSpends_consistent hp hhp sl hsl id' c' nf'' hsi hid
      · simp [slotInfo] at hsi
    have hcc0 : ∀ c ∈ ρ.certs, ∀ sl ∈ ρ.clients.set i .empty, ∀ id' c' nf'',
        slotInfo sl = some (id', c', nf'') → c.id = id' → c.msg.2.1 = c' ∧ c.msg.1 = nf'' := by
      intro c hc sl hsl id' c' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.certs_consistent c hc sl hsl id' c' nf'' hsi hid
      · simp [slotInfo] at hsi
    split at hz
    · rename_i hupd
      split at hz
      · rename_i hok
        simp only [bind_assoc, pure_bind] at hz
        supp_cases hz with ⟨nf', o', -, π, -, hz⟩
        let c' := P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'
        let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
        let pres : VPres V := (cred.nf, s, c', π)
        let e : SignedSpend (voleActTypes V) SCtx Origin D :=
          ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩
        have hsim' : ∀ x ∈ stmt :: ρ.simLog, ∃ e' ∈ e :: ρ.signed,
            x.ctx = e'.ctx ∧ x.nf = e'.nf ∧
              x.chal = B.spendDigest e'.sctx e'.sb ∧ x.s = e'.s ∧ x.com' = e'.pres.2.2.1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨e, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨e', he', hx'⟩ := h.simLog_ok x hx
            exact ⟨e', List.mem_cons_of_mem _ he', hx'⟩
        have hsp' : ∀ e' ∈ e :: ρ.signed, e'.pres.1 = e'.nf ∧ e'.pres.2.1 = e'.s := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact ⟨rfl, rfl⟩
          · exact h.signed_pres_ok e' he'
        split at hz
        · rename_i hv
          split at hz
          · let a : AcceptedSpend (voleActTypes V) SCtx Origin D :=
              ⟨ctx, cred.nf, s, sctx, req, params, sb, pres, false⟩
            have hacc' : ∀ x ∈ a :: ρ.accepted,
                P.nizk.verify crs (acceptedStmt ck keys.1 B x) x.pres.2.2.2 = true := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · simpa only [acceptedStmt, a, pres, stmt, spendStmt, h.pk_eq] using hv.2
              · exact h.acc_ok x hx
            have hap' : ∀ x ∈ a :: ρ.accepted, x.pres.1 = x.nf ∧ x.pres.2.1 = x.s := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨rfl, rfl⟩
              · exact h.acc_pres_ok x hx
            split at hz
            · rename_i hr
              supp_cases hz with ⟨salt, σ, hσ, hz⟩
              obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hupd
              have hlt' : cred.t + cred.x - s + r < 2 ^ w := by
                have := (Balance.update_eq_some_iff.mp hb').2.1
                simpa only [vcredBal, dite_eq_left hbal] using this
              have hvsig : P.sig.verify ρ.pk
                  (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                    salt, false, ctx, ⟨r, hr⟩) σ = true := by
                have hpk := h.pk_eq
                have h0 := hsig keys hkeys
                  (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                    salt, false, ctx, ⟨r, hr⟩) σ hσ
                exact congrArg (fun pk => P.sig.verify pk _ _) hpk |>.trans h0
              simp only [hlt', hvsig, ↓reduceIte] at hz
              supp_cases hz
              refine ⟨h.pk_eq, hrev0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim', hacc', hsp', hap'⟩
              · intro sl hsl id' c'' nf'' hsi
                rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
                · exact hslots0 sl hsl id' c'' nf'' hsi
                · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
                  obtain ⟨rfl, _, _⟩ := hsi; exact Nat.lt_succ_self _
              · intro id' c'' cr' hm
                rcases List.mem_or_eq_of_mem_set hm with hm | he
                · obtain ⟨h1, h2, n, hn, h3⟩ := hlive0 id' c'' cr' hm
                  exact ⟨h1, h2, n, List.mem_cons_of_mem _ hn, h3⟩
                · cases he
                  exact ⟨hlt', ⟨hok.2.change_lt, rfl⟩, _, List.mem_cons_self, rfl, rfl, rfl⟩
              · intro id' c'' ps' hm
                rcases List.mem_or_eq_of_mem_set hm with hm | he
                · exact hpend0 id' c'' ps' hm
                · cases he
              · intro hp hhp
                obtain ⟨h1, h2, h3⟩ := hhs0 hp hhp
                exact ⟨h1, h2, fun hr' =>
                  let ⟨n, hn, h4⟩ := h3 hr'; ⟨n, List.mem_cons_of_mem _ hn, h4⟩⟩
              · intro ct hct
                rcases List.mem_cons.mp hct with rfl | hct
                · exact ⟨Nat.lt_succ_self _, rfl, fun _ =>
                    ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩⟩
                · obtain ⟨h1, h2, h3⟩ := hcerts0 ct hct
                  exact ⟨h1, h2, fun hr' =>
                    let ⟨n, hn, h4⟩ := h3 hr'; ⟨n, List.mem_cons_of_mem _ hn, h4⟩⟩
              · intro hp hhp sl hsl id' c'' nf'' hsi hid
                rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
                · exact hhsc0 hp hhp sl hsl id' c'' nf'' hsi hid
                · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
                  obtain ⟨rfl, _, _⟩ := hsi
                  exact absurd hid (Nat.ne_of_lt (h.honestSpends_ok hp hhp).1)
              · intro ct hct sl hsl id' c'' nf'' hsi hid
                rcases List.mem_cons.mp hct with rfl | hct <;>
                  rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
                · rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
                  · exact absurd hid.symm (Nat.ne_of_lt (h.slots_id_lt sl hsl id' c'' nf'' hsi))
                  · simp [slotInfo] at hsi
                · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
                  obtain ⟨_, rfl, rfl⟩ := hsi; exact ⟨rfl, rfl⟩
                · exact hcc0 ct hct sl hsl id' c'' nf'' hsi hid
                · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
                  obtain ⟨rfl, _, _⟩ := hsi
                  exact absurd hid (Nat.ne_of_lt (h.certs_ok ct hct).1)
            · supp_cases hz
              exact ⟨h.pk_eq, hrev0, hslots0, hlive0, hpend0, hhs0, hcerts0, hhsc0, hcc0, hsim',
                hacc', hsp', hap'⟩
          · supp_cases hz
            exact ⟨h.pk_eq, hrev0, hslots0, hlive0, hpend0, hhs0, hcerts0, hhsc0, hcc0, hsim',
              h.acc_ok, hsp', h.acc_pres_ok⟩
        · supp_cases hz
          exact ⟨h.pk_eq, hrev0, hslots0, hlive0, hpend0, hhs0, hcerts0, hhsc0, hcc0, hsim',
            h.acc_ok, hsp', h.acc_pres_ok⟩
      · supp_cases hz
        exact ⟨h.pk_eq, hrev0, hslots0, hlive0, hpend0, hhs0, hcerts0, hhsc0, hcc0, h.simLog_ok,
          h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
    · supp_cases hz; exact h

private theorem ibindInv_step_refund {w : ℕ} {P : VoleActPrims w V}
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK) (sh r : ℕ)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.refund sh r) ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [ibindOracleM, simOps, id_eq] at hz
  cases hsh : ρ.subHandles[sh]? with
  | none => simp only [hsh] at hz; supp_cases hz; exact h
  | some idx =>
    simp only [hsh] at hz
    rcases hp : ρ.pending[idx]? with _ | _ | ⟨ctx, pres⟩
    · simp only [hp] at hz; supp_cases hz; exact h
    · simp only [hp] at hz; supp_cases hz; exact h
    simp only [hp] at hz
    cases hf : ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
    | none => simp only [hf] at hz; supp_cases hz; exact h
    | some hs =>
      simp only [hf] at hz
      have hsmem : hs ∈ ρ.honestSpends := List.mem_of_find?_eq_some hf
      have hseq : hs.ctx = ctx ∧ hs.pres = pres := by
        have hf' := List.find?_some hf; exact of_decide_eq_true hf'
      split_ifs at hz with hr
      · supp_cases hz with ⟨salt, σ, -, rfl⟩
        refine ⟨h.pk_eq, h.revealed_lt, h.slots_id_lt, h.live_ok, h.pending_ok, h.honestSpends_ok,
          ?_, h.honestSpends_consistent, ?_, h.simLog_ok, h.acc_ok, h.signed_pres_ok,
          h.acc_pres_ok⟩
        · intro ct hct
          rcases List.mem_cons.mp hct with rfl | hct
          · obtain ⟨h1, h2, h3⟩ := h.honestSpends_ok hs hsmem
            exact ⟨h1, hseq.2 ▸ h2, h3⟩
          · exact h.certs_ok ct hct
        · intro ct hct sl hsl id' ctx' nf' hsi hid
          rcases List.mem_cons.mp hct with rfl | hct
          · exact h.honestSpends_consistent hs hsmem sl hsl id' ctx' nf' hsi hid
          · exact h.certs_consistent ct hct sl hsl id' ctx' nf' hsi hid
      · supp_cases hz; exact h

private theorem ibindInv_step_finalize {w : ℕ} {P : VoleActPrims w V}
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (i : ℕ) (u : ℕ × V.Salt × V.Sg)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.finalize i u) ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [ibindOracleM] at hz
  rcases hci : ρ.clients[i]? with _ | _ | _ | ⟨id', ctx, ps⟩
  · simp only [hci] at hz; supp_cases hz; exact h
  · simp only [hci] at hz; supp_cases hz; exact h
  · simp only [hci] at hz; supp_cases hz; exact h
  simp only [hci] at hz
  have hpmem : InterleavedSlot.pending id' ctx ps ∈ ρ.clients := List.mem_of_getElem? hci
  have hplt : id' < ρ.nextId := h.slots_id_lt _ hpmem id' ctx ps.nf' rfl
  have hpop := h.pending_ok id' ctx ps hpmem
  split_ifs at hz with hlt hvs
  · supp_cases hz
    refine ⟨h.pk_eq, h.revealed_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.simLog_ok, h.acc_ok,
      h.signed_pres_ok, h.acc_pres_ok⟩
    · intro sl hsl id'' ctx'' nf'' hsi
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.slots_id_lt sl hsl id'' ctx'' nf'' hsi
      · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
        obtain ⟨rfl, _, _⟩ := hsi; exact hplt
    · intro id'' ctx'' cred'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · obtain ⟨h1, h2, n, hn, h3⟩ := h.live_ok id'' ctx'' cred'' hm
        exact ⟨h1, h2, n, List.mem_cons_of_mem _ hn, h3⟩
      · cases he
        exact ⟨hlt, hpop, _, List.mem_cons_self, rfl, rfl, rfl⟩
    · intro id'' ctx'' ps'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.pending_ok id'' ctx'' ps'' hm
      · cases he
    · intro hp hhp
      obtain ⟨h1, h2, h3⟩ := h.honestSpends_ok hp hhp
      exact ⟨h1, h2, fun hr => let ⟨n, hn, h4⟩ := h3 hr; ⟨n, List.mem_cons_of_mem _ hn, h4⟩⟩
    · intro ct hct
      obtain ⟨h1, h2, h3⟩ := h.certs_ok ct hct
      exact ⟨h1, h2, fun hr => let ⟨n, hn, h4⟩ := h3 hr; ⟨n, List.mem_cons_of_mem _ hn, h4⟩⟩
    · intro hp hhp sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.honestSpends_consistent hp hhp sl hsl id'' ctx'' nf'' hsi hid
      · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
        obtain ⟨rfl, rfl, rfl⟩ := hsi
        exact h.honestSpends_consistent hp hhp _ hpmem id' ctx ps.nf' rfl hid
    · intro ct hct sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.certs_consistent ct hct sl hsl id'' ctx'' nf'' hsi hid
      · simp only [slotInfo, Option.some.injEq, Prod.mk.injEq] at hsi
        obtain ⟨rfl, rfl, rfl⟩ := hsi
        exact h.certs_consistent ct hct _ hpmem id' ctx ps.nf' rfl hid
  · supp_cases hz
    refine ⟨h.pk_eq, h.revealed_lt, ?_, ?_, ?_, h.honestSpends_ok, h.certs_ok, ?_, ?_,
      h.simLog_ok, h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
    · intro sl hsl id'' ctx'' nf'' hsi
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.slots_id_lt sl hsl id'' ctx'' nf'' hsi
      · simp [slotInfo] at hsi
    · intro id'' ctx'' cred'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.live_ok id'' ctx'' cred'' hm
      · cases he
    · intro id'' ctx'' ps'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.pending_ok id'' ctx'' ps'' hm
      · cases he
    · intro hp hhp sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.honestSpends_consistent hp hhp sl hsl id'' ctx'' nf'' hsi hid
      · simp [slotInfo] at hsi
    · intro ct hct sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.certs_consistent ct hct sl hsl id'' ctx'' nf'' hsi hid
      · simp [slotInfo] at hsi
  · supp_cases hz
    refine ⟨h.pk_eq, h.revealed_lt, ?_, ?_, ?_, h.honestSpends_ok, h.certs_ok, ?_, ?_,
      h.simLog_ok, h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
    · intro sl hsl id'' ctx'' nf'' hsi
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.slots_id_lt sl hsl id'' ctx'' nf'' hsi
      · simp [slotInfo] at hsi
    · intro id'' ctx'' cred'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.live_ok id'' ctx'' cred'' hm
      · cases he
    · intro id'' ctx'' ps'' hm
      rcases List.mem_or_eq_of_mem_set hm with hm | he
      · exact h.pending_ok id'' ctx'' ps'' hm
      · cases he
    · intro hp hhp sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.honestSpends_consistent hp hhp sl hsl id'' ctx'' nf'' hsi hid
      · simp [slotInfo] at hsi
    · intro ct hct sl hsl id'' ctx'' nf'' hsi hid
      rcases List.mem_or_eq_of_mem_set hsl with hsl | rfl
      · exact h.certs_consistent ct hct sl hsl id'' ctx'' nf'' hsi hid
      · simp [slotInfo] at hsi

private theorem ibindInv_step {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) q ρ)).support,
      IBindInv w P B ck crs keys.1 z.2 := by
  cases q with
  | issue ctx c => exact ibindInv_step_issue hsig B pol ck crs td hkeys ctx c h
  | rawIssue => intro z hz; simp only [ibindOracleM] at hz; supp_cases hz; exact h
  | spendSign i sctx req params s =>
    exact ibindInv_step_spendSign B pol ck crs td keys i sctx req params s h
  | present i sctx req params s r =>
    exact ibindInv_step_present hsig B pol ck crs td hkeys i sctx req params s r h
  | submit ctx sctx req params s pres =>
    intro z hz
    simp only [ibindOracleM] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      split_ifs at hz with hv hc
      · supp_cases hz
        refine ⟨h.pk_eq, h.revealed_lt, h.slots_id_lt, h.live_ok, h.pending_ok, h.honestSpends_ok,
          h.certs_ok, h.honestSpends_consistent, h.certs_consistent, h.simLog_ok, ?_,
          h.signed_pres_ok, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa only [acceptedStmt, ← hc.1, h.pk_eq] using hv.2
          · exact h.acc_ok x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨rfl, hc.1⟩
          · exact h.acc_pres_ok x hx
      · supp_cases hz; exact h
      · supp_cases hz; exact h
  | refund sh r => exact ibindInv_step_refund B pol ck crs td keys sh r h
  | finalize i u => exact ibindInv_step_finalize B pol ck crs td keys i u h
  | corruptClient i =>
    intro z hz
    simp only [ibindOracleM] at hz
    rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp only [hci] at hz; supp_cases hz; exact h
    · simp only [hci] at hz; supp_cases hz; exact h
    swap
    · simp only [hci] at hz; supp_cases hz; exact h
    simp only [hci] at hz
    supp_cases hz
    have hlmem : InterleavedSlot.live id ctx cred ∈ ρ.clients := List.mem_of_getElem? hci
    have hlt := h.slots_id_lt _ hlmem id ctx cred.nf rfl
    have ⟨_, _, n, hn, hnid, hnctx, hnnf⟩ := h.live_ok id ctx cred hlmem
    refine ⟨h.pk_eq, ?_, h.slots_id_lt, h.live_ok, h.pending_ok, ?_, ?_,
      h.honestSpends_consistent, h.certs_consistent, h.simLog_ok, h.acc_ok, h.signed_pres_ok,
      h.acc_pres_ok⟩
    · intro id' hid'
      rcases Finset.mem_insert.mp hid' with rfl | hid'
      · exact hlt
      · exact h.revealed_lt id' hid'
    · intro hp hhp
      obtain ⟨h1, h2, h3⟩ := h.honestSpends_ok hp hhp
      refine ⟨h1, h2, fun hrev => ?_⟩
      rcases Finset.mem_insert.mp hrev with heq | hrev
      · have ⟨hc, hnf⟩ := h.honestSpends_consistent hp hhp _ hlmem id ctx cred.nf rfl heq
        exact ⟨n, hn, by rw [hnid, heq], by rw [hnctx, hc], by rw [hnnf, hnf]⟩
      · exact h3 hrev
    · intro ct hct
      obtain ⟨h1, h2, h3⟩ := h.certs_ok ct hct
      refine ⟨h1, h2, fun hrev => ?_⟩
      rcases Finset.mem_insert.mp hrev with heq | hrev
      · have ⟨hc, hnf⟩ := h.certs_consistent ct hct _ hlmem id ctx cred.nf rfl heq
        exact ⟨n, hn, by rw [hnid, heq], by rw [hnctx, hc], by rw [hnnf, hnf]⟩
      · exact h3 hrev

private theorem ibindOracle_nextId_le (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (kn : BindKnobs) (fp : Bool) (alt : Option (ComMsg w V → ComMsg w V))
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) (ρ : IBindState w V SCtx Origin D) :
    ∀ z ∈ (ProbComp.eval (ibindOracleM w P B pol ck crs kn
      (simOps P ck crs td ssk kn.plantId fp alt) q ρ)).support,
      z.2.nextId ≤ ρ.nextId + 1 := by
  intro z hz
  cases q with
  | issue =>
    simp only [ibindOracleM, simOps, id_eq] at hz
    supp_cases hz with ⟨_, _, -, _, _, -, hz⟩
    split at hz <;> supp_cases hz <;> simp [irecordPlant_nextId]
  | rawIssue => simp only [ibindOracleM] at hz; supp_cases hz; exact Nat.le_succ _
  | spendSign =>
    simp only [ibindOracleM, simOps, id_eq] at hz
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨_, _, -, _, -, rfl⟩; simp [irecordPlant_nextId]
        · supp_cases hz; exact le_rfl
        · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | present =>
    simp only [ibindOracleM, simOps, id_eq] at hz
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split at hz
        · split at hz
          · supp_cases hz with ⟨_, _, -, _, -, hz⟩
            split at hz
            · split at hz
              · split at hz
                · supp_cases hz with ⟨_, _, -, hz⟩
                  split at hz
                  · split at hz <;> supp_cases hz <;> simp [irecordPlant_nextId]
                  · supp_cases hz; simp [irecordPlant_nextId]
                · supp_cases hz; simp [irecordPlant_nextId]
              · supp_cases hz; simp [irecordPlant_nextId]
            · supp_cases hz; simp [irecordPlant_nextId]
          · supp_cases hz; exact le_rfl
        · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | submit =>
    simp only [ibindOracleM] at hz
    repeat' split at hz
    all_goals (supp_cases hz; exact Nat.le_succ _)
  | refund =>
    simp only [ibindOracleM, simOps, id_eq] at hz
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split at hz
        · supp_cases hz; exact Nat.le_succ _
        · split_ifs at hz
          · supp_cases hz with ⟨_, _, -, rfl⟩; exact Nat.le_succ _
          · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | finalize =>
    simp only [ibindOracleM] at hz
    split at hz
    · split_ifs at hz <;> supp_cases hz <;> exact Nat.le_succ _
    · supp_cases hz; exact Nat.le_succ _
  | corruptClient _ =>
    simp only [ibindOracleM] at hz
    split at hz <;> supp_cases hz <;> exact Nat.le_succ _

section InterleavedEvents

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- First accepted spend in `ρ.accepted` satisfying transcript predicate `pred`. -/
def IBindState.firstChangedWith {w : ℕ}
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : IBindState w V SCtx Origin D) :
    Option (AcceptedSpend (voleActTypes V) SCtx Origin D) :=
  ρ.accepted.find? fun a => pred ρ.notes ρ.revealed ρ.signed a

/-- Candidate `(stmt, π)` for `firstChangedWith pred`. -/
def IBindState.seCandidateWith {w : ℕ} (ck : V.CK) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : IBindState w V SCtx Origin D) : Option (SpendStmt V × V.Pi) :=
  (ρ.firstChangedWith pred).map fun a => (acceptedStmt ck ρ.pk B a, a.pres.2.2.2)

/-- Witness extraction for `firstChangedWith pred`. -/
def IBindState.extractFirstWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : IBindState w V SCtx Origin D) : Option (TrueStatement (spendRel w .full P)) :=
  (ρ.seCandidateWith ck B pred).bind fun xπ =>
    (E crs etd xπ.1 xπ.2).bind fun wt =>
      if h : spendRel w .full P wt xπ.1 then some ⟨(xπ.1, wt), h⟩ else none

/-- Signature-forgery candidate for `firstChangedWith pred`. -/
def IBindState.sigCandidateWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : IBindState w V SCtx Origin D) : Option (TagMsg w V × V.Sg) :=
  (ρ.extractFirstWith w P E ck crs etd B pred).map fun p => (inTag P p, p.val.2.sig)

/-- Commitment-binding collision candidate for `firstChangedWith pred`. -/
def IBindState.collCandidateWith [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : IBindState w V SCtx Origin D) :
    Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  (ρ.extractFirstWith w P E ck crs etd B pred).bind fun p =>
    (ρ.certs.find? fun c => decide (c.tag = inTag P p)).map fun c =>
      ⟨c.tag.1, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn, c.msg, c.opn⟩

/-- Event that `extractFirstWith` opens the honest certified commitment with index `j`. -/
def IBindState.openAtCertWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ) (ρ : IBindState w V SCtx Origin D) : Bool :=
  decide (j ∉ ρ.revealed) &&
    match ρ.extractFirstWith w P E ck crs etd B pred with
    | none => false
    | some p =>
      ρ.certs.any fun c =>
        decide (c.id = j ∧ P.com.com ck c.msg p.val.2.opn = c.tag.1)

/-- Event that `extractFirstWith` opens `ρ.planted = some (m*, c*)` to `m*` while `j ∉ revealed`. -/
def IBindState.openAtPlantedWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ) (ρ : IBindState w V SCtx Origin D) : Bool :=
  decide (j ∉ ρ.revealed) &&
    match ρ.planted, ρ.extractFirstWith w P E ck crs etd B pred with
    | some (m, c), some p => decide (P.com.com ck m p.val.2.opn = c)
    | _, _ => false

omit [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Chal] [DecidableEq V.Pi]
    [DecidableEq Origin] [DecidableEq D] in
private theorem ibindInv_decompose_with [DecidableEq V.Salt] [Inhabited V.Sg]
    {w : ℕ} {P : VoleActPrims w V} (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) {ck : V.CK} {crs : V.CRS} (etd : ExtTrap)
    {pk : V.SPK} (salt : V.Salt)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (isFresh : IBindState w V SCtx Origin D → SpendStmt V × V.Pi → Bool)
    {ρ : IBindState w V SCtx Origin D} (h : IBindInv w P B ck crs pk ρ)
    (hUnrev : ∀ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true →
      bindUnrevealed ρ.notes ρ.revealed a.ctx a.nf)
    (hFresh : ∀ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true →
      isFresh ρ (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) = true)
    (hwin : ∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true) :
    (match ρ.seCandidateWith ck B pred with
      | none => false
      | some xπ => isFresh ρ xπ &&
          Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2) = true ∨
    (let fg := (ρ.sigCandidateWith w P E ck crs etd B pred).getD (dummyForgery P ck salt);
     P.sig.verify pk fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)) = true ∨
    (P.com.toScheme hM).isBindingCollision ck
      ((ρ.collCandidateWith w P E ck crs etd B pred).getD (dummyCollision P ck)) = true ∨
    decide (∃ j < ρ.nextId, ρ.openAtCertWith w P E ck crs etd B pred j = true) = true := by
  obtain ⟨a₀, ha₀, hch₀⟩ := hwin
  cases hfc : ρ.firstChangedWith pred with
  | none =>
    have := List.find?_eq_none.mp hfc a₀ ha₀
    simp [hch₀] at this
  | some a =>
    have ha : a ∈ ρ.accepted := List.mem_of_find?_eq_some hfc
    have hch : pred ρ.notes ρ.revealed ρ.signed a = true := List.find?_some hfc
    have hse : ρ.seCandidateWith ck B pred = some (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) := by
      simp [IBindState.seCandidateWith, hfc]
    have hfr := hFresh a ha hch
    have hunr := hUnrev a ha hch
    have hver : P.nizk.verify crs (acceptedStmt ck ρ.pk B a) a.pres.2.2.2 = true := by
      rw [h.pk_eq]; exact h.acc_ok a ha
    cases hE : E crs etd (acceptedStmt ck ρ.pk B a) a.pres.2.2.2 with
    | none => exact .inl (by simp [hse, hfr, Escapes, hver, hE])
    | some wt =>
      by_cases hrel : spendRel w .full P wt (acceptedStmt ck ρ.pk B a)
      · let p : TrueStatement (spendRel w .full P) := ⟨(acceptedStmt ck ρ.pk B a, wt), hrel⟩
        have hext : ρ.extractFirstWith w P E ck crs etd B pred = some p := by
          simp [IBindState.extractFirstWith, hse, hE, hrel, p]
        cases hcf : ρ.certs.find? fun c => decide (c.tag = inTag P p) with
        | none =>
          refine .inr (.inl ?_)
          have hnot : inTag P p ∉ ρ.certs.map BindCert.tag := by
            intro hm
            obtain ⟨c, hc, hct⟩ := List.mem_map.mp hm
            have := List.find?_eq_none.mp hcf c hc
            simp [hct] at this
          have hvs : P.sig.verify pk (inTag P p) wt.sig = true := by
            have hs := hrel.sig_ok
            simpa only [acceptedStmt, h.pk_eq, comMsg_full, tagMsg_full, inTag, p] using hs
          simp [IBindState.sigCandidateWith, hext, p, hvs, hnot]
        | some cert =>
          have hcm : cert ∈ ρ.certs := List.mem_of_find?_eq_some hcf
          have hct : cert.tag = inTag P p := by
            have hf := List.find?_some hcf
            exact of_decide_eq_true hf
          obtain ⟨hid, hcopn, hrev⟩ := h.certs_ok cert hcm
          let mExt : ComMsg w V := (a.nf, a.ctx, ⟨wt.t, hrel.t_lt⟩)
          have hopen : P.com.com ck mExt wt.opn = cert.tag.1 :=
            (congrArg Prod.fst hct).symm
          by_cases hmeq : mExt = cert.msg
          · refine .inr (.inr (.inr (decide_eq_true ⟨cert.id, hid, ?_⟩)))
            have hnr : cert.id ∉ ρ.revealed := by
              intro hr
              obtain ⟨n, hn, hnid, hnctx, hnnf⟩ := hrev hr
              refine hunr.2 n hn ?_ ?_ (hnid.symm ▸ hr)
              · rw [hnctx, ← hmeq]
              · rw [hnnf, ← hmeq]
            simp only [IBindState.openAtCertWith, hnr, not_false_eq_true, decide_true,
              Bool.true_and, hext, List.any_eq_true, decide_eq_true_eq]
            exact ⟨cert, hcm, rfl, hmeq ▸ hopen⟩
          · refine .inr (.inr (.inl ?_))
            have hcc : ρ.collCandidateWith w P E ck crs etd B pred =
                some ⟨cert.tag.1, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩),
                  p.val.2.opn, cert.msg, cert.opn⟩ := by
              simp [IBindState.collCandidateWith, hext, hcf]
            rw [hcc, Option.getD_some]
            change (P.com.toScheme hM).isBindingCollision ck
              ⟨cert.tag.1, mExt, wt.opn, cert.msg, cert.opn⟩ = true
            simp [Commitment.Scheme.isBindingCollision, HashCommitment.toScheme,
              hmeq, hopen, hcopn]
      · exact .inl (by simp [hse, hfr, Escapes, hver, hE, hrel])

end InterleavedEvents

/-! ### Step 4: Interleaved SE, signature, and direct-binding reductions -/

section InterleavedSeSigColl

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- Generic stateful reduction from `simIBindGame` to `crsSimExtractGame` or
`strongCrsSimExtractGame`. -/
noncomputable def ibindSeRedWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (keys : V.SPK × V.SSK)
    (cand : IBindState w V SCtx Origin D → Option (SpendStmt V × V.Pi)) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : SpendStmt V => V.Pi)
      (IBindState w V SCtx Origin D) V.SPK V.CRS Out (Option (SpendStmt V × V.Pi)) where
  init _ := pure (keys.1, IBindState.empty keys.1)
  handler := ibindOracleM w P B pol ck crs ⟨true, none, none⟩ (seOps P ck keys.2)
  out _ ρ := cand ρ

/-- **Weak SE reduction for `actBindInterleavedAdv_voleAct_le`.** Makes at most `q` queries; does
not invoke `E`, `td`, or `etd`. -/
noncomputable def ibindSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks =>
        (ibindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
          ρ.seCandidateWith ckks.1 B (bindChangedPred B)).adv (A (ckks.1, crs)) crs

/-- **Weak SE reduction for `actBindComInterleavedAdv_voleAct_le`.** Makes at most `q` queries;
does not invoke `E`, `td`, or `etd`. -/
noncomputable def ibindComSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks =>
        (ibindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
          ρ.seCandidateWith ckks.1 B (bindChangedComPred B)).adv (A (ckks.1, crs)) crs

/-- **Strong SE reduction for `actBindPresInterleavedAdv_voleAct_le`.** Makes at most `q` queries;
does not invoke `E`, `td`, or `etd`. -/
noncomputable def ibindPresStrongSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks =>
        (ibindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
          ρ.seCandidateWith ckks.1 B (bindChangedPresPred B)).adv (A (ckks.1, crs)) crs

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_ibindSeRedWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (cand : V.CK → IBindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks => (ibindSeRedWith w P B pol ckks.1 crs ckks.2 (cand ckks.1)).adv
        (A (ckks.1, crs)) crs).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ck, ks⟩ => ?_
  have h := (ibindSeRedWith (Out := Out) w P B pol ck crs ks (cand ck)).isQueryBounded_adv (k := 1)
    (fun qry ρ => by
      cases qry with
      | issue =>
        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        dsimp only; split_ifs <;> exact .pure _ 1
      | rawIssue => exact .pure _ 1
      | spendSign =>
        simp only [ibindSeRedWith, ibindOracleM, seOps]
        split
        · exact .pure _ 1
        · split
          · split_ifs
            · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
            · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | present =>
        simp only [ibindSeRedWith, ibindOracleM, seOps]
        split
        · exact .pure _ 1
        · split
          · split
            · split
              · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
                split
                · split
                  · split
                    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                        ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                      split_ifs <;> exact .pure _ 0
                    · exact .pure _ 0
                  · exact .pure _ 0
                · exact .pure _ 0
              · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | submit =>
        simp only [ibindSeRedWith, ibindOracleM]
        repeat' split
        all_goals exact .pure _ 1
      | refund =>
        simp only [ibindSeRedWith, ibindOracleM, seOps]
        split
        · exact .pure _ 1
        · split
          · split
            · exact .pure _ 1
            · split_ifs
              · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
              · exact .pure _ 1
          · exact .pure _ 1
      | finalize =>
        simp only [ibindSeRedWith, ibindOracleM]
        split
        · split_ifs <;> exact .pure _ 1
        · exact .pure _ 1
      | corruptClient _ =>
        simp only [ibindSeRedWith, ibindOracleM]
        split <;> exact .pure _ 1)
    (hA (ck, crs)) crs
  rwa [Nat.one_mul] at h

/-- `ibindSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (ibindSeReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_ibindSeRedWith w P B pol
    (fun ck ρ => ρ.seCandidateWith ck B (bindChangedPred B)) hA crs

/-- `ibindComSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindComSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (ibindComSeReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_ibindSeRedWith w P B pol
    (fun ck ρ => ρ.seCandidateWith ck B (bindChangedComPred B)) hA crs

/-- `ibindPresStrongSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindPresStrongSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (ibindPresStrongSeReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_ibindSeRedWith w P B pol
    (fun ck ρ => ρ.seCandidateWith ck B (bindChangedPresPred B)) hA crs

/-- Generic stateful reduction from `simIBindGame` to `sigGame P.sig`. -/
noncomputable def ibindSigRedWith [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (salt : V.Salt)
    (cand : IBindState w V SCtx Origin D → Option (TagMsg w V × V.Sg)) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : TagMsg w V => V.Sg)
      (IBindState w V SCtx Origin D) V.SPK V.SPK Out (TagMsg w V × V.Sg) where
  init pk := pure (pk, IBindState.empty pk)
  handler := ibindOracleM w P B pol ck crs ⟨true, none, none⟩ (sigOps P ck crs td)
  out _ ρ := (cand ρ).getD (dummyForgery P ck salt)

/-- **EUF-CMA signature reduction for `actBindInterleavedAdv_voleAct_le`.** Makes at most `q`
signing queries; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
        ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B (bindChangedPred B)).adv
        (A (s.1, s.2.1.1.1)) pk

/-- **EUF-CMA signature reduction for `actBindComInterleavedAdv_voleAct_le`.** Makes at most `q`
signing queries; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindComSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
        ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B (bindChangedComPred B)).adv
        (A (s.1, s.2.1.1.1)) pk

/-- **EUF-CMA signature reduction for `actBindPresInterleavedAdv_voleAct_le`.** Makes at most `q`
signing queries; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindPresSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
        ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B (bindChangedPresPred B)).adv
        (A (s.1, s.2.1.1.1)) pk

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_ibindSigRedWith [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (cand : V.CK → V.CRS → ExtTrap → IBindState w V SCtx Origin D → Option (TagMsg w V × V.Sg))
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2
        (cand s.1 s.2.1.1.1 s.2.1.2)).adv (A (s.1, s.2.1.1.1)) pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun s => ?_
  have h := (ibindSigRedWith (Out := Out) w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2
    (cand s.1 s.2.1.1.1 s.2.1.2)).isQueryBounded_adv (k := 1) (fun qry ρ => by
      cases qry with
      | issue =>
        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
        dsimp only; split_ifs <;> exact .pure _ 0
      | rawIssue => exact .pure _ 1
      | spendSign =>
        simp only [ibindSigRedWith, ibindOracleM, sigOps]
        split
        · exact .pure _ 1
        · split
          · split_ifs
            · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
            · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | present =>
        simp only [ibindSigRedWith, ibindOracleM, sigOps]
        split
        · exact .pure _ 1
        · split
          · split
            · split
              · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                split
                · split
                  · split
                    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
                      split_ifs <;> exact .pure _ 0
                    · exact .pure _ 1
                  · exact .pure _ 1
                · exact .pure _ 1
              · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | submit =>
        simp only [ibindSigRedWith, ibindOracleM]
        repeat' split
        all_goals exact .pure _ 1
      | refund =>
        simp only [ibindSigRedWith, ibindOracleM, sigOps]
        split
        · exact .pure _ 1
        · split
          · split
            · exact .pure _ 1
            · split_ifs
              · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
              · exact .pure _ 1
          · exact .pure _ 1
      | finalize =>
        simp only [ibindSigRedWith, ibindOracleM]
        split
        · split_ifs <;> exact .pure _ 1
        · exact .pure _ 1
      | corruptClient _ =>
        simp only [ibindSigRedWith, ibindOracleM]
        split <;> exact .pure _ 1)
    (hA (s.1, s.2.1.1.1)) pk
  rwa [Nat.one_mul] at h

/-- `ibindSigReduction` makes at most `q` signing queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (ibindSigReduction w P seSetup E B pol A pk).IsQueryBounded q :=
  isQueryBounded_ibindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidateWith w P E ck crs etd B (bindChangedPred B)) hA pk

/-- `ibindComSigReduction` makes at most `q` signing queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindComSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (ibindComSigReduction w P seSetup E B pol A pk).IsQueryBounded q :=
  isQueryBounded_ibindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidateWith w P E ck crs etd B (bindChangedComPred B)) hA pk

/-- `ibindPresSigReduction` makes at most `q` signing queries when `A` makes at most `q`. -/
theorem isQueryBounded_ibindPresSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (ibindPresSigReduction w P seSetup E B pol A pk).IsQueryBounded q :=
  isQueryBounded_ibindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidateWith w P E ck crs etd B (bindChangedPresPred B)) hA pk

/-- **Direct commitment-binding reduction for `actBindInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindCollReduction [DecidableEq V.Salt] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B (bindChangedPred B)).getD
          (dummyCollision P ck))

/-- **Direct commitment-binding reduction for `actBindComInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindComCollReduction [DecidableEq V.Salt] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B (bindChangedComPred B)).getD
          (dummyCollision P ck))

/-- **Direct commitment-binding reduction for `actBindPresInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindPresCollReduction [DecidableEq V.Salt] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B (bindChangedPresPred B)).getD
          (dummyCollision P ck))

private theorem eval_simIBind_eq_seRed_with [DecidableEq V.CK] [DecidableEq V.SPK] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (cand : IBindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun _ ρ => match cand ρ with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2)).run A) =
      ProbComp.eval (((ibindSeRedWith w P B pol ck crs keys cand).game
        (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).run A) := by
  have hred : ∀ q (st : IBindState w V SCtx Origin D × List (SpendStmt V)),
      ((ibindSeRedWith (Out := Out) w P B pol ck crs keys cand).game
        (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((ibindSeRedWith (Out := Out) w P B pol ck crs keys cand).handler q st.1).runState
          (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle).run st.2 :=
    fun _ _ => rfl
  have hse : ∀ (x : SpendStmt V) (log : List (SpendStmt V)),
      ((crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle x).run log =
        (P.nizk.simProve crs td x >>= fun π => pure (π, x :: log)) := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent _ _ (fun ρ => (ρ, ρ.simLog)) ?_ ?_
    (fun _ ρ => by
      dsimp only [simIBindGame, Reduction.game, ibindSeRedWith, crsSimExtractGame]
      cases cand ρ <;> rfl) A
  · simp [simIBindGame, Reduction.game, ibindSeRedWith, crsSimExtractGame, IBindState.empty,
      PMF.pure_map]
  · intro q ρ
    simp only [OracleGame.oracleLaw, simIBindGame, hred]
    cases q with
    | issue =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map, IBindState.recordPlant]
    | rawIssue => simp [ibindSeRedWith, ibindOracleM, PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, hse, bind_assoc, pure_bind, map_bind, map_pure,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map, IBindState.recordPlant])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq, IBindState.recordPlant,
        reduceCtorEq, ↓reduceIte]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        split
        · split
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hse, bind_assoc,
              pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
              congrArg _ (funext fun _ => ?_)))
            split
            · split
              · split
                · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
                    ProbComp.eval_bind, PMF.map_bind]
                  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                  split_ifs <;> simp [PMF.pure_map]
                · simp [PMF.pure_map]
              · simp [PMF.pure_map]
            · simp [PMF.pure_map]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | submit =>
      simp only [ibindSeRedWith, ibindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | refund sh r =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq]
      cases ρ.subHandles[sh]? with
      | none => simp [PMF.pure_map]
      | some h =>
        dsimp only
        rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => simp [PMF.pure_map]
        | some hp =>
          dsimp only
          split_ifs
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by simp [PMF.pure_map]))
          · simp [PMF.pure_map]
    | finalize i u =>
      simp only [ibindSeRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      dsimp only
      split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [ibindSeRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _ <;> simp [PMF.pure_map]

private theorem eval_simIBind_eq_strongSeRed_with [DecidableEq V.CK] [DecidableEq V.SPK]
    {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (cand : IBindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun _ ρ => match cand ρ with
          | none => false
          | some xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed) &&
              Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2)).run A) =
      ProbComp.eval (((ibindSeRedWith w P B pol ck crs keys cand).game
        (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).run A) := by
  have hred : ∀ q (st : IBindState w V SCtx Origin D × List (SpendStmt V × V.Pi)),
      ((ibindSeRedWith (Out := Out) w P B pol ck crs keys cand).game
        (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((ibindSeRedWith (Out := Out) w P B pol ck crs keys cand).handler q st.1).runState
          (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle).run st.2 :=
    fun _ _ => rfl
  have hse : ∀ (x : SpendStmt V) (log : List (SpendStmt V × V.Pi)),
      ((strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle x).run log =
        (P.nizk.simProve crs td x >>= fun π => pure (π, (x, π) :: log)) := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent _ _
    (fun ρ => (ρ, signedProofLog ck ρ.pk B ρ.signed)) ?_ ?_
    (fun _ ρ => by
      dsimp only [simIBindGame, Reduction.game, ibindSeRedWith, strongCrsSimExtractGame]
      cases cand ρ <;> rfl) A
  · simp [simIBindGame, Reduction.game, ibindSeRedWith, strongCrsSimExtractGame, IBindState.empty,
      signedProofLog, PMF.pure_map]
  · intro q ρ
    simp only [OracleGame.oracleLaw, simIBindGame, hred]
    cases q with
    | issue =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map, IBindState.recordPlant]
    | rawIssue => simp [ibindSeRedWith, ibindOracleM, PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, hse, bind_assoc, pure_bind, map_bind, map_pure,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
            congrArg _ (funext fun _ => by
              simp [PMF.pure_map, IBindState.recordPlant, signedProofLog, signedStmt, spendStmt])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq, IBindState.recordPlant,
        reduceCtorEq, ↓reduceIte]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        split
        · split
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hse, bind_assoc,
              pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
              congrArg _ (funext fun _ => ?_)))
            split
            · split
              · split
                · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
                    ProbComp.eval_bind, PMF.map_bind]
                  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                  split_ifs <;>
                    simp [PMF.pure_map, signedProofLog, signedStmt, spendStmt]
                · simp [PMF.pure_map, signedProofLog, signedStmt, spendStmt]
              · simp [PMF.pure_map, signedProofLog, signedStmt, spendStmt]
            · simp [PMF.pure_map, signedProofLog, signedStmt, spendStmt]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | submit =>
      simp only [ibindSeRedWith, ibindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | refund sh r =>
      simp only [ibindSeRedWith, ibindOracleM, simOps, seOps, id_eq]
      cases ρ.subHandles[sh]? with
      | none => simp [PMF.pure_map]
      | some h =>
        dsimp only
        rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => simp [PMF.pure_map]
        | some hp =>
          dsimp only
          split_ifs
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by simp [PMF.pure_map]))
          · simp [PMF.pure_map]
    | finalize i u =>
      simp only [ibindSeRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      dsimp only
      split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [ibindSeRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _ <;> simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
private theorem imap_sigRed_present [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (ρ : IBindState w V SCtx Origin D) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (s r : ℕ) :
    (ProbComp.eval ((fun z => (z.1, (keys, z.2))) <$>
        ibindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td keys.2 none false none) (.present i sctx req params s r) ρ)).map
        (Prod.map id fun st : (V.SPK × V.SSK) × IBindState w V SCtx Origin D =>
          (st.2, (st.1, st.2.certs.map BindCert.tag))) =
      ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
        ((ibindOracleM w P B pol ck crs ⟨true, none, none⟩ (sigOps P ck crs td)
          (.present i sctx req params s r) ρ).runState
            (sigGame P.sig).oracle).run (keys, ρ.certs.map BindCert.tag)) := by
  have hsigO : ∀ m st, ((sigGame P.sig).oracle m).run st =
      (sigGame P.sig).oracle m st := fun _ _ => rfl
  simp only [ibindOracleM, simOps, sigOps, id_eq, IBindState.recordPlant, reduceCtorEq, ↓reduceIte]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | _ | _
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    swap
    · simp [PMF.pure_map]
    dsimp only
    split
    · split
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
          congrArg _ (funext fun _ => ?_)))
        split
        · split
          · split
            · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hsigO]
              simp only [sigGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
                PMF.map_bind]
              refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
              split_ifs <;> simp [PMF.pure_map]
            · simp [PMF.pure_map]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
      · simp [PMF.pure_map]
    · simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
private theorem eval_simIBind_eq_sigRed_with [DecidableEq V.Salt] [Inhabited V.Sg] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (salt : V.Salt)
    (cand : IBindState w V SCtx Origin D → Option (TagMsg w V × V.Sg))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (cand ρ).getD (dummyForgery P ck salt)
            P.sig.verify keys.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run A) =
      ProbComp.eval
        (((ibindSigRedWith w P B pol ck crs td salt cand).game (sigGame P.sig)).run A) := by
  let G₀ : OracleGame _ ((V.SPK × V.SSK) × IBindState w V SCtx Origin D) V.SPK Out :=
    { init := P.sig.keyGen >>= fun keys => pure (keys.1, (keys, IBindState.empty keys.1))
      oracle := fun q st =>
        (fun z => (z.1, (st.1, z.2))) <$>
          ibindOracleM w P B pol ck crs ⟨true, none, none⟩
            (simOps P ck crs td st.1.2 none false none) q st.2
      finish := fun _ st =>
        let fg := (cand st.2).getD (dummyForgery P ck salt)
        P.sig.verify st.1.1 fg.1 fg.2 && decide (fg.1 ∉ st.2.certs.map BindCert.tag) }
  have hlhs : ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (cand ρ).getD (dummyForgery P ck salt)
            P.sig.verify keys.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run A) =
      ProbComp.eval (G₀.run A) := by
    simp only [OracleGame.run, G₀, simIBindGame, bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => ?_)
    let Gk : OracleGame _ ((V.SPK × V.SSK) × IBindState w V SCtx Origin D) V.SPK Out :=
      { init := pure (keys.1, (keys, IBindState.empty keys.1))
        oracle := G₀.oracle
        finish := G₀.finish }
    have hr := OracleGame.eval_run_eq_of_represent
      (simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun o ρ => G₀.finish o (keys, ρ)))
      Gk (fun ρ => (keys, ρ))
      (by simp [simIBindGame, Gk, PMF.pure_map])
      (fun q ρ => by simp [OracleGame.oracleLaw, simIBindGame, Gk, G₀, ProbComp.eval_map]; rfl)
      (fun _ _ => rfl) A
    simpa only [OracleGame.run, simIBindGame, Gk, G₀, pure_bind, ProbComp.eval_bind] using hr
  rw [hlhs]
  have hred : ∀ q st,
      ((ibindSigRedWith (Out := Out) w P B pol ck crs td salt cand).game
        (sigGame P.sig)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((ibindSigRedWith (Out := Out) w P B pol ck crs td salt cand).handler q st.1).runState
          (sigGame P.sig).oracle).run st.2 := fun _ _ => rfl
  have hsigO : ∀ m s, ((sigGame P.sig).oracle m).run s =
      (sigGame P.sig).oracle m s := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent G₀
    ((ibindSigRedWith (Out := Out) w P B pol ck crs td salt cand).game (sigGame P.sig))
    (fun st => (st.2, (st.1, st.2.certs.map BindCert.tag))) ?_ ?_ (fun _ _ => rfl) A
  · simp only [G₀, Reduction.game, ibindSigRedWith, sigGame, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q ⟨keys, ρ⟩
    simp only [OracleGame.oracleLaw, G₀, hred]
    cases q with
    | issue =>
      simp only [ibindSigRedWith, ibindOracleM, simOps, sigOps, id_eq, IBindState.recordPlant,
        reduceCtorEq, ↓reduceIte, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
        StateT.run_lift, hsigO]
      simp only [sigGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map]
    | rawIssue => simp [ibindSigRedWith, ibindOracleM, PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [ibindSigRedWith, ibindOracleM, simOps, sigOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map, IBindState.recordPlant])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      exact imap_sigRed_present w P B pol ck crs td keys ρ i sctx req params s r
    | submit =>
      simp only [ibindSigRedWith, ibindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | refund sh r =>
      simp only [ibindSigRedWith, ibindOracleM, simOps, sigOps, id_eq]
      cases ρ.subHandles[sh]? with
      | none => simp [PMF.pure_map]
      | some h =>
        dsimp only
        rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => simp [PMF.pure_map]
        | some hp =>
          dsimp only
          split_ifs
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hsigO]
            simp only [sigGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by simp [PMF.pure_map]))
          · simp [PMF.pure_map]
    | finalize i u =>
      simp only [ibindSigRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      dsimp only
      split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [ibindSigRedWith, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ | _ <;> simp [PMF.pure_map]

end InterleavedSeSigColl

/-! ### Step 5: Interleaved single-query hiding + binding hop -/

section InterleavedOpenHop

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- Generic single-query commitment-hiding reduction for `interleavedSpendSignGame`. -/
noncomputable def ibindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  fun ck =>
    match q with
    | 0 => pure false
    | k + 1 => do
      let s ← ProbOracleComp.sample seSetup
      let ks ← ProbOracleComp.sample P.sig.keyGen
      let j ← ProbOracleComp.sample (ProbComp.unifFin k)
      let z ← (ProbOracleComp.simulateState
        (ibindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
          (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val))
        (A (ck, s.1.1) ks.1)).run (IBindState.empty ks.1)
      pure (z.2.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)

/-- **Single-query commitment-hiding reduction for `actBindInterleavedAdv_voleAct_le`.** Makes at
most `1` `hideGame` query; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  ibindHideReductionWith w hw P seSetup E B pol (bindChangedPred B) q A

/-- **Single-query commitment-hiding reduction for `actBindComInterleavedAdv_voleAct_le`.** Makes
at most `1` `hideGame` query; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindComHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  ibindHideReductionWith w hw P seSetup E B pol (bindChangedComPred B) q A

/-- **Single-query commitment-hiding reduction for `actBindPresInterleavedAdv_voleAct_le`.** Makes
at most `1` `hideGame` query; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindPresHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  ibindHideReductionWith w hw P seSetup E B pol (bindChangedPresPred B) q A

/-- Generic planted-commitment binding reduction for `interleavedSpendSignGame`. -/
noncomputable def ibindOpenCollReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    match q with
    | 0 => pure (dummyCollision P ck)
    | k + 1 =>
      seSetup >>= fun s => P.sig.keyGen >>= fun ks => ProbComp.unifFin k >>= fun j =>
        (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
          (some (flipMsg hw)) (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
          pure <| match z.2.planted, z.2.extractFirstWith w P E ck s.1.1 s.2 B pred with
            | some (m, c), some p => ⟨c, m, p.val.2.opn, flipMsg hw m, z.2.plantedOpn⟩
            | _, _ => dummyCollision P ck

/-- **Planted-commitment binding reduction for `actBindInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindOpenCollReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  ibindOpenCollReductionWith w hw P seSetup E B pol (bindChangedPred B) q A

/-- **Planted-commitment binding reduction for `actBindComInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindComOpenCollReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  ibindOpenCollReductionWith w hw P seSetup E B pol (bindChangedComPred B) q A

/-- **Planted-commitment binding reduction for `actBindPresInterleavedAdv_voleAct_le`.** Invokes
`seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def ibindPresOpenCollReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  ibindOpenCollReductionWith w hw P seSetup E B pol (bindChangedPresPred B) q A

private def ihideBudget (j n : ℕ) : ℕ := if j < n then 0 else 1

private theorem ibudget_mono_nextId {j n₀ n₁ : ℕ} (h : n₀ ≤ n₁) :
    ihideBudget j n₁ ≤ ihideBudget j n₀ := by
  unfold ihideBudget; split_ifs <;> omega

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_ibindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (ibindHideReductionWith w hw P seSetup E B pol pred q A ck).IsQueryBounded 1 := by
  cases q with
  | zero => exact .pure false 1
  | succ k =>
    simp only [ibindHideReductionWith]
    refine ProbOracleComp.isCostBounded_sample_bind fun s =>
      ProbOracleComp.isCostBounded_sample_bind fun ks =>
        ProbOracleComp.isCostBounded_sample_bind fun j => ?_
    have hcommit : ∀ {β : Type} (id : ℕ) (msg : ComMsg w V)
        (cont : V.Com × V.Opn × V.Opn →
          ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) β),
        (∀ x, (cont x).IsQueryBounded (ihideBudget j.val (id + 1))) →
        ((hideOps hw P ck s.1.1 s.1.2 ks.2 j.val).commitAt id msg >>= cont).IsQueryBounded
          (ihideBudget j.val id) := by
      intro β id msg cont hc
      simp only [hideOps]
      by_cases hid : id = j.val
      · subst hid
        have h0 : ¬(j.val < j.val) := Nat.lt_irrefl j.val
        have h1 : j.val < j.val + 1 := Nat.lt_succ_self j.val
        simp only [ihideBudget, ↓reduceIte, h0, bind_assoc, pure_bind]
        refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun c => ?_
        simpa only [ihideBudget, h1, ↓reduceIte] using hc (c, default, default)
      · simp only [hid, ↓reduceIte, bind_assoc, pure_bind]
        exact ProbOracleComp.isCostBounded_sample_bind fun o =>
          (hc _).mono (ibudget_mono_nextId (Nat.le_succ id))
    have hsim := isimulateState_isQueryBounded_once
      (ibindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
        (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val))
      (fun ρ => j.val < ρ.nextId)
      (fun qry ρ {β} cont hk => by
        have hk' : ∀ x, (cont x).IsQueryBounded (ihideBudget j.val x.2.nextId) := hk
        have hkp : ∀ x, x.2.nextId = ρ.nextId + 1 →
            (cont x).IsQueryBounded (ihideBudget j.val (ρ.nextId + 1)) := fun x hx => hx ▸ hk' x
        change (_ >>= cont).IsQueryBounded (ihideBudget j.val ρ.nextId)
        cases qry with
        | issue =>
          simp only [ibindOracleM, bind_assoc]
          refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
            hcommit ρ.nextId _ _ fun ⟨_, _, _⟩ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          split <;> (rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId]))
        | rawIssue => simp only [ibindOracleM, pure_bind]; exact hk' _
        | spendSign =>
          simp only [ibindOracleM]
          split
          · rw [pure_bind]; exact hk' _
          · split
            · split
              · split
                · simp only [bind_assoc]
                  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    hcommit ρ.nextId _ _ fun ⟨_, _, _⟩ =>
                      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                  rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId])
                · rw [pure_bind]; exact (hk' _).mono (ibudget_mono_nextId (Nat.le_succ _))
              · rw [pure_bind]; exact hk' _
            · rw [pure_bind]; exact hk' _
        | present =>
          simp only [ibindOracleM]
          split
          · rw [pure_bind]; exact hk' _
          · split
            · split
              · split
                · simp only [bind_assoc]
                  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    hcommit ρ.nextId _ _ fun ⟨_, _, _⟩ =>
                      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                  split
                  · split
                    · split
                      · simp only [bind_assoc]
                        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                        split
                        · split <;> (rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId]))
                        · rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId])
                      · rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId])
                    · rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId])
                  · rw [pure_bind]; exact hkp _ (by simp [irecordPlant_nextId])
                · rw [pure_bind]; exact (hk' _).mono (ibudget_mono_nextId (Nat.le_succ _))
              · rw [pure_bind]; exact hk' _
            · rw [pure_bind]; exact hk' _
        | submit =>
          simp only [ibindOracleM]
          repeat' split
          all_goals (rw [pure_bind]; exact hk' _)
        | refund =>
          simp only [ibindOracleM, hideOps]
          split
          · rw [pure_bind]; exact hk' _
          · split
            · split
              · rw [pure_bind]; exact hk' _
              · split
                · simp only [bind_assoc, pure_bind]
                  exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_sample_bind fun _ => hk' _
                · rw [pure_bind]; exact hk' _
            · rw [pure_bind]; exact hk' _
        | finalize =>
          simp only [ibindOracleM]
          split
          · split_ifs <;> (rw [pure_bind]; exact hk' _)
          · rw [pure_bind]; exact hk' _
        | corruptClient _ =>
          simp only [ibindOracleM]
          split <;> (rw [pure_bind]; exact hk' _))
      (A (ck, s.1.1) ks.1) (IBindState.empty ks.1)
    have h0 : (if j.val < (IBindState.empty (w := w) (V := V) (SCtx := SCtx) (Origin := Origin)
        (D := D) ks.1).nextId then 0 else 1) = 1 := by simp [IBindState.empty]
    rw [h0] at hsim
    have hb := hsim.bind fun z =>
      OracleComp.IsCostBounded.pure (z.2.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val) 0
    exact hb.mono (le_of_eq (Nat.add_zero 1))

/-- **`ibindHideReduction` makes at most `1` `hideGame` query.** -/
theorem isQueryBounded_ibindHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (ibindHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_ibindHideReductionWith w hw P seSetup E B pol _ q A ck

/-- **`ibindComHideReduction` makes at most `1` `hideGame` query.** -/
theorem isQueryBounded_ibindComHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (ibindComHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_ibindHideReductionWith w hw P seSetup E B pol _ q A ck

/-- **`ibindPresHideReduction` makes at most `1` `hideGame` query.** -/
theorem isQueryBounded_ibindPresHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (ibindPresHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_ibindHideReductionWith w hw P seSetup E B pol _ q A ck

private def ieraseSlotOpn (j : ℕ) :
    InterleavedSlot (voleActTypes V) → InterleavedSlot (voleActTypes V)
  | .empty => .empty
  | .live id ctx cred => .live id ctx (if id = j then { cred with opn := default } else cred)
  | .pending id' ctx ps => .pending id' ctx (if id' = j then { ps with opn' := default } else ps)

private def ieraseHonestOpn {w : ℕ} (j : ℕ) (hp : IBindHonest w V) : IBindHonest w V :=
  if hp.id = j then { hp with opn := default } else hp

private def ieraseCertOpn {w : ℕ} (j : ℕ) (c : BindCert w V) : BindCert w V :=
  if c.id = j then { c with opn := default } else c

private def ieraseOpn {w : ℕ} (j : ℕ) (ρ : IBindState w V SCtx Origin D) :
    IBindState w V SCtx Origin D :=
  { ρ with
    clients := ρ.clients.map (ieraseSlotOpn j)
    honestSpends := ρ.honestSpends.map (ieraseHonestOpn j)
    certs := ρ.certs.map (ieraseCertOpn j) }

omit [DecidableEq V.Chal] in
/-- Hop 5a: drop `credOpens` (exact under `IBindInv`). -/
private theorem eval_idrop_checkOpens {Out : Type} {w : ℕ} {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (fin : Out → IBindState w V SCtx Origin D → Bool)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none fin).run
        A) =
      ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin).run
        A) := by
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (simIBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none fin)
    (simIBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin)
    id (IBindInv w P B ck crs keys.1)
    (by simp [simIBindGame, Prod.map_id])
    (fun ps hps => by
      simp only [simIBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps
      exact ⟨rfl, by simp [IBindState.empty], by simp [IBindState.empty],
        by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
        by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
        by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
        by simp [IBindState.empty]⟩)
    (fun q ρ hρ => ⟨?_, ibindInv_step hsig B pol ck crs td hkeys q hρ⟩) A
  · rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]; rfl
  · simp only [Prod.map_id, PMF.map_id, id_eq, OracleGame.oracleLaw, simIBindGame]
    cases q with
    | spendSign i sctx req params s =>
      simp only [ibindOracleM, Bool.false_eq_true, false_implies, true_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => rfl
      | some sb =>
        dsimp only
        rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
        have hop := (hρ.live_ok id ctx cred (List.mem_of_getElem? hci)).2.1
        dsimp only
        by_cases hs : s ≤ (vcredBal w cred).val
        · rw [ite_eq_left hs, ite_eq_left hs]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left ⟨hop, hok⟩, dite_eq_left hok]
          · rw [dite_eq_right (fun h => hok h.2), dite_eq_right hok]
        · rw [ite_eq_right hs, ite_eq_right hs]
    | present i sctx req params s r =>
      simp only [ibindOracleM, Bool.false_eq_true, false_implies, true_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => rfl
      | some sb =>
        dsimp only
        rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
        have hop := (hρ.live_ok id ctx cred (List.mem_of_getElem? hci)).2.1
        dsimp only
        by_cases hu : ((vcredBal w cred).update s r).isSome = true
        · rw [ite_eq_left hu, ite_eq_left hu]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left ⟨hop, hok⟩, dite_eq_left hok]
          · rw [dite_eq_right (fun h => hok h.2), dite_eq_right hok]
        · rw [ite_eq_right hu, ite_eq_right hu]
    | _ => rfl

omit [DecidableEq V.Chal] in
/-- Hop 5b: mask `corruptClient` on `j` (exact on `openAtCertWith j` via `IdenticalUntilBad`). -/
private theorem eval_imask_corrupt_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    let fin : Out → IBindState w V SCtx Origin D → Bool :=
      fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin).run
        A) true =
      ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none
        fin).run A) true := by
  dsimp only
  let G (mid : Option ℕ) :=
    simIBindGame (Out := Out) w P B pol ck crs td keys ⟨false, mid, none⟩ false none
      (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)
  rw [OracleGame.eval_run_true, OracleGame.eval_run_true]
  refine OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad (G none) (G (some j))
    (fun ρ => j ∈ ρ.revealed) rfl ?_ A _ fun z hz => ?_
  · have hmono (mid : Option ℕ) (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
        (ρ : IBindState w V SCtx Origin D) (hj : j ∈ ρ.revealed) :
        ∀ x ∈ ((G mid).oracleLaw q ρ).support, j ∈ x.2.revealed := by
      intro x hx
      cases q with
      | issue =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hx
        supp_cases hx with ⟨_, _, -, _, _, -, hx⟩
        split at hx <;> supp_cases hx <;> simpa [irecordPlant_revealed] using hj
      | rawIssue =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hx
        supp_cases hx; exact hj
      | spendSign =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hx
        split at hx
        · supp_cases hx; exact hj
        · split at hx
          · split_ifs at hx
            · supp_cases hx with ⟨_, _, -, _, -, rfl⟩
              simpa [irecordPlant_revealed] using hj
            · supp_cases hx; exact hj
            · supp_cases hx; exact hj
          · supp_cases hx; exact hj
      | present =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hx
        split at hx
        · supp_cases hx; exact hj
        · split at hx
          · split at hx
            · split at hx
              · supp_cases hx with ⟨_, _, -, _, -, hx⟩
                split at hx
                · split at hx
                  · split at hx
                    · supp_cases hx with ⟨_, _, -, hx⟩
                      split at hx
                      · split at hx <;> supp_cases hx <;> simpa [irecordPlant_revealed] using hj
                      · supp_cases hx; simpa [irecordPlant_revealed] using hj
                    · supp_cases hx; simpa [irecordPlant_revealed] using hj
                  · supp_cases hx; simpa [irecordPlant_revealed] using hj
                · supp_cases hx; simpa [irecordPlant_revealed] using hj
              · supp_cases hx; exact hj
            · supp_cases hx; exact hj
          · supp_cases hx; exact hj
      | submit =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hx
        repeat' split at hx
        all_goals (supp_cases hx; exact hj)
      | refund =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hx
        split at hx
        · supp_cases hx; exact hj
        · split at hx
          · split at hx
            · supp_cases hx; exact hj
            · split_ifs at hx
              · supp_cases hx with ⟨_, _, -, rfl⟩; exact hj
              · supp_cases hx; exact hj
          · supp_cases hx; exact hj
      | finalize =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hx
        split at hx
        · split_ifs at hx <;> supp_cases hx <;> exact hj
        · supp_cases hx; exact hj
      | corruptClient i =>
        simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hx
        split at hx <;> supp_cases hx
        · exact Finset.mem_insert_of_mem hj
        · exact hj
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, hmono none, hmono (some j)⟩
    intro q ρ _ a ρ' hnot
    cases q with
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM]
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
      by_cases hid : j = id
      · subst hid
        have hz (mid : Option ℕ) :
            ProbComp.eval (pure (some (if mid = some j then { cred with opn := default } else cred),
              { ρ with revealed := insert j ρ.revealed })) (a, ρ') = 0 := by
          refine (PMF.apply_eq_zero_iff _ _).mpr fun hm => hnot ?_
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
          obtain ⟨-, rfl⟩ := Prod.mk.inj hm
          exact Finset.mem_insert_self j ρ.revealed
        exact (hz none).trans (hz (some j)).symm
      · simp [hid]
    | _ => rfl
  · simp only [Set.mem_ofPred_eq, simIBindGame, IBindState.openAtCertWith, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    exact hz.1

omit [DecidableEq V.Chal] in
/-- Hop 5c (part 1): recording `planted` at `j` does not alter `openAtCertWith j`. -/
private theorem eval_itrack_planted_eq_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) =
      ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) := by
  let dropP (ρ : IBindState w V SCtx Origin D) : IBindState w V SCtx Origin D :=
    { ρ with planted := none, plantedOpn := default }
  let G (pid : Option ℕ) :=
    simIBindGame (Out := Out) w P B pol ck crs td keys ⟨false, some j, pid⟩ false none
      (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)
  refine OracleGame.eval_run_eq_of_represent (G (some j)) (G none) dropP ?_ ?_ (fun _ _ => rfl) A
  · simp [G, simIBindGame, IBindState.empty, dropP, PMF.pure_map]
  · intro q ρ
    cases q with
    | issue =>
      by_cases hj : j = ρ.nextId <;>
        (simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, simCommitAt, id_eq,
          IBindState.recordPlant, dropP, Option.some.injEq, hj, Bool.false_eq_true, reduceCtorEq,
          ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind];
         refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
           congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))));
         split_ifs <;> simp [PMF.pure_map])
    | rawIssue =>
      simp [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, dropP, PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq, dropP,
        Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        by_cases hs : s ≤ (vcredBal w cred).val
        · rw [ite_eq_left hs, ite_eq_left hs]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left hok, dite_eq_left hok]
            by_cases hj : j = ρ.nextId <;>
              (simp only [simCommitAt, IBindState.recordPlant, Option.some.injEq, hj,
                Bool.false_eq_true, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind,
                ProbComp.eval_bind, PMF.map_bind];
               refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                 congrArg _ (funext fun _ => by simp [PMF.pure_map]))))
          · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
        · rw [ite_eq_right hs, ite_eq_right hs]; simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq, dropP,
        Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        swap
        · simp [PMF.pure_map]
        dsimp only
        by_cases hupd : ((vcredBal w cred).update s r).isSome = true
        · rw [ite_eq_left hupd, ite_eq_left hupd]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left hok, dite_eq_left hok]
            by_cases hj : j = ρ.nextId <;>
              (simp only [simCommitAt, IBindState.recordPlant, Option.some.injEq, hj,
                Bool.false_eq_true, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind,
                ProbComp.eval_bind, PMF.map_bind];
               refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                 congrArg _ (funext fun _ => ?_)));
               split
               · split
                 · split
                   · simp only [ProbComp.eval_bind, PMF.map_bind]
                     refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                     split_ifs <;> simp [PMF.pure_map]
                   · simp [PMF.pure_map]
                 · simp [PMF.pure_map]
               · simp [PMF.pure_map])
          · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
        · rw [ite_eq_right hupd, ite_eq_right hupd]; simp [PMF.pure_map]
    | submit =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, dropP]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | refund sh r =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq, dropP]
      cases ρ.subHandles[sh]? with
      | none => simp [PMF.pure_map]
      | some h =>
        dsimp only
        rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => simp [PMF.pure_map]
        | some hp =>
          dsimp only
          split_ifs
          · simp only [ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by simp [PMF.pure_map]))
          · simp [PMF.pure_map]
    | finalize i u =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, dropP]
      rcases ρ.clients[i]? with _ | _ | _ | _
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      · simp [PMF.pure_map]
      dsimp only
      split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, dropP]
      rcases ρ.clients[i]? with _ | _ | _ | _ <;> simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
/-- Hop 5c: track `planted` at `j`, and weaken `openAtCertWith j` to `openAtPlantedWith j`. -/
private theorem eval_itrack_planted_le_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) true ≤
      ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
        (fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j)).run A) true := by
  rw [← eval_itrack_planted_eq_with w P E B pol ck crs td etd keys pred j A]
  let PInv (ρ : IBindState w V SCtx Origin D) : Prop :=
    (∀ hp ∈ ρ.honestSpends,
      hp.id < ρ.nextId ∧ (hp.id = j → ρ.planted = some (hp.msg, hp.pres.2.2.1))) ∧
    (∀ c ∈ ρ.certs, c.id < ρ.nextId ∧ (c.id = j → ρ.planted = some (c.msg, c.tag.1)))
  have hkeep : ∀ {ρ ρ₁ : IBindState w V SCtx Origin D}, PInv ρ →
      ρ₁.planted = ρ.planted →
      ∀ (m : ComMsg w V) (cm : V.Com) (oS : V.Opn),
        let pl := (ρ₁.recordPlant (some j) ρ.nextId m cm oS).planted
        (∀ hp ∈ ρ.honestSpends,
          hp.id < ρ.nextId + 1 ∧ (hp.id = j → pl = some (hp.msg, hp.pres.2.2.1))) ∧
        (∀ c ∈ ρ.certs, c.id < ρ.nextId + 1 ∧ (c.id = j → pl = some (c.msg, c.tag.1))) ∧
        (ρ.nextId = j → pl = some (m, cm)) := by
    intro ρ ρ₁ hρ hpl m cm oS
    dsimp only [IBindState.recordPlant]
    by_cases hj : j = ρ.nextId
    · simp only [Option.some.injEq, hj, ↓reduceIte]
      exact ⟨fun hp hhp => ⟨Nat.lt_succ_of_lt (hρ.1 hp hhp).1, fun he =>
          absurd he (Nat.ne_of_lt (hρ.1 hp hhp).1)⟩,
        fun c hc => ⟨Nat.lt_succ_of_lt (hρ.2 c hc).1, fun he =>
          absurd he (Nat.ne_of_lt (hρ.2 c hc).1)⟩, fun _ => trivial⟩
    · simp only [Option.some.injEq, hj, ↓reduceIte, hpl]
      exact ⟨fun hp hhp => ⟨Nat.lt_succ_of_lt (hρ.1 hp hhp).1, (hρ.1 hp hhp).2⟩,
        fun c hc => ⟨Nat.lt_succ_of_lt (hρ.2 c hc).1, (hρ.2 c hc).2⟩,
        fun he => absurd he.symm hj⟩
  have hinv := OracleGame.forall_mem_support_law
    (simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
      (fun (_ : Out) _ => false)) PInv
    (fun ps hps => by
      simp only [simIBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; simp [PInv, IBindState.empty])
    (fun q ρ hρ z hz => by
      cases q with
      | issue ctx c =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hz
        supp_cases hz with ⟨nf, co, -, _, _, -, hz⟩
        have hk := hkeep (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ rfl
          (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) co.1 co.2.2
        split at hz <;> supp_cases hz <;>
          (refine ⟨fun hp hhp => ?_, fun ct hct => ?_⟩
           · simp only [irecordPlant_honestSpends, irecordPlant_nextId] at hhp ⊢; exact hk.1 hp hhp
           · simp only [irecordPlant_certs, irecordPlant_nextId] at hct ⊢
             rcases List.mem_cons.mp hct with rfl | hct
             · exact ⟨Nat.lt_succ_self _, hk.2.2⟩
             · exact hk.2.1 ct hct)
      | rawIssue =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hz; supp_cases hz; exact hρ
      | spendSign i sctx req params s =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hz
        split at hz
        · supp_cases hz; exact hρ
        · split at hz
          · rename_i id ctx cred _
            split_ifs at hz with hs hok
            · supp_cases hz with ⟨nf', co, -, _, -, rfl⟩
              have hk := hkeep (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ rfl
                (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) co.1 co.2.2
              refine ⟨fun hp hhp => ?_, fun ct hct => ?_⟩
              · simp only [irecordPlant_honestSpends, irecordPlant_nextId] at hhp ⊢
                rcases List.mem_cons.mp hhp with rfl | hhp
                · exact ⟨Nat.lt_succ_self _, hk.2.2⟩
                · exact hk.1 hp hhp
              · simp only [irecordPlant_certs, irecordPlant_nextId] at hct ⊢; exact hk.2.1 ct hct
            · supp_cases hz
              exact ⟨fun hp hhp => ⟨Nat.lt_succ_of_lt (hρ.1 hp hhp).1, (hρ.1 hp hhp).2⟩,
                fun c hc => ⟨Nat.lt_succ_of_lt (hρ.2 c hc).1, (hρ.2 c hc).2⟩⟩
            · supp_cases hz; exact hρ
          · supp_cases hz; exact hρ
      | present i sctx req params s r =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hz
        split at hz
        · supp_cases hz; exact hρ
        · split at hz
          · rename_i id ctx cred _
            split at hz
            · split at hz
              · rename_i hok
                supp_cases hz with ⟨nf', co, -, _, -, hz⟩
                let ρ1 := { ρ with clients := ρ.clients.set i .empty, nextId := ρ.nextId + 1 }
                have hk := hkeep (ρ₁ := ρ1) hρ rfl
                  (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) co.1 co.2.2
                have hno : ∀ (ρ' : IBindState w V SCtx Origin D),
                    ρ'.honestSpends =
                      (ρ1.recordPlant (some j) ρ.nextId
                        (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
                        co.1 co.2.2).honestSpends →
                    ρ'.certs =
                      (ρ1.recordPlant (some j) ρ.nextId
                        (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
                        co.1 co.2.2).certs →
                    ρ'.nextId =
                      (ρ1.recordPlant (some j) ρ.nextId
                        (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
                        co.1 co.2.2).nextId →
                    ρ'.planted =
                      (ρ1.recordPlant (some j) ρ.nextId
                        (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
                        co.1 co.2.2).planted →
                    PInv ρ' := by
                  intro ρ' h1 h2 h3 h4
                  refine ⟨fun hp hhp => ?_, fun ct hct => ?_⟩
                  · rw [h1, irecordPlant_honestSpends] at hhp
                    rw [h3, irecordPlant_nextId, h4]; exact hk.1 hp hhp
                  · rw [h2, irecordPlant_certs] at hct
                    rw [h3, irecordPlant_nextId, h4]; exact hk.2.1 ct hct
                split at hz
                · split at hz
                  · split at hz
                    · supp_cases hz with ⟨_, _, -, hz⟩
                      split at hz
                      · split at hz <;> supp_cases hz <;>
                          (refine ⟨fun hp hhp => ?_, fun ct hct => ?_⟩
                           · simp only [irecordPlant_honestSpends, irecordPlant_nextId] at hhp ⊢
                             exact hk.1 hp hhp
                           · simp only [irecordPlant_certs, irecordPlant_nextId] at hct ⊢
                             rcases List.mem_cons.mp hct with rfl | hct
                             · exact ⟨Nat.lt_succ_self _, hk.2.2⟩
                             · exact hk.2.1 ct hct)
                      · supp_cases hz
                        refine ⟨fun hp hhp => ?_, fun ct hct => ?_⟩
                        · simp only [irecordPlant_honestSpends, irecordPlant_nextId] at hhp ⊢
                          exact hk.1 hp hhp
                        · simp only [irecordPlant_certs, irecordPlant_nextId] at hct ⊢
                          rcases List.mem_cons.mp hct with rfl | hct
                          · exact ⟨Nat.lt_succ_self _, hk.2.2⟩
                          · exact hk.2.1 ct hct
                    · supp_cases hz; exact hno _ rfl rfl rfl rfl
                  · supp_cases hz; exact hno _ rfl rfl rfl rfl
                · supp_cases hz; exact hno _ rfl rfl rfl rfl
              · supp_cases hz
                exact ⟨fun hp hhp => ⟨Nat.lt_succ_of_lt (hρ.1 hp hhp).1, (hρ.1 hp hhp).2⟩,
                  fun c hc => ⟨Nat.lt_succ_of_lt (hρ.2 c hc).1, (hρ.2 c hc).2⟩⟩
            · supp_cases hz; exact hρ
          · supp_cases hz; exact hρ
      | submit =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hz
        repeat' split at hz
        all_goals (supp_cases hz; exact hρ)
      | refund sh r =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq] at hz
        split at hz
        · supp_cases hz; exact hρ
        · split at hz
          · rename_i ctx pres _
            cases hf : ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
            | none => simp only [hf] at hz; supp_cases hz; exact hρ
            | some hs =>
              simp only [hf] at hz
              have hsmem : hs ∈ ρ.honestSpends := List.mem_of_find?_eq_some hf
              have hseq : hs.ctx = ctx ∧ hs.pres = pres := by
                have hf' := List.find?_some hf; exact of_decide_eq_true hf'
              split_ifs at hz
              · supp_cases hz with ⟨_, _, -, rfl⟩
                refine ⟨hρ.1, fun ct hct => ?_⟩
                rcases List.mem_cons.mp hct with rfl | hct
                · exact ⟨(hρ.1 hs hsmem).1, fun hid => hseq.2 ▸ (hρ.1 hs hsmem).2 hid⟩
                · exact hρ.2 ct hct
              · supp_cases hz; exact hρ
          · supp_cases hz; exact hρ
      | finalize =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hz
        split at hz
        · split_ifs at hz <;> supp_cases hz <;> exact hρ
        · supp_cases hz; exact hρ
      | corruptClient _ =>
        simp only [OracleGame.oracleLaw, simIBindGame, ibindOracleM] at hz
        split at hz <;> supp_cases hz <;> exact hρ) A
  exact OracleGame.eval_run_true_le_of_imp
    (simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none (fun _ _ => false))
    _ _ A fun z hz hw => by
      simp only [IBindState.openAtCertWith, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨hnr, hrest⟩ := hw
      cases hext : z.2.extractFirstWith w P E ck crs etd B pred with
      | none => simp [hext] at hrest
      | some p =>
        simp only [hext, List.any_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨c, hc, hcid, hcop⟩ := hrest
        have hpl := (hinv z hz).2 c hc |>.2 hcid
        simp [IBindState.openAtPlantedWith, hnr, hpl, hext, hcop]

omit [DecidableEq V.Chal] in
private theorem map_ierase_present (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK) (j : ℕ)
    (ρ : IBindState w V SCtx Origin D) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (s r : ℕ) :
    (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (simOps P ck crs td ssk (some j) false none) (.present i sctx req params s r) ρ)).map
        (Prod.map id (ieraseOpn j)) =
      ProbComp.eval (ibindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (simOps P ck crs td ssk (some j) true none) (.present i sctx req params s r)
        (ieraseOpn j ρ)) := by
  simp only [ibindOracleM, simOps, id_eq, ieraseOpn, List.getElem?_map,
    Bool.false_eq_true, false_implies, true_and]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map, ieraseOpn]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp [PMF.pure_map, ieraseOpn]
    · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
    swap
    · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
    simp only [Option.map_some, ieraseSlotOpn]
    by_cases hid : id = j <;>
      simp only [hid, ↓reduceIte, ivcredBal_with_opn, icredOk_with_opn, ispendStmt_with_opn] <;>
      (by_cases hupd : ((vcredBal w cred).update s r).isSome = true
       · simp only [hupd, ↓reduceIte]
         by_cases hok : credOk w .full P ρ.pk ctx cred s
         · rw [dite_eq_left hok, dite_eq_left ⟨fun h => Bool.noConfusion h, hok⟩]
           by_cases hj : j = ρ.nextId
           · simp only [simCommitAt, IBindState.recordPlant, hj, Bool.false_eq_true,
               ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
             refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
               congrArg _ (funext fun π => ?_)))
             by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
                 (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
                   (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o')) π = true
             · simp only [hv.1, hv.2, and_self, ↓reduceIte]
               by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
               · simp only [hfr, not_true_eq_false, ↓reduceIte]
                 simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
               · simp only [hfr, not_false_eq_true, ↓reduceIte]
                 by_cases hr : r < 2 ^ w
                 · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
                   refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                   by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                   · by_cases hvs : P.sig.verify ρ.pk
                         (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o',
                           salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                       (simp only [hlt, hvs, ↓reduceIte]
                        simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, ieraseCertOpn,
                          vcredBal])
                   · simp only [hlt, ↓reduceIte]
                     simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, ieraseCertOpn]
                 · simp only [hr, ↓reduceDIte]
                   simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
             · simp only [hv, ↓reduceIte]
               simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
           · simp only [simCommitAt, IBindState.recordPlant, Option.some.injEq, hj, ↓reduceIte,
               bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
             refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
               congrArg _ (funext fun π => ?_)))
             by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
                 (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
                   (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o')) π = true
             · simp only [hv.1, hv.2, and_self, ↓reduceIte]
               by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
               · simp only [hfr, not_true_eq_false, ↓reduceIte]
                 simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
               · simp only [hfr, not_false_eq_true, ↓reduceIte]
                 by_cases hr : r < 2 ^ w
                 · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
                   refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                   by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                   · by_cases hvs : P.sig.verify ρ.pk
                         (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o',
                           salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                       (simp only [hlt, hvs, ↓reduceIte]
                        simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, ieraseCertOpn,
                          Ne.symm hj])
                   · simp only [hlt, ↓reduceIte]
                     simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, ieraseCertOpn,
                       Ne.symm hj]
                 · simp only [hr, ↓reduceDIte]
                   simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
             · simp only [hv, ↓reduceIte]
               simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
         · rw [dite_eq_right hok, dite_eq_right (fun h => hok h.2)]
           simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
       · simp only [hupd]; simp [PMF.pure_map, ieraseOpn])

omit [DecidableEq V.Chal] in
/-- Hop 5d: erase the opening stored at `id = j` (`forgetPlant : false → true`). -/
private theorem eval_ierase_planted_opn_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    let fin : Out → IBindState w V SCtx Origin D → Bool :=
      fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j
    ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
        fin).run A) =
      ProbComp.eval ((simIBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ true none
        fin).run A) := by
  dsimp only
  let G (fp : Bool) :=
    simIBindGame (Out := Out) w P B pol ck crs td keys ⟨false, some j, some j⟩ fp none
      (fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j)
  refine OracleGame.eval_run_eq_of_represent (G false) (G true) (ieraseOpn j) ?_ ?_
    (fun _ _ => rfl) A
  · simp [G, simIBindGame, IBindState.empty, ieraseOpn, PMF.pure_map]
  · intro q ρ
    cases q with
    | issue =>
      by_cases hj : j = ρ.nextId
      · simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, simCommitAt, id_eq,
          IBindState.recordPlant, ieraseOpn, hj, Bool.false_eq_true, ↓reduceIte,
          bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
        split_ifs <;> simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn, ieraseCertOpn, vcredBal]
      · simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, simCommitAt, id_eq,
          IBindState.recordPlant, ieraseOpn, Option.some.injEq, hj, ↓reduceIte,
          bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
        split_ifs <;> simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn, ieraseCertOpn, Ne.symm hj]
    | rawIssue =>
      simp [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, ieraseOpn, PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq, ieraseOpn,
        List.getElem?_map, Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, ieraseOpn]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
        · simp [PMF.pure_map, ieraseOpn]
        · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
        swap
        · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
        simp only [Option.map_some, ieraseSlotOpn]
        by_cases hid : id = j <;>
          simp only [hid, ↓reduceIte, ivcredBal_with_opn, icredOk_with_opn, ispendStmt_with_opn] <;>
          (by_cases hs : s ≤ (vcredBal w cred).val
           · simp only [hs, ↓reduceIte]
             by_cases hok : credOk w .full P ρ.pk ctx cred s
             · simp only [hok, ↓reduceDIte]
               by_cases hj : j = ρ.nextId
               · simp only [simCommitAt, IBindState.recordPlant, hj, Bool.false_eq_true, ↓reduceIte,
                   bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                 refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                   congrArg _ (funext fun _ => by
                     simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn,
                       ieraseHonestOpn])))
               · simp only [simCommitAt, IBindState.recordPlant, Option.some.injEq, hj, ↓reduceIte,
                   bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                 refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                   congrArg _ (funext fun _ => by
                     simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn,
                       ieraseHonestOpn, Ne.symm hj])))
             · simp only [hok, ↓reduceDIte]
               simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
           · simp only [hs, ↓reduceIte]; simp [PMF.pure_map, ieraseOpn])
    | present i sctx req params s r =>
      exact map_ierase_present w P B pol ck crs td keys.2 j ρ i sctx req params s r
    | submit =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, ieraseOpn]
      split
      · simp [PMF.pure_map, ieraseOpn]
      · split_ifs <;> simp [PMF.pure_map, ieraseOpn]
    | refund sh r =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, simOps, id_eq, ieraseOpn]
      cases ρ.subHandles[sh]? with
      | none => simp [PMF.pure_map, ieraseOpn]
      | some h =>
        dsimp only
        rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_map, ieraseOpn]
        · simp [PMF.pure_map, ieraseOpn]
        dsimp only
        have hfm : (ρ.honestSpends.map (ieraseHonestOpn j)).find?
              (fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres)) =
            (ρ.honestSpends.find? (fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres))).map
              (ieraseHonestOpn j) := by
          rw [List.find?_map]
          refine congrArg (fun p => Option.map (ieraseHonestOpn j) (List.find? p ρ.honestSpends))
            (funext fun hp => ?_)
          dsimp only [Function.comp_def]; unfold ieraseHonestOpn; split_ifs <;> rfl
        rw [hfm]
        cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
        | none => simp [PMF.pure_map, ieraseOpn]
        | some hp =>
          simp only [Option.map_some]
          by_cases hr : r < 2 ^ w
          · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
            by_cases hhp : hp.id = j <;>
              simp [PMF.pure_map, ieraseOpn, ieraseHonestOpn, ieraseCertOpn, hhp]
          · simp only [hr, ↓reduceDIte]; simp [PMF.pure_map, ieraseOpn]
    | finalize i u =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, ieraseOpn, List.getElem?_map]
      rcases ρ.clients[i]? with _ | _ | _ | ⟨id', ctx, ps⟩
      · simp [PMF.pure_map, ieraseOpn]
      · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
      · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
      simp only [Option.map_some, ieraseSlotOpn]
      by_cases hid : id' = j
      · subst hid
        simp only [↓reduceIte]
        by_cases hlt : ps.t' + u.1 < 2 ^ w
        · simp only [hlt, ↓reduceDIte]
          split_ifs <;> simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, vcredBal]
        · simp only [hlt, ↓reduceDIte]
          simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn]
      · simp only [hid, ↓reduceIte]
        split_ifs <;> simp [PMF.pure_map, ieraseOpn, List.map_set, ieraseSlotOpn, hid]
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simIBindGame, ibindOracleM, ieraseOpn, List.getElem?_map]
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
      · simp [PMF.pure_map, ieraseOpn]
      · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
      swap
      · simp [PMF.pure_map, ieraseOpn, ieraseSlotOpn]
      simp only [Option.map_some, ieraseSlotOpn]
      by_cases hid : id = j
      · subst hid; simp [PMF.pure_map, ieraseOpn]
      · simp [PMF.pure_map, ieraseOpn, hid, Ne.symm hid]

omit [DecidableEq V.Chal] in
private theorem imap_hideOps_present (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK) (j : ℕ) (b : Bool)
    (ρ : IBindState w V SCtx Origin D) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (amt r : ℕ) :
    let impl : ComMsg w V × ComMsg w V → ProbComp V.Com :=
      fun mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o)
    (ProbComp.eval (ibindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (simOps P ck crs td ssk (some j) true (if b then some (flipMsg hw) else none))
        (.present i sctx req params amt r) ρ)).map
        (Prod.map id fun st => { st with plantedOpn := default }) =
      ProbComp.eval ((ibindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (hideOps hw P ck crs td ssk j) (.present i sctx req params amt r)
        { ρ with plantedOpn := default }).run impl) := by
  dsimp only
  simp only [ibindOracleM, simOps, id_eq, Bool.false_eq_true, false_implies, true_and]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    swap
    · simp [PMF.pure_map]
    dsimp only
    by_cases hupd : ((vcredBal w cred).update amt r).isSome = true
    · rw [ite_eq_left hupd, ite_eq_left hupd]
      by_cases hok : credOk w .full P ρ.pk ctx cred amt
      · rw [dite_eq_left hok, dite_eq_left hok]
        by_cases hj : ρ.nextId = j
        · cases b <;>
            (simp only [simCommitAt, hideOps, IBindState.recordPlant, hj,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_query,
              bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind];
             refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
               congrArg _ (funext fun _ => ?_)));
             split
             · split
               · split
                 · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                     ProbComp.eval_bind, PMF.map_bind]
                   refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                   split_ifs <;> simp [PMF.pure_map]
                 · simp [PMF.pure_map]
               · simp [PMF.pure_map]
             · simp [PMF.pure_map])
        · simp only [simCommitAt, hideOps, IBindState.recordPlant, Option.some.injEq, hj,
            Ne.symm hj, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => ?_)))
          split
          · split
            · split
              · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                  ProbComp.eval_bind, PMF.map_bind]
                refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                split_ifs <;> simp [PMF.pure_map]
              · simp [PMF.pure_map]
            · simp [PMF.pure_map]
          · simp [PMF.pure_map]
      · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
    · rw [ite_eq_right hupd, ite_eq_right hupd]; simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
/-- Hop 5e: relate `hideGame P.com b` on `ibindHideReductionWith` to `simIBindGame`. -/
private theorem eval_ihideGame_ibindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (k : ℕ) (b : Bool) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    ProbComp.eval ((hideGame P.com b).run
        (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
            (if b then some (flipMsg hw) else none)
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))) := by
  rw [OracleGame.run_of_readOnly (hideGame P.com b)
    (fun ck mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o))
    (fun _ _ => by simp only [hideGame, StateT.run, map_bind, map_pure])]
  simp only [hideGame, ibindHideReductionWith, bind_assoc, pure_bind, bind_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
    congrArg _ (funext fun ks => congrArg _ (funext fun j => ?_))))
  let impl : ComMsg w V × ComMsg w V → ProbComp V.Com :=
    fun mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o)
  let dropO (ρ : IBindState w V SCtx Origin D) : IBindState w V SCtx Origin D :=
    { ρ with plantedOpn := default }
  let O₀ : (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (IBindState w V SCtx Origin D) ProbComp q.Reply :=
    fun q ρ => (ibindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
      (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val) q ρ).run impl
  rw [irun_simulateState_eq _ impl O₀ (fun _ _ => rfl)]
  let G₀ : OracleGame _ (IBindState w V SCtx Origin D) V.SPK Out :=
    { init := pure (ks.1, IBindState.empty ks.1)
      oracle := O₀
      finish := fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val }
  have hrep := OracleGame.eval_run_eq_of_represent
    (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
      (if b then some (flipMsg hw) else none)
      (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val))
    G₀ dropO
    (by simp [simIBindGame, G₀, IBindState.empty, dropO, PMF.pure_map])
    (fun q ρ => by
      cases q with
      | issue =>
        by_cases hj : ρ.nextId = j.val
        · cases b <;>
            (simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, simOps,
              simCommitAt, hideOps, impl, id_eq, IBindState.recordPlant, dropO, hj,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_query, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind];
             refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
               congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))));
             split_ifs <;> simp [PMF.pure_map])
        · simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, simOps, simCommitAt,
            hideOps, id_eq, IBindState.recordPlant, dropO, Option.some.injEq, hj, Ne.symm hj,
            ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
          split_ifs <;> simp [PMF.pure_map]
      | rawIssue =>
        simp [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, dropO, PMF.pure_map]
      | spendSign i sctx req params amt =>
        simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, simOps, id_eq, dropO,
          Bool.false_eq_true, false_implies, true_and]
        cases pol.checkReq B.bodyHash req params with
        | none => simp [PMF.pure_map]
        | some sb =>
          dsimp only
          rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
          · simp [PMF.pure_map]
          · simp [PMF.pure_map]
          swap
          · simp [PMF.pure_map]
          dsimp only
          by_cases hs : amt ≤ (vcredBal w cred).val
          · rw [ite_eq_left hs, ite_eq_left hs]
            by_cases hok : credOk w .full P ρ.pk ctx cred amt
            · rw [dite_eq_left hok, dite_eq_left hok]
              by_cases hj : ρ.nextId = j.val
              · cases b <;>
                  (simp only [simCommitAt, hideOps, impl, IBindState.recordPlant, hj,
                    Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
                    ProbOracleComp.run_sample, ProbOracleComp.run_query, bind_assoc, pure_bind,
                    ProbComp.eval_bind, PMF.map_bind];
                   refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                     congrArg _ (funext fun _ => by simp [PMF.pure_map]))))
              · simp only [simCommitAt, hideOps, IBindState.recordPlant, Option.some.injEq, hj,
                  Ne.symm hj, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                  bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                  congrArg _ (funext fun _ => by simp [PMF.pure_map])))
            · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
          · rw [ite_eq_right hs, ite_eq_right hs]; simp [PMF.pure_map]
      | present i sctx req params amt r =>
        exact imap_hideOps_present w hw P B pol ck s.1.1 s.1.2 ks.2 j.val b ρ i sctx req params
          amt r
      | submit =>
        simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, dropO]
        split
        · simp [PMF.pure_map]
        · split_ifs <;> simp [PMF.pure_map]
      | refund sh r =>
        simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, simOps, hideOps,
          id_eq, dropO]
        cases ρ.subHandles[sh]? with
        | none => simp [PMF.pure_map]
        | some h =>
          dsimp only
          rcases ρ.pending[h]? with _ | _ | ⟨ctx, pres⟩
          · simp [PMF.pure_map]
          · simp [PMF.pure_map]
          dsimp only
          cases ρ.honestSpends.find? fun hp => decide (hp.ctx = ctx ∧ hp.pres = pres) with
          | none => simp [PMF.pure_map]
          | some hp =>
            dsimp only
            split_ifs
            · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                ProbOracleComp.run_pure, ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => by
                simp [PMF.pure_map]))
            · simp [PMF.pure_map]
      | finalize i u =>
        simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, dropO]
        rcases ρ.clients[i]? with _ | _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split_ifs <;> simp [PMF.pure_map]
      | corruptClient i =>
        simp only [OracleGame.oracleLaw, simIBindGame, G₀, O₀, ibindOracleM, dropO]
        rcases ρ.clients[i]? with _ | _ | _ | _ <;> simp [PMF.pure_map])
    (fun _ _ => rfl) (A (ck, s.1.1))
  simpa only [OracleGame.run, G₀, pure_bind, ProbComp.eval_bind] using hrep.symm

omit [DecidableEq V.Chal] in
/-- Hop 5f: in the flipped world, `openAtPlantedWith j` produces a valid `BindingCollision`. -/
private theorem pr_iflipped_le_ibindOpenCollWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (k : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
            (some (flipMsg hw))
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))] ≤
      bindAdv P.com (comMsg_nontrivial w hw V)
        (ibindOpenCollReductionWith w hw P seSetup E B pol pred (k + 1) A) := by
  let hM := comMsg_nontrivial w hw V
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme,
    ibindOpenCollReductionWith, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun j => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le) zero_le
  let G := simIBindGame (Out := Out) w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩
    true (some (flipMsg hw)) (fun _ _ => false)
  let FInv (ρ : IBindState w V SCtx Origin D) : Prop :=
    ∀ m c, ρ.planted = some (m, c) → P.com.com ck (flipMsg hw m) ρ.plantedOpn = c
  have hrec : ∀ {ρ₁ : IBindState w V SCtx Origin D}, FInv ρ₁ →
      ∀ (id : ℕ) (msg : ComMsg w V) (co : V.Com × V.Opn × V.Opn),
        co ∈ (ProbComp.eval
          (simCommitAt P ck (some j.val) true (some (flipMsg hw)) id msg)).support →
        FInv (ρ₁.recordPlant (some j.val) id msg co.1 co.2.2) := by
    intro ρ₁ hρ₁ id msg co hco
    simp only [simCommitAt] at hco
    supp_cases hco with ⟨o, -, hco⟩
    unfold IBindState.recordPlant
    by_cases hj : some j.val = some id
    · simp only [hj, ↓reduceIte] at hco ⊢
      supp_cases hco
      intro m c hm; cases hm; rfl
    · simp only [hj, ↓reduceIte]; exact hρ₁
  have hinv : ∀ z ∈ (G.law (A (ck, s.1.1))).support, FInv z.2 :=
    OracleGame.forall_mem_support_law G FInv
      (fun ps hps => by
        simp only [G, simIBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
        subst hps; simp [FInv, IBindState.empty])
      (fun q ρ hρ z hz => by
        cases q with
        | issue =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM, simOps, id_eq] at hz
          supp_cases hz with ⟨_, co, hco, _, _, -, hz⟩
          have hr := hrec (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ _ _ co hco
          split at hz <;> supp_cases hz <;> exact hr
        | rawIssue =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM] at hz
          supp_cases hz; exact hρ
        | spendSign =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM, simOps, id_eq] at hz
          split at hz
          · supp_cases hz; exact hρ
          · split at hz
            · split_ifs at hz
              · supp_cases hz with ⟨_, co, hco, _, -, rfl⟩
                exact hrec (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ _ _ co hco
              · supp_cases hz; exact hρ
              · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
        | present i sctx req params amt r =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM, simOps, id_eq] at hz
          split at hz
          · supp_cases hz; exact hρ
          · split at hz
            · split at hz
              · split at hz
                · supp_cases hz with ⟨_, co, hco, _, -, hz⟩
                  have hr := hrec
                    (ρ₁ := { ρ with clients := ρ.clients.set i .empty, nextId := ρ.nextId + 1 })
                    hρ _ _ co hco
                  split at hz
                  · split at hz
                    · split at hz
                      · supp_cases hz with ⟨_, _, -, hz⟩
                        split at hz
                        · split at hz <;> supp_cases hz <;> exact hr
                        · supp_cases hz; exact hr
                      · supp_cases hz; exact hr
                    · supp_cases hz; exact hr
                  · supp_cases hz; exact hr
                · supp_cases hz; exact hρ
              · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
        | submit =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM] at hz
          repeat' split at hz
          all_goals (supp_cases hz; exact hρ)
        | refund =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM, simOps, id_eq] at hz
          split at hz
          · supp_cases hz; exact hρ
          · split at hz
            · split at hz
              · supp_cases hz; exact hρ
              · split_ifs at hz
                · supp_cases hz with ⟨_, _, -, rfl⟩; exact hρ
                · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
        | finalize =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM] at hz
          split at hz
          · split_ifs at hz <;> supp_cases hz <;> exact hρ
          · supp_cases hz; exact hρ
        | corruptClient _ =>
          simp only [OracleGame.oracleLaw, G, simIBindGame, ibindOracleM] at hz
          split at hz <;> supp_cases hz <;> exact hρ)
      (A (ck, s.1.1))
  let g : Out → IBindState w V SCtx Origin D → Bool := fun _ ρ =>
    (P.com.toScheme hM).isBindingCollision ck
      (match ρ.planted, ρ.extractFirstWith w P E ck s.1.1 s.2 B pred with
        | some (m, c), some p => ⟨c, m, p.val.2.opn, flipMsg hw m, ρ.plantedOpn⟩
        | _, _ => dummyCollision P ck)
  have himp := OracleGame.eval_run_true_le_of_imp G
    (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val) g (A (ck, s.1.1))
    fun z hz hw' => by
      simp only [IBindState.openAtPlantedWith, Bool.and_eq_true, decide_eq_true_eq] at hw'
      cases hpl : z.2.planted with
      | none => simp [hpl] at hw'
      | some mc =>
        cases hext : z.2.extractFirstWith w P E ck s.1.1 s.2 B pred with
        | none => simp [hpl, hext] at hw'
        | some p =>
          simp only [hpl, hext, decide_eq_true_eq] at hw'
          have hfl := hinv z hz mc.1 mc.2 hpl
          simp [g, hpl, hext, Commitment.Scheme.isBindingCollision, HashCommitment.toScheme,
            flipMsg_ne hw mc.1, hw'.2, hfl]
  rw [OracleGame.run_eq_exec (G.withFinish g), ProbComp.eval_bind, PMF.bind_apply] at himp
  exact himp

omit [DecidableEq V.Chal] in
/-- Combine uniform index guessing and Hops 5a through 5f to bound the interleaved opening event by
`q * (hideAdv + bindAdv)`. -/
private theorem pr_iopenAny_le_with {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))] ≤
      (q : ℝ) *
        ((hideAdv P.com (ibindHideReductionWith w hw P seSetup E B pol pred q A) : ℝ) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (ibindOpenCollReductionWith w hw P seSetup E B pol pred q A)) := by
  have hnext (ck : V.CK) (s : (V.CRS × V.Trap) × ExtTrap) (ks : V.SPK × V.SSK) :
      ∀ z ∈ ((simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun (_ : Out) _ => false)).law (A (ck, s.1.1))).support, z.2.nextId ≤ q := by
    intro z hz
    rw [OracleGame.law, PMF.mem_support_bind_iff] at hz
    obtain ⟨ps, hps, hzs⟩ := hz
    simp only [simIBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
    subst hps
    have hm := ProbOracleComp.measure_runState_le (hA (ck, s.1.1) ks.1)
      (ibindOracleM w P B pol ck s.1.1 ⟨true, none, none⟩
        (simOps P ck s.1.1 s.1.2 ks.2 none false none))
      IBindState.nextId
      (fun qry ρ => ibindOracle_nextId_le w P B pol ck s.1.1 s.1.2 ks.2 _ _ _ qry ρ)
      (IBindState.empty ks.1) z (by rw [ProbOracleComp.eval_runState]; exact hzs)
    simpa only [IBindState.empty, Nat.zero_add] using hm
  cases q with
  | zero =>
    have hz : Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))] = 0 := by
      refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
      obtain ⟨ck, -, s, -, ks, -, hb⟩ := hb
      rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      have h0 := hnext ck s ks z hz
      simp only [simIBindGame, decide_eq_false_iff_not, not_exists, not_and]
      intro j hj; omega
    rw [hz, Nat.cast_zero, zero_mul]
  | succ k =>
    let eGuess : Experiment :=
      P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true none
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))
    have hmass : ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s =>
          P.sig.keyGen >>= fun ks =>
            (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
              (fun _ ρ => decide (∃ j < ρ.nextId,
                ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))) true ≤
        ((k + 1 : ℕ) : ℝ≥0∞) * ProbComp.eval eGuess true := by
      simp only [eGuess, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply]
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ck => ?_
      conv_rhs => rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun s => ?_
      conv_rhs => rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ks => ?_
      by_cases hks : ks ∈ (ProbComp.eval P.sig.keyGen).support
      · conv_rhs => rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
        let G0 := simIBindGame (Out := Out) w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false
          none (fun _ _ => false)
        have hsum := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin (k + 1))) G0
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))
          (fun j _ ρ => ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j.val)
          (A (ck, s.1.1)) fun z hz hw => by
            obtain ⟨j, hj, ho⟩ := of_decide_eq_true hw
            exact ⟨⟨j, lt_of_lt_of_le hj (hnext ck s ks z hz)⟩, Finset.mem_univ _, ho⟩
        refine hsum.trans ?_
        rw [tsum_fintype, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
            (ENNReal.natCast_ne_top _), one_mul]
        have h5a := congrArg (fun p : PMF Bool => p true)
          (eval_idrop_checkOpens hsig B pol ck s.1.1 s.1.2 hks
            (fun (_ : Out) ρ => ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j.val) (A (ck, s.1.1)))
        have h5b := eval_imask_corrupt_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
          (A (ck, s.1.1))
        have h5c := eval_itrack_planted_le_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
          (A (ck, s.1.1))
        have h5d := congrArg (fun p : PMF Bool => p true)
          (eval_ierase_planted_opn_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
            (A (ck, s.1.1)))
        exact (le_of_eq (h5a.trans h5b)).trans (h5c.trans (le_of_eq h5d))
      · rw [(PMF.apply_eq_zero_iff _ ks).mpr hks, zero_mul, zero_mul, mul_zero]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hf := eval_ihideGame_ibindHideReductionWith w hw P seSetup E B pol pred k false A
    have ht := eval_ihideGame_ibindHideReductionWith w hw P seSetup E B pol pred k true A
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
    have hguess : Pr[eGuess] ≤
        (hideAdv P.com (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A) : ℝ) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (ibindOpenCollReductionWith w hw P seSetup E B pol pred (k + 1) A) := by
      have hadv := ipr_le_adv_add
        ((hideGame P.com false).run (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A))
        ((hideGame P.com true).run (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A))
      have hflip := pr_iflipped_le_ibindOpenCollWith w hw P seSetup E B pol pred k A
      have hpf : Pr[eGuess] =
          Pr[(hideGame P.com false).run
            (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)] := by
        rw [hf]
      have hpt : Pr[(hideGame P.com true).run
            (ibindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)] =
          Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
            ProbComp.unifFin k >>= fun j =>
              (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
                (some (flipMsg hw))
                (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
                  (A (ck, s.1.1))] := by
        rw [ht]
      unfold hideAdv
      linarith
    exact hreal.trans (mul_le_mul_of_nonneg_left hguess (Nat.cast_nonneg _))

end InterleavedOpenHop

/-! ### Step 6: Main VOLE-ACT discharges and end-to-end interleaved request binding -/

section InterleavedMain

variable [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Chal] [DecidableEq V.Salt]
  [Inhabited V.Sg] {ExtTrap : Type}

omit [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Chal] in
private theorem simIBind_four_way_with {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (isFresh : V.CK → IBindState w V SCtx Origin D → SpendStmt V × V.Pi → Bool)
    (hunr : ∀ ck crs pk ρ a, IBindInv w P B ck crs pk ρ →
      pred ρ.notes ρ.revealed ρ.signed a = true →
      bindUnrevealed ρ.notes ρ.revealed a.ctx a.nf)
    (hfresh : ∀ ck crs pk ρ a, IBindInv w P B ck crs pk ρ →
      a ∈ ρ.accepted → pred ρ.notes ρ.revealed ρ.signed a = true →
      isFresh ck ρ (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) = true)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    let hM := comMsg_nontrivial w hw V
    let setup := bindSeSetup P seSetup
    Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1))] ≤
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
            | none => false
            | some xπ => isFresh s.1 ρ xπ &&
                Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
          (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyForgery P s.1 s.2.2)
            P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
          (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
            ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run
          (A (s.1, s.2.1.1.1))] := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  refine ipr_bind_le_four (bindSeSetup P seSetup) fun s => ?_
  let g : Fin 4 → V.SPK × V.SSK → Out → IBindState w V SCtx Origin D → Bool :=
    fun i ks _ ρ => match i with
      | 0 => match ρ.seCandidateWith s.1 B pred with
          | none => false
          | some xπ => isFresh s.1 ρ xπ &&
              Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2
      | 1 =>
          let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyForgery P s.1 s.2.2)
          P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)
      | 2 => (P.com.toScheme hM).isBindingCollision s.1
          ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD (dummyCollision P s.1))
      | 3 => decide (∃ j < ρ.nextId, ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true)
  have hs := eval_bind_true_le_sum (Finset.univ : Finset (Fin 4)) P.sig.keyGen
    (X := fun ks =>
      (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1)))
    (Y := fun i ks =>
      (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (g i ks)).run (A (s.1, s.2.1.1.1)))
    fun ks hks => by
      let G := simIBindGame (Out := Out) w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks
        ⟨true, none, none⟩ false none (fun _ _ => false)
      have hinv := OracleGame.forall_mem_support_law G (IBindInv w P B s.1 s.2.1.1.1 ks.1)
        (fun ps hps => by
          simp only [G, simIBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
          subst hps
          exact ⟨rfl, by simp [IBindState.empty], by simp [IBindState.empty],
            by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
            by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
            by simp [IBindState.empty], by simp [IBindState.empty], by simp [IBindState.empty],
            by simp [IBindState.empty]⟩)
        (fun qry _ hρ => ibindInv_step hsig B pol s.1 s.2.1.1.1 s.2.1.1.2 hks qry hρ)
        (A (s.1, s.2.1.1.1))
      refine OracleGame.eval_run_true_le_sum Finset.univ G _ (fun i => g i ks)
        (A (s.1, s.2.1.1.1)) fun z hz hw' => ?_
      simp only [decide_eq_true_eq] at hw'
      have hbi := hinv z hz
      rcases ibindInv_decompose_with hM E B s.2.1.2 s.2.2 pred (isFresh s.1) hbi
          (fun a _ hch => hunr s.1 s.2.1.1.1 ks.1 z.2 a hbi hch)
          (fun a ha hch => hfresh s.1 s.2.1.1.1 ks.1 z.2 a hbi ha hch)
          hw' with h0 | h1 | h2 | h3
      · exact ⟨0, Finset.mem_univ _, h0⟩
      · exact ⟨1, Finset.mem_univ _, h1⟩
      · exact ⟨2, Finset.mem_univ _, h2⟩
      · exact ⟨3, Finset.mem_univ _, h3⟩
  simpa only [Fin.sum_univ_four, g] using hs

private theorem interleaved_weakSe_core {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : InterleavedState (voleActTypes V) SCtx Origin D → Bool)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (hfin : ∀ st, fin st = decide (∃ a ∈ st.accepted, pred st.notes st.revealed st.signed a = true))
    (hunr : ∀ ck crs pk ρ a, IBindInv w P B ck crs pk ρ →
      pred ρ.notes ρ.revealed ρ.signed a = true →
      bindUnrevealed ρ.notes ρ.revealed a.ctx a.nf)
    (hfresh : ∀ ck crs pk ρ a, IBindInv w P B ck crs pk ρ →
      a ∈ ρ.accepted → pred ρ.notes ρ.revealed ρ.signed a = true →
      decide (acceptedStmt ck ρ.pk B a ∉ ρ.simLog) = true)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    Pr[interleavedSpendSignExperiment (voleAct w .full P).toActScheme B pol (fun _ st => fin st)
        A] ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedZkReductionWith w P B pol fin A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (fun crs => ProbOracleComp.sample
            (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>= fun ckks =>
              (ibindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
                ρ.seCandidateWith ckks.1 B pred).adv (A (ckks.1, crs)) crs) +
        sigUfAdv P.sig
          (fun pk => ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
            (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
              ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).adv (A (s.1, s.2.1.1.1)) pk) +
        bindAdv P.com hM
          (fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
            (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
              (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
              pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B pred).getD (dummyCollision P ck))) +
        (q : ℝ) *
          ((hideAdv P.com (ibindHideReductionWith w hw P seSetup E B pol pred q A) : ℝ) +
            bindAdv P.com hM (ibindOpenCollReductionWith w hw P seSetup E B pol pred q A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  have hzk := interleaved_le_zk_add_sim w P B pol fin A
  let setup := bindSeSetup P seSetup
  have hdrop (f : V.CK → (V.CRS × V.Trap) × ExtTrap → Experiment) :
      ProbComp.eval (setup >>= fun s => f s.1 s.2.1) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => f ck ct) := by
    simp only [setup, bindSeSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]
  have hsim_eq : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (interleavedSpendSignGame (interleavedVoleActSim w P ct.2) B pol (ck, ct.1)
          (fun _ st => fin st)).run (A (ck, ct.1))) =
      ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
            (A (s.1, s.2.1.1.1))) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (ck, ct.1.1))]
    simp only [ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ct => ?_))
    have h := eval_interleavedSim_eq_simIBindGame_with w P B pol ck ct.1.1 ct.1.2
      (fun v => decide (∃ a ∈ v.accepted, pred v.notes v.revealed v.signed a = true))
      (A (ck, ct.1.1))
    have heq : (fun (_ : Out) (st : InterleavedState (voleActTypes V) SCtx Origin D) => fin st) =
      (fun (_ : Out) (st : InterleavedState (voleActTypes V) SCtx Origin D) =>
        decide (∃ a ∈ (isimViewOfInterleaved st).accepted,
          pred (isimViewOfInterleaved st).notes (isimViewOfInterleaved st).revealed
            (isimViewOfInterleaved st).signed a = true)) :=
      funext fun _ => funext fun st => hfin st
    have hfeq : (fun (_ : Out) (ρ : IBindState w V SCtx Origin D) =>
        decide (∃ a ∈ (isimViewOfBind ρ).accepted,
          pred (isimViewOfBind ρ).notes (isimViewOfBind ρ).revealed
            (isimViewOfBind ρ).signed a = true)) =
      (fun (_ : Out) (ρ : IBindState w V SCtx Origin D) =>
        decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true)) := rfl
    rw [heq]; rw [hfeq] at h; simpa only [ProbComp.eval_bind] using h
  have hfour := simIBind_four_way_with w hw hsig seSetup E B pol pred
    (fun _ ρ xπ => decide (xπ.1 ∉ ρ.simLog)) hunr hfresh A
  dsimp only at hfour
  have hY₀ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
            | none => false
            | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
                Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval (crsSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (fun crs => ProbOracleComp.sample
          (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>= fun ckks =>
            (ibindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
              ρ.seCandidateWith ckks.1 B pred).adv (A (ckks.1, crs)) crs)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith ck B pred with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) ct.1.1 ct.2 xπ.1 xπ.2)).run (A (ck, ct.1.1))]
    simp only [crsSimExtractExperiment, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => ?_)
    rw [eval_run_sample_bind]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ks => ?_))
    rw [eval_simIBind_eq_seRed_with, Reduction.run_game]; rfl
  have hY₁ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyForgery P s.1 s.2.2)
            P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval ((sigGame P.sig).run
        (fun pk => ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
          (ibindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
            ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).adv
            (A (s.1, s.2.1.1.1)) pk)) := by
    rw [eval_run_sample_bind]
    refine eval_bind_congr_of_support setup fun s _ => ?_
    rw [← Reduction.run_game]
    exact eval_simIBind_eq_sigRed_with w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 _ _
  have hY₂ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
            ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment
        (fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
          (simIBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
            (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
            pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B pred).getD
              (dummyCollision P ck)))) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision ck
          ((ρ.collCandidateWith w P E ck ct.1.1 ct.2 B pred).getD (dummyCollision P ck)))).run
        (A (ck, ct.1.1))]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, bind_assoc, pure_bind]
    refine congrArg ProbComp.eval (bind_congr fun ck => bind_congr fun ct =>
      bind_congr fun ks => OracleGame.run_eq_exec _ _)
  have hY₃ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))) :=
    hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))
  have hopen := pr_iopenAny_le_with w hw hsig seSetup E B pol pred hA
  rw [← hsim_eq, hY₀, hY₁, hY₂, hY₃] at hfour
  unfold bindAdv at hopen
  unfold crsSimExtractAdv sigUfAdv bindAdv
  dsimp only [hM] at hfour
  linarith

/-- **VOLE-ACT primitive discharge of `actBindInterleavedAdv` (interleaved `.honest`, weak SE).**
Lifts the terminal-per-slot restriction on `spendSign` outputs by allowing arbitrary interleaving
of `spendSign`, `submit`, honest-output `refund`, and `finalize` under fresh-statement (weak)
`crsSimExtractAdv`. -/
theorem actBindInterleavedAdv_voleAct_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindInterleavedAdv (voleAct w .full P).toActScheme B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (ibindSeReduction w P B pol A) +
        sigUfAdv P.sig (ibindSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (ibindCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (ibindHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (ibindOpenCollReduction w hw P seSetup E B pol q A)) := by
  exact interleaved_weakSe_core w hw P hsig seSetup hse E B pol
    (fun st => spendChangedBool B st.toSignState) (bindChangedPred B)
    (fun st => decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ => by
      simp only [bindChangedPred, SpendChangedAt, UnrevealedHonestNf, bindChangedAt, bindUnrevealed,
        InterleavedState.toSignState]
      exact decide_eq_true_iff.symm))
    (fun _ _ _ _ _ _ hch => by
      simp only [bindChangedPred, decide_eq_true_eq] at hch; exact hch.1)
    (fun _ _ _ _ _ hbi _ hch => decide_eq_true fun hmem => by
      simp only [bindChangedPred, decide_eq_true_eq] at hch
      obtain ⟨e, he, hc, hn, hchal, hs, _⟩ := hbi.simLog_ok _ hmem
      rcases hch.2 e he hc.symm hn.symm with hne | hne
      · exact hne hchal.symm
      · exact hne hs.symm)
    hA

/-- **VOLE-ACT `actBindInterleavedAdv` against single-instance primitive experiments (interleaved
`.honest`, weak SE).** -/
theorem actBindInterleavedAdv_voleAct_le_hiding {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (ibindHideReduction w hw P seSetup E B pol q A)
    actBindInterleavedAdv (voleAct w .full P).toActScheme B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (ibindSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (ibindSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (ibindCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (ibindOpenCollReduction w hw P seSetup E B pol q A)]) := by
  dsimp only
  have h := actBindInterleavedAdv_voleAct_le w hw P hsig seSetup hse E B pol hA
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (ibindHideReduction w hw P seSetup E B pol q A)
    (fun ck _ => isQueryBounded_ibindHideReduction w hw P seSetup E B pol q A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

/-- **VOLE-ACT primitive discharge of `actBindComInterleavedAdv` (interleaved `.honest`, weak
SE).** Protects `(chal, s)` and `com'` (`voleActPresCom`) across arbitrarily interleaved
`spendSign`/`submit`/honest-output `refund`/`finalize` chains under fresh-statement (weak)
`crsSimExtractAdv`. -/
theorem actBindComInterleavedAdv_voleAct_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindComInterleavedAdv (voleAct w .full P).toActScheme voleActPresCom B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (ibindComSeReduction w P B pol A) +
        sigUfAdv P.sig (ibindComSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (ibindComCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (ibindComHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (ibindComOpenCollReduction w hw P seSetup E B pol q A)) := by
  exact interleaved_weakSe_core w hw P hsig seSetup hse E B pol
    (fun st => spendChangedComBool B st.toSignState) (bindChangedComPred B)
    (fun st => decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ => by
      simp only [bindChangedComPred, SpendChangedComAt, UnrevealedHonestNf, bindChangedComAt,
        bindUnrevealed, InterleavedState.toSignState]
      exact decide_eq_true_iff.symm))
    (fun _ _ _ _ _ _ hch => by
      simp only [bindChangedComPred, decide_eq_true_eq] at hch; exact hch.1)
    (fun _ _ _ _ _ hbi _ hch => decide_eq_true fun hmem => by
      simp only [bindChangedComPred, decide_eq_true_eq] at hch
      obtain ⟨e, he, hc, hn, hchal, hs, hcom⟩ := hbi.simLog_ok _ hmem
      rcases hch.2 e he hc.symm hn.symm with hne | hne | hne
      · exact hne hchal.symm
      · exact hne hs.symm
      · exact hne hcom.symm)
    hA

/-- **VOLE-ACT `actBindComInterleavedAdv` against single-instance primitive experiments
(interleaved `.honest`, weak SE).** -/
theorem actBindComInterleavedAdv_voleAct_le_hiding {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (ibindComHideReduction w hw P seSetup E B pol q A)
    actBindComInterleavedAdv (voleAct w .full P).toActScheme voleActPresCom B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (ibindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (ibindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (ibindComCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (ibindComOpenCollReduction w hw P seSetup E B pol q A)]) := by
  dsimp only
  have h := actBindComInterleavedAdv_voleAct_le w hw P hsig seSetup hse E B pol hA
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (ibindComHideReduction w hw P seSetup E B pol q A)
    (fun ck _ => isQueryBounded_ibindComHideReduction w hw P seSetup E B pol q A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

/-- **VOLE-ACT primitive discharge of `actBindPresInterleavedAdv` (interleaved `.honest`, strong
SE).** Changing any part of `pres` (including `com'` and proof `π`) across arbitrarily interleaved
`spendSign`/`submit`/honest-output `refund`/`finalize` chains is bounded under explicit strong
simulation-extractability `strongCrsSimExtractAdv`. -/
theorem actBindPresInterleavedAdv_voleAct_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindPresInterleavedAdv (voleAct w .full P).toActScheme B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (ibindPresStrongSeReduction w P B pol A) +
        sigUfAdv P.sig (ibindPresSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (ibindPresCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (ibindPresHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (ibindPresOpenCollReduction w hw P seSetup E B pol q A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  let pred := bindChangedPresPred B
  have hzk : actBindPresInterleavedAdv (voleAct w .full P).toActScheme B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindPresZkReduction w P B pol A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (interleavedSpendSignGame (interleavedVoleActSim w P ct.2) B pol (ck, ct.1)
            (fun _ st => spendChangedPresBool B st.toSignState)).run (A (ck, ct.1))] :=
    interleaved_le_zk_add_sim w P B pol (fun st => spendChangedPresBool B st.toSignState) A
  let setup := bindSeSetup P seSetup
  have hdrop (f : V.CK → (V.CRS × V.Trap) × ExtTrap → Experiment) :
      ProbComp.eval (setup >>= fun s => f s.1 s.2.1) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => f ck ct) := by
    simp only [setup, bindSeSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]
  have hsim_eq : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (interleavedSpendSignGame (interleavedVoleActSim w P ct.2) B pol (ck, ct.1)
          (fun _ st => spendChangedPresBool B st.toSignState)).run (A (ck, ct.1))) =
      ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
            (A (s.1, s.2.1.1.1))) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (ck, ct.1.1))]
    simp only [ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ct => ?_))
    have h := eval_interleavedSim_eq_simIBindGame_with w P B pol ck ct.1.1 ct.1.2
      (fun v => decide (∃ a ∈ v.accepted, pred v.notes v.revealed v.signed a = true))
      (A (ck, ct.1.1))
    have heq : (fun (_ : Out) (st : InterleavedState (voleActTypes V) SCtx Origin D) =>
        spendChangedPresBool B st.toSignState) =
      (fun (_ : Out) (st : InterleavedState (voleActTypes V) SCtx Origin D) =>
        decide (∃ a ∈ (isimViewOfInterleaved st).accepted,
          pred (isimViewOfInterleaved st).notes (isimViewOfInterleaved st).revealed
            (isimViewOfInterleaved st).signed a = true)) :=
      funext fun _ => funext fun st => decide_eq_decide.mpr (exists_congr fun a =>
        and_congr_right fun _ => by
          simp only [pred, bindChangedPresPred, SpendChangedPresAt, UnrevealedHonestNf,
            bindChangedPresAt, bindUnrevealed, InterleavedState.toSignState, isimViewOfInterleaved]
          exact (@decide_eq_true_iff _
            (instDecidableBindChangedPresAt B st.notes st.revealed st.signed a)).symm)
    have hfeq : (fun (_ : Out) (ρ : IBindState w V SCtx Origin D) =>
        decide (∃ a ∈ (isimViewOfBind ρ).accepted,
          pred (isimViewOfBind ρ).notes (isimViewOfBind ρ).revealed
            (isimViewOfBind ρ).signed a = true)) =
      (fun (_ : Out) (ρ : IBindState w V SCtx Origin D) =>
        decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true)) := rfl
    rw [heq]; rw [hfeq] at h; simpa only [ProbComp.eval_bind] using h
  have hfour := simIBind_four_way_with w hw hsig seSetup E B pol pred
    (fun ck ρ xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed))
    (fun _ _ _ _ _ _ hch => by
      simp only [pred, bindChangedPresPred, decide_eq_true_eq] at hch; exact hch.1)
    (fun ck _ _ ρ a hbi ha hch => decide_eq_true fun hmem => by
      simp only [pred, bindChangedPresPred, decide_eq_true_eq] at hch
      obtain ⟨e, he, hpair⟩ := List.mem_map.mp hmem
      obtain ⟨hstmt, hpi⟩ := Prod.mk.inj hpair
      have hctx : e.ctx = a.ctx := congrArg SpendStmt.ctx hstmt
      have hchal : B.spendDigest e.sctx e.sb = B.spendDigest a.sctx a.sb :=
        congrArg SpendStmt.chal hstmt
      have hnf : e.nf = a.nf := congrArg SpendStmt.nf hstmt
      have hseq : e.s = a.s := congrArg SpendStmt.s hstmt
      have hcom : e.pres.2.2.1 = a.pres.2.2.1 := congrArg SpendStmt.com' hstmt
      have ⟨hep1, hep2⟩ := hbi.signed_pres_ok e he
      have ⟨hap1, hap2⟩ := hbi.acc_pres_ok a ha
      have hpres : e.pres = a.pres :=
        Prod.ext (by rw [hep1, hap1, hnf])
          (Prod.ext (by rw [hep2, hap2, hseq]) (Prod.ext hcom hpi))
      rcases hch.2 e he hctx hnf with hne | hne | hne
      · exact hne hchal
      · exact hne hseq
      · exact hne hpres)
    A
  dsimp only at hfour
  have hY₀ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
            | none => false
            | some xπ => decide (xπ ∉ signedProofLog s.1 ρ.pk B ρ.signed) &&
                Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval (strongCrsSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (ibindPresStrongSeReduction w P B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith ck B pred with
          | none => false
          | some xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed) &&
              Escapes P.nizk E (spendRel w .full P) ct.1.1 ct.2 xπ.1 xπ.2)).run (A (ck, ct.1.1))]
    simp only [strongCrsSimExtractExperiment, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => ?_)
    unfold ibindPresStrongSeReduction
    rw [eval_run_sample_bind]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ks => ?_))
    rw [eval_simIBind_eq_strongSeRed_with, Reduction.run_game]; rfl
  have hY₁ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyForgery P s.1 s.2.2)
            P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval ((sigGame P.sig).run (ibindPresSigReduction w P seSetup E B pol A)) := by
    unfold ibindPresSigReduction
    rw [eval_run_sample_bind]
    refine eval_bind_congr_of_support setup fun s _ => ?_
    rw [← Reduction.run_game]
    exact eval_simIBind_eq_sigRed_with w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 _ _
  have hY₂ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
            ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment
        (ibindPresCollReduction w P seSetup E B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision ck
          ((ρ.collCandidateWith w P E ck ct.1.1 ct.2 B pred).getD (dummyCollision P ck)))).run
        (A (ck, ct.1.1))]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme,
      ibindPresCollReduction, bind_assoc, pure_bind]
    refine congrArg ProbComp.eval (bind_congr fun ck => bind_congr fun ct =>
      bind_congr fun ks => OracleGame.run_eq_exec _ _)
  have hY₃ : ProbComp.eval (setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run
          (A (s.1, s.2.1.1.1))) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => P.sig.keyGen >>= fun ks =>
        (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))) :=
    hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simIBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))
  have hopen := pr_iopenAny_le_with w hw hsig seSetup E B pol pred hA
  rw [← hsim_eq, hY₀, hY₁, hY₂, hY₃] at hfour
  unfold ibindPresHideReduction ibindPresOpenCollReduction
  unfold bindAdv at hopen
  unfold strongCrsSimExtractAdv sigUfAdv bindAdv
  dsimp only [hM] at hfour
  linarith

/-- **VOLE-ACT `actBindPresInterleavedAdv` against single-instance primitive experiments
(interleaved `.honest`, strong SE).** -/
theorem actBindPresInterleavedAdv_voleAct_le_hiding {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (ibindPresHideReduction w hw P seSetup E B pol q A)
    actBindPresInterleavedAdv (voleAct w .full P).toActScheme B pol A ≤
      (zkAdv P.nizk (spendRel w .full P) (interleavedBindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (ibindPresStrongSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (ibindPresSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (ibindPresCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (ibindPresOpenCollReduction w hw P seSetup E B pol q A)]) := by
  dsimp only
  have h := actBindPresInterleavedAdv_voleAct_le w hw P hsig seSetup hse E B pol hA
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (ibindPresHideReduction w hw P seSetup E B pol q A)
    (fun ck _ => isQueryBounded_ibindPresHideReduction w hw P seSetup E B pol q A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

/-- **End-to-end interleaved VOLE-ACT request + `com'` binding (weak SE).** Chains
`moleOnly_act_interleaved_reqBind_com`, `actBindComInterleavedAdv_voleAct_le_hiding`, and
`HashCR.digestCollAdv_eq_collisionExperiment` under arbitrary interleaving of `spendSign`, `submit`,
honest-output `refund`, and `finalize`. -/
theorem moleOnly_act_interleaved_reqBind_com_voleAct {Param : Type} [DecidableEq SCtx]
    [Inhabited SCtx] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) V.Chal)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let B := SpendReqBinding.ofHashCR hChal hBody d
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (ibindComHideReduction w hw P seSetup E B pol q A)
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        decide (FieldTransplanted st.toSignState fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            voleActPresCom e.pres ≠ voleActPresCom a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (interleavedBindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (ibindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (ibindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (ibindComCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (ibindComOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (interleavedDigestCollFinder S B pol A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (interleavedBodyCollFinder S B pol A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_interleaved_reqBind_com (voleAct w .full P).toActScheme voleActPresCom
    (SpendReqBinding.ofHashCR hChal hBody d) pol hfc A
  have hact := actBindComInterleavedAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

/-- **End-to-end interleaved VOLE-ACT full-presentation request binding (strong SE).** Chains
`moleOnly_act_interleaved_reqBind_pres`, `actBindPresInterleavedAdv_voleAct_le_hiding`, and
`HashCR.digestCollAdv_eq_collisionExperiment` under arbitrary interleaving of `spendSign`, `submit`,
honest-output `refund`, and `finalize`. -/
theorem moleOnly_act_interleaved_reqBind_pres_voleAct {Param : Type} [DecidableEq SCtx]
    [Inhabited SCtx] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) V.Chal)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let B := SpendReqBinding.ofHashCR hChal hBody d
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (ibindPresHideReduction w hw P seSetup E B pol q A)
    Pr[interleavedSpendSignExperiment S B pol (fun _ st =>
        decide (FieldTransplanted st.toSignState fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            e.pres ≠ a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (interleavedBindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (ibindPresStrongSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (ibindPresSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (ibindPresCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (ibindPresOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (interleavedDigestCollFinder S B pol A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (interleavedBodyCollFinder S B pol A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_interleaved_reqBind_pres (voleAct w .full P).toActScheme
    (SpendReqBinding.ofHashCR hChal hBody d) pol hfc A
  have hact := actBindPresInterleavedAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

end InterleavedMain

end IBindOracle

end MoleSpec.RequestBinding.MoleOnly
