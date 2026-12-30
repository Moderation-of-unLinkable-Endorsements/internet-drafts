module

public import MoleSpec.Credential.Discharge.Conservation
import CslibFrontier.Tactic.SuppCases

/-!
# Revocation for VOLE-ACT

This module bounds `actHonestForgeAdv` and `actHonestZeroForgeAdv` (`S6`) for the salted,
proof-free VOLE-ACT scheme with all bindings enabled (`Binding.full`) and width `1 < 2 ^ w`,
assuming `P.sig.Correct`.

In `honestGame`, the Moderator signs tags only for honest Clients' issuances and updates (there is
no raw `issue` even for `c = 0`, `submit` issues no `update` even for `r = 0`, and `present`
refuses when `Balance.update s r = none`), while the adversary may inspect every message, reveal
any honest Client's Credential, and submit presentations of its own. The reduction `revLogRed`
plays this game around the signing oracle of `sigGame` and records every certified tag together
with the honest Client's `w`-bit message and opening, as well as every accepted submitted
presentation.

Under an extraction reference string sampled from `extSetup : ProbComp (V.CRS × ExtTrap)` (separate
from `P.nizk.simSetup`, paid for by `distAdvantage P.nizk.setup (Prod.fst <$> extSetup)` on
`revCrsDist`), the internal invariant `RevInv` ensures that every signed tag corresponds to a
recorded honest `Note` whose balance is `t + x`. (`P.sig.Correct` is needed so that every tag the
Moderator signs is accepted by the honest Client and therefore recorded as a `Note`.) For any
accepted submitted presentation, unless its proof escapes the extractor (`revKsReduction`,
emitting at most `q` proofs for a `q`-query adversary), its extracted tag is unsigned
(`revSigReduction`), or its extracted opening collides with the honest opening of the signed tag
(`revBindReduction`), the extracted witness matches that `Note`'s context, nullifier, and balance
`t + x` in the *final* `st.notes`. Since `spendRel w .full P` enforces `t + x = t' + s` over `ℕ`,
`s ≤ t + x` holds. `actHonestZeroForgeAdv_voleAct_le` follows from `actHonestForgeAdv_voleAct_le`
via `actHonestZeroForgeAdv_le`; because `SpendsRevoked` requires *all* matching honest notes in the
final `st.notes` to have balance zero (excluding nullifier collisions with positive-balance honest
notes, even issued later), no `q² / |V.Nf|` birthday term appears. Separately,
`zero_balance_no_witness` is a standalone relation-level corollary showing `¬(1 ≤ st.s)` when
`wt.t + wt.x = 0`.

## Main definitions

* `MoleSpec.Credential.RevState`, `MoleSpec.Credential.revHandler`,
  `MoleSpec.Credential.revLogRed`: the transcript-keeping reduction around `sigGame`.
* `MoleSpec.Credential.revCrsDist`, `MoleSpec.Credential.revKsReduction`,
  `MoleSpec.Credential.revSigReduction`, `MoleSpec.Credential.revBindReduction`: the four
  explicit reductions.

## Main results

* `MoleSpec.Credential.zero_balance_no_witness`: standalone relation-level corollary that no
  witness of `spendRel w .full P` spends a positive amount when `wt.t + wt.x = 0`.
* `MoleSpec.Credential.actHonestForgeAdv_voleAct_le`: every accepted submitted presentation is
  covered by an honest Credential in the final `st.notes` (same context and nullifier), up to the
  four primitive advantages.
* `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le`: zero-balance revocation soundness
  (`SpendsRevoked` on final `st.notes`, excluding nullifier collisions) for VOLE-ACT.
* `MoleSpec.Credential.isQueryBounded_revSigReduction`,
  `MoleSpec.Credential.length_le_of_mem_support_revKsReduction`: signing-query and proof-count
  bounds.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

variable {V : VoleActTypes} [Inhabited V.Ctx]

/-! ### The Moderator and the honest Clients around a signing oracle -/

/-- The state of the reduction that plays the game for revocation around a signing oracle: the
Moderator's public key, the books of the game other than the secret key, and a transcript. -/
structure RevState (w : ℕ) (V : VoleActTypes) where
  /-- The Moderator's public key. -/
  pk : V.SPK
  /-- The nullifier store. -/
  seen : List (V.Ctx × V.Nf)
  /-- The honest Clients' Credentials. -/
  clients : List (Option (V.Ctx × VCred V))
  /-- Every Credential an honest Client has held. -/
  notes : List (Note (voleActTypes V))
  /-- The submitted presentations the Moderator accepted. -/
  accepted : List (V.Ctx × V.Nf × ℕ)
  /-- The honest Credential states the Moderator certified: the signed tag, the `w`-bit message
  its commitment commits to, and the honest opening. -/
  certs : List (TagMsg w V × ComMsg w V × V.Opn)
  /-- The statements and proofs of the submitted presentations the Moderator accepted. -/
  subs : List (SpendStmt V × V.Pi)

/-- **Zero-balance underflow is impossible (standalone relation-level corollary).** Under full
bindings, no witness of `spendRel` can spend a positive amount when its credit and tag amount sum
to zero. (The game-level `actHonestZeroForgeAdv_voleAct_le` instead follows from
`actHonestForgeAdv_voleAct_le` via `actHonestZeroForgeAdv_le`.) -/
theorem zero_balance_no_witness {w : ℕ} {P : VoleActPrims w V} {wt : SpendWit V}
    {st : SpendStmt V} (hrel : spendRel w .full P wt st) (hzero : wt.t + wt.x = 0) :
    ¬(1 ≤ st.s) := by
  have heq : wt.t + wt.x = wt.t' + st.s := hrel.sum_eq rfl
  omega

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]

/-- The operations of the game for revocation for VOLE-ACT, with every signature of the Moderator
obtained from a signing oracle. Each handler also extends the transcript. -/
noncomputable def revHandler (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) :
    (q : HonestQuery w (voleActTypes V)) →
      StateT (RevState w V) (ProbOracleComp (fun _ : TagMsg w V => V.Sg)) q.Reply
  | .issue ctx c => fun ρ =>
    ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf =>
    ProbOracleComp.sample P.com.openGen >>= fun o =>
    ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
    let z0 : Balance w := ⟨0, Nat.two_pow_pos w⟩
    let c0 := P.com.com ck (nf, ctx, z0) o
    ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg) (c0, salt, true, ctx, c) >>= fun σ =>
    if P.sig.verify ρ.pk (c0, salt, true, ctx, c) σ then
      pure (some (c0, (salt, σ)),
        { ρ with
          clients := ρ.clients ++ [some (ctx, ⟨nf, 0, o, c0, salt, true, c.val, σ⟩)]
          notes := ⟨ctx, nf, ((voleAct w .full P).balance
            ⟨nf, 0, o, c0, salt, true, c.val, σ⟩).val⟩ :: ρ.notes
          certs := ((c0, salt, true, ctx, c), (nf, ctx, z0), o) :: ρ.certs })
    else
      pure (some (c0, (salt, σ)),
        { ρ with
          clients := ρ.clients ++ [none]
          certs := ((c0, salt, true, ctx, c), (nf, ctx, z0), o) :: ρ.certs })
  | .present i chal s r => fun ρ =>
    match ρ.clients[i]? with
    | some (some (ctx, cred)) =>
      if (((voleAct w .full P).balance cred).update s r).isSome then
        if hok : spendOk w .full P ck ρ.pk ctx cred s then
          ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
          ProbOracleComp.sample P.com.openGen >>= fun o' =>
          let t' : Balance w := ⟨cred.t + cred.x - s, hok.2.change_lt⟩
          let c' := P.com.com ck (nf', ctx, t') o'
          ProbOracleComp.sample (P.nizk.prove crs
            (spendStmt ck ρ.pk ctx chal cred s c') (spendWit cred s nf' o')) >>= fun π =>
          if s < 2 ^ w ∧
              P.nizk.verify crs ⟨ck, ρ.pk, ctx, chal, cred.nf, s, c'⟩ π = true then
            if s = s ∧ (ctx, cred.nf) ∉ ρ.seen then
              if hr : r < 2 ^ w then
                ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
                ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg)
                  (c', salt, false, ctx, ⟨r, hr⟩) >>= fun σ =>
                if cred.t + cred.x - s + r < 2 ^ w then
                  if P.sig.verify ρ.pk (c', salt, false, ctx, ⟨r, hr⟩) σ = true then
                    pure (some ((cred.nf, s, c', π), some (r, salt, σ)),
                      { ρ with
                        seen := (ctx, cred.nf) :: ρ.seen
                        clients := (ρ.clients.set i none).set i (some (ctx,
                          ⟨nf', cred.t + cred.x - s, o', c', salt, false, r, σ⟩))
                        notes := ⟨ctx, nf', ((voleAct w .full P).balance
                          ⟨nf', cred.t + cred.x - s, o', c', salt, false, r, σ⟩).val⟩ :: ρ.notes
                        certs := ((c', salt, false, ctx, ⟨r, hr⟩), (nf', ctx, t'), o') :: ρ.certs })
                  else
                    pure (some ((cred.nf, s, c', π), some (r, salt, σ)),
                      { ρ with
                        seen := (ctx, cred.nf) :: ρ.seen
                        clients := ρ.clients.set i none
                        certs := ((c', salt, false, ctx, ⟨r, hr⟩), (nf', ctx, t'), o') :: ρ.certs })
                else
                  pure (some ((cred.nf, s, c', π), some (r, salt, σ)),
                    { ρ with
                      seen := (ctx, cred.nf) :: ρ.seen
                      clients := ρ.clients.set i none
                      certs := ((c', salt, false, ctx, ⟨r, hr⟩), (nf', ctx, t'), o') :: ρ.certs })
              else
                pure (some ((cred.nf, s, c', π), none),
                  { ρ with seen := (ctx, cred.nf) :: ρ.seen, clients := ρ.clients.set i none })
            else
              pure (some ((cred.nf, s, c', π), none), { ρ with clients := ρ.clients.set i none })
          else
            pure (some ((cred.nf, s, c', π), none), { ρ with clients := ρ.clients.set i none })
        else pure (none, { ρ with clients := ρ.clients.set i none })
      else pure (none, ρ)
    | _ => pure (none, ρ)
  | .reveal i => fun ρ =>
    match ρ.clients[i]? with
    | some (some (_, cred)) => pure (some cred, ρ)
    | _ => pure (none, ρ)
  | .submit ctx chal s pres => fun ρ =>
    if pres.2.1 < 2 ^ w ∧
        P.nizk.verify crs ⟨ck, ρ.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩ pres.2.2.2 = true then
      if pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.seen then
        pure (true,
          { ρ with
            seen := (ctx, pres.1) :: ρ.seen
            accepted := (ctx, pres.1, s) :: ρ.accepted
            subs := (⟨ck, ρ.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩, pres.2.2.2) :: ρ.subs })
      else pure (false, ρ)
    else pure (false, ρ)

/-- The reduction that plays the game for revocation for VOLE-ACT around a signing oracle, for
the commitment key `ck` and the reference string `crs`. Its output is computed from its final
state by `out`. -/
noncomputable def revLogRed (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) {Out' : Type}
    (out : Unit → RevState w V → Out') :
    Reduction (HonestQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg w V => V.Sg)
      (RevState w V) V.SPK V.SPK Unit Out' where
  init pk := pure (pk, ⟨pk, [], [], [], [], [], []⟩)
  handler := revHandler w P ck crs
  out := out

/-- The game for revocation for VOLE-ACT, played by the reduction `revLogRed` around the signing
game. -/
private noncomputable abbrev revGame [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (ck : V.CK) (crs : V.CRS) (out : Unit → RevState w V → TagMsg w V × V.Sg) :
    OracleGame (HonestQuery.Reply (w := w) (T := voleActTypes V))
      (RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) V.SPK Unit :=
  (revLogRed w P ck crs out).game (sigGame P.sig)

/-- The state of the game for revocation that a state of `revGame` stands for: the transcript
and the tags signed are dropped. -/
private def revRep {w : ℕ} (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    HonestState (voleActTypes V) :=
  ⟨st.1.pk, (st.1.pk, st.2.1.2), st.1.seen, st.1.clients, st.1.notes, st.1.accepted⟩

section Bridge

variable [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V} {ck : V.CK} {crs : V.CRS}
  {out : Unit → RevState w V → TagMsg w V × V.Sg}

private theorem oracle_revGame (q : HonestQuery w (voleActTypes V))
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    (revGame w P ck crs out).oracle q st = (fun x => (x.1.1, x.1.2, x.2)) <$>
      ((revHandler w P ck crs q st.1).runState (sigGame P.sig).oracle).run st.2 := rfl

private theorem map_revRep_present (i : ℕ) (chal : V.Chal) (s r : ℕ)
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    (ProbComp.eval ((revGame w P ck crs out).oracle (.present i chal s r) st)).map
        (Prod.map id revRep) =
      ProbComp.eval
        (honestOracle (voleAct w .full P).toActScheme (ck, crs) (.present i chal s r)
          (revRep st)) := by
  simp only [oracle_revGame, revHandler, honestOracle, revRep, HonestState.addNote]
  generalize (voleAct w .full P).balance = bal
  rcases st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩
  · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  · by_cases hupd : ((bal cred).update s r).isSome = true
    · by_cases hok : spendOk w .full P ck st.1.pk ctx cred s
      · simp only [ite_eq_left hupd, voleAct, dite_eq_left hok, tagMsg_full, comMsg_full,
          ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
          StateT.run_lift, map_bind, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π => ?_)))
        by_cases hπ : s < 2 ^ w ∧ P.nizk.verify crs
            ⟨ck, st.1.pk, ctx, chal, cred.nf, s,
              P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'⟩ π = true
        · by_cases hfr : (ctx, cred.nf) ∈ st.1.seen
          · simp only [ite_eq_left hπ, hfr, not_true_eq_false, and_false, ite_false,
              ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
              PMF.pure_map]
            rfl
          · by_cases hr : r < 2 ^ w
            · simp only [ite_eq_left hπ, hfr, not_false_eq_true, and_self, ite_true,
                dite_eq_left hr, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift,
                run_sigGame_oracle, map_bind, bind_assoc, pure_bind, ProbComp.eval_bind,
                PMF.map_bind]
              refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
              by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
              · by_cases hv : P.sig.verify st.1.pk
                    (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                      salt, false, ctx, ⟨r, hr⟩) σ = true
                · simp only [ite_eq_left hlt, dite_eq_left hlt, hv, ite_true,
                    ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
                    PMF.pure_map]
                  rfl
                · replace hv := Bool.eq_false_iff.mpr hv
                  simp only [ite_eq_left hlt, dite_eq_left hlt, hv, Bool.false_eq_true, ite_false,
                    ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
                    PMF.pure_map]
                  rfl
              · simp only [ite_eq_right hlt, dite_eq_right hlt, ProbOracleComp.runState_pure,
                  StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
                rfl
            · simp only [ite_eq_left hπ, hfr, not_false_eq_true, and_self, ite_true,
                dite_eq_right hr, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
                pure_bind, ProbComp.eval_pure, PMF.pure_map]
              rfl
        · simp only [ite_eq_right hπ, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
      · simp only [ite_eq_left hupd, voleAct, dite_eq_right hok, ProbOracleComp.runState_pure,
          StateT.run_pure, map_pure, pure_bind, ProbComp.eval_pure, PMF.pure_map]
        rfl
    · simp only [ite_eq_right hupd, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.pure_map]
      rfl

private theorem map_revRep_oracle (q : HonestQuery w (voleActTypes V))
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    (ProbComp.eval ((revGame w P ck crs out).oracle q st)).map (Prod.map id revRep) =
      ProbComp.eval (honestOracle (voleAct w .full P).toActScheme (ck, crs) q (revRep st)) := by
  cases q with
  | issue ctx c =>
    simp only [oracle_revGame, revHandler, honestOracle, voleAct, HonestState.addNote,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, run_sigGame_oracle,
      map_bind, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind, revRep, tagMsg_full,
      comMsg_full]
    refine congrArg _ (funext fun nf => congrArg _ (funext fun o => congrArg _ (funext fun salt =>
      congrArg _ (funext fun σ => ?_))))
    by_cases hv : P.sig.verify st.1.pk
        (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true
    · simp only [hv, ite_true, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · replace hv := Bool.eq_false_iff.mpr hv
      simp only [hv, Bool.false_eq_true, ite_false, ProbOracleComp.runState_pure, StateT.run_pure,
        map_pure, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | present i chal s r => exact map_revRep_present i chal s r st
  | reveal i =>
    simp only [oracle_revGame, revHandler, honestOracle, revRep]
    rcases st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩ <;>
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
        PMF.pure_map] <;> rfl
  | submit ctx chal s pres =>
    simp only [oracle_revGame, revHandler, honestOracle, revRep, voleAct]
    by_cases hv : pres.2.1 < 2 ^ w ∧
        P.nizk.verify crs ⟨ck, st.1.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩ pres.2.2.2 = true
    · simp only [ite_eq_left hv]
      by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ st.1.seen
      · simp only [hc, not_false_eq_true, and_self, ite_true, ProbOracleComp.runState_pure,
          StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
        rfl
      · simp only [hc, ite_false, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
          ProbComp.eval_pure, PMF.pure_map]
        rfl
    · simp only [ite_eq_right hv, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.pure_map]
      rfl

private theorem map_revRep_init (zero : Bool) :
    (ProbComp.eval (revGame w P ck crs out).init).map (Prod.map id revRep) =
      ProbComp.eval (honestGame (voleAct w .full P).toActScheme (ck, crs) zero).init := by
  simp only [revGame, Reduction.game, revLogRed, sigGame, honestGame, voleAct, bind_assoc,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

private theorem map_revRep_law (zero : Bool)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ((revGame w P ck crs out).law A).map (Prod.map id revRep) =
      (honestGame (voleAct w .full P).toActScheme (ck, crs) zero).law A :=
  OracleGame.law_map_of_represent _ _ revRep (map_revRep_init zero)
    (fun q st => map_revRep_oracle q st) A

end Bridge

/-! ### What the transcript always satisfies -/

/-- The invariant of `revGame` for the commitment key `ck` and the reference string `crs`. -/
structure RevInv (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) : Prop where
  /-- The key pair of the signing game is one that key generation outputs. -/
  keys_mem : st.2.1 ∈ (ProbComp.eval P.sig.keyGen).support
  /-- The reduction holds the public key of the signing game. -/
  pk_eq : st.1.pk = st.2.1.1
  /-- The tags the signing game signed are the certified tags of the transcript. -/
  signed_eq : st.2.2 = st.1.certs.map Prod.fst
  /-- Every certified tag carries the commitment to its message under its opening, and an honest
  Client has held a Credential with the context and the nullifier of the message, whose balance
  is the credit of the message plus the amount of the tag. -/
  certs : ∀ c ∈ st.1.certs, c.1.1 = P.com.com ck c.2.1 c.2.2 ∧
    ∃ n ∈ st.1.notes, n.ctx = c.2.1.2.1 ∧ n.nf = c.2.1.1 ∧
      n.bal = c.2.1.2.2.val + c.1.2.2.2.2.val
  /-- Every accepted submitted presentation is recorded with its statement. -/
  accepted : ∀ a ∈ st.1.accepted, ∃ xπ ∈ st.1.subs, a = (xπ.1.ctx, xπ.1.nf, xπ.1.s)
  /-- Every recorded statement is for this commitment key and public key, and its proof
  verifies. -/
  subs : ∀ xπ ∈ st.1.subs, xπ.1.ck = ck ∧ xπ.1.pk = st.1.pk ∧ P.nizk.verify crs xπ.1 xπ.2 = true
  /-- The balance of every Credential an honest Client holds is in range. -/
  clients : ∀ ctx cred, some (ctx, cred) ∈ st.1.clients → cred.t + cred.x < 2 ^ w

section Invariant

variable [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V} {ck : V.CK} {crs : V.CRS}
  {out : Unit → RevState w V → TagMsg w V × V.Sg}

private theorem revInv_init :
    ∀ ps ∈ (ProbComp.eval (revGame w P ck crs out).init).support, RevInv w P ck crs ps.2 := by
  intro ps hps
  simp only [revGame, Reduction.game, revLogRed, sigGame, bind_assoc, pure_bind] at hps
  supp_cases hps with ⟨keys, hkeys, rfl⟩
  exact ⟨hkeys, rfl, rfl, by simp, by simp, by simp, by simp⟩

omit [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
private theorem val_balance_voleAct (cred : VCred V) (h : cred.t + cred.x < 2 ^ w) :
    ((voleAct w .full P).balance cred).val = cred.t + cred.x := by
  simp only [voleAct, dite_eq_left h]

private theorem revInv_present (hsig : P.sig.Correct) (i : ℕ) (chal : V.Chal) (s r : ℕ)
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) (h : RevInv w P ck crs st) :
    ∀ z ∈ ((revGame w P ck crs out).oracleLaw (.present i chal s r) st).support,
      RevInv w P ck crs z.2 := by
  have hclients_none : ∀ ctx' cred',
      some (ctx', cred') ∈ st.1.clients.set i none → cred'.t + cred'.x < 2 ^ w := by
    intro ctx' cred' hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact h.clients ctx' cred' hm
    · cases hm
  intro z hz
  simp only [OracleGame.oracleLaw, oracle_revGame, revHandler] at hz
  rcases hcl : st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩
  · simp only [hcl, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
    supp_cases hz
    exact h
  · simp only [hcl, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
    supp_cases hz
    exact h
  · simp only [hcl] at hz
    have hcred_lt : cred.t + cred.x < 2 ^ w := h.clients ctx cred (List.mem_of_getElem? hcl)
    have hdrop : RevInv w P ck crs ({ st.1 with clients := st.1.clients.set i none }, st.2) :=
      ⟨h.keys_mem, h.pk_eq, h.signed_eq, h.certs, h.accepted, h.subs, hclients_none⟩
    by_cases hupd : (((voleAct w .full P).balance cred).update s r).isSome = true
    · by_cases hok : spendOk w .full P ck st.1.pk ctx cred s
      · simp only [ite_eq_left hupd, dite_eq_left hok, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc,
          pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨nf', -, o', -, π, -, hz⟩ := hz
        by_cases hπ : s < 2 ^ w ∧ P.nizk.verify crs
            ⟨ck, st.1.pk, ctx, chal, cred.nf, s,
              P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'⟩ π = true
        · by_cases hfr : (ctx, cred.nf) ∈ st.1.seen
          · simp only [ite_eq_left hπ, hfr, not_true_eq_false, and_false, ite_false,
              ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            subst hz
            exact hdrop
          · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hupd
            have hlt' : cred.t + cred.x - s + r < 2 ^ w := by
              have := (Balance.update_eq_some_iff.mp hc').2.1
              rwa [val_balance_voleAct cred hcred_lt] at this
            have hr : r < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt'
            simp only [ite_eq_left hπ, hfr, not_false_eq_true, and_self, ite_true,
              dite_eq_left hr, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift,
              run_sigGame_oracle, map_bind, bind_assoc, pure_bind, ProbComp.eval_bind,
              PMF.mem_support_bind_iff] at hz
            obtain ⟨salt, -, σ, hσ, hz⟩ := hz
            have hchg : cred.t + cred.x - s < 2 ^ w := hok.2.change_lt
            have hv : P.sig.verify st.1.pk
                (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hchg⟩) o',
                  salt, false, ctx, ⟨r, hr⟩) σ = true := by
              rw [h.pk_eq]
              exact hsig st.2.1 h.keys_mem _ σ hσ
            simp only [ite_eq_left hlt', ite_eq_left hv, ProbOracleComp.runState_pure,
              StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz
            refine ⟨h.keys_mem, h.pk_eq, congrArg (List.cons _) h.signed_eq, ?_, h.accepted,
              h.subs, ?_⟩
            · intro cert hcert
              rcases List.mem_cons.mp hcert with rfl | hcert
              · refine ⟨rfl, ⟨ctx, nf', _⟩, List.mem_cons_self, rfl, rfl, ?_⟩
                exact val_balance_voleAct _ hlt'
              · obtain ⟨hcom, n, hn, hnc, hnn, hnb⟩ := h.certs cert hcert
                exact ⟨hcom, n, List.mem_cons_of_mem _ hn, hnc, hnn, hnb⟩
            · intro ctx' cred' hm
              rcases List.mem_or_eq_of_mem_set hm with hm | hm
              · exact hclients_none ctx' cred' hm
              · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                exact hlt'
        · simp only [ite_eq_right hπ, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact hdrop
      · simp only [ite_eq_left hupd, dite_eq_right hok, ProbOracleComp.runState_pure,
          StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz
        exact hdrop
    · simp only [ite_eq_right hupd, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      exact h

private theorem revInv_oracle (hsig : P.sig.Correct) (q : HonestQuery w (voleActTypes V))
    (st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) (h : RevInv w P ck crs st) :
    ∀ z ∈ ((revGame w P ck crs out).oracleLaw q st).support, RevInv w P ck crs z.2 := by
  intro z hz
  cases q with
  | issue ctx c =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, run_sigGame_oracle,
      map_bind, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨nf, -, o, -, salt, -, σ, hσ, hz⟩ := hz
    have hv : P.sig.verify st.1.pk
        (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true := by
      rw [h.pk_eq]
      exact hsig st.2.1 h.keys_mem _ σ hσ
    simp only [ite_eq_left hv, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    have hlt : 0 + c.val < 2 ^ w := by simpa only [Nat.zero_add] using c.isLt
    refine ⟨h.keys_mem, h.pk_eq, congrArg (List.cons _) h.signed_eq, ?_, h.accepted, h.subs, ?_⟩
    · intro cert hcert
      rcases List.mem_cons.mp hcert with rfl | hcert
      · refine ⟨rfl, ⟨ctx, nf, _⟩, List.mem_cons_self, rfl, rfl, ?_⟩
        exact val_balance_voleAct _ hlt
      · obtain ⟨hcom, n, hn, hnc, hnn, hnb⟩ := h.certs cert hcert
        exact ⟨hcom, n, List.mem_cons_of_mem _ hn, hnc, hnn, hnb⟩
    · intro ctx' cred' hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h.clients ctx' cred' hm
      · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hlt
  | present i chal s r => exact revInv_present hsig i chal s r st h z hz
  | reveal i =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler] at hz
    rcases hcl : st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩ <;>
      simp only [hcl, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz <;>
      supp_cases hz <;> exact h
  | submit ctx chal s pres =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler] at hz
    by_cases hv : pres.2.1 < 2 ^ w ∧
        P.nizk.verify crs ⟨ck, st.1.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩ pres.2.2.2 = true
    · by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ st.1.seen
      · simp only [ite_eq_left hv, ite_eq_left hc, ProbOracleComp.runState_pure, StateT.run_pure,
          map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz
        refine ⟨h.keys_mem, h.pk_eq, h.signed_eq, h.certs, ?_, ?_, h.clients⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨_, List.mem_cons_self, by simp only [hc.1]⟩
          · obtain ⟨xπ, hxπ, rfl⟩ := h.accepted a ha
            exact ⟨xπ, List.mem_cons_of_mem _ hxπ, rfl⟩
        · intro xπ hxπ
          rcases List.mem_cons.mp hxπ with rfl | hxπ
          · exact ⟨rfl, rfl, hv.2⟩
          · exact h.subs xπ hxπ
      · simp only [ite_eq_left hv, ite_eq_right hc, ProbOracleComp.runState_pure, StateT.run_pure,
          map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz
        exact h
    · simp only [ite_eq_right hv, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      exact h

private theorem revInv_law (hsig : P.sig.Correct)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ∀ z ∈ ((revGame w P ck crs out).law A).support, RevInv w P ck crs z.2 :=
  OracleGame.forall_mem_support_law _ _ revInv_init (revInv_oracle hsig) A

end Invariant

/-! ### What the trapdoor finds in a revocation transcript -/

namespace RevState

/-- Whether some accepted submitted proof escapes the extractor. -/
private def escapes {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : RevState w V) : Bool :=
  ρ.subs.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2

/-- The first extracted witness whose presented tag is not among the certified honest tags. -/
def forgery {ExtTrap : Type} [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : RevState w V) : Option (TagMsg w V × V.Sg) :=
  findForgery P (ρ.certs.map Prod.fst) (extractWits w P E crs td ρ.subs)

/-- The openings named by the extracted submitted witnesses together with the honest openings of
all certified tags. -/
def openings {w : ℕ} (P : VoleActPrims w V) (wits : List (TrueStatement (spendRel w .full P)))
    (ρ : RevState w V) : List (Opening w V) :=
  wits.map (inOpening P) ++ ρ.certs.map fun c => (c.1.1, c.2.1, c.2.2)

/-- The first collision between extracted openings and honest certified openings. -/
def collision {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : RevState w V) : Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  findCollision (ρ.openings P (extractWits w P E crs td ρ.subs))

end RevState

section Events

variable {ExtTrap : Type} [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V}
  {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {ck : V.CK} {crs : V.CRS}
  {td : ExtTrap} {st : RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))}

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] in
private theorem RevInv.covered (h : RevInv w P ck crs st)
    (hks : st.1.escapes w P E crs td = false) (hforge : st.1.forgery w P E crs td = none)
    (hbind : st.1.collision w P E crs td = none) :
    ∀ a ∈ st.1.accepted, Covered st.1.notes a.1 a.2.1 a.2.2 := by
  intro a ha
  obtain ⟨xπ, hxπ, rfl⟩ := h.accepted a ha
  have hfst := map_fst_extractWits w P E crs td st.1.subs (fun x hx => (h.subs x hx).2.2) hks
  have hmem_fst : xπ.1 ∈ (extractWits w P E crs td st.1.subs).map (fun p => p.val.1) := by
    rw [hfst]
    exact List.mem_map.mpr ⟨xπ, hxπ, rfl⟩
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hmem_fst
  have htag := mem_of_findForgery_eq_none hforge p hp
  obtain ⟨cert, hcert, hctag⟩ := List.mem_map.mp htag
  have hin : inOpening P p ∈ st.1.openings P (extractWits w P E crs td st.1.subs) :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hco : (cert.1.1, cert.2.1, cert.2.2) ∈
      st.1.openings P (extractWits w P E crs td st.1.subs) :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨cert, hcert, rfl⟩))
  have hcom : (inOpening P p).1 = cert.1.1 := (congrArg Prod.fst hctag).symm
  have hmsg : (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩) = cert.2.1 :=
    eq_of_findCollision_eq_none hbind _ hin _ hco hcom
  have hx : cert.1.2.2.2.2.val = p.val.2.x :=
    congrArg (fun τ : TagMsg w V => τ.2.2.2.2.val) hctag
  obtain ⟨-, n, hn, hnc, hnn, hnb⟩ := h.certs cert hcert
  have hsum : p.val.2.t + p.val.2.x = p.val.2.t' + p.val.1.s := p.property.sum_eq rfl
  rw [← hpx]
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · rw [hnc, ← hmsg]
  · rw [hnn, ← hmsg]
  · rw [hnb, ← hmsg, hx]
    dsimp only
    omega

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Nf] in
private theorem RevInv.verify_forgery (h : RevInv w P ck crs st) {c : TagMsg w V × V.Sg}
    (hc : st.1.forgery w P E crs td = some c) :
    P.sig.verify st.2.1.1 c.1 c.2 = true ∧ c.1 ∉ st.2.2 := by
  obtain ⟨⟨p, hp, rfl⟩, hnot⟩ := of_findForgery_eq_some hc
  obtain ⟨π, hπ⟩ := of_mem_extractWits hp
  refine ⟨?_, by rwa [h.signed_eq]⟩
  rw [← h.pk_eq, ← (h.subs _ hπ).2.1]
  exact p.property.sig_ok

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Salt] in
private theorem RevInv.isBindingCollision_collision (h : RevInv w P ck crs st)
    (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    {c : Commitment.BindingCollision (ComMsg w V) V.Com V.Opn}
    (hc : st.1.collision w P E crs td = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  refine isBindingCollision_of_findCollision P hM ck (fun o ho => ?_) hc
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨π, hπ⟩ := of_mem_extractWits hp
    have hck : p.val.1.ck = ck := (h.subs _ hπ).1
    simp only [inOpening, hck]
  · obtain ⟨cert, hcert, rfl⟩ := List.mem_map.mp ho
    exact (h.certs cert hcert).1.symm

end Events

/-! ### The four reductions and the revocation bounds -/

section Reductions

/-- Run `A` in the revocation game for VOLE-ACT and return its output with the transcript and the
signing game's state. -/
noncomputable def revTrace (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ProbComp (Unit × RevState w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :=
  ((revLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig)).exec A

private theorem isQueryBounded_revHandler (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (q : HonestQuery w (voleActTypes V)) (ρ : RevState w V) :
    (revHandler w P ck crs q ρ).IsQueryBounded 1 := by
  cases q with
  | issue ctx c =>
    refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    split <;> exact OracleComp.IsCostBounded.pure _ 0
  | present i chal s r =>
    simp only [revHandler]
    split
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
                repeat' split
                all_goals exact OracleComp.IsCostBounded.pure _ 0
              · exact OracleComp.IsCostBounded.pure _ 1
            · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
        · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1
  | reveal i =>
    simp only [revHandler]
    split <;> exact OracleComp.IsCostBounded.pure _ 1
  | submit ctx chal s pres =>
    simp only [revHandler]
    repeat' split
    all_goals exact OracleComp.IsCostBounded.pure _ 1

/-- **Reference-string distinguisher for revocation.** Given `crs`, sample a commitment key and
run the revocation game of VOLE-ACT (with `zero := false`) against `A`. -/
noncomputable def revCrsDist (w : ℕ) (P : VoleActPrims w V)
    (A : HonestAdversary w (voleActTypes V)) : V.CRS → Experiment := fun crs =>
  P.com.keyGen >>= fun ck =>
    (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs))

/-- **Knowledge-soundness reduction for revocation.** Given `crs`, sample a commitment key, run
the revocation game against `A`, and output the statements and proofs of all accepted submitted
presentations. -/
noncomputable def revKsReduction (w : ℕ) (P : VoleActPrims w V)
    (A : HonestAdversary w (voleActTypes V)) : V.CRS → ProbComp (List (SpendStmt V × V.Pi)) :=
  fun crs =>
    P.com.keyGen >>= fun ck =>
      revTrace w P ck crs (A (ck, crs)) >>= fun z => pure z.2.1.subs

/-- Every list of proofs output by `revKsReduction` has length at most `q` when `A` makes at most
`q` queries in `honestGame`. -/
theorem length_le_of_mem_support_revKsReduction (w : ℕ) (P : VoleActPrims w V)
    {A : HonestAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (revKsReduction w P A crs)).support, proofs.length ≤ q := by
  intro proofs hp
  simp only [revKsReduction, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hp
  obtain ⟨ck, -, z, hz, rfl⟩ := hp
  rw [revTrace, OracleGame.eval_exec] at hz
  have hle := OracleGame.measure_le_of_queryBounded
    ((revLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig))
    (fun st => st.1.subs.length) 0 ?_ ?_ (hA (ck, crs)) z hz
  · simpa only [Nat.zero_add] using hle
  · intro ps hps
    simp only [Reduction.game, revLogRed, sigTraceGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    exact le_rfl
  · intro qry st r hr
    change r ∈ (ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
      ((revHandler w P ck crs qry st.1).runState
        (sigTraceGame P.sig).oracle).run st.2)).support at hr
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    suffices hs : ∀ y ∈ (ProbComp.eval (((revHandler w P ck crs qry st.1).runState
        (sigTraceGame P.sig).oracle).run st.2)).support,
        y.1.2.subs.length ≤ st.1.subs.length + 1 from hs y hy
    cases qry with
    | issue ctx c =>
      simp only [revHandler]
      refine forall_mem_support_runState_bind fun _ _ _ =>
        forall_mem_support_runState_bind fun _ _ _ =>
          forall_mem_support_runState_bind fun _ _ _ =>
            forall_mem_support_runState_bind fun _ _ _ => ?_
      split <;> intro u hu <;> rw [mem_support_runState_pure hu] <;> exact Nat.le_succ _
    | present i chal s amt =>
      simp only [revHandler]
      split
      · split
        · split
          · refine forall_mem_support_runState_bind fun _ _ _ =>
              forall_mem_support_runState_bind fun _ _ _ =>
                forall_mem_support_runState_bind fun _ _ _ => ?_
            split
            · split
              · split
                · refine forall_mem_support_runState_bind fun _ _ _ =>
                    forall_mem_support_runState_bind fun _ _ _ => ?_
                  repeat' split
                  all_goals (intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _)
                · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
              · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
            · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
          · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
        · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
      · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
    | reveal i =>
      simp only [revHandler]
      split <;> intro u hu <;> rw [mem_support_runState_pure hu] <;> exact Nat.le_succ _
    | submit ctx chal s pres =>
      simp only [revHandler]
      split
      · split
        · intro u hu; rw [mem_support_runState_pure hu]; exact le_rfl
        · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _
      · intro u hu; rw [mem_support_runState_pure hu]; exact Nat.le_succ _

/-- **Signature-forgery reduction for revocation.** Given the Moderator's public key, sample a
commitment key, an extraction reference string with its trapdoor from `extSetup`, and a fallback
salt; play the revocation game around the signing oracle; extract witnesses from all accepted
submitted presentations; and output the first unsigned tag with its signature (or `dummyForgery`
if none exists). -/
noncomputable def revSigReduction {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn]
    [Inhabited V.Sg] (w : ℕ) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) : Signature.Forger V.SPK (TagMsg w V) V.Sg := fun pk =>
  ProbOracleComp.sample (extractSetup P extSetup) >>= fun s =>
    (revLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).adv
        (A (s.1, s.2.1.1)) pk

/-- **Commitment-binding reduction for revocation.** Given a commitment key, sample an extraction
reference string with its trapdoor from `extSetup`, run the revocation game against `A`, extract
witnesses from all accepted submitted presentations, and output the first collision with an honest
opening (or `dummyCollision` if none exists). -/
noncomputable def revBindReduction {ExtTrap : Type} [Inhabited V.Opn] (w : ℕ)
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) := fun ck =>
  extSetup >>= fun ct =>
    revTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
      pure ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck))

/-- The signature-forgery reduction for revocation makes at most as many signing queries as `A`
makes queries. -/
theorem isQueryBounded_revSigReduction {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn]
    [Inhabited V.Sg] (w : ℕ) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : HonestAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (revSigReduction w P extSetup E A pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun s => ?_
  have h := (revLogRed w P s.1 s.2.1.1 fun _ ρ =>
    (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).isQueryBounded_adv
      (isQueryBounded_revHandler w P s.1 s.2.1.1) (hA (s.1, s.2.1.1)) pk
  rw [Nat.one_mul] at h
  exact h

/-- **Honest-Credential coverage for VOLE-ACT.** For `1 < 2 ^ w` and `P.sig.Correct`, in
`honestGame` (no raw `issue` even for `c = 0`, no `update` on `submit` even for `r = 0`, `present`
gated on `Balance.update`), the probability that an accepted submission is not covered by any
honest Credential in the *final* `st.notes` with the same context, nullifier, and balance at least
`s` is at most the sum of the four primitive advantages under `extSetup`. -/
theorem actHonestForgeAdv_voleAct_le {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn]
    [Inhabited V.Sg] (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (revKsReduction w P A) +
        sigUfAdv P.sig (revSigReduction w P extSetup E A) +
        bindAdv P.com (comMsg_nontrivial w hw V) (revBindReduction w P extSetup E A) := by
  let hM := comMsg_nontrivial w hw V
  -- Step 1: replace the honest reference string by the extraction reference string.
  have hsetup : honestExperiment (voleAct w .full P).toActScheme false A =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs =>
        (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs)) := by
    simp only [honestExperiment, voleAct, bind_assoc, pure_bind]
  have hcrs := pr_le_extCrs_add P.nizk extSetup P.com.keyGen
    (fun ck crs => (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs)))
  -- Step 2: under an extraction reference string, split an uncovered spend into escape, forgery,
  -- or commitment collision.
  let out (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Unit → RevState w V → TagMsg w V × V.Sg :=
    fun _ ρ => (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)
  let G (s : V.CK × (V.CRS × ExtTrap) × V.Salt) := revGame w P s.1 s.2.1.1 (out s)
  let Y₀ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => st.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))
  let Y₁ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    (G s).run (A (s.1, s.2.1.1))
  let Y₂ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => (P.com.toScheme hM).isBindingCollision s.1
      ((st.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))).run (A (s.1, s.2.1.1))
  have hsplit : Pr[extractSetup P extSetup >>= fun s =>
      (honestGame (voleAct w .full P).toActScheme (s.1, s.2.1.1) false).run (A (s.1, s.2.1.1))] ≤
      Pr[extractSetup P extSetup >>= Y₀] + Pr[extractSetup P extSetup >>= Y₁] +
        Pr[extractSetup P extSetup >>= Y₂] := by
    refine pr_bind_le_three (extractSetup P extSetup) fun s => ?_
    have hbridge : ProbComp.eval
        ((honestGame (voleAct w .full P).toActScheme (s.1, s.2.1.1) false).run
          (A (s.1, s.2.1.1))) =
        ProbComp.eval (((G s).withFinish fun _ st =>
          decide (∃ a ∈ st.1.accepted, ¬Covered st.1.notes a.1 a.2.1 a.2.2)).run
            (A (s.1, s.2.1.1))) := by
      rw [OracleGame.eval_run, OracleGame.eval_run, OracleGame.law_withFinish,
        ← map_revRep_law (out := out s) false (A (s.1, s.2.1.1)), PMF.map_comp]
      rfl
    rw [hbridge]
    refine eval_run_true_le_three (G s) _ _ (G s).finish _ (A (s.1, s.2.1.1)) fun z hz hfail => ?_
    have hinv := revInv_law (out := out s) hsig (A (s.1, s.2.1.1)) z hz
    obtain ⟨a, ha, huncov⟩ := of_decide_eq_true hfail
    cases hks : z.2.1.escapes w P E s.2.1.1 s.2.1.2 with
    | true => exact Or.inl rfl
    | false =>
      cases hfg : z.2.1.forgery w P E s.2.1.1 s.2.1.2 with
      | some c =>
        obtain ⟨hv, hfresh⟩ := hinv.verify_forgery hfg
        refine Or.inr (Or.inl ?_)
        simp only [G, revGame, Reduction.game, revLogRed, sigGame, out, hfg, Option.getD_some, hv,
          hfresh, not_false_eq_true, decide_true, Bool.and_self]
      | none =>
        cases hcol : z.2.1.collision w P E s.2.1.1 s.2.1.2 with
        | some c =>
          refine Or.inr (Or.inr ?_)
          simpa only [Option.getD_some] using hinv.isBindingCollision_collision hM hcol
        | none => exact (huncov (hinv.covered hks hfg hcol a ha)).elim
  -- Step 3: identify each averaged event with the corresponding primitive experiment.
  have hX := eval_extractSetup_bind P extSetup fun ck ct =>
    (honestGame (voleAct w .full P).toActScheme (ck, ct.1) false).run (A (ck, ct.1))
  have hY₀ : ProbComp.eval (extractSetup P extSetup >>= Y₀) =
      ProbComp.eval
        (ksExperiment P.nizk extSetup E (spendRel w .full P) (revKsReduction w P A)) := by
    have hdrop := eval_extractSetup_bind P extSetup fun ck ct =>
      revTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure (z.2.1.escapes w P E ct.1 ct.2)
    have heq : Y₀ = fun s => revTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure (z.2.1.escapes w P E s.2.1.1 s.2.1.2) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [ksExperiment, revKsReduction, RevState.escapes, bind_assoc, pure_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hY₁ : ProbComp.eval (extractSetup P extSetup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (revSigReduction w P extSetup E A)) := by
    unfold revSigReduction
    rw [eval_run_sample_bind]
    refine congrArg ProbComp.eval (congrArg _ (funext fun s => ?_))
    exact Reduction.run_game _ _ _
  have hY₂ : ProbComp.eval (extractSetup P extSetup >>= Y₂) =
      ProbComp.eval
        ((P.com.toScheme hM).bindingExperiment (revBindReduction w P extSetup E A)) := by
    have hdrop := eval_extractSetup_bind P extSetup fun ck ct =>
      revTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision ck
          ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck)))
    have heq : Y₂ = fun s => revTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision s.1
          ((z.2.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, revBindReduction,
      bind_assoc, pure_bind]
  rw [actHonestForgeAdv, hsetup]
  rw [hX, hY₀, hY₁, hY₂] at hsplit
  unfold revCrsDist ksAdv sigUfAdv bindAdv
  dsimp only [hM] at hsplit
  linarith

/-- **Zero-balance revocation soundness for VOLE-ACT.** For `1 < 2 ^ w` and `P.sig.Correct`, in
`honestGame` (under its oracle restrictions; see `HonestQuery`), the probability of an accepted
positive-amount submission under a `(ctx, nf)` whose matching honest Credentials in the *final*
`st.notes` are nonempty and *all* have balance zero (excluding nullifier collisions with
positive-balance honest notes, even issued later, so no birthday term appears) is at most the sum
of the four primitive advantages under `extSetup`. Derived from `actHonestForgeAdv_voleAct_le` via
`actHonestZeroForgeAdv_le`. -/
theorem actHonestZeroForgeAdv_voleAct_le {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn]
    [Inhabited V.Sg] (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestZeroForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (revKsReduction w P A) +
        sigUfAdv P.sig (revSigReduction w P extSetup E A) +
        bindAdv P.com (comMsg_nontrivial w hw V) (revBindReduction w P extSetup E A) :=
  (actHonestZeroForgeAdv_le _ A).trans (actHonestForgeAdv_voleAct_le w hw P hsig extSetup E A)

end Reductions

end MoleSpec.Credential
