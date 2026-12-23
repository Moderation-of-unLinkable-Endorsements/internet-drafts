module

public import MoleSpec.Credential.Discharge.Conservation
import CslibFrontier.Tactic.SuppCases

/-!
# Revocation for VOLE-ACT

This module bounds `actHonestForgeAdv` and `actHonestZeroForgeAdv` (`S6`) for VOLE-ACT with all
bindings enabled (`Binding.full`), assuming the signature scheme is correct.

In `honestGame`, the Moderator signs tags only for honest Clients' issuances and updates, while
the adversary may inspect every message, reveal any honest Client's Credential, and submit
presentations of its own. The reduction `revLogRed` plays this game around the signing oracle of
`sigGame` and records every certified tag together with the honest Client's message and opening,
as well as every accepted submitted presentation.

Under a simulated reference string (paid for by `CRSNIZK.crsAdvantage` on `revCrsDist`), the
invariant `RevInv` ensures that every signed tag corresponds to a recorded honest `Note` whose
balance is `t + x`. (Signature correctness ensures that every tag the Moderator signs is accepted
by the honest Client and therefore recorded as a `Note`.) For any accepted submitted presentation,
unless its proof escapes the extractor (`revKsReduction`), its extracted tag is unsigned
(`revSigReduction`), or its extracted opening collides with the honest opening of the signed tag
(`revBindReduction`), the extracted witness matches that `Note`'s context, nullifier, and balance
`t + x`. Since `spendRel w .full P` enforces `t + x = t' + s` over the natural numbers, `s ≤ t + x`
holds: in particular, when `t + x = 0`, `0 - s` cannot succeed for any `s ≥ 1`
(`zero_balance_no_witness`).

## Main definitions

* `MoleSpec.Credential.RevState`, `MoleSpec.Credential.revHandler`,
  `MoleSpec.Credential.revLogRed`, `MoleSpec.Credential.RevInv`: the transcript-keeping reduction
  around `sigGame` and its invariant.
* `MoleSpec.Credential.revCrsDist`, `MoleSpec.Credential.revKsReduction`,
  `MoleSpec.Credential.revSigReduction`, `MoleSpec.Credential.revBindReduction`: the four
  explicit reductions.

## Main results

* `MoleSpec.Credential.zero_balance_no_witness`: no witness of `spendRel w .full P` spends a
  positive amount from a Credential of balance zero.
* `MoleSpec.Credential.actHonestForgeAdv_voleAct_le`: every accepted submitted presentation is
  covered by an honest Credential, up to the four primitive advantages.
* `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le`: zero-balance revocation soundness for
  VOLE-ACT.
* `MoleSpec.Credential.isQueryBounded_revSigReduction`: `revSigReduction` makes at most as many
  signing queries as the adversary makes queries.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

variable {V : VoleActTypes} [Inhabited V.Ctx]

/-! ### The Moderator and the honest Clients around a signing oracle -/

/-- The state of the reduction that plays the game for revocation around a signing oracle: the
Moderator's public key, the books of the game other than the secret key, and a transcript. -/
structure RevState (V : VoleActTypes) where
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
  /-- The honest Credential states the Moderator certified: the signed tag, the message its
  commitment commits to, and the honest opening. -/
  certs : List (TagMsg V × ComMsg V × V.Opn)
  /-- The statements and proofs of the submitted presentations the Moderator accepted. -/
  subs : List (SpendStmt V × V.Pi)

/-- **Zero-balance underflow is impossible.** Under full bindings, no witness of `spendRel` can
spend a positive amount from a Credential whose credit and tag amount sum to zero. -/
theorem zero_balance_no_witness {w : ℕ} {P : VoleActPrims V} {wt : SpendWit V} {st : SpendStmt V}
    (hrel : spendRel w .full P wt st) (hzero : wt.t + wt.x = 0) : ¬(1 ≤ st.s) := by
  have heq : wt.t + wt.x = wt.t' + st.s := hrel.2.2.2.1
  omega

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]

/-- The operations of the game for revocation for VOLE-ACT, with every signature of the Moderator
obtained from a signing oracle. Each handler also extends the transcript. -/
noncomputable def revHandler (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) :
    (q : HonestQuery w (voleActTypes V)) →
      StateT (RevState V) (ProbOracleComp (fun _ : TagMsg V => V.Sg)) q.Reply
  | .issue ctx c => fun ρ =>
    ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf =>
    ProbOracleComp.sample P.com.openGen >>= fun o =>
    ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
    ProbOracleComp.query (spec := fun _ : TagMsg V => V.Sg)
      (P.com.com ck (nf, ctx, 0) o, salt, true, ctx, c.val) >>= fun σ =>
    if P.sig.verify ρ.pk (P.com.com ck (nf, ctx, 0) o, salt, true, ctx, c.val) σ then
      pure (some (P.com.com ck (nf, ctx, 0) o, (salt, σ)),
        { ρ with
          clients := ρ.clients ++
            [some (ctx, ⟨nf, 0, o, P.com.com ck (nf, ctx, 0) o, salt, true, c.val, σ⟩)]
          notes := ⟨ctx, nf, ((voleAct w .full P).balance
            ⟨nf, 0, o, P.com.com ck (nf, ctx, 0) o, salt, true, c.val, σ⟩).val⟩ :: ρ.notes
          certs := ((P.com.com ck (nf, ctx, 0) o, salt, true, ctx, c.val), (nf, ctx, 0), o) ::
            ρ.certs })
    else
      pure (some (P.com.com ck (nf, ctx, 0) o, (salt, σ)),
        { ρ with
          clients := ρ.clients ++ [none]
          certs := ((P.com.com ck (nf, ctx, 0) o, salt, true, ctx, c.val), (nf, ctx, 0), o) ::
            ρ.certs })
  | .present i chal s r => fun ρ =>
    match ρ.clients[i]? with
    | some (some (ctx, cred)) =>
      if (((voleAct w .full P).balance cred).update s r).isSome then
        if spendOk w .full P ck ρ.pk ctx cred s then
          ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
          ProbOracleComp.sample P.com.openGen >>= fun o' =>
          ProbOracleComp.sample (P.nizk.prove crs
            (spendStmt ck ρ.pk ctx chal cred s
              (P.com.com ck (nf', ctx, cred.t + cred.x - s) o'))
            (spendWit cred s nf' o')) >>= fun π =>
          if P.nizk.verify crs
              ⟨ck, ρ.pk, ctx, chal, cred.nf, s, P.com.com ck (nf', ctx, cred.t + cred.x - s) o'⟩
              π then
            if s = s ∧ (ctx, cred.nf) ∉ ρ.seen then
              ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
              ProbOracleComp.query (spec := fun _ : TagMsg V => V.Sg)
                (P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, ctx, r) >>=
                  fun σ =>
              if P.sig.verify ρ.pk
                  (P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, ctx, r) σ = true ∧
                  cred.t + cred.x - s + r < 2 ^ w then
                pure (some ((cred.nf, s, P.com.com ck (nf', ctx, cred.t + cred.x - s) o', π),
                    some (r, salt, σ)),
                  { ρ with
                    seen := (ctx, cred.nf) :: ρ.seen
                    clients := (ρ.clients.set i none).set i (some (ctx,
                      ⟨nf', cred.t + cred.x - s, o',
                        P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, r, σ⟩))
                    notes := ⟨ctx, nf', ((voleAct w .full P).balance
                      ⟨nf', cred.t + cred.x - s, o',
                        P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, r, σ⟩).val⟩ ::
                      ρ.notes
                    certs := ((P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, ctx,
                      r), (nf', ctx, cred.t + cred.x - s), o') :: ρ.certs })
              else
                pure (some ((cred.nf, s, P.com.com ck (nf', ctx, cred.t + cred.x - s) o', π),
                    some (r, salt, σ)),
                  { ρ with
                    seen := (ctx, cred.nf) :: ρ.seen
                    clients := ρ.clients.set i none
                    certs := ((P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, ctx,
                      r), (nf', ctx, cred.t + cred.x - s), o') :: ρ.certs })
            else
              pure (some ((cred.nf, s, P.com.com ck (nf', ctx, cred.t + cred.x - s) o', π), none),
                { ρ with clients := ρ.clients.set i none })
          else
            pure (some ((cred.nf, s, P.com.com ck (nf', ctx, cred.t + cred.x - s) o', π), none),
              { ρ with clients := ρ.clients.set i none })
        else pure (none, { ρ with clients := ρ.clients.set i none })
      else pure (none, ρ)
    | _ => pure (none, ρ)
  | .reveal i => fun ρ =>
    match ρ.clients[i]? with
    | some (some (_, cred)) => pure (some cred, ρ)
    | _ => pure (none, ρ)
  | .submit ctx chal s pres => fun ρ =>
    if P.nizk.verify crs ⟨ck, ρ.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩ pres.2.2.2 then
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
noncomputable def revLogRed (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) {Out' : Type}
    (out : Unit → RevState V → Out') :
    Reduction (HonestQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg V => V.Sg)
      (RevState V) V.SPK V.SPK Unit Out' where
  init pk := pure (pk, ⟨pk, [], [], [], [], [], []⟩)
  handler := revHandler w P ck crs
  out := out

/-- The game for revocation for VOLE-ACT, played by the reduction `revLogRed` around the signing
game: its state is the reduction's state together with the key pair of the signing game and the
tags it signed. -/
noncomputable abbrev revGame [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims V) (ck : V.CK)
    (crs : V.CRS) (out : Unit → RevState V → TagMsg V × V.Sg) :
    OracleGame (HonestQuery.Reply (w := w) (T := voleActTypes V))
      (RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) V.SPK Unit :=
  (revLogRed w P ck crs out).game (sigGame P.sig)

/-- The state of the game for revocation that a state of `revGame` stands for: the transcript
and the tags signed are dropped. -/
def revRep (st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) :
    HonestState (voleActTypes V) :=
  ⟨st.1.pk, (st.1.pk, st.2.1.2), st.1.seen, st.1.clients, st.1.notes, st.1.accepted⟩

section Bridge

private theorem runState_ite {Query α σ : Type} {spec : Query → Type} (c : Prop) [Decidable c]
    (a b : ProbOracleComp spec α) (O : (q : Query) → StateT σ ProbComp (spec q)) :
    (if c then a else b).runState O = if c then a.runState O else b.runState O := by
  split <;> rfl

private theorem stateT_run_ite {α σ : Type} {m : Type → Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split <;> rfl

private theorem eval_ite {α : Type} (c : Prop) [Decidable c] (a b : ProbComp α) :
    ProbComp.eval (if c then a else b) = if c then ProbComp.eval a else ProbComp.eval b := by
  split <;> rfl

private theorem pmf_map_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : PMF α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  split <;> rfl

private theorem pmf_bind_ite {α β : Type} (f : α → PMF β) (c : Prop) [Decidable c] (a b : PMF α) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

variable [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims V} {ck : V.CK} {crs : V.CRS}
  {out : Unit → RevState V → TagMsg V × V.Sg}

private theorem oracle_revGame (q : HonestQuery w (voleActTypes V))
    (st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) :
    (revGame w P ck crs out).oracle q st = (fun x => (x.1.1, x.1.2, x.2)) <$>
      ((revHandler w P ck crs q st.1).runState (sigGame P.sig).oracle).run st.2 := rfl

omit [Inhabited V.Ctx] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
  [DecidableEq V.Nf] in
private theorem run_oracle_sigGame (m : TagMsg V) (st : (V.SPK × V.SSK) × List (TagMsg V)) :
    ((sigGame P.sig).oracle m).run st =
      P.sig.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2)) := rfl

theorem map_revRep_oracle (q : HonestQuery w (voleActTypes V))
    (st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) :
    (ProbComp.eval ((revGame w P ck crs out).oracle q st)).map (Prod.map id revRep) =
      ProbComp.eval (honestOracle (voleAct w .full P).toActScheme (ck, crs) q (revRep st)) := by
  cases q with
  | issue ctx c =>
    simp only [oracle_revGame, revHandler, honestOracle, voleAct, HonestState.addNote,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, runState_ite,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, stateT_run_ite, run_oracle_sigGame,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, eval_ite, PMF.map_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.pure_map, pmf_map_ite, revRep, tagMsg_full, comMsg_full]
    refine congrArg _ (funext fun nf => congrArg _ (funext fun o => congrArg _ (funext fun salt =>
      congrArg _ (funext fun σ => ?_))))
    split <;> rename_i hc <;> simp only [hc, ↓reduceIte, ProbComp.eval_pure] <;> rfl
  | present i chal s r =>
    simp only [oracle_revGame, revHandler, honestOracle, revRep, HonestState.addNote]
    generalize (voleAct w .full P).balance = bal
    rcases hcl : st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [voleAct,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, runState_ite,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, stateT_run_ite, run_oracle_sigGame,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, eval_ite, PMF.map_bind,
        PMF.bind_bind, PMF.pure_bind, PMF.pure_map, pmf_map_ite, pmf_bind_ite, tagMsg_full,
        comMsg_full]
      split
      · split
        · refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
            congrArg _ (funext fun π => ?_)))
          split
          · simp only [true_and]
            split
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
              split <;> rename_i hc <;> simp only [hc, ↓reduceIte, ProbComp.eval_pure] <;> rfl
            · rfl
          · simp only [ProbComp.eval_pure]
            rfl
        · rfl
      · rfl
  | reveal i =>
    simp only [oracle_revGame, revHandler, honestOracle, revRep]
    rcases hcl : st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩ <;>
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map] <;> rfl
  | submit ctx chal s pres =>
    simp only [oracle_revGame, revHandler, honestOracle, revRep, voleAct,
      ProbOracleComp.runState_pure, runState_ite,
      StateT.run_pure, stateT_run_ite,
      ProbComp.eval_pure, ProbComp.eval_map, eval_ite, PMF.pure_map, pmf_map_ite]
    split
    · split <;> rename_i hc <;> simp only [hc, ↓reduceIte, ProbComp.eval_pure] <;> rfl
    · rfl

/-- The game `revGame` starts in a state that stands for the initial state of the game for
revocation. -/
theorem map_revRep_init (zero : Bool) :
    (ProbComp.eval (revGame w P ck crs out).init).map (Prod.map id revRep) =
      ProbComp.eval (honestGame (voleAct w .full P).toActScheme (ck, crs) zero).init := by
  simp only [revGame, Reduction.game, revLogRed, sigGame, honestGame, voleAct, bind_assoc,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

/-- **The bridge.** The game for revocation for VOLE-ACT is the game `revGame` with the
transcript dropped: the two have the same law, read through `revRep`. -/
theorem map_revRep_law (zero : Bool)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ((revGame w P ck crs out).law A).map (Prod.map id revRep) =
      (honestGame (voleAct w .full P).toActScheme (ck, crs) zero).law A :=
  OracleGame.law_map_of_represent _ _ revRep (map_revRep_init zero)
    (fun q st => map_revRep_oracle q st) A

end Bridge

/-! ### What the transcript always satisfies -/

/-- The invariant of `revGame` for the commitment key `ck` and the reference string `crs`. -/
structure RevInv (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) : Prop where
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
    ∃ n ∈ st.1.notes, n.ctx = c.2.1.2.1 ∧ n.nf = c.2.1.1 ∧ n.bal = c.2.1.2.2 + c.1.2.2.2.2
  /-- Every accepted submitted presentation is recorded with its statement. -/
  accepted : ∀ a ∈ st.1.accepted, ∃ xπ ∈ st.1.subs, a = (xπ.1.ctx, xπ.1.nf, xπ.1.s)
  /-- Every recorded statement is for this commitment key and public key, and its proof
  verifies. -/
  subs : ∀ xπ ∈ st.1.subs, xπ.1.ck = ck ∧ xπ.1.pk = st.1.pk ∧ P.nizk.verify crs xπ.1 xπ.2 = true
  /-- The balance of every Credential an honest Client holds is in range. -/
  clients : ∀ ctx cred, some (ctx, cred) ∈ st.1.clients → cred.t + cred.x < 2 ^ w

section Invariant

variable [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims V} {ck : V.CK} {crs : V.CRS}
  {out : Unit → RevState V → TagMsg V × V.Sg}

theorem revInv_init :
    ∀ ps ∈ (ProbComp.eval (revGame w P ck crs out).init).support, RevInv w P ck crs ps.2 := by
  intro ps hps
  simp only [revGame, Reduction.game, revLogRed, sigGame, bind_assoc, pure_bind] at hps
  supp_cases hps with ⟨keys, hkeys, rfl⟩
  exact ⟨hkeys, rfl, rfl, by simp, by simp, by simp, by simp⟩

private theorem mem_of_mem_set_or_eq {α : Type} {a b : α} :
    ∀ {l : List α} {i : ℕ}, a ∈ l.set i b → a ∈ l ∨ a = b
  | [], _, h => by simp at h
  | _ :: _, 0, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | _ :: _, i + 1, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl List.mem_cons_self
    · exact (mem_of_mem_set_or_eq h).imp (List.mem_cons_of_mem _) id

omit [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
private theorem val_balance_voleAct (cred : VCred V) (h : cred.t + cred.x < 2 ^ w) :
    ((voleAct w .full P).balance cred).val = cred.t + cred.x := by
  simp only [voleAct, dite_eq_left h]

/-- Every oracle procedure of `revGame` preserves `RevInv` when the signature scheme is
correct. -/
theorem revInv_oracle (hsig : P.sig.Correct) (q : HonestQuery w (voleActTypes V))
    (st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) (h : RevInv w P ck crs st) :
    ∀ z ∈ ((revGame w P ck crs out).oracleLaw q st).support, RevInv w P ck crs z.2 := by
  have hclients_none (i : ℕ) : ∀ ctx' cred',
      some (ctx', cred') ∈ st.1.clients.set i none → cred'.t + cred'.x < 2 ^ w := by
    intro ctx' cred' hm
    rcases mem_of_mem_set_or_eq hm with hm | hm
    · exact h.clients ctx' cred' hm
    · cases hm
  intro z hz
  cases q with
  | issue ctx c =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, runState_ite,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, stateT_run_ite, run_oracle_sigGame,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, eval_ite, PMF.map_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.pure_map, pmf_map_ite] at hz
    simp only [PMF.mem_support_bind_iff] at hz
    obtain ⟨nf, -, o, -, salt, -, σ, hσ, hz⟩ := hz
    have hv : P.sig.verify st.1.pk
        (P.com.com ck (nf, ctx, 0) o, salt, true, ctx, c.val) σ = true := by
      rw [h.pk_eq]
      exact hsig st.2.1 h.keys_mem _ σ hσ
    simp only [ite_eq_left hv, PMF.mem_support_pure_iff] at hz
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
  | present i chal s r =>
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
        ⟨h.keys_mem, h.pk_eq, h.signed_eq, h.certs, h.accepted, h.subs, hclients_none i⟩
      by_cases hupd : (((voleAct w .full P).balance cred).update s r).isSome = true
      · by_cases hok : spendOk w .full P ck st.1.pk ctx cred s
        · simp only [ite_eq_left hupd, ite_eq_left hok, ProbOracleComp.runState_bind,
            ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc,
            pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨nf', -, o', -, π, -, hz⟩ := hz
          by_cases hπ : P.nizk.verify crs
              ⟨ck, st.1.pk, ctx, chal, cred.nf, s,
                P.com.com ck (nf', ctx, cred.t + cred.x - s) o'⟩ π = true
          · by_cases hfr : (ctx, cred.nf) ∈ st.1.seen
            · simp only [ite_eq_left hπ, hfr, not_true_eq_false, and_false, ite_false,
                ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hz
              subst hz
              exact hdrop
            · simp only [ite_eq_left hπ, hfr, not_false_eq_true, and_self, ite_true,
                ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift,
                run_oracle_sigGame, map_bind, bind_assoc, pure_bind, ProbComp.eval_bind,
                PMF.mem_support_bind_iff] at hz
              obtain ⟨salt, -, σ, hσ, hz⟩ := hz
              have hv : P.sig.verify st.1.pk
                  (P.com.com ck (nf', ctx, cred.t + cred.x - s) o', salt, false, ctx, r) σ =
                    true := by
                rw [h.pk_eq]
                exact hsig st.2.1 h.keys_mem _ σ hσ
              obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hupd
              have hlt' : cred.t + cred.x - s + r < 2 ^ w := by
                have := (Balance.update_eq_some_iff.mp hc').2.1
                rwa [val_balance_voleAct cred hcred_lt] at this
              simp only [ite_eq_left (And.intro hv hlt'), ProbOracleComp.runState_pure,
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
                rcases mem_of_mem_set_or_eq hm with hm | hm
                · exact hclients_none i ctx' cred' hm
                · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl⟩ := hm
                  exact hlt'
          · simp only [ite_eq_right hπ, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
              ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
            subst hz
            exact hdrop
        · simp only [ite_eq_left hupd, ite_eq_right hok, ProbOracleComp.runState_pure,
            StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          exact hdrop
      · simp only [ite_eq_right hupd, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz
        exact h
  | reveal i =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler] at hz
    rcases hcl : st.1.clients[i]? with _ | _ | ⟨ctx, cred⟩ <;>
      simp only [hcl, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz <;>
      supp_cases hz <;> exact h
  | submit ctx chal s pres =>
    simp only [OracleGame.oracleLaw, oracle_revGame, revHandler] at hz
    by_cases hv : P.nizk.verify crs ⟨ck, st.1.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
        pres.2.2.2 = true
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
          · exact ⟨rfl, rfl, hv⟩
          · exact h.subs xπ hxπ
      · simp only [ite_eq_left hv, ite_eq_right hc, ProbOracleComp.runState_pure, StateT.run_pure,
          map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        subst hz
        exact h
    · simp only [ite_eq_right hv, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      exact h

/-- `RevInv` holds on every run of `revGame` when the signature scheme is correct. -/
theorem revInv_law (hsig : P.sig.Correct)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ∀ z ∈ ((revGame w P ck crs out).law A).support, RevInv w P ck crs z.2 :=
  OracleGame.forall_mem_support_law _ _ revInv_init (revInv_oracle hsig) A

end Invariant

/-! ### What the trapdoor finds in a revocation transcript -/

namespace RevState

/-- Whether some accepted submitted proof escapes the extractor. -/
def escapes (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : RevState V) : Bool :=
  ρ.subs.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2

/-- The first extracted witness whose presented tag is not among the certified honest tags. -/
def forgery [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : RevState V) : Option (TagMsg V × V.Sg) :=
  findForgery P (ρ.certs.map Prod.fst) (extractWits w P E crs td ρ.subs)

/-- The openings named by the extracted submitted witnesses together with the honest openings of
all certified tags. -/
def openings (P : VoleActPrims V) (wits : List (SpendStmt V × SpendWit V)) (ρ : RevState V) :
    List (Opening V) :=
  wits.map (inOpening P) ++ ρ.certs.map fun c => (c.1.1, c.2.1, c.2.2)

/-- The first collision between extracted openings and honest certified openings. -/
def collision (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : RevState V) : Option (Commitment.BindingCollision (ComMsg V) V.Com V.Opn) :=
  findCollision (ρ.openings P (extractWits w P E crs td ρ.subs))

end RevState

section Events

variable [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims V}
  {E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi} {ck : V.CK} {crs : V.CRS}
  {td : V.Trap} {st : RevState V × ((V.SPK × V.SSK) × List (TagMsg V))}

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] in
/-- **Revocation, offline.** Under `RevInv`, if no accepted submitted proof escapes the extractor,
no extracted witness carries an unsigned tag, and no extracted opening collides with an honest
opening, then every accepted submitted presentation is covered by an honest Credential. -/
theorem RevInv.covered (h : RevInv w P ck crs st) (hks : st.1.escapes w P E crs td = false)
    (hforge : st.1.forgery w P E crs td = none) (hbind : st.1.collision w P E crs td = none) :
    ∀ a ∈ st.1.accepted, Covered st.1.notes a.1 a.2.1 a.2.2 := by
  intro a ha
  obtain ⟨xπ, hxπ, rfl⟩ := h.accepted a ha
  have hfst := map_fst_extractWits w P E crs td st.1.subs (fun x hx => (h.subs x hx).2.2) hks
  have hmem_fst : xπ.1 ∈ (extractWits w P E crs td st.1.subs).map Prod.fst := by
    rw [hfst]
    exact List.mem_map.mpr ⟨xπ, hxπ, rfl⟩
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hmem_fst
  have hrel : spendRel w .full P p.2 p.1 := (of_mem_extractWits hp).2
  have htag := mem_of_findForgery_eq_none hforge p hp
  obtain ⟨cert, hcert, hctag⟩ := List.mem_map.mp htag
  have hin : inOpening P p ∈ st.1.openings P (extractWits w P E crs td st.1.subs) :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hco : (cert.1.1, cert.2.1, cert.2.2) ∈
      st.1.openings P (extractWits w P E crs td st.1.subs) :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨cert, hcert, rfl⟩))
  have hcom : (inOpening P p).1 = cert.1.1 := (congrArg Prod.fst hctag).symm
  have hmsg : (p.1.nf, p.1.ctx, p.2.t) = cert.2.1 :=
    eq_of_findCollision_eq_none hbind _ hin _ hco hcom
  have hx : cert.1.2.2.2.2 = p.2.x := congrArg (fun τ : TagMsg V => τ.2.2.2.2) hctag
  obtain ⟨-, n, hn, hnc, hnn, hnb⟩ := h.certs cert hcert
  have hsum : p.2.t + p.2.x = p.2.t' + p.1.s := hrel.2.2.2.1
  rw [← hpx]
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · rw [hnc, ← hmsg]
  · rw [hnn, ← hmsg]
  · rw [hnb, ← hmsg, hx]
    dsimp only
    omega

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] in
/-- In particular, under the hypotheses of `RevInv.covered`, no accepted submitted presentation
spends a positive amount from revoked (zero-balance) honest Credentials. -/
theorem RevInv.not_spendsRevoked (h : RevInv w P ck crs st)
    (hks : st.1.escapes w P E crs td = false) (hforge : st.1.forgery w P E crs td = none)
    (hbind : st.1.collision w P E crs td = none) :
    ∀ a ∈ st.1.accepted, ¬SpendsRevoked st.1.notes a.1 a.2.1 a.2.2 :=
  fun a ha hrev => not_covered_of_spendsRevoked hrev (h.covered hks hforge hbind a ha)

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Nf] in
/-- A forgery found in a revocation transcript satisfying `RevInv` is a valid signature under the
signing game's public key on a tag the signing game never signed. -/
theorem RevInv.verify_forgery (h : RevInv w P ck crs st) {c : TagMsg V × V.Sg}
    (hc : st.1.forgery w P E crs td = some c) :
    P.sig.verify st.2.1.1 c.1 c.2 = true ∧ c.1 ∉ st.2.2 := by
  obtain ⟨⟨p, hp, rfl⟩, hnot⟩ := of_findForgery_eq_some hc
  obtain ⟨⟨π, hπ⟩, hrel⟩ := of_mem_extractWits hp
  refine ⟨?_, by rwa [h.signed_eq]⟩
  rw [← h.pk_eq, ← (h.subs _ hπ).2.1]
  exact hrel.1

omit [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Salt] in
/-- A collision found in a revocation transcript satisfying `RevInv` wins the binding experiment
for `ck`. -/
theorem RevInv.isBindingCollision_collision (h : RevInv w P ck crs st)
    (hM : ∃ m₀ m₁ : ComMsg V, m₀ ≠ m₁)
    {c : Commitment.BindingCollision (ComMsg V) V.Com V.Opn}
    (hc : st.1.collision w P E crs td = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  refine isBindingCollision_of_findCollision P hM ck (fun o ho => ?_) hc
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨⟨π, hπ⟩, -⟩ := of_mem_extractWits hp
    have hck : p.1.ck = ck := (h.subs _ hπ).1
    simp only [inOpening, hck]
  · obtain ⟨cert, hcert, rfl⟩ := List.mem_map.mp ho
    exact (h.certs cert hcert).1.symm

end Events

/-! ### The four reductions and the revocation bounds -/

section Reductions

/-- Run `A` in the revocation game for VOLE-ACT and return its output with the transcript and the
signing game's state. -/
noncomputable def revTrace (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (A : V.SPK → ProbOracleComp (HonestQuery.Reply (w := w) (T := voleActTypes V)) Unit) :
    ProbComp (Unit × RevState V × ((V.SPK × V.SSK) × List (TagMsg V))) :=
  ((revLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig)).exec A

private theorem isQueryBounded_sample_bind_one {Query α β : Type} {spec : Query → Type}
    {p : ProbComp α} {next : α → ProbOracleComp spec β}
    (h : ∀ a, (next a).IsQueryBounded 1) :
    (ProbOracleComp.sample p >>= next).IsQueryBounded 1 := by
  simpa only [Nat.zero_add] using (ProbOracleComp.IsQueryBounded.sample p).bind h

/-- Each query to `revHandler` makes at most one signing query. -/
theorem isQueryBounded_revHandler (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (q : HonestQuery w (voleActTypes V)) (ρ : RevState V) :
    (revHandler w P ck crs q ρ).IsQueryBounded 1 := by
  cases q with
  | issue ctx c =>
    refine isQueryBounded_sample_bind_one fun _ =>
      isQueryBounded_sample_bind_one fun _ =>
        isQueryBounded_sample_bind_one fun _ =>
          OracleComp.IsCostBounded.bind (m := 0) (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_
    split <;> exact OracleComp.IsCostBounded.pure _ 0
  | present i chal s r =>
    simp only [revHandler]
    split
    · split
      · split
        · refine isQueryBounded_sample_bind_one fun _ =>
            isQueryBounded_sample_bind_one fun _ =>
              isQueryBounded_sample_bind_one fun _ => ?_
          split
          · split
            · refine isQueryBounded_sample_bind_one fun _ =>
                OracleComp.IsCostBounded.bind (m := 0) (ProbOracleComp.IsQueryBounded.query _)
                  fun _ => ?_
              split <;> exact OracleComp.IsCostBounded.pure _ 0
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
    split
    · split <;> exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1

/-- **Reference-string distinguisher for revocation.** Given `crs`, sample a commitment key and
run the revocation game of VOLE-ACT (with `zero := false`) against `A`. -/
noncomputable def revCrsDist (w : ℕ) (P : VoleActPrims V)
    (A : HonestAdversary w (voleActTypes V)) : V.CRS → Experiment := fun crs =>
  P.com.keyGen >>= fun ck =>
    (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs))

/-- **Knowledge-soundness reduction for revocation.** Given `crs`, sample a commitment key, run
the revocation game against `A`, and output the statements and proofs of all accepted submitted
presentations. -/
noncomputable def revKsReduction (w : ℕ) (P : VoleActPrims V)
    (A : HonestAdversary w (voleActTypes V)) : V.CRS → ProbComp (List (SpendStmt V × V.Pi)) :=
  fun crs =>
    P.com.keyGen >>= fun ck =>
      revTrace w P ck crs (A (ck, crs)) >>= fun z => pure z.2.1.subs

/-- **Signature-forgery reduction for revocation.** Given the Moderator's public key, sample a
commitment key, a simulated reference string with its trapdoor, and a fallback salt; play the
revocation game around the signing oracle; extract witnesses from all accepted submitted
presentations; and output the first unsigned tag with its signature (or `dummyForgery` if none
exists). -/
noncomputable def revSigReduction [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims V) (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) : Signature.Forger V.SPK (TagMsg V) V.Sg := fun pk =>
  ProbOracleComp.sample (extractSetup P) >>= fun s =>
    (revLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).adv
        (A (s.1, s.2.1.1)) pk

/-- **Commitment-binding reduction for revocation.** Given a commitment key, sample a simulated
reference string with its trapdoor, run the revocation game against `A`, extract witnesses from all
accepted submitted presentations, and output the first collision with an honest opening (or
`dummyCollision` if none exists). -/
noncomputable def revBindReduction [Inhabited V.Opn] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg V) V.Com V.Opn) := fun ck =>
  P.nizk.simSetup >>= fun ct =>
    revTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
      pure ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck))

/-- The signature-forgery reduction for revocation makes at most as many signing queries as `A`
makes queries. -/
theorem isQueryBounded_revSigReduction [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]
    (w : ℕ) (P : VoleActPrims V) (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    {A : HonestAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (revSigReduction w P E A pk).IsQueryBounded q := by
  have h := (ProbOracleComp.IsQueryBounded.sample
      (spec := fun _ : TagMsg V => V.Sg) (extractSetup P)).bind fun s =>
    (revLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).isQueryBounded_adv
        (isQueryBounded_revHandler w P s.1 s.2.1.1) (hA (s.1, s.2.1.1)) pk
  rw [Nat.zero_add, Nat.one_mul] at h
  exact h

/-- **Honest-Credential coverage for VOLE-ACT.** When the signature scheme is correct, the
probability that an adversary in `honestGame` has a submitted presentation accepted without an
honest Credential of matching context, nullifier, and sufficient balance is at most the sum of the
four primitive advantages: reference-string indistinguishability, knowledge soundness, signature
unforgeability, and commitment binding. -/
theorem actHonestForgeAdv_voleAct_le [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]
    (w : ℕ) (P : VoleActPrims V) (hsig : P.sig.Correct)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestForgeAdv (voleAct w .full P).toActScheme A ≤
      (P.nizk.crsAdvantage (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk E (spendRel w .full P) (revKsReduction w P A) +
        sigUfAdv P.sig (revSigReduction w P E A) +
        bindAdv P.com (comMsg_nontrivial V) (revBindReduction w P E A) := by
  let hM := comMsg_nontrivial V
  -- Step 1: replace the honest reference string by a simulated one.
  have hsetup : honestExperiment (voleAct w .full P).toActScheme false A =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs =>
        (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs)) := by
    simp only [honestExperiment, voleAct, bind_assoc, pure_bind]
  have hcrs := pr_le_crsAdvantage_add P.nizk P.com.keyGen
    (fun ck crs => (honestGame (voleAct w .full P).toActScheme (ck, crs) false).run (A (ck, crs)))
  -- Step 2: under a simulated reference string, split an uncovered spend into escape, forgery, or
  -- commitment collision.
  let out (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Unit → RevState V → TagMsg V × V.Sg :=
    fun _ ρ => (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)
  let G (s : V.CK × (V.CRS × V.Trap) × V.Salt) := revGame w P s.1 s.2.1.1 (out s)
  let Y₀ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => st.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))
  let Y₁ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    (G s).run (A (s.1, s.2.1.1))
  let Y₂ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => (P.com.toScheme hM).isBindingCollision s.1
      ((st.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))).run (A (s.1, s.2.1.1))
  have hsplit : Pr[extractSetup P >>= fun s =>
      (honestGame (voleAct w .full P).toActScheme (s.1, s.2.1.1) false).run (A (s.1, s.2.1.1))] ≤
      Pr[extractSetup P >>= Y₀] + Pr[extractSetup P >>= Y₁] + Pr[extractSetup P >>= Y₂] := by
    refine pr_bind_le_three (extractSetup P) fun s => ?_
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
  have hX := eval_extractSetup_bind P fun ck ct =>
    (honestGame (voleAct w .full P).toActScheme (ck, ct.1) false).run (A (ck, ct.1))
  have hY₀ : ProbComp.eval (extractSetup P >>= Y₀) =
      ProbComp.eval (ksExperiment P.nizk E (spendRel w .full P) (revKsReduction w P A)) := by
    have hdrop := eval_extractSetup_bind P fun ck ct =>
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
  have hY₁ : ProbComp.eval (extractSetup P >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (revSigReduction w P E A)) := by
    unfold revSigReduction
    rw [eval_run_sample_bind]
    refine congrArg ProbComp.eval (congrArg _ (funext fun s => ?_))
    exact Reduction.run_game _ _ _
  have hY₂ : ProbComp.eval (extractSetup P >>= Y₂) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment (revBindReduction w P E A)) := by
    have hdrop := eval_extractSetup_bind P fun ck ct =>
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

/-- **Zero-balance revocation soundness for VOLE-ACT.** When the signature scheme is correct,
spending a positive amount under the nullifier of revoked (zero-balance) honest Credentials
succeeds with probability at most the sum of the four primitive advantages. -/
theorem actHonestZeroForgeAdv_voleAct_le [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]
    (w : ℕ) (P : VoleActPrims V) (hsig : P.sig.Correct)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestZeroForgeAdv (voleAct w .full P).toActScheme A ≤
      (P.nizk.crsAdvantage (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk E (spendRel w .full P) (revKsReduction w P A) +
        sigUfAdv P.sig (revSigReduction w P E A) +
        bindAdv P.com (comMsg_nontrivial V) (revBindReduction w P E A) :=
  (actHonestZeroForgeAdv_le _ A).trans (actHonestForgeAdv_voleAct_le w P hsig E A)

end Reductions

end MoleSpec.Credential
