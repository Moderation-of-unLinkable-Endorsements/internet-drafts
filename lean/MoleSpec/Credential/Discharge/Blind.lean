module

public import MoleSpec.Credential.Discharge.Hybrids
import CslibFrontier.Tactic.SuppCases

/-!
# Forgetting the openings

Once the proofs of VOLE-ACT are simulated, a Client uses the opening of its commitment for one
thing only: before presenting, it checks that the commitment it stores is the commitment to its
nullifier, the context and its credit under that opening. For an honest Client this check always
succeeds, because the Client computed the commitment itself and has kept it next to the values it
commits to ever since. The Clients can therefore store a fixed value in place of every opening
and skip the check, and no adversary sees a difference. This is the hop from game 1 to game 1' of
`MoleSpec.Credential.Discharge.Hybrids`, and it is free.

The proof is a perfect hop under an invariant. The state of game 1' is the state of game 1 with
every opening replaced by the fixed value; the invariant of game 1 is that every stored
commitment opens as expected.

## Main definitions

* `MoleSpec.Credential.forgetState`: the state of the Clients with every opening replaced by a
  fixed value.
* `MoleSpec.Credential.OpensOk`: every commitment a Client stores is the commitment to the
  nullifier, the context and the credit stored with it, under the opening stored with it.

## Main results

* `MoleSpec.Credential.eval_hybrid_blind`: games 1 and 1' have the same outcome distribution.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-! ### Forgetting the openings of a state -/

/-- A pending issuance without its opening. -/
def forgetIssue (ist : VIssueState V) : VIssueState V := { ist with opn := default }

/-- A Credential without its opening. -/
def forgetCred (cred : VCred V) : VCred V := { cred with opn := default }

/-- A pending presentation without its opening. -/
def forgetPres (ps : VPresState V) : VPresState V := { ps with opn' := default }

/-- A Client without the opening it stores. -/
def forgetClient {w : ℕ} : RealClient w (voleActTypes V) → RealClient w (voleActTypes V)
  | .idle => .idle
  | .issuing pk ctx c ist => .issuing pk ctx c (forgetIssue ist)
  | .live pk ctx cred => .live pk ctx (forgetCred cred)
  | .presenting pk ctx ps => .presenting pk ctx (forgetPres ps)
  | .paired pk ctx ps => .paired pk ctx (forgetPres ps)

/-- The state of the real game without the openings the Clients store. -/
def forgetState {w k : ℕ} (st : RealState w (voleActTypes V) k) : RealState w (voleActTypes V) k :=
  ⟨forgetClient ∘ st.clients, st.pair⟩

/-- The commitment a Client stores is the commitment to the nullifier, the context and the credit
it stores, under the opening it stores. The credit of a pending issuance is zero. -/
def ClientOpensOk {w : ℕ} (b : Binding) (P : VoleActPrims V) (ck : V.CK) :
    RealClient w (voleActTypes V) → Prop
  | .idle => True
  | .issuing _ ctx _ ist => ist.com = P.com.com ck (comMsg b ist.nf ctx 0) ist.opn
  | .live _ ctx cred => cred.com = P.com.com ck (comMsg b cred.nf ctx cred.t) cred.opn
  | .presenting _ ctx ps => ps.com' = P.com.com ck (comMsg b ps.nf' ctx ps.t') ps.opn'
  | .paired _ ctx ps => ps.com' = P.com.com ck (comMsg b ps.nf' ctx ps.t') ps.opn'

/-- Every Client's commitment opens as expected. -/
def OpensOk {w k : ℕ} (b : Binding) (P : VoleActPrims V) (ck : V.CK)
    (cl : Fin k → RealClient w (voleActTypes V)) : Prop :=
  ∀ i, ClientOpensOk b P ck (cl i)

variable {w k : ℕ} {b : Binding} {P : VoleActPrims V}

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Forgetting its opening does not change whether a Client holds a Credential. -/
private theorem isLive_forgetClient (c : RealClient w (voleActTypes V)) :
    (forgetClient c).isLive = c.isLive := by
  cases c <;> rfl

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- A Client holds a Credential after forgetting its opening only if it did before. -/
private theorem forgetClient_eq_live {c : RealClient w (voleActTypes V)} {pk : V.SPK}
    {ctx : V.Ctx} {cred : VCred V} (h : forgetClient c = .live pk ctx cred) :
    ∃ cred', c = .live pk ctx cred' := by
  cases c with
  | live pk' ctx' cred' =>
    simp only [forgetClient, RealClient.live.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨cred', rfl⟩
  | _ => cases h

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- A Client awaits the update of a pair after forgetting its opening only if it did before. -/
private theorem forgetClient_eq_paired {c : RealClient w (voleActTypes V)} {pk : V.SPK}
    {ctx : V.Ctx} {ps : VPresState V} (h : forgetClient c = .paired pk ctx ps) :
    ∃ ps', c = .paired pk ctx ps' := by
  cases c with
  | paired pk' ctx' ps' =>
    simp only [forgetClient, RealClient.paired.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨ps', rfl⟩
  | _ => cases h

omit [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
  [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- The invariant survives a change of one Client to a state whose commitment opens. -/
private theorem OpensOk.update {ck : V.CK} {cl : Fin k → RealClient w (voleActTypes V)}
    (hcl : OpensOk b P ck cl) (i : Fin k) {c : RealClient w (voleActTypes V)}
    (hc : ClientOpensOk b P ck c) : OpensOk b P ck (Function.update cl i c) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa only [Function.update_self] using hc
  · simpa only [Function.update_of_ne hj] using hcl j

/-! ### The algorithms of the two schemes -/

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- The blind Client's issuance request is the Client's, with the opening forgotten. -/
private theorem eval_issueReq_blind (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (c : Balance w) :
    ProbComp.eval ((hybridScheme w b P td true false).issueReq pp pk ctx c) =
      (ProbComp.eval ((hybridScheme w b P td false false).issueReq pp pk ctx c)).map
        (Prod.map forgetIssue id) := by
  simp only [hybridScheme, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- The commitment of an issuance request opens to the nullifier, the context and the credit
zero. -/
private theorem opens_issueReq (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (c : Balance w) :
    ∀ z ∈ (ProbComp.eval ((hybridScheme w b P td false false).issueReq pp pk ctx c)).support,
      z.1.com = P.com.com pp.1 (comMsg b z.1.nf ctx 0) z.1.opn := by
  intro z hz
  simp only [hybridScheme] at hz
  supp_cases hz
  rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Completing an issuance commutes with forgetting the opening. -/
private theorem finalizeIssue_forgetIssue (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (c : Balance w) (ist : VIssueState V) (resp : V.Salt × V.Sg) :
    (hybridScheme w b P td true false).finalizeIssue pp pk ctx c (forgetIssue ist) resp =
      ((hybridScheme w b P td false false).finalizeIssue pp pk ctx c ist resp).map
        forgetCred := by
  simp only [hybridScheme, voleAct, forgetIssue]
  split <;> rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- A completed issuance keeps the commitment of the request, with credit zero. -/
private theorem opens_finalizeIssue (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (c : Balance w) (ist : VIssueState V) (resp : V.Salt × V.Sg) (cred : VCred V)
    (hist : ist.com = P.com.com pp.1 (comMsg b ist.nf ctx 0) ist.opn)
    (h : (hybridScheme w b P td false false).finalizeIssue pp pk ctx c ist resp = some cred) :
    cred.com = P.com.com pp.1 (comMsg b cred.nf ctx cred.t) cred.opn := by
  simp only [hybridScheme, voleAct] at h
  split at h
  · cases h
    exact hist
  · cases h

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- The balance of a Credential does not depend on its opening. -/
private theorem balance_forgetCred (td : Option V.Trap) (cred : VCred V) :
    (hybridScheme w b P td true false).balance (forgetCred cred) =
      (hybridScheme w b P td false false).balance cred := rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- With simulated proofs, the blind Client's presentation of a Credential without its opening
is the Client's presentation of the Credential, with the new opening forgotten, provided the
Credential's commitment opens. -/
private theorem eval_present_blind (td : V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (s : ℕ)
    (hcred : cred.com = P.com.com pp.1 (comMsg b cred.nf ctx cred.t) cred.opn) :
    ProbComp.eval
        ((hybridScheme w b P (some td) true false).present pp pk ctx chal (forgetCred cred) s) =
      (ProbComp.eval
        ((hybridScheme w b P (some td) false false).present pp pk ctx chal cred s)).map
          (Option.map (Prod.map forgetPres id)) := by
  have hok : credOk w b P pk ctx (forgetCred cred) s ↔ credOk w b P pk ctx cred s := Iff.rfl
  simp only [hybridScheme, hok, ← hcred, true_or, true_and, or_true]
  split
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · simp only [ProbComp.eval_pure, PMF.pure_map]
    rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- The new commitment of a presentation opens to the new nullifier, the context and the
change. -/
private theorem opens_present (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (s : ℕ) (ps : VPresState V) (pres : VPres V)
    (h : some (ps, pres) ∈ (ProbComp.eval
      ((hybridScheme w b P td false false).present pp pk ctx chal cred s)).support) :
    ps.com' = P.com.com pp.1 (comMsg b ps.nf' ctx ps.t') ps.opn' := by
  simp only [hybridScheme] at h
  split at h
  · supp_cases h
    rfl
  · supp_cases h

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Completing an update commutes with forgetting the opening. -/
private theorem realFinalize_forgetPres (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (ps : VPresState V) (u : Option (ℕ × V.Salt × V.Sg)) :
    realFinalize (hybridScheme w b P td true false) pp pk ctx (forgetPres ps) u =
      forgetClient (realFinalize (hybridScheme w b P td false false) pp pk ctx ps u) := by
  cases u with
  | none => rfl
  | some u =>
    simp only [realFinalize, hybridScheme, voleAct, forgetPres]
    by_cases hu : P.sig.verify pk (tagMsg b ps.com' u.2.1 false ctx u.1) u.2.2 = true ∧
        ps.t' + u.1 < 2 ^ w
    · rw [ite_eq_left hu, ite_eq_left hu]
      rfl
    · rw [ite_eq_right hu, ite_eq_right hu]
      rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Whether two updates announce the same refund does not depend on the openings. -/
private theorem sameRefund_blind (td : Option V.Trap) (u₁ u₂ : Option (ℕ × V.Salt × V.Sg)) :
    sameRefund (hybridScheme w b P td true false) u₁ u₂ =
      sameRefund (hybridScheme w b P td false false) u₁ u₂ := rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- A completed update keeps the commitment of the presentation. -/
private theorem clientOpensOk_realFinalize (td : Option V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (ps : VPresState V) (u : Option (ℕ × V.Salt × V.Sg))
    (hps : ps.com' = P.com.com pp.1 (comMsg b ps.nf' ctx ps.t') ps.opn') :
    ClientOpensOk b P pp.1
      (realFinalize (hybridScheme w b P td false false) pp pk ctx ps u) := by
  cases u with
  | none => trivial
  | some u =>
    simp only [realFinalize, hybridScheme, voleAct]
    by_cases hu : P.sig.verify pk (tagMsg b ps.com' u.2.1 false ctx u.1) u.2.2 = true ∧
        ps.t' + u.1 < 2 ^ w
    · rw [ite_eq_left hu]
      exact hps
    · rw [ite_eq_right hu]
      trivial

/-! ### The oracle procedures -/

/-- From a state whose commitments open, the oracle procedures of the game with openings commute
with forgetting the openings. -/
private theorem map_forgetState_privRealOracle (td : V.Trap) (rule : PairRule)
    (pp : V.CK × V.CRS) (q : PrivQuery w (voleActTypes V) k)
    (st : RealState w (voleActTypes V) k) (hst : OpensOk b P pp.1 st.clients) :
    (ProbComp.eval
        (privRealOracle (hybridScheme w b P (some td) false false) rule pp q st)).map
          (Prod.map id forgetState) =
      ProbComp.eval
        (privRealOracle (hybridScheme w b P (some td) true false) rule pp q (forgetState st)) := by
  cases q with
  | issue i pk ctx c =>
    simp only [privRealOracle, forgetState, Function.comp_apply]
    cases st.clients i with
    | idle =>
      -- The request of the blind Client is the request of the Client, without the opening.
      simp only [forgetClient, ProbComp.eval_bind, PMF.map_bind]
      rw [eval_issueReq_blind, PMF.bind_map]
      refine congrArg _ (funext fun x => ?_)
      simp only [Function.comp_apply, ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
        Function.comp_update, forgetClient, id]
    | _ =>
      simp only [forgetClient, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | issueDone i resp =>
    simp only [privRealOracle, forgetState, Function.comp_apply]
    cases st.clients i with
    | issuing pk ctx c ist =>
      -- Both Clients accept or reject, and the Credentials differ in the opening only.
      simp only [forgetClient]
      rw [finalizeIssue_forgetIssue]
      cases (hybridScheme w b P (some td) false false).finalizeIssue pp pk ctx c ist resp with
      | none =>
        simp only [Option.map_none, ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
          Function.comp_update, forgetClient, id]
      | some cred =>
        simp only [Option.map_some]
        rw [balance_forgetCred]
        split <;>
          simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
            Function.comp_update, forgetClient, id]
    | _ =>
      simp only [forgetClient, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | present i chal s =>
    have hi := hst i
    simp only [privRealOracle, forgetState, Function.comp_apply]
    cases hcl : st.clients i with
    | live pk ctx cred =>
      -- The Credential's commitment opens, so both Clients present, with the same message.
      rw [hcl] at hi
      simp only [forgetClient]
      rw [balance_forgetCred]
      split
      · simp only [ProbComp.eval_bind, PMF.map_bind]
        rw [eval_present_blind td pp pk ctx chal cred s hi, PMF.bind_map]
        refine congrArg _ (funext fun o => ?_)
        rcases o with _ | ⟨ps, pres⟩ <;>
          simp only [Function.comp_apply, Option.map_none, Option.map_some, ProbComp.eval_pure,
            PMF.pure_map, Prod.map, forgetState, Function.comp_update, forgetClient, id]
      · simp only [ProbComp.eval_pure, PMF.pure_map]
        rfl
    | _ =>
      simp only [forgetClient, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | update i u =>
    simp only [privRealOracle, forgetState, Function.comp_apply]
    cases st.clients i with
    | presenting pk ctx ps =>
      -- Both Clients accept or reject the update, and end in the same state up to the opening.
      simp only [forgetClient]
      rw [realFinalize_forgetPres]
      simp only [isLive_forgetClient, ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
        Function.comp_update, id]
    | _ =>
      simp only [forgetClient, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | presentPair i j chal s =>
    have hi := hst i
    have hj := hst j
    simp only [privRealOracle, forgetState, Function.comp_apply]
    split
    next pk ctx cred pk' ctx' cred' hp hci hcj =>
      -- No pair is pending and both Clients hold Credentials, whose commitments open.
      rw [hci] at hi
      rw [hcj] at hj
      simp only [hp, hci, hcj, forgetClient]
      rw [balance_forgetCred, balance_forgetCred]
      by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧
          s ≤ ((hybridScheme w b P (some td) false false).balance cred).val ∧
          s ≤ ((hybridScheme w b P (some td) false false).balance cred').val
      · obtain ⟨hij, rfl, rfl, hb, hb'⟩ := hg
        rw [ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩, ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩]
        simp only [ProbComp.eval_bind, PMF.map_bind]
        rw [eval_present_blind td pp pk ctx chal cred s hi,
          eval_present_blind td pp pk ctx chal cred' s hj]
        simp only [PMF.bind_map]
        refine congrArg _ (funext fun o => congrArg _ (funext fun o' => ?_))
        rcases o with _ | ⟨ps, pres⟩ <;> rcases o' with _ | ⟨ps', pres'⟩ <;>
          simp only [Function.comp_apply, Option.map_none, Option.map_some, Prod.map, id] <;>
          (try split) <;>
          simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
            Function.comp_update, forgetClient, id]
      · rw [ite_eq_right hg, ite_eq_right hg]
        simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState, hp, id]
    next hneg =>
      -- Otherwise neither game answers.
      split
      next pk ctx cred pk' ctx' cred' hp hci hcj =>
        obtain ⟨c, hc⟩ := forgetClient_eq_live hci
        obtain ⟨c', hc'⟩ := forgetClient_eq_live hcj
        exact (hneg _ _ _ _ _ _ hp hc hc').elim
      next =>
        simp only [ProbComp.eval_pure, PMF.pure_map]
        rfl
  | updatePair u₁ u₂ =>
    rcases st with ⟨cl, pr⟩
    simp only [privRealOracle, forgetState, Function.comp_apply]
    cases pr with
    | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState, id]
    | some x =>
      obtain ⟨a, c⟩ := x
      simp only
      split
      next pk ctx ps pk' ctx' ps' ha hc =>
        -- Both Clients of the pair await their updates: the two games finalize alike.
        simp only [ha, hc, forgetClient]
        rw [realFinalize_forgetPres, realFinalize_forgetPres]
        simp only [isLive_forgetClient, sameRefund_blind]
        split
        · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
            Function.comp_update, id]
        · split
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
              Function.comp_update, id]
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState,
              Function.comp_update, forgetClient, id]
      next hneg =>
        split
        next pk ctx ps pk' ctx' ps' ha hc =>
          obtain ⟨p, hp⟩ := forgetClient_eq_paired ha
          obtain ⟨p', hp'⟩ := forgetClient_eq_paired hc
          exact (hneg _ _ _ _ _ _ hp hp').elim
        next => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, forgetState, id]

/-- Every oracle procedure of the game with openings keeps the commitments open. -/
private theorem opensOk_privRealOracle (td : Option V.Trap) (rule : PairRule)
    (pp : V.CK × V.CRS) (q : PrivQuery w (voleActTypes V) k)
    (st : RealState w (voleActTypes V) k) (hst : OpensOk b P pp.1 st.clients) :
    ∀ z ∈ (ProbComp.eval
        (privRealOracle (hybridScheme w b P td false false) rule pp q st)).support,
      OpensOk b P pp.1 z.2.clients := by
  intro z hz
  cases q with
  | issue i pk ctx c =>
    simp only [privRealOracle] at hz
    split at hz
    next =>
      supp_cases hz with ⟨x, hx, rfl⟩
      exact hst.update i (opens_issueReq td pp pk ctx c x hx)
    next =>
      supp_cases hz
      exact hst
  | issueDone i resp =>
    have hi := hst i
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx c ist hcl =>
      rw [hcl] at hi
      split at hz
      next cred hfin =>
        split at hz <;> supp_cases hz
        · exact hst.update i (opens_finalizeIssue td pp pk ctx c ist resp cred hi hfin)
        · exact hst.update i trivial
      next =>
        supp_cases hz
        exact hst.update i trivial
    next =>
      supp_cases hz
      exact hst
  | present i chal s =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx cred _ =>
      split at hz
      · supp_cases hz with ⟨o, ho, hz⟩
        rcases o with _ | ⟨ps, pres⟩ <;> supp_cases hz
        · exact hst.update i trivial
        · exact hst.update i (opens_present td pp pk ctx chal cred s ps pres ho)
      · supp_cases hz
        exact hst
    next =>
      supp_cases hz
      exact hst
  | update i u =>
    have hi := hst i
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx ps hcl =>
      rw [hcl] at hi
      supp_cases hz
      exact hst.update i (clientOpensOk_realFinalize td pp pk ctx ps u hi)
    next =>
      supp_cases hz
      exact hst
  | presentPair i j chal s =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx cred _ _ cred' _ _ _ =>
      split at hz
      · supp_cases hz with ⟨o, ho, o', ho', hz⟩
        rcases o with _ | ⟨ps, pres⟩ <;> rcases o' with _ | ⟨ps', pres'⟩ <;>
          simp only at hz <;> (try split at hz) <;> supp_cases hz <;>
          refine OpensOk.update (OpensOk.update hst i ?_) j ?_ <;> try trivial
        · exact opens_present td pp pk ctx chal cred s ps pres ho
        · exact opens_present td pp pk ctx chal cred' s ps' pres' ho'
      · supp_cases hz
        exact hst
    next =>
      supp_cases hz
      exact hst
  | updatePair u₁ u₂ =>
    simp only [privRealOracle] at hz
    split at hz
    next a c _ =>
      have ha := hst a
      have hc := hst c
      split at hz
      next pk ctx ps pk' ctx' ps' hca hcc =>
        rw [hca] at ha
        rw [hcc] at hc
        have hfa := clientOpensOk_realFinalize (w := w) td pp pk ctx ps u₁ ha
        have hfc := clientOpensOk_realFinalize (w := w) td pp pk' ctx' ps' u₂ hc
        split at hz
        · supp_cases hz
          exact (hst.update a hfa).update c hfc
        · split at hz <;> supp_cases hz
          · exact (hst.update a hfa).update c hfc
          · refine OpensOk.update (OpensOk.update hst a ?_) c ?_ <;> trivial
      next =>
        supp_cases hz
        exact hst
    next =>
      supp_cases hz
      exact hst

/-! ### The hop -/

/-- **Game 1 to game 1': forgetting the openings is free.** With simulated proofs, Clients that
store a fixed value in place of every opening, and do not check before presenting that their
commitment opens, answer every adversary exactly as Clients that keep the openings and check. -/
theorem eval_hybrid_blind (w : ℕ) (b : Binding) (P : VoleActPrims V) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w (voleActTypes V) k) :
    ProbComp.eval (hybridExperiment w b P rule k false false A) =
      ProbComp.eval (hybridExperiment w b P rule k true false A) := by
  simp only [hybridExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun ppt => ?_)
  -- The state of the blind game is the state of the game with openings, without the openings.
  rw [OracleGame.eval_run, OracleGame.eval_run,
    ← OracleGame.law_map_of_represent_of_invariant
      (privRealGame (hybridScheme w b P (some ppt.2) false false) rule k ppt.1)
      (privRealGame (hybridScheme w b P (some ppt.2) true false) rule k ppt.1)
      forgetState (fun st => OpensOk b P ppt.1.1 st.clients) ?_ ?_ ?_ (fun _ => A ppt.1),
    PMF.map_comp]
  · rfl
  · -- Initially no Client stores anything.
    simp only [privRealGame, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · intro ps hps
    simp only [privRealGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
    subst hps
    exact fun _ => trivial
  · intro q s hs
    exact ⟨map_forgetState_privRealOracle ppt.2 rule ppt.1 q s hs,
      opensOk_privRealOracle (some ppt.2) rule ppt.1 q s hs⟩

end MoleSpec.Credential
