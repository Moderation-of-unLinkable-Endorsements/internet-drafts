module

public import MoleSpec.Credential.Discharge.Hybrids

/-!
# Two hops: simulated proofs and commitments to a fixed message

Two of the hybrids between VOLE-ACT and its simulator differ from their predecessors in what one
primitive hides. This module pays for each of these two hops with an explicit reduction to the
game of that primitive.

* From game 0 to game 1, every proof of a presentation is replaced by a simulated proof under a
  simulated reference string. The reduction `zkReduction` receives a reference string, samples
  the commitment key itself, and plays the Clients of VOLE-ACT, asking the proving oracle of the
  zero-knowledge game for every proof. An honest Client proves only true statements, so every
  query is one the oracle answers. Against the honest prover the reduction is game 0, and
  against the simulator it is game 1.
* From game 1' to game 2, every commitment is replaced by a commitment to a fixed message. The
  reduction `hideReduction` receives a commitment key, samples a simulated reference string with
  its trapdoor, and plays the Clients with simulated proofs and without openings, asking the
  commitment oracle of the hiding game for every commitment, on the pair of the message the
  Client would commit to and the fixed message. Against the oracle that commits to the left
  messages the reduction is game 1', and against the one that commits to the right messages it
  is game 2.

Each reduction makes at most two oracle queries for each query of the adversary: a pair query
makes two presentations.

To compare a reduction with a game, the Clients' side of the protocol is written once more, over
an arbitrary monad in which the Client's two randomized algorithms run (`clientOracle`). Over
probabilistic programs it is `privRealOracle`. Over programs with an oracle it is how a
reduction answers the adversary, and running it against an oracle gives the Clients' side for
the two algorithms run against that oracle (`run_clientOracle`). The oracles of the three
primitive games never change the state of their game, so a reduction that plays such a game
runs against one fixed oracle (`MoleSpec.OracleGame.run_of_readOnly`).

## Main definitions

* `MoleSpec.Credential.clientOracle`: the Clients' side of the protocol over a monad.
* `MoleSpec.Credential.zkReduction`: the reduction to zero knowledge.
* `MoleSpec.Credential.hideReduction`: the reduction to hiding.

## Main results

* `MoleSpec.Credential.advantage_real_hybrid_le`: the advantage in telling game 0 from game 1
  is the zero-knowledge advantage of `zkReduction`.
* `MoleSpec.Credential.advantage_hybrid_blind_dummy_le`: the advantage in telling game 1' from
  game 2 is the hiding advantage of `hideReduction`.
* `MoleSpec.Credential.isQueryBounded_zkReduction`,
  `MoleSpec.Credential.isQueryBounded_hideReduction`: each reduction makes at most twice as
  many queries as the adversary.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-! ### The Clients' side over a monad -/

section ClientOracle

variable {w : ℕ} {T : ActTypes} {k : ℕ} [DecidableEq T.PK] [DecidableEq T.Ctx]
  {m : Type → Type} [Monad m]

/-- The Clients' side of the protocol for the scheme `S`, as `privRealOracle`, with the Client's
two randomized algorithms replaced by the programs `issueReq` and `present` of a monad `m`. The
Client's finalizations, the balance and the refund are those of `S`. -/
def clientOracle (S : ActScheme w T) (pp : T.PP) (rule : PairRule)
    (issueReq : T.PK → T.Ctx → Balance w → m (T.IssueState × T.IssueReq))
    (present : T.PK → T.Ctx → T.Chal → T.Cred → ℕ → m (Option (T.PresState × T.Pres))) :
    (q : PrivQuery w T k) → StateT (RealState w T k) m q.Reply
  | .issue i pk ctx c => fun st =>
    match st.clients i with
    | .idle => do
      let (ist, req) ← issueReq pk ctx c
      pure (some req, { st with clients := Function.update st.clients i (.issuing pk ctx c ist) })
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.clients i with
    | .issuing pk ctx c ist =>
      match S.finalizeIssue pp pk ctx c ist resp with
      | some cred =>
        if S.balance cred = c then
          pure (true, { st with clients := Function.update st.clients i (.live pk ctx cred) })
        else pure (false, { st with clients := Function.update st.clients i .idle })
      | none => pure (false, { st with clients := Function.update st.clients i .idle })
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.clients i with
    | .live pk ctx cred =>
      if s ≤ (S.balance cred).val then do
        match ← present pk ctx chal cred s with
        | some (ps, pres) =>
          pure (some pres,
            { st with clients := Function.update st.clients i (.presenting pk ctx ps) })
        | none => pure (none, { st with clients := Function.update st.clients i .idle })
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.clients i with
    | .presenting pk ctx ps =>
      let cl := realFinalize S pp pk ctx ps u
      pure (cl.isLive, { st with clients := Function.update st.clients i cl })
    | _ => pure (false, st)
  | .presentPair i j chal s => fun st =>
    match st.pair, st.clients i, st.clients j with
    | none, .live pk ctx cred, .live pk' ctx' cred' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ (S.balance cred).val ∧
          s ≤ (S.balance cred').val then do
        let o ← present pk ctx chal cred s
        let o' ← present pk ctx chal cred' s
        match o, o' with
        | some (ps, pres), some (ps', pres') =>
          if rule = .retire then
            pure (some (pres, pres'), { st with
              clients := Function.update (Function.update st.clients i .idle) j .idle })
          else
            pure (some (pres, pres'),
              ⟨Function.update (Function.update st.clients i (.paired pk ctx ps)) j
                (.paired pk ctx ps'), some (i, j)⟩)
        | _, _ =>
          pure (none, { st with
            clients := Function.update (Function.update st.clients i .idle) j .idle })
      else pure (none, st)
    | _, _, _ => pure (none, st)
  | .updatePair u₁ u₂ => fun st =>
    match st.pair with
    | some (a, b) =>
      match st.clients a, st.clients b with
      | .paired pk ctx ps, .paired pk' ctx' ps' =>
        let ca := realFinalize S pp pk ctx ps u₁
        let cb := realFinalize S pp pk' ctx' ps' u₂
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else if ca.isLive && cb.isLive && sameRefund S u₁ u₂ then
          pure (true, ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else
          pure (false, ⟨Function.update (Function.update st.clients a .idle) b .idle, none⟩)
      | _, _ => pure (false, { st with pair := none })
    | none => pure (false, st)

omit [Monad m] in
/-- With the Client's own algorithms, in the monad of probabilistic programs, the Clients' side
over a monad is `privRealOracle`. -/
theorem clientOracle_eq_privRealOracle (S : ActScheme w T) (pp : T.PP) (rule : PairRule) :
    clientOracle (k := k) S pp rule (S.issueReq pp) (S.present pp) = privRealOracle S rule pp := by
  funext q
  cases q <;> rfl

variable {Query' : Type} {spec' : Query' → Type}

omit [Monad m] in
/-- Running the Clients' side over programs with an oracle against an oracle `impl` gives the
Clients' side over probabilistic programs, for the two algorithms run against `impl`. -/
theorem run_clientOracle (S : ActScheme w T) (pp : T.PP) (rule : PairRule)
    (issueReq : T.PK → T.Ctx → Balance w → ProbOracleComp spec' (T.IssueState × T.IssueReq))
    (present : T.PK → T.Ctx → T.Chal → T.Cred → ℕ →
      ProbOracleComp spec' (Option (T.PresState × T.Pres)))
    (impl : (q' : Query') → ProbComp (spec' q')) (q : PrivQuery w T k) (st : RealState w T k) :
    ((clientOracle S pp rule issueReq present q).run st).run impl =
      (clientOracle S pp rule (fun pk ctx c => (issueReq pk ctx c).run impl)
        (fun pk ctx chal cred s => (present pk ctx chal cred s).run impl) q).run st := by
  -- Running against `impl` commutes with sequencing and leaves returned values alone. A branch
  -- that returns at once is therefore unchanged, and a branch that calls one of the two
  -- algorithms runs that algorithm against `impl` and continues as before.
  cases q with
  | issue i pk ctx c =>
    simp only [clientOracle, StateT.run]
    split
    · simp only [ProbOracleComp.run_bind]
      rfl
    · rfl
  | issueDone i resp =>
    simp only [clientOracle, StateT.run]
    repeat' split
    all_goals rfl
  | present i chal s =>
    simp only [clientOracle, StateT.run]
    split
    · split
      · -- One presentation, then a case distinction on whether it was produced.
        rw [ProbOracleComp.run_bind]
        refine congrArg _ (funext fun o => ?_)
        rcases o with _ | ⟨ps, pres⟩ <;> rfl
      · rfl
    · rfl
  | update i u =>
    simp only [clientOracle, StateT.run]
    repeat' split
    all_goals rfl
  | presentPair i j chal s =>
    simp only [clientOracle, StateT.run]
    split
    · split
      · -- Two presentations, then a case distinction on whether both were produced.
        simp only [ProbOracleComp.run_bind]
        refine congrArg _ (funext fun o => congrArg _ (funext fun o' => ?_))
        rcases o with _ | ⟨ps, pres⟩ <;> rcases o' with _ | ⟨ps', pres'⟩ <;> try rfl
        dsimp only
        split <;> rfl
      · rfl
    · rfl
  | updatePair u₁ u₂ =>
    simp only [clientOracle, StateT.run]
    repeat' split
    all_goals rfl

omit [Monad m] in
/-- The Clients' side makes at most two oracle queries for each query it answers, when each of
the two algorithms makes at most one: a pair query makes two presentations. -/
theorem isQueryBounded_clientOracle (S : ActScheme w T) (pp : T.PP) (rule : PairRule)
    {issueReq : T.PK → T.Ctx → Balance w → ProbOracleComp spec' (T.IssueState × T.IssueReq)}
    {present : T.PK → T.Ctx → T.Chal → T.Cred → ℕ →
      ProbOracleComp spec' (Option (T.PresState × T.Pres))}
    (hissue : ∀ pk ctx c, (issueReq pk ctx c).IsQueryBounded 1)
    (hpresent : ∀ pk ctx chal cred s, (present pk ctx chal cred s).IsQueryBounded 1)
    (q : PrivQuery w T k) (st : RealState w T k) :
    (clientOracle S pp rule issueReq present q st).IsQueryBounded 2 := by
  -- An issuance request and a presentation call one algorithm once, a pair query calls
  -- `present` twice, and every other branch returns at once.
  cases q with
  | issue i pk ctx c =>
    simp only [clientOracle]
    split
    · exact (hissue pk ctx c).bind fun _ => OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 2
  | issueDone i resp =>
    simp only [clientOracle]
    repeat' split
    all_goals exact OracleComp.IsCostBounded.pure _ 2
  | present i chal s =>
    simp only [clientOracle]
    split
    · split
      · refine OracleComp.IsCostBounded.bind (m := 1) (hpresent _ _ chal _ s) fun o => ?_
        rcases o with _ | ⟨ps, pres⟩ <;> exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 2
    · exact OracleComp.IsCostBounded.pure _ 2
  | update i u =>
    simp only [clientOracle]
    repeat' split
    all_goals exact OracleComp.IsCostBounded.pure _ 2
  | presentPair i j chal s =>
    simp only [clientOracle]
    split
    · split
      · refine OracleComp.IsCostBounded.bind (m := 1) (hpresent _ _ chal _ s) fun o =>
          OracleComp.IsCostBounded.bind (m := 0) (hpresent _ _ chal _ s) fun o' => ?_
        rcases o with _ | ⟨ps, pres⟩ <;> rcases o' with _ | ⟨ps', pres'⟩ <;>
          try exact OracleComp.IsCostBounded.pure _ 0
        dsimp only
        split <;> exact OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 2
    · exact OracleComp.IsCostBounded.pure _ 2
  | updatePair u₁ u₂ =>
    simp only [clientOracle]
    repeat' split
    all_goals exact OracleComp.IsCostBounded.pure _ 2

end ClientOracle

/-! ### Games whose oracles keep their state -/

section ReadOnly

variable {Query : Type} {spec : Query → Type} {σ Pub Out α : Type}

/-- Against an oracle that answers from its state and never changes it, a stateful run is a run
against the answers for the initial state, and it ends in the initial state. -/
theorem runState_run_of_readOnly (O : (q : Query) → StateT σ ProbComp (spec q))
    (impl : σ → (q : Query) → ProbComp (spec q))
    (hO : ∀ q s, (O q).run s = (fun a => (a, s)) <$> impl s q)
    (p : ProbOracleComp spec α) (s : σ) :
    (p.runState O).run s = (fun a => (a, s)) <$> p.run (impl s) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    -- A private coin keeps the state, and the continuation runs from the same state.
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, ProbOracleComp.run_bind, ProbOracleComp.run_sample, bind_assoc, pure_bind,
      ih, map_bind]
  | query_bind q cont ih =>
    -- An oracle call keeps the state by hypothesis, and the continuation runs from the same
    -- state.
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind, hO,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, bind_map_left, ih, map_bind]

/-- A game whose oracle procedures answer from the state and never change it runs its adversary
against the answers for the initial state. -/
theorem _root_.MoleSpec.OracleGame.run_of_readOnly (G : OracleGame spec σ Pub Out)
    (impl : σ → (q : Query) → ProbComp (spec q))
    (hO : ∀ q s, (G.oracle q).run s = (fun a => (a, s)) <$> impl s q)
    (B : Pub → ProbOracleComp spec Out) :
    G.run B = G.init >>= fun ps =>
      (B ps.1).run (impl ps.2) >>= fun out => pure (G.finish out ps.2) := by
  simp only [OracleGame.run, runState_run_of_readOnly G.oracle impl hO, bind_map_left]

end ReadOnly

/-! ### Hybrid schemes -/

section Hybrid

variable {w : ℕ} {b : Binding} {P : VoleActPrims V} {k : ℕ}

/-- The Clients' side of a hybrid scheme is the Clients' side over probabilistic programs for
the finalizations of VOLE-ACT and the two randomized algorithms of the hybrid. -/
theorem clientOracle_hybridScheme (td : Option V.Trap) (blind dummy : Bool) (rule : PairRule)
    (pp : V.CK × V.CRS) :
    clientOracle (k := k) (voleAct w b P).toActScheme pp rule
        ((hybridScheme w b P td blind dummy).issueReq pp)
        ((hybridScheme w b P td blind dummy).present pp) =
      privRealOracle (hybridScheme w b P td blind dummy) rule pp := by
  funext q
  cases q <;> rfl

end Hybrid

/-! ### The reduction to zero knowledge -/

section ZeroKnowledge

variable (w : ℕ) (b : Binding) (P : VoleActPrims V)

/-- A presentation of VOLE-ACT whose proof comes from a proving oracle. The Client checks
`spendOk`, draws a new nullifier and opening, commits to the change, and asks the oracle for a
proof of the statement of its presentation, handing it the witness. By `spendRel_of_spendOk` the
statement is true. -/
noncomputable def zkPresent (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal)
    (cred : VCred V) (s : ℕ) :
    ProbOracleComp (fun _ : TrueStatement (spendRel w b P) => V.Pi)
      (Option (VPresState V × VPres V)) :=
  if h : spendOk w b P ck pk ctx cred s then
    ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
      ProbOracleComp.sample P.com.openGen >>= fun o' =>
        ProbOracleComp.query (spec := fun _ : TrueStatement (spendRel w b P) => V.Pi)
            ⟨(spendStmt ck pk ctx chal cred s
                (P.com.com ck (comMsg b nf' ctx (cred.t + cred.x - s)) o'),
              spendWit cred s nf' o'), spendRel_of_spendOk h chal nf' o'⟩ >>= fun π =>
          pure (some
            (⟨nf', cred.t + cred.x - s, o',
                P.com.com ck (comMsg b nf' ctx (cred.t + cred.x - s)) o',
                (cred.nf, s, P.com.com ck (comMsg b nf' ctx (cred.t + cred.x - s)) o', π)⟩,
              (cred.nf, s, P.com.com ck (comMsg b nf' ctx (cred.t + cred.x - s)) o', π)))
  else pure none

omit [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Against the honest prover, the presentation with a proving oracle is the presentation of
VOLE-ACT. -/
theorem run_zkPresent_prove (ck : V.CK) (crs : V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    (zkPresent w b P ck pk ctx chal cred s).run (fun q => P.nizk.prove crs q.val.1 q.val.2) =
      (voleAct w b P).present (ck, crs) pk ctx chal cred s := by
  by_cases h : spendOk w b P ck pk ctx cred s
  · simp only [zkPresent, voleAct, dite_eq_left h, ite_eq_left h, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure]
  · simp only [zkPresent, voleAct, dite_eq_right h, ite_eq_right h, ProbOracleComp.run_pure]

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Against the simulator, the presentation with a proving oracle is the presentation of the
hybrid scheme with simulated proofs. -/
theorem run_zkPresent_simProve (ck : V.CK) (crs : V.CRS) (td : V.Trap) (pk : V.SPK)
    (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    (zkPresent w b P ck pk ctx chal cred s).run (fun q => P.nizk.simProve crs td q.val.1) =
      (hybridScheme w b P (some td) false false).present (ck, crs) pk ctx chal cred s := by
  by_cases h : spendOk w b P ck pk ctx cred s
  · have h' : (false = true ∨ cred.com = P.com.com ck (comMsg b cred.nf ctx cred.t) cred.opn) ∧
        credOk w b P pk ctx cred s := ⟨Or.inr h.1, h.2⟩
    simp only [zkPresent, hybridScheme, dite_eq_left h, ite_eq_left h', ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure]
    rfl
  · have h' : ¬((false = true ∨
        cred.com = P.com.com ck (comMsg b cred.nf ctx cred.t) cred.opn) ∧
          credOk w b P pk ctx cred s) :=
      fun h' => h ⟨h'.1.resolve_left Bool.false_ne_true, h'.2⟩
    simp only [zkPresent, hybridScheme, dite_eq_right h, ite_eq_right h', ProbOracleComp.run_pure]

variable (rule : PairRule) (k : ℕ)

/-- How the reduction to zero knowledge answers a query to the Clients: as VOLE-ACT does, with
every proof obtained from the proving oracle. -/
noncomputable def zkHandler (pp : V.CK × V.CRS) :
    (q : PrivQuery w (voleActTypes V) k) →
      StateT (RealState w (voleActTypes V) k)
        (ProbOracleComp (fun _ : TrueStatement (spendRel w b P) => V.Pi)) q.Reply :=
  clientOracle (voleAct w b P).toActScheme pp rule
    (fun pk ctx c => ProbOracleComp.sample ((voleAct w b P).issueReq pp pk ctx c))
    (zkPresent w b P pp.1)

omit [Inhabited V.Opn] in
/-- Against the honest prover, the reduction answers a query to the Clients as VOLE-ACT
does. -/
theorem run_zkHandler_prove (ck : V.CK) (crs : V.CRS) :
    (fun q st => ((zkHandler w b P rule k (ck, crs) q).run st).run fun q' =>
        P.nizk.prove crs q'.val.1 q'.val.2) =
      privRealOracle (voleAct w b P).toActScheme rule (ck, crs) := by
  funext q st
  rw [zkHandler, run_clientOracle]
  simp only [ProbOracleComp.run_sample, run_zkPresent_prove]
  exact congrFun (congrFun (clientOracle_eq_privRealOracle _ _ _) q) st

/-- Against the simulator, the reduction answers a query to the Clients as the hybrid scheme
with simulated proofs does. -/
theorem run_zkHandler_simProve (ck : V.CK) (crs : V.CRS) (td : V.Trap) :
    (fun q st => ((zkHandler w b P rule k (ck, crs) q).run st).run fun q' =>
        P.nizk.simProve crs td q'.val.1) =
      privRealOracle (hybridScheme w b P (some td) false false) rule (ck, crs) := by
  funext q st
  rw [zkHandler, run_clientOracle]
  simp only [ProbOracleComp.run_sample, run_zkPresent_simProve]
  exact congrFun (congrFun (clientOracle_hybridScheme (some td) false false rule (ck, crs)) q) st

variable (A : PrivAdversary w (voleActTypes V) k)

/-- **The reduction to zero knowledge.** On input a reference string, the reduction samples a
commitment key, runs the adversary on the two, and plays the Clients of VOLE-ACT, except that it
obtains every proof of a presentation from its proving oracle. It outputs the adversary's bit. -/
noncomputable def zkReduction :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w b P) => V.Pi) Bool := fun crs =>
  ProbOracleComp.sample P.com.keyGen >>= fun ck =>
    (ProbOracleComp.simulateState (zkHandler w b P rule k (ck, crs)) (A (ck, crs))).run
      ⟨fun _ => .idle, none⟩ >>= fun z => pure z.1

omit [Inhabited V.Opn] in
/-- **Game 0 is the reduction against the honest prover.** The real experiment of VOLE-ACT and
the real zero-knowledge game against `zkReduction` have the same outcome distribution: they
differ in the order in which the commitment key and the reference string are sampled. -/
theorem eval_privRealExperiment_eq_zkRealGame :
    ProbComp.eval (privRealExperiment (voleAct w b P) rule k A) =
      ProbComp.eval ((zkRealGame P.nizk (spendRel w b P)).run (zkReduction w b P rule k A)) := by
  have hsetup : (voleAct w b P).setup =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs => pure (ck, crs) := rfl
  -- The proving oracle keeps the reference string, so the reduction runs against the honest
  -- prover for the sampled reference string.
  rw [OracleGame.run_of_readOnly (zkRealGame P.nizk (spendRel w b P))
    (fun crs q => P.nizk.prove crs q.val.1 q.val.2) (fun _ _ => bind_pure_comp _ _)]
  -- Run against that prover, the reduction's handler is the Clients' side of VOLE-ACT. Both
  -- sides now sample the key and the reference string and run the adversary against it.
  simp only [privRealExperiment, hsetup, OracleGame.run, privRealGame, zkRealGame, zkReduction,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, run_zkHandler_prove, bind_assoc, pure_bind,
    ProbComp.eval_bind]
  -- The two samplings are independent, so their order does not matter.
  exact PMF.bind_comm _ _ _

/-- **Game 1 is the reduction against the simulator.** The hybrid with simulated proofs and the
simulated zero-knowledge game against `zkReduction` have the same outcome distribution. -/
theorem eval_hybridExperiment_eq_zkSimGame :
    ProbComp.eval (hybridExperiment w b P rule k false false A) =
      ProbComp.eval ((zkSimGame P.nizk (spendRel w b P)).run (zkReduction w b P rule k A)) := by
  have hsetup : (voleAct w b P).simSetup =
      P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct => pure ((ck, ct.1), ct.2) := rfl
  -- The simulating oracle keeps the reference string and the trapdoor, so the reduction runs
  -- against the simulator for the sampled pair.
  rw [OracleGame.run_of_readOnly (zkSimGame P.nizk (spendRel w b P))
    (fun ct q => P.nizk.simProve ct.1 ct.2 q.val.1) (fun _ _ => bind_pure_comp _ _)]
  -- Run against that simulator, the reduction's handler is the Clients' side of the hybrid.
  simp only [hybridExperiment, hsetup, OracleGame.run, privRealGame, zkSimGame, zkReduction,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, run_zkHandler_simProve, bind_assoc, pure_bind,
    ProbComp.eval_bind]
  -- The key and the reference string are sampled independently, in either order.
  exact PMF.bind_comm _ _ _

/-- **From game 0 to game 1.** The advantage in telling the real experiment of VOLE-ACT from
the hybrid with simulated proofs is the zero-knowledge advantage of `zkReduction`. -/
theorem advantage_real_hybrid_le :
    Adv[privRealExperiment (voleAct w b P) rule k A, hybridExperiment w b P rule k false false A] ≤
      zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k A) := by
  rw [zkAdv, eval_privRealExperiment_eq_zkRealGame, eval_hybridExperiment_eq_zkSimGame]

omit [Inhabited V.Opn] in
/-- The reduction to zero knowledge asks for at most two proofs for each query of the
adversary. -/
theorem isQueryBounded_zkReduction {n : ℕ} (hA : ∀ pp, (A pp).IsQueryBounded n) (crs : V.CRS) :
    (zkReduction w b P rule k A crs).IsQueryBounded (2 * n) := by
  have hpresent (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
      (zkPresent w b P ck pk ctx chal cred s).IsQueryBounded 1 := by
    unfold zkPresent
    split
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1
  have hhandler (ck : V.CK) (q : PrivQuery w (voleActTypes V) k)
      (st : RealState w (voleActTypes V) k) :
      (zkHandler w b P rule k (ck, crs) q st).IsQueryBounded 2 :=
    isQueryBounded_clientOracle _ _ _
      (fun _ _ _ => (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
      (hpresent ck) q st
  -- Sampling the key asks nothing, and the handler asks at most twice per query of `A`.
  have h := (ProbOracleComp.IsQueryBounded.sample
      (spec := fun _ : TrueStatement (spendRel w b P) => V.Pi) P.com.keyGen).bind fun ck =>
    (ProbOracleComp.simulateState_isQueryBounded _ (hhandler ck) (hA (ck, crs))
      ⟨fun _ => .idle, none⟩).bind fun z => OracleComp.IsCostBounded.pure z.1 0
  rw [Nat.zero_add, Nat.add_zero] at h
  exact h

end ZeroKnowledge

/-! ### The reduction to hiding -/

section Hiding

variable (w : ℕ) (b : Binding) (P : VoleActPrims V)

/-- An issuance request of VOLE-ACT whose commitment comes from a commitment oracle. The Client
draws a nullifier and asks the oracle for a commitment to one of two messages: the nullifier
with the context and the credit zero, or the fixed message. It learns no opening. -/
noncomputable def hideIssueReq (ctx : V.Ctx) :
    ProbOracleComp (fun _ : ComMsg V × ComMsg V => V.Com) (VIssueState V × V.Com) :=
  ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf =>
    ProbOracleComp.query (spec := fun _ : ComMsg V × ComMsg V => V.Com)
        (comMsg b nf ctx 0, dummyMsg V) >>= fun c =>
      pure (⟨nf, default, c⟩, c)

/-- A presentation of VOLE-ACT with a simulated proof whose commitment comes from a commitment
oracle. The Client checks `credOk`, draws a new nullifier, asks the oracle for a commitment to
one of two messages, the new nullifier with the context and the change or the fixed message,
and simulates the proof from the trapdoor `td`. It learns no opening. -/
noncomputable def hidePresent (td : V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    ProbOracleComp (fun _ : ComMsg V × ComMsg V => V.Com) (Option (VPresState V × VPres V)) :=
  if credOk w b P pk ctx cred s then
    ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
      ProbOracleComp.query (spec := fun _ : ComMsg V × ComMsg V => V.Com)
          (comMsg b nf' ctx (cred.t + cred.x - s), dummyMsg V) >>= fun c' =>
        ProbOracleComp.sample
            (P.nizk.simProve pp.2 td (spendStmt pp.1 pk ctx chal cred s c')) >>= fun π =>
          pure (some
            (⟨nf', cred.t + cred.x - s, default, c', (cred.nf, s, c', π)⟩,
              (cred.nf, s, c', π)))
  else pure none

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Against the commitment oracle of the hiding game with bit `d`, the issuance request with a
commitment oracle is the issuance request of the hybrid scheme without openings, with
commitments to the fixed message when `d` is set. -/
theorem run_hideIssueReq (d : Bool) (td : Option V.Trap) (ck : V.CK) (crs : V.CRS) :
    (fun (_ : V.SPK) (ctx : V.Ctx) (_ : Balance w) => (hideIssueReq b ctx).run fun mm =>
        P.com.openGen >>= fun o => pure (P.com.com ck (if d then mm.2 else mm.1) o)) =
      (hybridScheme w b P td true d).issueReq (ck, crs) := by
  funext pk ctx c
  simp only [hideIssueReq, hybridScheme, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, bind_assoc, pure_bind]
  cases d <;> rfl

omit [DecidableEq V.SPK] [DecidableEq V.Ctx] in
/-- Against the commitment oracle of the hiding game with bit `d`, the presentation with a
commitment oracle is the presentation of the hybrid scheme with simulated proofs and without
openings, with commitments to the fixed message when `d` is set. -/
theorem run_hidePresent (d : Bool) (td : V.Trap) (ck : V.CK) (crs : V.CRS) (pk : V.SPK)
    (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    (hidePresent w b P td (ck, crs) pk ctx chal cred s).run (fun mm =>
        P.com.openGen >>= fun o => pure (P.com.com ck (if d then mm.2 else mm.1) o)) =
      (hybridScheme w b P (some td) true d).present (ck, crs) pk ctx chal cred s := by
  by_cases h : credOk w b P pk ctx cred s
  · simp only [hidePresent, hybridScheme, h, true_or, and_self, ite_true,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, bind_assoc, pure_bind]
  · simp only [hidePresent, hybridScheme, h, and_false, ite_false, ProbOracleComp.run_pure]

variable (rule : PairRule) (k : ℕ)

/-- How the reduction to hiding answers a query to the Clients: as the hybrid scheme with
simulated proofs and without openings does, with every commitment obtained from the commitment
oracle. -/
noncomputable def hideHandler (td : V.Trap) (pp : V.CK × V.CRS) :
    (q : PrivQuery w (voleActTypes V) k) →
      StateT (RealState w (voleActTypes V) k)
        (ProbOracleComp (fun _ : ComMsg V × ComMsg V => V.Com)) q.Reply :=
  clientOracle (voleAct w b P).toActScheme pp rule (fun _ ctx _ => hideIssueReq b ctx)
    (hidePresent w b P td pp)

/-- Against the commitment oracle of the hiding game with bit `d`, the reduction answers a
query to the Clients as the hybrid scheme with simulated proofs and without openings does, with
commitments to the fixed message when `d` is set. -/
theorem run_hideHandler (d : Bool) (td : V.Trap) (ck : V.CK) (crs : V.CRS) :
    (fun q st => ((hideHandler w b P rule k td (ck, crs) q).run st).run fun mm =>
        P.com.openGen >>= fun o => pure (P.com.com ck (if d then mm.2 else mm.1) o)) =
      privRealOracle (hybridScheme w b P (some td) true d) rule (ck, crs) := by
  funext q st
  rw [hideHandler, run_clientOracle, run_hideIssueReq w b P d (some td) ck crs]
  simp only [run_hidePresent]
  exact congrFun (congrFun (clientOracle_hybridScheme (some td) true d rule (ck, crs)) q) st

variable (A : PrivAdversary w (voleActTypes V) k)

/-- **The reduction to hiding.** On input a commitment key, the reduction samples a simulated
reference string with its trapdoor, runs the adversary on the key and the reference string, and
plays the Clients of the hybrid scheme with simulated proofs and without openings, except that
it obtains every commitment from its commitment oracle, on the pair of the message the Client
would commit to and the fixed message. It outputs the adversary's bit. -/
noncomputable def hideReduction :
    V.CK → ProbOracleComp (fun _ : ComMsg V × ComMsg V => V.Com) Bool := fun ck =>
  ProbOracleComp.sample P.nizk.simSetup >>= fun ct =>
    (ProbOracleComp.simulateState (hideHandler w b P rule k ct.2 (ck, ct.1)) (A (ck, ct.1))).run
      ⟨fun _ => .idle, none⟩ >>= fun z => pure z.1

/-- **Games 1' and 2 are the reduction against the two commitment oracles.** The hybrid without
openings, with commitments to the fixed message when `d` is set, and the hiding game with bit
`d` against `hideReduction` have the same outcome distribution. -/
theorem eval_hybridExperiment_eq_hideGame (d : Bool) :
    ProbComp.eval (hybridExperiment w b P rule k true d A) =
      ProbComp.eval ((hideGame P.com d).run (hideReduction w b P rule k A)) := by
  have hsetup : (voleAct w b P).simSetup =
      P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct => pure ((ck, ct.1), ct.2) := rfl
  -- The commitment oracle keeps the key, so the reduction runs against the oracle that commits
  -- under the sampled key.
  rw [OracleGame.run_of_readOnly (hideGame P.com d)
    (fun ck mm => P.com.openGen >>= fun o => pure (P.com.com ck (if d then mm.2 else mm.1) o))
    (fun mm ck => by simp only [hideGame, StateT.run, map_bind, map_pure])]
  -- Run against that oracle, the reduction's handler is the Clients' side of the hybrid. Both
  -- sides sample the key, then the reference string, and run the adversary against it.
  simp only [hybridExperiment, hsetup, OracleGame.run, privRealGame, hideGame, hideReduction,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, run_hideHandler, bind_assoc, pure_bind]

/-- **From game 1' to game 2.** The advantage in telling the hybrid that commits to the Clients'
states from the hybrid that commits to the fixed message is the hiding advantage of
`hideReduction`. -/
theorem advantage_hybrid_blind_dummy_le :
    Adv[hybridExperiment w b P rule k true false A, hybridExperiment w b P rule k true true A] ≤
      hideAdv P.com (hideReduction w b P rule k A) := by
  rw [hideAdv, eval_hybridExperiment_eq_hideGame, eval_hybridExperiment_eq_hideGame]

/-- The reduction to hiding asks for at most two commitments for each query of the adversary. -/
theorem isQueryBounded_hideReduction {n : ℕ} (hA : ∀ pp, (A pp).IsQueryBounded n) (ck : V.CK) :
    (hideReduction w b P rule k A ck).IsQueryBounded (2 * n) := by
  have hissue (ctx : V.Ctx) : (hideIssueReq b ctx).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hpresent (td : V.Trap) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal)
      (cred : VCred V) (s : ℕ) : (hidePresent w b P td pp pk ctx chal cred s).IsQueryBounded 1 := by
    unfold hidePresent
    split
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1
  have hhandler (ct : V.CRS × V.Trap) (q : PrivQuery w (voleActTypes V) k)
      (st : RealState w (voleActTypes V) k) :
      (hideHandler w b P rule k ct.2 (ck, ct.1) q st).IsQueryBounded 2 :=
    isQueryBounded_clientOracle _ _ _ (fun _ ctx _ => hissue ctx) (hpresent ct.2 (ck, ct.1)) q st
  -- Sampling the reference string asks nothing, and the handler asks at most twice per query
  -- of `A`.
  have h := (ProbOracleComp.IsQueryBounded.sample
      (spec := fun _ : ComMsg V × ComMsg V => V.Com) P.nizk.simSetup).bind fun ct =>
    (ProbOracleComp.simulateState_isQueryBounded _ (hhandler ct) (hA (ck, ct.1))
      ⟨fun _ => .idle, none⟩).bind fun z => OracleComp.IsCostBounded.pure z.1 0
  rw [Nat.zero_add, Nat.add_zero] at h
  exact h

end Hiding

end MoleSpec.Credential
