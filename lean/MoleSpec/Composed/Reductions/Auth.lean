module

public import MoleSpec.Composed.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# The composed protocol: authenticator-layer reduction

Explicit, computable single-layer reduction `Config.authAdv` from `Config.jointGame` to
`Auth.game`, simulating the Endorsement and Credential layers internally. Exact distribution
equality (`eval_auth_eq`) holds for every terminal predicate `win` of the authenticator state, so
`ufAdv`, `eufAdv`, `ufRoleAdv`, `roleSepAdv`, and `bindAdv` all transfer. For a `q`-query adversary
`A`, `authAdv` makes at most `max 2 cfg.maxRps * q` queries (`issue`, `verify`, and `corrupt`
combined; repeated `corruptModerator` calls are not cached).
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent

private theorem qb_sample_bind {Q α β : Type} {spec : Q → Type} {k : ℕ} (p : ProbComp α)
    {f : α → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded k :=
  ProbOracleComp.isCostBounded_sample_bind hf

private theorem qb_query_bind {Q β : Type} {spec : Q → Type} {k : ℕ} (q : Q)
    {f : spec q → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.query (spec := spec) q >>= f).IsQueryBounded (1 + k) :=
  (ProbOracleComp.IsQueryBounded.query q).bind hf

private theorem runState_sample_bind_eq {Q σ α β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α)
    (f : α → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.sample p >>= f).runState O).run s) =
      p >>= fun a => ((f a).runState O).run s := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind]

private theorem runState_query_bind_eq {Q σ β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.query q >>= f).runState O).run s) =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

private theorem runState_pure_eq {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    (((pure a : ProbOracleComp spec α).runState O).run s) = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

private theorem oracleLaw_eq {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (q : Q) (s : σ) :
    G.oracleLaw q s = ProbComp.eval (G.oracle q s) := rfl

private theorem red_oracleLaw_eq {Q Q' ρ σ Pub' Pub'' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (R : Credential.Reduction spec spec' ρ Pub' Pub'' Out Out')
    (P : OracleGame spec' σ Pub'' Out') (q : Q) (rs : ρ × σ) :
    (R.game P).oracleLaw q rs =
      ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
        (((R.handler q rs.1).runState P.oracle).run rs.2)) := rfl

private theorem pmf_map_eq_bind {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

private theorem eval_map_runState_sample {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α) (s : σ) (g : α × σ → γ) :
    ProbComp.eval (g <$> ((ProbOracleComp.sample p).runState O).run s) =
      (ProbComp.eval p).map fun a => g (a, s) := by
  simp only [ProbOracleComp.runState_sample, StateT.run_lift, map_bind, map_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-! ### Reduction 3: Authenticator (`AuthScheme`) -/

/-- The internal simulation state of the authenticator reduction: everything in `JointState`
except `auth` (held by the `Auth.game` challenger). -/
structure AuthSimState (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions, most recent first. -/
  redemptions : List (Redemption K M)
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated multi-Moderator Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Locally maintained Moderation memory. -/
  mod : ModMem K M
  /-- Presentation-to-handle link table. -/
  presTable : List (PresEntry K M)
  /-- Cached Credential updates. -/
  updCache : List (Update K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `JointState` into the authenticator reduction's state and the `Auth.game`
challenger's state. -/
def splitAuth {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    AuthSimState K N M × AuthState K M :=
  (⟨st.anchorKeys, st.omuf, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod,
    st.presTable, st.updCache, st.directCorruptRPs⟩, st.auth)

namespace Config

section AuthReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Local update step inside the authenticator reduction, mirroring `Config.applyCredUpdate`. -/
def authApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (ρ : AuthSimState K N M) : ProbComp (Option (U16 × K.cred.Upd) × AuthSimState K N M) :=
  let pr := e.presentation
  match findCachedIn ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := ρ.cred.inst m
      do
        match ← cfg.act.update ρ.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, ρ)
        | some upd =>
          let u : Update K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { ρ with
            cred := { ρ.cred with inst := Function.update ρ.cred.inst m mst' }
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

private theorem map_authApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16)
    (byRP : Bool) (st : JointState K N M) :
    (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).map (Prod.map id splitAuth) =
      (ProbComp.eval (cfg.authApplyUpdate e amt byRP (splitAuth st).1)).map
        fun z => (z.1, z.2, (splitAuth st).2) := by
  simp only [applyCredUpdate, authApplyUpdate, splitAuth]
  cases findCachedIn st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn st.mod e.presentation = true
    · simp [h1, ProbComp.eval_pure, PMF.pure_map, splitAuth]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]

variable [DecidableEq K.endorse.Nullifier]

/-- The explicit stateful reduction from `jointGame` to `Auth.game`. It samples and runs `ihat`
and `act` internally and works for every setting of `Moderation.Fixes`. -/
def authRed {β : Type} (cfg : Config K N M) :
    Credential.Reduction (Spec K N M) (AuthSpec K M) (AuthSimState K N M)
      (Pub K N M) K.AuthPub β Unit where
  init apub := do
    let pp ← cfg.act.setup
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.State.init, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' (fun k => (ρ.anchorKeys k).pk)
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let (oresp, mst') ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m') req)
              (ρ.cred.inst m'))
          let cred' := { ρ.cred with inst := Function.update ρ.cred.inst m' mst' }
          match oresp with
          | none => pure (none, { ρ with cred := cred' })
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions
              cred := cred' })
    | .challenge r s mt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.challenge r s mt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let ok ← Moderation.verify (cfg.deploy.keyOf origin) (.spend p) spendCtx
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁ })
          | some (nf, h) => do
            let rt ← Moderation.issue (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : Presentation K M := ⟨origin, rcpt⟩
            let e : PresEntry K M := ⟨pr, h, pres⟩
            let ρ₁ : AuthSimState K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.present ρ.mod pr false
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.authApplyUpdate e (cfg.deploy.defaultRefund p) false ρ₁)
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, ρ)
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.deliver r x)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .authorize r x amt => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.authorize r x amt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .finalize x refund => fun ρ =>
      match findPresIn ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        ProbOracleComp.sample
          (cfg.authApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOk amt x.spent.params then do
          let ok ← Moderation.verify (cfg.deploy.keyOf e.presentation.origin) (.refund amt x) t
          if ok then ProbOracleComp.sample (cfg.authApplyUpdate e amt true ρ)
          else pure (none, ρ)
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let (k, mod') ← (Moderation.handler cfg.deploy (.corrupt r)).run ρ.mod
      pure (k, { ρ with mod := mod', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let (resp, mod') ← (Moderation.handler cfg.deploy (.forge r v)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.cred.inst m').sk
      let (ks, mod') ← corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
        mod := mod' })
  out _ _ := ()

/-- The `Auth.Adversary` obtained by running `A` inside `authRed`. -/
def authAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Auth.Adversary K.KeyIdx K.AuthKey K.AuthPub (Msg K M) K.Tag Unit :=
  cfg.authRed.adv A

/-- `authAdv` makes at most `max 2 cfg.maxRps * q` authenticator queries (counting `issue`,
`verify` and `corrupt` queries together; repeated `corruptModerator` calls are not cached) for a
`q`-query adversary `A`. -/
theorem isQueryBounded_authAdv {β : Type} (cfg : Config K N M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apub : K.AuthPub) :
    (cfg.authAdv A apub).IsQueryBounded (max 2 cfg.maxRps * q) := by
  have h2 : 2 ≤ max 2 cfg.maxRps := le_max_left _ _
  have hmod : ∀ (mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag) (s : ModMem K M)
      {γ : Type} (f : mq.Resp K.AuthKey × ModMem K M → γ),
      (((Moderation.handler cfg.deploy mq).run s) >>= fun z =>
        (pure (f z) : ProbOracleComp (AuthSpec K M) γ)).IsQueryBounded (max 2 cfg.maxRps) :=
    fun mq s _ f =>
      ((Moderation.handler_isQueryBounded cfg.deploy mq s).bind fun _ => .pure _ 0).mono
        (by simp)
  refine cfg.authRed.isQueryBounded_adv (k := max 2 cfg.maxRps) (fun qry ρ => ?_) hA apub
  cases qry with
  | endorse _ => exact qb_sample_bind _ fun _ => .pure _ _
  | redeemIssue m' req tok =>
    dsimp only [authRed]
    cases cfg.ihat.scheme.verifyRedeem _ tok with
    | none => exact .pure _ _
    | some _ =>
      dsimp only; split_ifs
      · exact .pure _ _
      · exact qb_sample_bind _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ _
  | challenge r s mt => exact hmod (.challenge r s mt) ρ.mod _
  | spend o p ctx pres imm =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [authRed]
    by_cases hpre : cfg.SpendPreOk o p
    · simp only [ite_eq_left hpre]
      refine qb_query_bind (k := 1) _ fun ok => ?_
      cases ok with
      | false => exact .pure _ 1
      | true =>
        simp only [↓reduceIte]
        refine qb_sample_bind _ fun ⟨ores, _⟩ => ?_
        rcases ores with _ | ⟨nf, h⟩
        · exact .pure _ 1
        · refine qb_query_bind (k := 0) _ fun _ => ?_
          cases imm with
          | false => exact .pure _ 0
          | true => exact qb_sample_bind _ fun _ => .pure _ 0
    · simp only [ite_eq_right hpre]; exact .pure _ 2
  | deliver r x => exact hmod (.deliver r x) ρ.mod _
  | authorize r x amt => exact hmod (.authorize r x amt) ρ.mod _
  | finalize x ref =>
    refine OracleComp.IsCostBounded.mono ?_ h2
    dsimp only [authRed]
    cases findPresIn ρ.presTable x with
    | none => exact .pure _ 2
    | some e =>
      rcases ref with _ | ⟨amt, t⟩
      · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
      · dsimp only; split_ifs
        · refine qb_query_bind (k := 1) _ fun ok => ?_
          split_ifs
          · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
          · exact .pure _ 1
        · exact .pure _ 2
  | corruptRP r => exact hmod (.corrupt r) ρ.mod _
  | forge r v => exact hmod (.forge r v) ρ.mod _
  | corruptModerator m' =>
    have hc := (isQueryBounded_corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).bind
      fun z => OracleComp.IsCostBounded.pure (((ρ.cred.inst m').sk, z.1),
        { ρ with
          cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
          mod := z.2 }) 0
    exact hc.mono (by simpa using (cfg.length_rpsOf_le_maxRps m').trans (le_max_right 2 _))

variable [DecidableEq K.KeyIdx]

/-- **Exact distribution equality for the authenticator reduction**, for every terminal predicate
`win` of the authenticator challenger's state. -/
theorem eval_auth_eq {β : Type} (cfg : Config K N M) (win : AuthState K M → Bool)
    (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st => win st.auth) A) =
      ProbComp.eval (Auth.exp cfg.auth (fun _ a => win a) (cfg.authAdv A)) := by
  rw [jointExp, Auth.exp, authAdv, ← Credential.Reduction.run_game]
  refine OracleGame.eval_run_eq_of_represent _ _ splitAuth ?_ ?_ (fun _ _ => rfl) A
  · simp only [jointGame, jointInit, jointInitAt, Credential.Reduction.game, authRed, Auth.game,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    calc _ = (ProbComp.eval cfg.act.setup).bind fun pp =>
            (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
            (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
            (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
              (·.sk)).init).bind fun mc => _ := by
          refine congrArg _ (funext fun pp => ?_)
          rw [show ((ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind
              fun akeys => (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
                (·.sk)).init).bind fun mc => (ProbComp.eval cfg.auth.keyGen).bind fun ak => _) =
              (ProbComp.eval (OracleComp.replicateFin N cfg.ihat.scheme.keyGen)).bind fun akeys =>
                (ProbComp.eval cfg.auth.keyGen).bind fun ak =>
                (ProbComp.eval (Credential.multiGame M (Credential.consGame cfg.act pp)
                  (·.sk)).init).bind fun mc => _ from
            congrArg _ (funext fun _ => PMF.bind_comm _ _ _)]
          exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  · intro q st
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse _ =>
      simp only [jointGame, jointOracle, authRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | redeemIssue m' req tok =>
      simp only [jointGame, jointOracle, authRed, splitAuth,
        show st.anchorPKs = fun k => (st.anchorKeys k).pk from rfl]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, ProbComp.eval_pure, PMF.pure_map, splitAuth]
        · simp only [ite_eq_right hmem, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
      simp only [jointGame, jointOracle, runMod, authRed, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eq, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend o p ctx pres imm =>
      simp only [jointGame, jointOracle, authRed, Auth.game]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, Moderation.verify, runState_query_bind_eq, Auth.oracle,
          map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          rcases ores with _ | ⟨nf, h⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
          · simp only [Moderation.issue, runState_query_bind_eq, Auth.oracle, map_bind,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases imm with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              have hu := cfg.map_authApplyUpdate ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩
                (cfg.deploy.defaultRefund p) false
                { st with
                  cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                  mod := cfg.deploy.present st.mod ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ false
                  auth := a₂
                  presTable := st.presTable ++ [⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩] }
              have h1 := congrArg (fun μ => μ.map fun z =>
                (some ((⟨⟨p, ctx, nf⟩, rt⟩ : Receipt K M), z.1.map Prod.snd), z.2)) hu
              simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind] at h1
              exact h1
      · simp [ite_eq_right hpre, ProbComp.eval_pure, PMF.pure_map]
    | finalize x ref =>
      simp only [jointGame, jointOracle, authRed, Auth.game,
        show (splitAuth st).1.presTable = st.presTable from rfl]
      cases findPresIn st.presTable x with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · simp only [eval_map_runState_sample]
          exact cfg.map_authApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false st
        · dsimp only
          by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
          · simp only [ite_eq_left hcap, Moderation.verify, runState_query_bind_eq, Auth.oracle,
              map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitAuth]
            | true =>
              simp only [↓reduceIte, eval_map_runState_sample]
              exact cfg.map_authApplyUpdate e amt true { st with auth := a₁ }
          · simp [ite_eq_right hcap, ProbComp.eval_pure, PMF.pure_map]
    | corruptModerator _ =>
      simp only [jointGame, jointOracle, authRed, Auth.game, ProbOracleComp.runState_bind,
        StateT.run_bind, runState_pure_eq, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl

/-- The probability of an authenticator forgery in `jointGame` equals `cfg.auth.ufAdv` of
`cfg.authAdv A`. -/
theorem pr_authForged_eq_ufAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => st.auth.forged) A] = cfg.auth.ufAdv (cfg.authAdv A) := by
  rw [AuthScheme.ufAdv, AuthScheme.ufExp, cfg.eval_auth_eq (fun a => a.forged) A]

/-- The probability of an existential (value-fresh) authenticator forgery in `jointGame` equals
`cfg.auth.eufAdv` of `cfg.authAdv A`. -/
theorem pr_authEufForged_eq_eufAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => st.auth.eufForged) A] = cfg.auth.eufAdv (cfg.authAdv A) := by
  rw [AuthScheme.eufAdv, AuthScheme.eufExp, cfg.eval_auth_eq (fun a => a.eufForged) A]

/-- The probability of an authenticator tag collision in `jointGame` equals `cfg.auth.collAdv` of
`cfg.authAdv A`. -/
theorem pr_authCollided_eq_collAdv {β : Type} (cfg : Config K N M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => st.auth.collided) A] = cfg.auth.collAdv (cfg.authAdv A) := by
  rw [AuthScheme.collAdv, AuthScheme.collExp, cfg.eval_auth_eq (fun a => a.collided) A]

end AuthReduction

end Config

end MoleSpec.Composed
