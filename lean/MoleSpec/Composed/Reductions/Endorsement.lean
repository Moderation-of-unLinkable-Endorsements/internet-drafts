module

public import MoleSpec.Composed.Invariant
public import MoleSpec.Endorsement.Discharge
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: Endorsement-layer reductions

Explicit, computable single-layer reductions from `Config.jointGame` and `Config.bindingExpAt` to
the Endorsement (`VOLE-IHAT`) layer, simulating the Credential and authenticator layers internally:

* `Config.ihatGrantAdv`, `Config.ihatAdv`: reduce `jointGame` to `Endorsement.rateGame` and
  `IHAT.omufExperiment` with exact distribution equality (`eval_ihatRate_eq`, `eval_ihatOmuf_eq`),
  at most `q` issuance queries (`isQueryBounded_ihatGrantAdv`, `isQueryBounded_ihatAdv`), and at
  most `q` returned redemption attempts/proofs (`length_le_of_mem_support_ihatGrantAdv`,
  `length_le_of_mem_support_ihatAdv`, matching `Endorsement.redeemExtract_length_le`).
* `Config.bindingRedAt`: oracle-free (`ProbComp`) reduction from `Config.bindingExpAt` (at any
  `JInv`-satisfying post-stage-0 snapshot) to `Endorsement.bindingGame`, returning the **most
  recently** accepted matching redemption under a well-formed policy (`eval_bindingExpAt_eq`). It
  embeds `(st₀, aux₀, T)` as non-uniform advice and carries no oracle query-count bound because
  `Endorsement.Binder` is oracle-free.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal ENNReal Endorsement

private theorem qb_sample_bind {Q α β : Type} {spec : Q → Type} {k : ℕ} (p : ProbComp α)
    {f : α → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded k :=
  ProbOracleComp.isCostBounded_sample_bind hf

private theorem qb_query_bind {Q β : Type} {spec : Q → Type} {k : ℕ} (q : Q)
    {f : spec q → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.query (spec := spec) q >>= f).IsQueryBounded (1 + k) :=
  (ProbOracleComp.IsQueryBounded.query q).bind hf

private theorem eval_run_eq_of_law_map {Q σ₀ σ₁ Pub' Out : Type} {spec : Q → Type}
    (G₀ : OracleGame spec σ₀ Pub' Out) (G₁ : OracleGame spec σ₁ Pub' Out)
    (rep : σ₀ → σ₁) (A : Pub' → ProbOracleComp spec Out)
    (hlaw : (G₀.law A).map (Prod.map id rep) = G₁.law A)
    (hfin : ∀ o s, G₀.finish o s = G₁.finish o (rep s)) :
    ProbComp.eval (G₀.run A) = ProbComp.eval (G₁.run A) := by
  rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]
  exact congrArg (fun f => PMF.map f (G₀.law A)) (funext fun z => hfin z.1 z.2)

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

private theorem anchorPKs_eq {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    st.anchorPKs = fun k => (st.anchorKeys k).pk := rfl

private theorem pmf_map_eq_bind {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

private theorem eval_map_runState_sample {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α) (s : σ) (g : α × σ → γ) :
    ProbComp.eval (g <$> ((ProbOracleComp.sample p).runState O).run s) =
      (ProbComp.eval p).map fun a => g (a, s) := by
  simp only [ProbOracleComp.runState_sample, StateT.run_lift, map_bind, map_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-! ### Wrapping `IHAT.omufOracle` as an `OracleGame` -/

/-- The challenger state of the `OracleGame` wrapper around `IHAT.omufOracle`. -/
abbrev IhatGameState (C : IhatCarriers) (N : ℕ) : Type :=
  (Fin N → IHAT.KeyPair C.PK C.SK) × IHAT.OmufState (ihatTypes C) N

/-- `IHAT.omufOracle` packaged as a `MoleSpec.OracleGame` with an arbitrary terminal predicate. -/
def ihatOracleGame {C : IhatCarriers} [DecidableEq C.PK] (S : Endorsement.IhatScheme C)
    (N : ℕ) {Out : Type} (finish : Out → IhatGameState C N → Bool) :
    OracleGame (Endorsement.Issue C N) (IhatGameState C N) (Fin N → C.PK) Out where
  init := do
    let keys ← OracleComp.replicateFin N S.scheme.keyGen
    pure (fun k => (keys k).pk, (keys, ⟨[]⟩))
  oracle q := fun st => do
    let (r, omuf') ← IHAT.omufOracle S.scheme st.1 q st.2
    pure (r, (st.1, omuf'))
  finish := finish

/-- Evaluating `ihatOracleGame` agrees with running `IHAT.omufOracle` on freshly sampled Anchor
keys and applying `finish`. -/
theorem eval_run_ihatOracleGame {C : IhatCarriers} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) (N : ℕ) {Out : Type}
    (finish : Out → IhatGameState C N → Bool)
    (B : (Fin N → C.PK) → ProbOracleComp (Endorsement.Issue C N) Out) :
    ProbComp.eval ((ihatOracleGame S N finish).run B) =
      ProbComp.eval (do
        let keys ← OracleComp.replicateFin N S.scheme.keyGen
        let z ← ((B fun k => (keys k).pk).runState (IHAT.omufOracle S.scheme keys)).run ⟨[]⟩
        pure (finish z.1 (keys, z.2))) := by
  simp only [OracleGame.run, ihatOracleGame, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbOracleComp.eval_runState]
  refine congrArg _ (funext fun keys => ?_)
  have hmap := ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval (IHAT.omufOracle S.scheme keys q s))
    (fun q (st : IhatGameState C N) =>
      (ProbComp.eval (IHAT.omufOracle S.scheme st.1 q st.2)).bind fun a =>
        PMF.pure (a.1, st.1, a.2))
    (fun o => (keys, o)) (fun _ _ => rfl)
    (B fun k => (keys k).pk) ⟨[]⟩
  rw [← hmap, PMF.bind_map]
  rfl

/-! ### Reduction 1: Endorsement (`VOLE-IHAT`) -/

/-- The internal simulation state of the Endorsement reduction: everything in `JointState` except
the honest Anchors' secret keys and `omuf` log (retaining only their public keys). -/
structure IhatSimState (K : Carriers) (N M : ℕ) where
  /-- Public keys of the `N` honest Anchors, supplied by the `IHAT` challenger. -/
  anchorPKs : Fin N → K.endorse.PK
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
  /-- Locally simulated authenticator challenger state. -/
  auth : AuthState K M
  /-- Presentation-to-handle link table. -/
  presTable : List (PresEntry K M)
  /-- Cached Credential updates. -/
  updCache : List (Update K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project a `JointState` into the Endorsement reduction's state and the `IHAT` challenger's
state. -/
def splitIhat {K : Carriers} {N M : ℕ} (st : JointState K N M) :
    IhatSimState K N M × IhatGameState K.endorse N :=
  (⟨st.anchorPKs, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod, st.auth,
    st.presTable, st.updCache, st.directCorruptRPs⟩, (st.anchorKeys, st.omuf))

namespace Config

section IhatReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Local update step inside the Endorsement reduction, mirroring `Config.applyCredUpdate`. -/
def ihatApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16) (byRP : Bool)
    (ρ : IhatSimState K N M) : ProbComp (Option (U16 × K.cred.Upd) × IhatSimState K N M) :=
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

private theorem ihatApplyUpdate_redemptions (cfg : Config K N M) (e : PresEntry K M) (amt : U16)
    (byRP : Bool) (ρ : IhatSimState K N M) :
    ∀ z ∈ (ProbComp.eval (cfg.ihatApplyUpdate e amt byRP ρ)).support,
      z.2.redemptions = ρ.redemptions := by
  intro z hz
  simp only [ihatApplyUpdate] at hz
  cases hc : findCachedIn ρ.updCache e.presentation amt with
  | some _ =>
    simp only [hc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl
  | none =>
    simp only [hc] at hz
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn ρ.mod e.presentation = true
    · simp only [h1, and_self, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz; rfl
    · simp only [h1, ↓reduceIte] at hz
      supp_cases hz with ⟨o, -, hz⟩
      cases o <;>
        (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; rfl)

private theorem map_ihatApplyUpdate (cfg : Config K N M) (e : PresEntry K M) (amt : U16)
    (byRP : Bool) (st : JointState K N M) :
    (ProbComp.eval (cfg.applyCredUpdate e amt byRP st)).map (Prod.map id splitIhat) =
      (ProbComp.eval (cfg.ihatApplyUpdate e amt byRP (splitIhat st).1)).map
        fun z => (z.1, z.2, (splitIhat st).2) := by
  simp only [applyCredUpdate, ihatApplyUpdate, splitIhat]
  cases findCachedIn st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateIn st.mod e.presentation = true
    · simp [h1, ProbComp.eval_pure, PMF.pure_map, splitIhat]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx]

/-- The explicit stateful reduction from `jointGame` to the `IHAT` issuance oracle, outputting the
accepted redemption attempts at Moderator `m`. It samples and runs `act` and `auth` internally. -/
def ihatRed {β : Type} (cfg : Config K N M) (m : Fin M) :
    Credential.Reduction (Spec K N M) (Endorsement.Issue K.endorse N) (IhatSimState K N M)
      (Pub K N M) (Fin N → K.endorse.PK) β
      (Endorsement.Attempts K.endorse K.cred.IssueReq) where
  init pks := do
    let pp ← cfg.act.setup
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨pks, pp, mpks, apub⟩,
      ⟨pks, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.State.init,
        Auth.State.init authKeys, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let resp ← ProbOracleComp.query q
      pure (resp, ρ)
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' ρ.anchorPKs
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
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.challenge r s mt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOk origin p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁, auth := a₁ })
          | some (nf, h) => do
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : Receipt K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : Presentation K M := ⟨origin, rcpt⟩
            let e : PresEntry K M := ⟨pr, h, pres⟩
            let ρ₁ : IhatSimState K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.present ρ.mod pr false
              auth := a₂
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.ihatApplyUpdate e (cfg.deploy.defaultRefund p) false ρ₁)
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, { ρ with auth := a₁ })
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.deliver r x) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .authorize r x amt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runMod (.authorize r x amt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .finalize x refund => fun ρ =>
      match findPresIn ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        ProbOracleComp.sample
          (cfg.ihatApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOk amt x.spent.params then do
          let (ok, a₁) ← ProbOracleComp.sample
            (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
              (.refund amt x) t ρ.auth)
          if ok then
            ProbOracleComp.sample (cfg.ihatApplyUpdate e amt true { ρ with auth := a₁ })
          else pure (none, { ρ with auth := a₁ })
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let ((k, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.corrupt r) ρ.mod ρ.auth)
      pure (k, { ρ with
        mod := mod', auth := auth', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let ((resp, mod'), auth') ← ProbOracleComp.sample (cfg.runMod (.forge r v) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.cred.inst m').sk
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPList cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
        mod := mod', auth := auth' })
  out _ ρ := attemptsOf ρ.redemptions m

/-- The `Endorsement.GrantAdversary` obtained by running `A` inside `ihatRed cfg m`. -/
def ihatGrantAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Endorsement.GrantAdversary K.endorse N K.cred.IssueReq :=
  (cfg.ihatRed m).adv A

/-- The `IHAT.OmufAdversary` obtained by composing `ihatGrantAdv` with
`Endorsement.oneMoreReduction`. -/
def ihatAdv {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    IHAT.OmufAdversary (ihatTypes K.endorse) N :=
  Endorsement.oneMoreReduction cfg.ihat cfg.bind m (cfg.policy m) (cfg.ihatGrantAdv m A)

/-- `ihatGrantAdv` makes at most `q` Endorsement issuance queries for a `q`-query adversary. -/
theorem isQueryBounded_ihatGrantAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pks : Fin N → K.endorse.PK) : (cfg.ihatGrantAdv m A pks).IsQueryBounded q := by
  have h := (cfg.ihatRed m).isQueryBounded_adv (k := 1) (fun qry ρ => ?_) hA pks
  · rwa [Nat.one_mul] at h
  · cases qry with
    | endorse q' =>
      exact (qb_query_bind q' fun _ => .pure _ 0)
    | redeemIssue m' req tok =>
      dsimp only [ihatRed]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => exact .pure _ 1
      | some enf =>
        dsimp only; split_ifs
        · exact .pure _ 1
        · exact qb_sample_bind _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ 1
    | challenge r s mt => exact qb_sample_bind _ fun _ => .pure _ 1
    | spend o p ctx pres imm =>
      dsimp only [ihatRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre]
        refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => exact .pure _ 1
        | true =>
          simp only [↓reduceIte]
          refine qb_sample_bind _ fun ⟨ores, _⟩ => ?_
          rcases ores with _ | ⟨nf, h⟩
          · exact .pure _ 1
          · refine qb_sample_bind _ fun _ => ?_
            cases imm with
            | false => exact .pure _ 1
            | true => exact qb_sample_bind _ fun _ => .pure _ 1
      · simp only [ite_eq_right hpre]; exact .pure _ 1
    | deliver r x => exact qb_sample_bind _ fun _ => .pure _ 1
    | authorize r x amt => exact qb_sample_bind _ fun _ => .pure _ 1
    | finalize x ref =>
      dsimp only [ihatRed]
      cases findPresIn ρ.presTable x with
      | none => exact .pure _ 1
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
        · dsimp only; split_ifs
          · refine qb_sample_bind _ fun ⟨ok, _⟩ => ?_
            split_ifs
            · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
            · exact .pure _ 1
          · exact .pure _ 1
    | corruptRP r => exact qb_sample_bind _ fun _ => .pure _ 1
    | forge r v => exact qb_sample_bind _ fun _ => .pure _ 1
    | corruptModerator m' => exact qb_sample_bind _ fun _ => .pure _ 1

/-- `ihatAdv` makes at most `q` Endorsement issuance queries for a `q`-query adversary. -/
theorem isQueryBounded_ihatAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pks : Fin N → K.endorse.PK) : (cfg.ihatAdv m A pks).IsQueryBounded q :=
  Endorsement.oneMoreReduction_queries _ _ _ _ _ (cfg.isQueryBounded_ihatGrantAdv m hA) pks

private theorem ihatRed_handler_redemptions_le {β σ : Type} (cfg : Config K N M) (m : Fin M)
    (O : (qry : IHAT.OmufQuery (ihatTypes K.endorse) N) →
      StateT σ ProbComp (Endorsement.Issue K.endorse N qry))
    (qry : Query K N M) (rs : IhatSimState K N M × σ) :
    ∀ z ∈ (ProbComp.eval ((fun x : (qry.Reply × IhatSimState K N M) × σ => (x.1.1, x.1.2, x.2)) <$>
      ((((cfg.ihatRed (β := β) m).handler qry).run rs.1).runState O).run rs.2)).support,
      z.2.1.redemptions.length ≤ rs.1.redemptions.length + 1 := by
  intro z hz
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hz
  obtain ⟨⟨⟨a, ρ'⟩, s'⟩, hx, rfl⟩ := hz
  change ρ'.redemptions.length ≤ rs.1.redemptions.length + 1
  change ((a, ρ'), s') ∈ (ProbComp.eval
    ((((cfg.ihatRed (β := β) m).handler qry rs.1).runState O).run rs.2)).support at hx
  cases qry with
  | endorse _ =>
    simp only [ihatRed, runState_query_bind_eq, runState_pure_eq] at hx
    supp_cases hx with ⟨_, -, ⟨-, rfl⟩, -⟩; exact Nat.le_succ _
  | redeemIssue m' req tok =>
    simp only [ihatRed] at hx
    cases hv : cfg.ihat.scheme.verifyRedeem
        (cfg.bind.params (cfg.policy m' rs.1.anchorPKs) (m', req)) tok with
    | none =>
      simp only [hv, runState_pure_eq, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      cases hx; exact Nat.le_succ _
    | some enf =>
      simp only [hv] at hx
      by_cases hmem : enf ∈ (rs.1.endLedger m').spent
      · simp only [hmem, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hx
        cases hx; exact Nat.le_succ _
      · simp only [hmem, ↓reduceIte, runState_sample_bind_eq] at hx
        supp_cases hx with ⟨⟨o, _⟩, -, hx⟩
        cases o <;>
          (simp only [runState_pure_eq, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
           cases hx; simp)
  | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _
  | corruptModerator _ =>
    simp only [ihatRed, runState_sample_bind_eq, runState_pure_eq] at hx
    supp_cases hx with ⟨_, -, ⟨-, rfl⟩, -⟩; exact Nat.le_succ _
  | spend o p _ _ imm =>
    simp only [ihatRed] at hx
    by_cases hpre : cfg.SpendPreOk o p
    · simp only [hpre, ↓reduceIte, runState_sample_bind_eq] at hx
      supp_cases hx with ⟨⟨ok, _⟩, -, hx⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hx
        cases hx; exact Nat.le_succ _
      | true =>
        simp only [↓reduceIte, runState_sample_bind_eq] at hx
        supp_cases hx with ⟨⟨ores, _⟩, -, hx⟩
        rcases ores with _ | ⟨_, _⟩
        · simp only [runState_pure_eq, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
          cases hx; exact Nat.le_succ _
        · simp only [runState_sample_bind_eq] at hx
          supp_cases hx with ⟨⟨_, _⟩, -, hx⟩
          cases imm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hx
            cases hx; exact Nat.le_succ _
          | true =>
            simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq] at hx
            supp_cases hx with ⟨⟨ou, ρ₂⟩, hu, ⟨-, rfl⟩, -⟩
            have hr := cfg.ihatApplyUpdate_redemptions _ _ _ _ _ hu
            dsimp only at hr; rw [hr]; exact Nat.le_succ _
    · simp only [hpre, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hx
      cases hx; exact Nat.le_succ _
  | finalize x ref =>
    simp only [ihatRed] at hx
    cases hf : findPresIn rs.1.presTable x with
    | none =>
      simp only [hf, runState_pure_eq, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      cases hx; exact Nat.le_succ _
    | some e =>
      rcases ref with _ | ⟨amt, _⟩
      · simp only [hf] at hx
        obtain ⟨hu, -⟩ := Credential.mem_support_runState_sample hx
        have hr := cfg.ihatApplyUpdate_redemptions _ _ _ _ (a, ρ') hu
        dsimp only at hr; rw [hr]; exact Nat.le_succ _
      · simp only [hf] at hx
        by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
        · simp only [hcap, ↓reduceIte, runState_sample_bind_eq] at hx
          supp_cases hx with ⟨⟨ok, _⟩, -, hx⟩
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hx
            cases hx; exact Nat.le_succ _
          | true =>
            simp only [↓reduceIte] at hx
            obtain ⟨hu, -⟩ := Credential.mem_support_runState_sample hx
            have hr := cfg.ihatApplyUpdate_redemptions _ _ _ _ (a, ρ') hu
            dsimp only at hr; rw [hr]; exact Nat.le_succ _
        · simp only [hcap, ↓reduceIte, runState_pure_eq, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hx
          cases hx; exact Nat.le_succ _

/-- **Output-length bound for `ihatGrantAdv`.** Against any stateful issuance oracle `O`, a
`q`-query composed adversary `A` yields at most `q` returned redemption attempts at Moderator `m`
(because `ihatRed` prepends at most one entry to `redemptions` per `Query.redeemIssue`). -/
theorem length_le_of_mem_support_ihatGrantAdv {β σ : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (O : (qry : IHAT.OmufQuery (ihatTypes K.endorse) N) →
      StateT σ ProbComp (Endorsement.Issue K.endorse N qry))
    (pks : Fin N → K.endorse.PK) (s₀ : σ) :
    ∀ z ∈ (ProbComp.eval (((cfg.ihatGrantAdv m A pks).runState O).run s₀)).support,
      z.1.length ≤ q := by
  intro z hz
  simp only [ihatGrantAdv, Credential.Reduction.adv,
    ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eq,
    ProbOracleComp.runState_simulateState, bind_map_left] at hz
  supp_cases hz with ⟨⟨⟨pub, ρ₀⟩, s₁⟩, hinit, ⟨_, ρ', s'⟩, hrun, rfl⟩
  obtain ⟨hinit', hs₁⟩ := Credential.mem_support_runState_sample hinit
  have hρ₀ : ρ₀.redemptions = [] := by
    simp only [ihatRed] at hinit'
    supp_cases hinit' with ⟨_, -, ⟨_, _⟩, -, ⟨_, _⟩, -, ⟨-, rfl⟩⟩
    rfl
  subst hs₁
  have hle := ProbOracleComp.measure_runState_le (hA pub) _
    (fun rs : IhatSimState K N M × σ => rs.1.redemptions.length)
    (cfg.ihatRed_handler_redemptions_le m O) (ρ₀, _) (_, (ρ', s')) hrun
  dsimp only [ihatRed, attemptsOf] at hle ⊢
  rw [hρ₀, List.length_nil, Nat.zero_add] at hle
  exact (List.length_map _).le.trans ((List.length_filter_le _ _).trans hle)

/-- **Output-length bound for `ihatAdv` (matching `Endorsement.redeemExtract_length_le`).** For a
`q`-query composed adversary `A`, every transcript in the support of `runIhatOmufTranscript` on
`cfg.ihatAdv m A` contains at most `q` redemption proofs. -/
theorem length_le_of_mem_support_ihatAdv {β : Type} (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) :
    ∀ tr ∈ (runIhatOmufTranscript cfg.ihat.cfg N (cfg.ihatAdv m A)).eval.support,
      tr.2.1.redemptions.length ≤ q := by
  intro tr htr
  simp only [runIhatOmufTranscript, ProbOracleComp.run_simulateState, ihatAdv,
    Endorsement.oneMoreReduction, ProbOracleComp.runState_map, StateT.run_map,
    bind_map_left] at htr
  supp_cases htr with ⟨keys, -, ⟨rs, log⟩, hrun, rfl⟩
  have hlen := cfg.length_le_of_mem_support_ihatGrantAdv m hA _ (fun k => (keys k).1) []
    (rs, log) hrun
  exact (Endorsement.evidence_length_le _ _ _ _).trans
    (by simpa only [Endorsement.candidates, List.length_map] using hlen)

private theorem law_map_splitIhat {β : Type} (cfg : Config K N M) (m : Fin M)
    (fin₀ : β → JointState K N M → Bool)
    (fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool)
    (A : Adversary K N M β) :
    ((cfg.jointGame fin₀).law A).map (Prod.map id splitIhat) =
      ((cfg.ihatRed m).game (ihatOracleGame cfg.ihat N fin₁)).law A := by
  refine OracleGame.law_map_of_represent _ _ splitIhat ?_ ?_ A
  · simp only [jointGame, jointInit, jointInitAt, Credential.Reduction.game, ihatRed,
      ihatOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    rfl
  · intro q st
    rw [oracleLaw_eq, red_oracleLaw_eq]
    cases q with
    | endorse q' =>
      simp only [jointGame, jointOracle, ihatRed, ihatOracleGame, runState_query_bind_eq,
        runState_pure_eq, map_bind, map_pure, bind_assoc, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | redeemIssue m' req tok =>
      simp only [jointGame, jointOracle, ihatRed, splitIhat]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, ProbComp.eval_pure, PMF.pure_map, splitIhat]
        · simp only [ite_eq_right hmem, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
    | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _
    | corruptModerator _ =>
      simp only [jointGame, jointOracle, ihatRed, runState_sample_bind_eq, runState_pure_eq,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend o p ctx pres imm =>
      simp only [jointGame, jointOracle, ihatRed]
      by_cases hpre : cfg.SpendPreOk o p
      · simp only [ite_eq_left hpre, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          rcases ores with _ | ⟨nf, h⟩
          · simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
          · simp only [runState_sample_bind_eq, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases imm with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eq, runState_pure_eq, map_bind, map_pure,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              have hu := cfg.map_ihatApplyUpdate ⟨⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩, h, pres⟩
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
      simp only [jointGame, jointOracle, ihatRed,
        show (splitIhat st).1.presTable = st.presTable from rfl]
      cases findPresIn st.presTable x with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some e =>
        rcases ref with _ | ⟨amt, t⟩
        · simp only [eval_map_runState_sample]
          exact cfg.map_ihatApplyUpdate e (cfg.deploy.defaultRefund x.spent.params) false st
        · dsimp only
          by_cases hcap : Moderation.Deployment.CapOk amt x.spent.params
          · simp only [ite_eq_left hcap, runState_sample_bind_eq, map_bind, ProbComp.eval_bind,
              PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [ProbComp.eval_pure, PMF.pure_map, splitIhat, anchorPKs_eq]
            | true =>
              simp only [↓reduceIte, eval_map_runState_sample]
              exact cfg.map_ihatApplyUpdate e amt true { st with auth := a₁ }
          · simp [ite_eq_right hcap, ProbComp.eval_pure, PMF.pure_map]

variable [DecidableEq K.endorse.Context]

/-- The `IHAT-OMUF` winning event evaluated on a composed `JointState` for Moderator `m`. -/
def ihatOmufWin (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Bool :=
  IHAT.omufAccept cfg.ihat.scheme st.anchorPKs st.omuf
    (Endorsement.evidence cfg.ihat.scheme (cfg.policy m st.anchorPKs) (cfg.bind.red m)
      (Endorsement.candidates cfg.bind m (st.attempts m)))

/-- The Endorsement overflow bad event at Moderator `m`: `m`'s policy is honest and well formed,
and `m` accepted strictly more than `L * anchorGrants` Endorsement redemptions. -/
def ihatOverflow (cfg : Config K N M) (m : Fin M) (st : JointState K N M) : Bool :=
  decide (cfg.PolicyHonest m st.anchorPKs ∧
    st.showLimit cfg m * st.anchorGrants cfg m < (st.endLedger m).accepted.length)

/-- **Exact distribution equality for the Endorsement `rateGame` reduction.** -/
theorem eval_ihatRate_eq {β : Type} (cfg : Config K N M) (m : Fin M)
    (bad : ℕ → ℕ → ℕ → Prop) (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st =>
        Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
          ⟨st.anchorPKs, st.attempts m, st.omuf⟩) A) =
      ProbComp.eval (Endorsement.rateGame cfg.ihat cfg.bind m (cfg.policy m)
        (cfg.ihatGrantAdv m A) bad) := by
  let fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool := fun rs s =>
    Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
      ⟨fun k => (s.1 k).pk, rs, s.2⟩
  have h1 := eval_run_eq_of_law_map _ _ splitIhat A
    (cfg.law_map_splitIhat m (fun _ st =>
      Endorsement.rateEvent cfg.ihat cfg.bind m (cfg.policy m) bad
        ⟨st.anchorPKs, st.attempts m, st.omuf⟩) fin₁ A) (fun _ _ => rfl)
  rw [jointExp, h1, Credential.Reduction.run_game, eval_run_ihatOracleGame]
  simp only [Endorsement.rateGame, Endorsement.grantTrace, ihatGrantAdv, ← bind_pure_comp,
    bind_assoc, pure_bind, fin₁]

/-- **Exact distribution equality for the Endorsement `IHAT-OMUF` reduction.** -/
theorem eval_ihatOmuf_eq {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    ProbComp.eval (cfg.jointExp (fun _ st => cfg.ihatOmufWin m st) A) =
      ProbComp.eval (IHAT.omufExperiment cfg.ihat.scheme N (cfg.ihatAdv m A)) := by
  let fin₁ : Endorsement.Attempts K.endorse K.cred.IssueReq →
      IhatGameState K.endorse N → Bool := fun rs s =>
    IHAT.omufAccept cfg.ihat.scheme (fun k => (s.1 k).pk) s.2
      (Endorsement.evidence cfg.ihat.scheme (cfg.policy m fun k => (s.1 k).pk) (cfg.bind.red m)
        (Endorsement.candidates cfg.bind m rs))
  have h1 := eval_run_eq_of_law_map _ _ splitIhat A
    (cfg.law_map_splitIhat m (fun _ st => cfg.ihatOmufWin m st) fin₁ A) (fun _ _ => rfl)
  rw [jointExp, h1, Credential.Reduction.run_game, eval_run_ihatOracleGame]
  simp only [IHAT.omufExperiment, ihatAdv, Endorsement.oneMoreReduction, ihatGrantAdv,
    ← bind_pure_comp, ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eq,
    bind_assoc, pure_bind, fin₁]

/-- The probability of `ihatOmufWin m` in `jointGame` equals `ihatOneMoreAdv` of `ihatAdv m A`. -/
theorem pr_ihatOmuf_eq {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.ihatOmufWin m st) A] =
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  rw [Endorsement.ihatOneMoreAdv, Experiment.coe_succProbability, cfg.eval_ihatOmuf_eq m A]

/-- The probability of `ihatOverflow m` in `jointGame` is at most `ihatOneMoreAdv` of
`ihatAdv m A`. -/
theorem pr_ihatOverflow_le {β : Type} (cfg : Config K N M) (m : Fin M) (A : Adversary K N M β) :
    Pr[cfg.jointExp (fun _ st => cfg.ihatOverflow m st) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdv m A) : ℝ) := by
  rw [← cfg.pr_ihatOmuf_eq m A]
  refine pr_le_of_eval_le (OracleGame.eval_run_true_le_of_imp
    (cfg.jointGame fun _ _ => false) _ _ A fun z hz hbad => ?_)
  have hinv := jinv_of_mem_support cfg _ A z hz
  obtain ⟨⟨hwf, hhon⟩, hover⟩ := of_decide_eq_true hbad
  refine Endorsement.oneMore_of_overflow _ _ _ _ _ _ hwf hhon ?_
  change z.2.showLimit cfg m * z.2.anchorGrants cfg m <
    (Endorsement.replay (cfg.endCheck z.2.anchorPKs m)
      (Endorsement.candidates cfg.bind m (z.2.attempts m))).accepted.length
  rw [← hinv.endorse.ledger_eq m]
  exact hover

end IhatReduction

end Config

/-! ### Reduction 2: Endorsement binding (`S3a`, `S3b`) -/

namespace Config

section BindingReduction

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- The explicit, oracle-free (`ProbComp`) `Endorsement.Binder` reduction wrapping stages 1 and 2
of a `ComposedBinder` from a fixed post-stage-0 joint state `st₀`, retained state `aux₀`, and
chosen target `T` (embedded as non-uniform advice; a single uniform reduction would require a
stage-0 target-selection phase inside `Endorsement.bindingGame`). It runs `jointOracle` internally
without resampling `jointInit`, propagates issuance aborts (`none`), and returns the **most
recently** accepted redemption (since `jointOracle .redeemIssue` prepends to `redemptions`) whose
Moderator policy is well formed, whose nullifier matches the target's, and whose projected `field`
differs (or the target itself as a non-winning fallback). -/
def bindingRedAt (cfg : Config K N M) (st₀ : JointState K N M) {σ₀ σ₁ X : Type} [DecidableEq X]
    (aux₀ : σ₀) (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) :
    Endorsement.Binder cfg.ihat T (σ₁ × JointState K N M) where
  issue c := do
    let ((aux₁, osig), st₁) ← ((A.issue aux₀ T c).runState cfg.jointOracle).run st₀
    pure ((aux₁, st₁), osig)
  finish s nf pf := do
    let (_, st₂) ← ((A.run s.1 nf pf).runState cfg.jointOracle).run s.2
    match st₂.redemptions.find? fun rd =>
        decide ((cfg.policy rd.moderator st₂.anchorPKs).WellFormed ∧
          rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req)) with
    | some rd =>
      pure ⟨(rd.moderator, rd.req), cfg.policy rd.moderator st₂.anchorPKs, rd.token.proof⟩
    | none => pure ⟨T.intent, T.policy, pf⟩

/-- **Exact distribution equality for the three-layer binding reduction at a reachable snapshot.**
For every post-stage-0 joint state `st₀` satisfying `JInv cfg st₀`, `bindingExpAt` has the exact
same outcome distribution as `Endorsement.bindingGame` played by `bindingRedAt` (an oracle-free
`ProbComp` reduction embedding `(st₀, aux₀, T)` as non-uniform advice). -/
theorem eval_bindingExpAt_eq (cfg : Config K N M) {st₀ : JointState K N M} (hinv₀ : JInv cfg st₀)
    {σ₀ σ₁ X : Type} [DecidableEq X] (aux₀ : σ₀)
    (T : Endorsement.Target cfg.ihat (Fin M) K.cred.IssueReq)
    (A : ComposedBinder cfg σ₀ σ₁) (field : Fin M × K.cred.IssueReq → X) :
    ProbComp.eval (cfg.bindingExpAt st₀ aux₀ T A field) =
      ProbComp.eval (Endorsement.bindingGame cfg.ihat cfg.bind T
        (cfg.bindingRedAt st₀ aux₀ T A field) field) := by
  simp only [bindingExpAt, Endorsement.bindingGame, Endorsement.bindingTrace, Endorsement.prepare,
    bindingRedAt, Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun k => congrArg _ (funext fun r => ?_))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨aux₁, osig⟩, st₁⟩ hst₁ => ?_
  have hinv₁ := jinv_runState cfg _ hinv₀ _ hst₁
  cases osig with
  | none => simp [PMF.pure_bind]
  | some sig =>
    simp only [Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine congrArg _ (funext fun pf => ?_)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hst₂ => ?_
    have hinv₂ := jinv_runState cfg _ hinv₁ _ hst₂
    set nf := (Endorsement.Target.input cfg.ihat cfg.bind T k r sig.val sig.property).val.1.nf
    cases hfind : st₂.redemptions.find? fun rd =>
        decide ((cfg.policy rd.moderator st₂.anchorPKs).WellFormed ∧
          rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req)) with
    | none =>
      have hno : ¬∃ rd ∈ st₂.redemptions,
          (cfg.policy rd.moderator st₂.anchorPKs).WellFormed ∧
            rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req) := by
        rintro ⟨rd, hrd, hp⟩
        exact List.find?_eq_none.mp hfind rd hrd (decide_eq_true hp)
      simp [hno, PMF.pure_bind]
    | some rd =>
      have hrd := List.mem_of_find?_eq_some hfind
      have hd := List.find?_some hfind
      obtain ⟨hwf, hnf, hne⟩ := of_decide_eq_true hd
      have hver := hinv₂.endorse.redemption_valid rd hrd
      have htnf : rd.token.nf = nf := (hinv₂.endorse.redemption_token_nf hrd).trans hnf
      have htok : (⟨nf, rd.token.proof⟩ : (ihatTypes K.endorse).RedeemRequest) = rd.token := by
        cases ht : rd.token
        rw [ht] at htnf
        dsimp only at htnf
        subst htnf
        rfl
      have hacc : Endorsement.accepts cfg.ihat cfg.bind
          (nf, ⟨(rd.moderator, rd.req), cfg.policy rd.moderator st₂.anchorPKs, rd.token.proof⟩) =
          true := by
        simp only [Endorsement.accepts, hwf, decide_true, htok, hver, Option.isSome_some,
          Bool.and_self]
      have hex : ∃ rd ∈ st₂.redemptions,
          (cfg.policy rd.moderator st₂.anchorPKs).WellFormed ∧
            rd.nf = nf ∧ field T.intent ≠ field (rd.moderator, rd.req) :=
        ⟨rd, hrd, hwf, hnf, hne⟩
      simp [hex, hacc, hne, PMF.pure_bind]

end BindingReduction

end Config

end MoleSpec.Composed
