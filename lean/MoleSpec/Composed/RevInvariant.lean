module

public import MoleSpec.Composed.Invariant
import CslibFrontier.Tactic.SuppCases

/-!
# The composed protocol: revocation-game invariant

This module defines and proves the invariant `RevInv` of the honest-Client revocation game
`Config.revGame` (under `Credential.ActScheme.Correct`), together with `honestSpend_revoke_zero`
showing that a completed full-balance `RevQuery.honestSpend` with effective refund `0` yields a
balance-zero replacement Credential and `Credential.Note`.

`RevInv` is kept separate from `MoleSpec.Composed.Invariant` (`JInv`) because `revGame` and
`jointGame` are separate games: `revGame` settles honest updates atomically inside `honestSpend`
with an adversary-supplied refund, forwards `RevQuery.finalize` to the Moderation/authenticator
layer without invoking `act.update`, and leaves `RevQuery.endorse` decoupled from `honestIssue`.

## Main definitions

* `MoleSpec.Composed.RevInv`: the invariant of `Config.revGame`.

## Main results

* `MoleSpec.Composed.revInv_init`, `MoleSpec.Composed.revInv_oracle`,
  `MoleSpec.Composed.revInv_of_mem_support`: initialization and preservation of `RevInv`.
* `MoleSpec.Composed.honestSpend_revoke_zero`: a full-balance `honestSpend` with effective refund
  `0` leaves a balance-zero replacement Credential recorded in `notes`.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent

section RevInvariant

variable {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- The invariant of `Config.revGame`, parameterized by a Credential validity predicate `Valid`
for `Credential.ActScheme.Correct`. -/
structure RevInv (cfg : Config K N M)
    (Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop)
    (st : RevState K N M) : Prop where
  /-- The shared Credential public parameters come from `act.setup`. -/
  pp_mem : st.actPP ∈ (ProbComp.eval cfg.act.setup).support
  /-- Every Moderator's key pair comes from `act.keyGen st.actPP`. -/
  keys_mem : ∀ m, ((st.honest.inst m).pk, (st.honest.inst m).sk) ∈
    (ProbComp.eval (cfg.act.keyGen st.actPP)).support
  /-- Every live honest Client Credential at `m` sits in `credCtx m`, is `Valid`, and has a
  matching entry in `notes`. -/
  clients_valid : ∀ m (i : ℕ) ctx cred,
    (st.honest.inst m).clients[i]? = some (some (ctx, cred)) →
    ctx = cfg.credCtx m ∧
      Valid st.actPP (st.honest.inst m).pk (st.honest.inst m).sk ctx cred ∧
      (⟨ctx, cfg.act.nullifier cred, (cfg.act.balance cred).val⟩ : Credential.Note K.cred) ∈
        (st.honest.inst m).notes
  /-- Moderation-layer invariant (including `presented_moderator` and `presented_origin`). -/
  mod : Moderation.Inv cfg.deploy st.mod st.auth
  /-- Every nullifier used in Moderation at `m` is recorded in `m`'s honest-game `seen` list. -/
  used_in_seen : ∀ m nf, st.mod.Used m nf →
    (cfg.credCtx m, nf) ∈ (st.honest.inst m).seen
  /-- Every accepted Moderation presentation at `m` is either covered by an honest Credential of
  `m` (if it came from `honestSpend`) or logged in `m`'s `accepted` list (if it came from
  `submitSpend`). -/
  presented_origin_kind : ∀ pr ∈ st.mod.presented,
    let m := pr.receipt.spent.params.moderator
    Credential.Covered (st.honest.inst m).notes (cfg.credCtx m)
        pr.receipt.spent.nf pr.receipt.spent.params.spend.val ∨
      (cfg.credCtx m, pr.receipt.spent.nf, pr.receipt.spent.params.spend.val) ∈
        (st.honest.inst m).accepted
  /-- Exact cross-layer corruption tracking. -/
  corrupt : CorruptLink cfg st.honest.corrupted st.directCorruptRPs st.mod st.auth

private theorem covered_mono {T : Credential.ActTypes} {ns ns' : List (Credential.Note T)}
    (hsub : ∀ n ∈ ns, n ∈ ns') {ctx : T.Ctx} {nf : T.Nf} {s : ℕ}
    (h : Credential.Covered ns ctx nf s) : Credential.Covered ns' ctx nf s :=
  let ⟨n, hn, h1, h2, h3⟩ := h
  ⟨n, hsub n hn, h1, h2, h3⟩

/-- `RevInv` holds for every initial state of `revInit`. -/
theorem revInv_init (cfg : Config K N M)
    (Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop) :
    ∀ ps ∈ (ProbComp.eval cfg.revInit).support, RevInv cfg Valid ps.2 := by
  intro ps hps
  simp only [Config.revInit] at hps
  supp_cases hps with ⟨pp, hpp, hps⟩
  simp only [Config.revInitAt, Credential.multiGame, Credential.honestGame] at hps
  supp_cases hps with ⟨akeys, -, ⟨mpks, honest⟩, hh, ⟨apub, akeys'⟩, -, rfl⟩
  rcases hh with ⟨f, hf, hheq⟩; cases hheq
  have hfm : ∀ m, ((f m).2.pk, (f m).2.sk) ∈ (ProbComp.eval (cfg.act.keyGen pp)).support ∧
      (f m).2.clients = [] := fun m => by
    have hm := (ProbComp.mem_support_pi_iff _ f).mp hf m
    supp_cases hm with ⟨⟨pk, sk⟩, hks, heq⟩
    rw [heq]; exact ⟨hks, rfl⟩
  exact ⟨hpp, fun m => (hfm m).1,
    fun m i _ _ hi => by simp [(hfm m).2] at hi,
    Moderation.Inv.init _ _,
    by simp [Moderation.State.Used, Moderation.State.init],
    by simp [Moderation.State.init], ⟨rfl, by simp [Moderation.State.init]⟩⟩

variable [DecidableEq K.KeyIdx]

private theorem revInv_honestIssue {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    {st : RevState K N M} (h : RevInv cfg Valid st) (m : Fin M) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf (.honestIssue m) st)).support,
      RevInv cfg Valid z.2 := by
  intro z hz
  simp only [Config.revOracle, Credential.honestOracle] at hz
  supp_cases hz with ⟨⟨resp, hst'⟩, hh, rfl⟩
  rcases hh with ⟨⟨ist, req⟩, hreq, o, ho, hh⟩
  obtain ⟨r, cred, rfl, hfin, hv, -⟩ := hact.issue h.pp_mem (h.keys_mem m) hreq ho
  simp only [hfin] at hh
  supp_cases hh with ⟨rfl, rfl⟩
  refine ⟨h.pp_mem, ?_, ?_, h.mod, ?_, ?_, h.corrupt⟩
  · intro m'; by_cases hm' : m' = m <;>
      simpa [hm', Credential.HonestState.addNote] using h.keys_mem m'
  · intro m' i ctx c hi
    by_cases hm' : m' = m
    · subst hm'
      simp only [Function.update_self, Credential.HonestState.addNote] at hi ⊢
      by_cases hlt : i < (st.honest.inst m').clients.length
      · rw [List.getElem?_append_left hlt] at hi
        obtain ⟨h1, h2, h3⟩ := h.clients_valid m' i ctx c hi
        exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
        · simp only [← heq, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨rfl, hv, List.mem_cons_self⟩
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hi
          cases hi
    · simpa [hm'] using h.clients_valid m' i ctx c (by simpa [hm'] using hi)
  · intro m' nf hu
    by_cases hm' : m' = m <;>
      simpa [hm', Credential.HonestState.addNote] using h.used_in_seen m' nf hu
  · intro pr hpr
    have hok := h.presented_origin_kind pr hpr
    dsimp only at hok ⊢
    by_cases hm' : pr.receipt.spent.params.moderator = m
    · rw [hm'] at hok ⊢
      simp only [Function.update_self, Credential.HonestState.addNote]
      exact hok.imp (covered_mono fun _ hn => List.mem_cons_of_mem _ hn) id
    · simpa [hm'] using hok

omit [DecidableEq K.cred.Ctx] in
private theorem revInv_honestSpend_accept {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    {st : RevState K N M} (h : RevInv cfg Valid st)
    {origin : K.RP} {p : SpendParams K M} {spendCtx rt : K.Tag} {i : ℕ}
    {cred cred' : K.cred.Cred} {nf : K.cred.Nf}
    (hpre : cfg.SpendPreOk origin p)
    (hlt : i < (st.honest.inst p.moderator).clients.length)
    (hnote : (⟨cfg.credCtx p.moderator, cfg.act.nullifier cred, (cfg.act.balance cred).val⟩ :
      Credential.Note K.cred) ∈ (st.honest.inst p.moderator).notes)
    (hsle : p.spend.val ≤ (cfg.act.balance cred).val)
    (hv' : Valid st.actPP (st.honest.inst p.moderator).pk (st.honest.inst p.moderator).sk
      (cfg.credCtx p.moderator) cred')
    (hnf : nf = cfg.act.nullifier cred)
    (hfresh : (cfg.credCtx p.moderator, cfg.act.nullifier cred) ∉
      (st.honest.inst p.moderator).seen) :
    let m := p.moderator
    let hst := st.honest.inst m
    let hst' := Credential.HonestState.addNote cfg.act
      { hst with
        clients := (hst.clients.set i none).set i (some (cfg.credCtx m, cred'))
        seen := (cfg.credCtx m, cfg.act.nullifier cred) :: hst.seen }
      (cfg.credCtx m) cred'
    let a₁ := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
    let a₂ := a₁.issued ⟨cfg.deploy.keyOf origin, .receipt ⟨p, spendCtx, nf⟩, rt⟩
    RevInv cfg Valid { st with
      honest := { st.honest with inst := Function.update st.honest.inst m hst' }
      mod := cfg.deploy.present st.mod ⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩ false
      auth := a₂ } := by
  dsimp only
  set m := p.moderator
  set a₁ := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
  have hmod₁ : Moderation.Inv cfg.deploy st.mod a₁ := h.mod.verified _ true
  have hnotused : ¬st.mod.Used m nf := fun hu => hfresh (hnf ▸ h.used_in_seen m _ hu)
  have hmod₂ := hmod₁.present ⟨hpre.1, hpre.2.1, hnotused⟩ rt
    fun hf hk => Auth.State.mem_log_of_forged_verified_eq_false hf hk
  refine ⟨h.pp_mem, ?_, ?_, hmod₂, ?_, ?_, ?_⟩
  · intro m'; by_cases hm' : m' = m <;>
      simpa [hm', Credential.HonestState.addNote] using h.keys_mem m'
  · intro m' j ctx' c hj
    by_cases hm' : m' = m
    · subst hm'
      simp only [Function.update_self, Credential.HonestState.addNote, List.set_set] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem?_set_self hlt, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨rfl, hv', List.mem_cons_self⟩
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
        obtain ⟨h1, h2, h3⟩ := h.clients_valid m j ctx' c hj
        exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simpa [hm'] using h.clients_valid m' j ctx' c (by simpa [hm'] using hj)
  · intro m' nf' hu
    obtain ⟨pr, hpr, hpm, hpnf⟩ := hu
    rcases List.mem_append.mp hpr with hpr | hpr
    · have hold := h.used_in_seen m' nf' ⟨pr, hpr, hpm, hpnf⟩
      by_cases hm' : m' = m
      · subst hm'
        simp only [Function.update_self, Credential.HonestState.addNote]
        exact List.mem_cons_of_mem _ hold
      · simpa [hm'] using hold
    · obtain rfl := List.mem_singleton.mp hpr
      dsimp only at hpm hpnf
      subst hpm; subst hpnf
      simp [Credential.HonestState.addNote, m, hnf]
  · intro pr hpr
    rcases List.mem_append.mp hpr with hpr | hpr
    · have hok := h.presented_origin_kind pr hpr
      dsimp only at hok ⊢
      by_cases hm' : pr.receipt.spent.params.moderator = m
      · rw [hm'] at hok ⊢
        simp only [Function.update_self, Credential.HonestState.addNote]
        exact hok.imp (covered_mono fun _ hn => List.mem_cons_of_mem _ hn) id
      · simpa [hm'] using hok
    · obtain rfl := List.mem_singleton.mp hpr
      left
      simp only [m, Function.update_self, Credential.HonestState.addNote, hnf]
      exact ⟨⟨cfg.credCtx m, cfg.act.nullifier cred, (cfg.act.balance cred).val⟩,
        List.mem_cons_of_mem _ hnote, rfl, rfl, hsle⟩
  · exact ⟨by simpa [a₁, Moderation.Deployment.present] using h.corrupt.auth_corrupted_eq,
      h.corrupt.mem_mod_corrupted_iff⟩

private theorem revInv_honestSpend {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    {st : RevState K N M} (h : RevInv cfg Valid st) (origin : K.RP) (p : SpendParams K M)
    (spendCtx : K.Tag) (i : ℕ) (refund : Option U16) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf (.honestSpend origin p spendCtx i refund) st)).support,
      RevInv cfg Valid z.2 := by
  intro z hz
  simp only [Config.revOracle] at hz
  split_ifs at hz with hpre
  · simp only [Auth.verifyOracle] at hz
    supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
    rcases ha₁ with ⟨ok', -, ha₁⟩; cases ha₁
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Auth.State.verified_false] at hz
      supp_cases hz; exact h
    | true =>
      set m := p.moderator
      set amt := refund.getD (cfg.deploy.defaultRefund p)
      set a₁ := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
      have hmod₁ : Moderation.Inv cfg.deploy st.mod a₁ := h.mod.verified _ true
      have hcor₁ : CorruptLink cfg st.honest.corrupted st.directCorruptRPs st.mod a₁ :=
        ⟨by simpa [a₁] using h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩
      simp only [↓reduceIte, Credential.honestOracle] at hz
      supp_cases hz with ⟨⟨ores, hst₁⟩, hh, hz⟩
      cases hci : (st.honest.inst m).clients[i]? with
      | none =>
        simp only [hci] at hh; supp_cases hh with ⟨rfl, rfl⟩
        supp_cases hz; simp only [Function.update_eq_self]
        exact { h with mod := hmod₁, corrupt := hcor₁ }
      | some oc =>
        cases oc with
        | none =>
          simp only [hci] at hh; supp_cases hh with ⟨rfl, rfl⟩
          supp_cases hz; simp only [Function.update_eq_self]
          exact { h with mod := hmod₁, corrupt := hcor₁ }
        | some cc =>
          obtain ⟨ctx, cred⟩ := cc
          obtain ⟨rfl, hv, hnote⟩ := h.clients_valid m i ctx cred hci
          simp only [hci] at hh
          cases hupd : (cfg.act.balance cred).update p.spend.val amt.val with
          | none =>
            simp only [hupd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hh
            supp_cases hh with ⟨rfl, rfl⟩
            supp_cases hz; simp only [Function.update_eq_self]
            exact { h with mod := hmod₁, corrupt := hcor₁ }
          | some c' =>
            have hsle : p.spend.val ≤ (cfg.act.balance cred).val :=
              (Balance.update_eq_some_iff.mp hupd).1
            simp only [hupd, Option.isSome_some, ↓reduceIte] at hh
            supp_cases hh with ⟨op, hop, hh⟩
            obtain ⟨ps, pres, rfl, hver⟩ := hact.present hv hsle hop
            simp only [hver] at hh
            split_ifs at hh with hfresh
            · supp_cases hh with ⟨ou, hou, hh⟩
              obtain ⟨u, cred', rfl, -, hfin, hv', -⟩ := hact.update hv hop hupd hou
              simp only [hfin] at hh
              supp_cases hh with ⟨rfl, rfl⟩
              simp only [Auth.issueOracle] at hz
              supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
              rcases ha₂ with ⟨rt', -, ha₂⟩; cases ha₂
              subst hz
              exact revInv_honestSpend_accept h hpre.1 (List.getElem?_eq_some_iff.mp hci).1
                hnote hsle hv' (pnf.nfOf_eq _ _ _ _ _ _ _ hver) hfresh.2
            · supp_cases hh with ⟨rfl, rfl⟩
              supp_cases hz
              refine ⟨h.pp_mem, ?_, ?_, hmod₁, ?_, ?_, hcor₁⟩
              · intro m'; by_cases hm' : m' = m <;> simpa [hm'] using h.keys_mem m'
              · intro m' j ctx' c hj
                by_cases hm' : m' = m
                · subst hm'
                  simp only [Function.update_self] at hj ⊢
                  by_cases hji : j = i
                  · subst hji
                    have hlt := (List.getElem?_eq_some_iff.mp hci).1
                    simp [List.getElem?_set_self hlt] at hj
                  · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
                    exact h.clients_valid m j ctx' c hj
                · simpa [hm'] using h.clients_valid m' j ctx' c (by simpa [hm'] using hj)
              · intro m' nf' hu
                by_cases hm' : m' = m <;> simpa [hm'] using h.used_in_seen m' nf' hu
              · intro pr hpr
                have hok := h.presented_origin_kind pr hpr
                dsimp only at hok ⊢
                by_cases hm' : pr.receipt.spent.params.moderator = m <;> simpa [hm'] using hok
  · supp_cases hz; exact h

private theorem revInv_submitSpend {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (pnf : PublicNullifier cfg.act) {st : RevState K N M} (h : RevInv cfg Valid st)
    (origin : K.RP) (p : SpendParams K M) (spendCtx : K.Tag) (pres : K.cred.Pres) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf (.submitSpend origin p spendCtx pres) st)).support,
      RevInv cfg Valid z.2 := by
  intro z hz
  simp only [Config.revOracle] at hz
  split_ifs at hz with hpre
  · simp only [Auth.verifyOracle] at hz
    supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
    rcases ha₁ with ⟨ok', -, ha₁⟩; cases ha₁
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Auth.State.verified_false] at hz
      supp_cases hz; exact h
    | true =>
      set m := p.moderator
      set a₁ := st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
      have hmod₁ : Moderation.Inv cfg.deploy st.mod a₁ := h.mod.verified _ true
      have hcor₁ : CorruptLink cfg st.honest.corrupted st.directCorruptRPs st.mod a₁ :=
        ⟨by simpa [a₁] using h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩
      simp only [↓reduceIte, Credential.honestOracle] at hz
      supp_cases hz with ⟨⟨acc, hst₁⟩, hh, hz⟩
      cases hver : cfg.act.verify st.actPP (st.honest.inst m).sk (cfg.credCtx m)
          (cfg.spendChal origin p spendCtx) pres with
      | none =>
        simp only [hver] at hh; supp_cases hh with ⟨rfl, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz
        simp only [Function.update_eq_self]
        exact { h with mod := hmod₁, corrupt := hcor₁ }
      | some ns =>
        obtain ⟨nf, s'⟩ := ns
        simp only [hver] at hh
        split_ifs at hh with hc
        · supp_cases hh with ⟨rfl, rfl⟩
          simp only [↓reduceIte, Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
          rcases ha₂ with ⟨rt', -, ha₂⟩; cases ha₂
          subst hz
          have hnf : pnf.nfOf pres = nf := pnf.nfOf_eq _ _ _ _ _ _ _ hver
          have hnotused : ¬st.mod.Used m (pnf.nfOf pres) := fun hu =>
            hc.2 (hnf ▸ h.used_in_seen m _ hu)
          have hmod₂ := hmod₁.present ⟨hpre.1, hpre.2.1, hnotused⟩ rt
            fun hf hk => Auth.State.mem_log_of_forged_verified_eq_false hf hk
          refine ⟨h.pp_mem, ?_, ?_, hmod₂, ?_, ?_, ?_⟩
          · intro m'; by_cases hm' : m' = m <;> simpa [hm'] using h.keys_mem m'
          · intro m' j ctx' c hj; by_cases hm' : m' = m <;>
              simpa [hm'] using h.clients_valid m' j ctx' c (by simpa [hm'] using hj)
          · intro m' nf' hu
            obtain ⟨pr, hpr, hpm, hpnf⟩ := hu
            rcases List.mem_append.mp hpr with hpr | hpr
            · have hold := h.used_in_seen m' nf' ⟨pr, hpr, hpm, hpnf⟩
              by_cases hm' : m' = m
              · subst hm'; simp only [Function.update_self]; exact List.mem_cons_of_mem _ hold
              · simpa [hm'] using hold
            · obtain rfl := List.mem_singleton.mp hpr
              dsimp only at hpm hpnf; subst hpm; subst hpnf
              simp [m, hnf]
          · intro pr hpr
            rcases List.mem_append.mp hpr with hpr | hpr
            · have hok := h.presented_origin_kind pr hpr
              dsimp only at hok ⊢
              by_cases hm' : pr.receipt.spent.params.moderator = m
              · rw [hm'] at hok ⊢
                simp only [Function.update_self]
                exact hok.imp id (List.mem_cons_of_mem _)
              · simpa [hm'] using hok
            · obtain rfl := List.mem_singleton.mp hpr
              right; simp [m, hnf]
          · exact ⟨by simpa [Moderation.Deployment.present] using hcor₁.auth_corrupted_eq,
              hcor₁.mem_mod_corrupted_iff⟩
        · supp_cases hh with ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz
          simp only [Function.update_eq_self]
          exact { h with mod := hmod₁, corrupt := hcor₁ }
  · supp_cases hz; exact h

/-- Every oracle query of `revOracle` preserves `RevInv` when `cfg.act` is correct. -/
theorem revInv_oracle {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (q : RevQuery K N M) (st : RevState K N M) (h : RevInv cfg Valid st) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf q st)).support, RevInv cfg Valid z.2 := by
  have hmod_only : ∀ {mq : Moderation.Query (Fin M) K.RP K.cred.Nf K.Tag}
      {resp : mq.Resp K.AuthKey} {mod' : ModMem K M} {auth' : AuthState K M},
      Moderation.Step cfg.deploy cfg.auth mq st.mod st.auth resp mod' auth' →
      (∀ o p ctx nf imm, mq ≠ .present o p ctx nf imm) →
      (∀ r, mq ≠ .corrupt r) → auth'.corrupted = st.auth.corrupted →
      RevInv cfg Valid { st with mod := mod', auth := auth' } := by
    intro mq resp mod' auth' hs hnp hcor hac
    have hpres := hs.presented_eq hnp
    have hmc := hs.corrupted_eq hcor
    exact ⟨h.pp_mem, h.keys_mem, h.clients_valid, h.mod.step hs,
      fun m nf hu => h.used_in_seen m nf (by simpa [Moderation.State.Used, hpres] using hu),
      by rw [hpres]; exact h.presented_origin_kind,
      ⟨by rw [hac, hmc]; exact h.corrupt.auth_corrupted_eq,
       fun r => by rw [hmc]; exact h.corrupt.mem_mod_corrupted_iff r⟩⟩
  cases q with
  | endorse _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨_, _⟩, -, rfl⟩
    exact ⟨h.pp_mem, h.keys_mem, h.clients_valid, h.mod,
      h.used_in_seen, h.presented_origin_kind, h.corrupt⟩
  | honestIssue m => exact revInv_honestIssue hact pnf h m
  | challenge _ _ _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, _⟩, hs, rfl⟩
    have hs' := Config.mem_support_runMod_iff.mp hs
    obtain ⟨_, -, -, -, ha⟩ := Moderation.step_challenge hs'
    exact hmod_only hs' (by simp) (by simp) (by simp [ha])
  | honestSpend o p ctx i ref => exact revInv_honestSpend hact pnf h o p ctx i ref
  | reveal _ _ =>
    intro z hz; simp only [Config.revOracle, Credential.honestOracle] at hz
    supp_cases hz with ⟨⟨_, _⟩, hh, rfl⟩
    split at hh <;> supp_cases hh with ⟨-, rfl⟩ <;> simpa [Function.update_eq_self] using h
  | submitSpend o p ctx pres => exact revInv_submitSpend pnf h o p ctx pres
  | deliver _ _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, auth'⟩, hs, rfl⟩
    have hs' := Config.mem_support_runMod_iff.mp hs
    have hac : auth'.corrupted = st.auth.corrupted := by
      rcases Moderation.step_deliver hs' with ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, rfl⟩ <;> simp
    exact hmod_only hs' (by simp) (by simp) hac
  | authorize _ _ _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, auth'⟩, hs, rfl⟩
    have hs' := Config.mem_support_runMod_iff.mp hs
    have hac : auth'.corrupted = st.auth.corrupted := by
      rcases Moderation.step_authorize hs' with ⟨-, -, rfl, -⟩ | ⟨-, _, -, -, -, rfl⟩ <;> rfl
    exact hmod_only hs' (by simp) (by simp) hac
  | finalize _ _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, auth'⟩, hs, rfl⟩
    have hs' := Config.mem_support_runMod_iff.mp hs
    have hac : auth'.corrupted = st.auth.corrupted := by
      rcases Moderation.step_finalize hs' with
        ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, rfl⟩ | ⟨_, _, _, -, -, -, -, -, rfl⟩ <;> simp
    exact hmod_only hs' (by simp) (by simp) hac
  | corruptRP r =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, _⟩, hs, rfl⟩
    obtain ⟨-, rfl, rfl⟩ := Moderation.step_corrupt (Config.mem_support_runMod_iff.mp hs)
    exact ⟨h.pp_mem, h.keys_mem, h.clients_valid, h.mod.corrupt r,
      h.used_in_seen, h.presented_origin_kind,
      ⟨by simp [Moderation.State.addCorrupted, h.corrupt.auth_corrupted_eq], fun r' => by
        simp only [Moderation.State.addCorrupted, List.mem_cons, Finset.mem_insert,
          h.corrupt.mem_mod_corrupted_iff, or_assoc]⟩⟩
  | forge _ _ =>
    intro z hz; simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, auth'⟩, hs, rfl⟩
    have hs' := Config.mem_support_runMod_iff.mp hs
    have hac : auth'.corrupted = st.auth.corrupted := by
      rcases Moderation.step_forge hs' with ⟨-, -, rfl, -⟩ | ⟨-, _, -, -, -, rfl⟩ <;> rfl
    exact hmod_only hs' (by simp) (by simp) hac
  | corruptModerator m =>
    intro z hz
    simp only [Config.revOracle, runState_corruptRPList, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz
    obtain ⟨hmod', hcor', hpres, -⟩ := h.corrupt.corruptModerator h.mod m
    exact ⟨h.pp_mem, h.keys_mem, h.clients_valid, hmod',
      fun m' nf hu => h.used_in_seen m' nf (by simpa [Moderation.State.Used, hpres] using hu),
      by rw [hpres]; exact h.presented_origin_kind, hcor'⟩

/-- `RevInv` holds on every reachable final state of `revGame` when `cfg.act` is correct. -/
theorem revInv_of_mem_support {β : Type} {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    (finish : β → RevState K N M → Bool) (A : RevAdversary K N M β) :
    ∀ z ∈ ((cfg.revGame pnf finish).law A).support, RevInv cfg Valid z.2 :=
  OracleGame.forall_mem_support_law (cfg.revGame pnf finish) (RevInv cfg Valid)
    (revInv_init cfg Valid) (fun q s hs => revInv_oracle hact pnf q s hs) A

/-- **Revoking a full-balance spend leaves a balance-zero Credential in `revGame`.** Whenever an
honest Client `i` holds a Credential `cred` with `p.spend = act.balance cred` and completes
`RevQuery.honestSpend` (receiving `some (pres, some (rcpt, upd))`) with effective refund `0`
(either `refund = some 0`, or `refund = none` under `FIX_ZERO_DEFAULT`), its replacement Credential
`cred'` has balance `0` and is recorded as a balance-zero `Note` in `credCtx p.moderator`. Note
that `honestSpend` takes `refund` directly from the adversary rather than from
`authorize`/`finalize` (see `e2e_S10_revoke` and `JInv.revoked_replacement_balance_zero` for
`jointGame`). -/
theorem honestSpend_revoke_zero {cfg : Config K N M}
    {Valid : K.cred.PP → K.cred.PK → K.cred.SK → K.cred.Ctx → K.cred.Cred → Prop}
    (hact : cfg.act.Correct Valid) (pnf : PublicNullifier cfg.act)
    {st st' : RevState K N M} (h : RevInv cfg Valid st)
    {origin : K.RP} {p : SpendParams K M} {spendCtx : K.Tag} {i : ℕ} {refund : Option U16}
    {ctx : K.cred.Ctx} {cred : K.cred.Cred} {pres : K.cred.Pres} {rcpt : Receipt K M}
    {upd : K.cred.Upd}
    (hci : (st.honest.inst p.moderator).clients[i]? = some (some (ctx, cred)))
    (hfull : p.spend = cfg.act.balance cred)
    (hzero : refund.getD (cfg.deploy.defaultRefund p) = 0)
    (hz : (some (pres, some (rcpt, upd)), st') ∈
      (ProbComp.eval (cfg.revOracle pnf (.honestSpend origin p spendCtx i refund) st)).support) :
    ∃ cred', (st'.honest.inst p.moderator).clients[i]? =
        some (some (cfg.credCtx p.moderator, cred')) ∧
      cfg.act.balance cred' = 0 ∧
      (⟨cfg.credCtx p.moderator, cfg.act.nullifier cred', 0⟩ : Credential.Note K.cred) ∈
        (st'.honest.inst p.moderator).notes := by
  obtain ⟨rfl, hv, -⟩ := h.clients_valid p.moderator i ctx cred hci
  simp only [Config.revOracle, hzero] at hz
  split_ifs at hz with hpre
  · simp only [Auth.verifyOracle] at hz
    supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
    rcases ha₁ with ⟨ok', -, ha₁⟩; cases ha₁
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz
    | true =>
      simp only [↓reduceIte, hzero, Credential.honestOracle, hci] at hz
      supp_cases hz with ⟨⟨ores, hst₁⟩, hh, hz⟩
      have hbal : (cfg.act.balance cred).update p.spend.val (0 : U16).val = some (0 : U16) := by
        rw [Balance.update_eq_some_iff, hfull]; exact ⟨le_rfl, by simp, by simp⟩
      simp only [hbal, Option.isSome_some, ↓reduceIte] at hh
      supp_cases hh with ⟨op, hop, hh⟩
      obtain ⟨ps, pres', rfl, hver⟩ := hact.present hv (by rw [hfull]) hop
      simp only [hver] at hh
      split_ifs at hh with hfresh
      · supp_cases hh with ⟨ou, hou, hh⟩
        obtain ⟨u, cred', rfl, -, hfin, -, hbc⟩ := hact.update hv hop hbal hou
        simp only [hfin] at hh
        supp_cases hh with ⟨rfl, rfl⟩
        simp only [Auth.issueOracle] at hz
        supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
        rcases ha₂ with ⟨rt', -, ha₂⟩; cases ha₂
        rcases hz with ⟨-, rfl⟩
        have hlt := (List.getElem?_eq_some_iff.mp hci).1
        refine ⟨cred', ?_, hbc, ?_⟩
        · simp [Credential.HonestState.addNote, List.set_set, List.getElem?_set_self hlt]
        · simp [Credential.HonestState.addNote, hbc]
      · supp_cases hh with ⟨rfl, rfl⟩; supp_cases hz
  · supp_cases hz

/-- Every query of `revOracle` preserves `Moderation.ChallengeLogged` (without requiring
`ActScheme.Correct`). -/
theorem challengeLogged_revOracle (cfg : Config K N M) (pnf : PublicNullifier cfg.act)
    (q : RevQuery K N M) (st : RevState K N M)
    (h : Moderation.ChallengeLogged cfg.deploy st.mod st.auth) :
    ∀ z ∈ (ProbComp.eval (cfg.revOracle pnf q st)).support,
      Moderation.ChallengeLogged cfg.deploy z.2.mod z.2.auth := by
  intro z hz
  cases q with
  | endorse _ | honestIssue _ | reveal _ _ =>
    simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨_, _⟩, -, rfl⟩; exact h
  | challenge _ _ _ | deliver _ _ | authorize _ _ _ | finalize _ _ | corruptRP _ | forge _ _ =>
    simp only [Config.revOracle] at hz
    supp_cases hz with ⟨⟨⟨_, _⟩, _⟩, hs, rfl⟩
    exact h.step (Config.mem_support_runMod_iff.mp hs)
  | honestSpend o p ctx _ _ =>
    simp only [Config.revOracle] at hz
    split_ifs at hz
    · simp only [Auth.verifyOracle] at hz
      supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
      rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
      have h₁ : Moderation.ChallengeLogged cfg.deploy st.mod
          (st.auth.verified ⟨cfg.deploy.keyOf o, .spend p, ctx⟩ ok) :=
        h.of_challenges_eq rfl fun _ hx => by simpa using hx
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₁
      | true =>
        simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨ores, _⟩, -, hz⟩
        rcases ores with _ | ⟨_, _ | _⟩
        · supp_cases hz; exact h₁
        · supp_cases hz; exact h₁
        · simp only [Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨_, _⟩, ha₂, hz⟩
          rcases ha₂ with ⟨_, -, ha₂⟩; cases ha₂
          subst hz
          exact h₁.of_challenges_eq rfl fun _ hx => List.mem_append_left _ hx
    · supp_cases hz; exact h
  | submitSpend o p ctx _ =>
    simp only [Config.revOracle] at hz
    split_ifs at hz
    · simp only [Auth.verifyOracle] at hz
      supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
      rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
      have h₁ : Moderation.ChallengeLogged cfg.deploy st.mod
          (st.auth.verified ⟨cfg.deploy.keyOf o, .spend p, ctx⟩ ok) :=
        h.of_challenges_eq rfl fun _ hx => by simpa using hx
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₁
      | true =>
        simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨acc, _⟩, -, hz⟩
        cases acc with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; exact h₁
        | true =>
          simp only [↓reduceIte, Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨_, _⟩, ha₂, hz⟩
          rcases ha₂ with ⟨_, -, ha₂⟩; cases ha₂
          subst hz
          exact h₁.of_challenges_eq rfl fun _ hx => List.mem_append_left _ hx
    · supp_cases hz; exact h
  | corruptModerator m =>
    simp only [Config.revOracle, runState_corruptRPList, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz
    exact foldl_corrupt_challengeLogged (cfg.rpsOf m) h

/-- `Moderation.ChallengeLogged` holds on every reachable final state of `revGame` (kept separate
from `RevInv` so `RevInv`'s fields remain unchanged). -/
theorem challengeLogged_of_mem_support_rev {β : Type} (cfg : Config K N M)
    (pnf : PublicNullifier cfg.act) (finish : β → RevState K N M → Bool)
    (A : RevAdversary K N M β) :
    ∀ z ∈ ((cfg.revGame pnf finish).law A).support,
      Moderation.ChallengeLogged cfg.deploy z.2.mod z.2.auth := by
  refine OracleGame.forall_mem_support_law (cfg.revGame pnf finish)
    (fun st => Moderation.ChallengeLogged cfg.deploy st.mod st.auth) ?_
    (fun q s hs => challengeLogged_revOracle cfg pnf q s hs) A
  intro ps hps
  simp only [Config.revGame, Config.revInit] at hps
  supp_cases hps with ⟨pp, -, hps⟩
  simp only [Config.revInitAt] at hps
  supp_cases hps with ⟨_, -, ⟨_, _⟩, -, ⟨_, _⟩, -, rfl⟩
  exact Moderation.ChallengeLogged.init _ _

end RevInvariant

end MoleSpec.Composed
