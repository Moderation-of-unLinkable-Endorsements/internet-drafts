module

public import MoleSpec.Credential.Discharge.Hybrids
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.SuppCases

/-!
# Drawing nullifiers when they are revealed

In game 2 of `MoleSpec.Credential.Discharge.Hybrids`, every proof is simulated, no opening is
stored, and every commitment is to the fixed message `dummyMsg`. A Client still draws its next
nullifier ahead of time, when it requests a Credential or presents the previous one, and keeps it
until the next presentation reveals it. Nothing depends on that nullifier in the meantime, so
drawing it when it is revealed instead leaves every adversary's view unchanged. This is the hop
from game 2 to the ideal experiment (game 3), and it is free.

The proof passes through `eagerGame`, the ideal game augmented with a store of each active
Client's next nullifier (and `default` for every idle Client):

* From `eagerGame` to `privIdealGame` is deferred sampling (`OracleGame.eval_run_eq_of_kernel`),
  with kernel `fillStore` that fills the store with independent uniform nullifiers, masked to
  `default` at idle Clients.
* From game 2 to `eagerGame` is a perfect hop under the invariant `DummyOk`
  (`OracleGame.law_map_of_represent_of_invariant`): every live Client holds a Credential whose
  signature verifies, whose `is_init` flag agrees with its credit, and whose balance is in range,
  so `credOk` holds whenever the balance covers the spend; and every waiting Client remembers the
  presentation that carries its new commitment.

## Main results

* `MoleSpec.Credential.eval_hybrid_dummy_eq_ideal`: game 2 and the ideal experiment have the same
  outcome distribution, via `eval_hybrid_dummy_eq_eagerGame` (using `DummyOk` and `eagerGame`) and
  `eval_eagerGame_eq_privIdealGame` (using `fillStore`).
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Resampling a coordinate of a uniform function -/

/-- **Revealing and resampling a coordinate.** Reading the coordinate `i` of a uniform function
and replacing it by a fresh uniform value gives a pair of a uniform value and an independent
uniform function. -/
private theorem uniform_bind_reveal_update {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (i : ι) (F : α → (ι → α) → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun u =>
      (PMF.uniformOfFintype α).bind fun x => F (u i) (Function.update u i x)) =
      (PMF.uniformOfFintype α).bind fun y =>
        (PMF.uniformOfFintype (ι → α)).bind fun u => F y u := by
  let e : (ι → α) × α ≃ α × (ι → α) :=
    { toFun := fun p => (p.1 i, Function.update p.1 i p.2)
      invFun := fun p => (Function.update p.2 i p.1, p.2 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := Probability.PMF.uniformOfFintype_bind_bind_equiv e (fun p => F p.1 p.2)
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind] at h
  simp only [PMF.bind_map, Function.comp_def] at h
  exact h

/-- **Resampling a coordinate.** Replacing the coordinate `i` of a uniform function by a fresh
uniform value gives a uniform function. -/
private theorem uniform_bind_update {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (i : ι) (G : (ι → α) → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun u =>
      (PMF.uniformOfFintype α).bind fun x => G (Function.update u i x)) =
      (PMF.uniformOfFintype (ι → α)).bind G := by
  rw [uniform_bind_reveal_update i fun _ u => G u, PMF.bind_const]

/-- Revealing and resampling a coordinate, when the revealed value is used by a sampler `S`
before the new function is. -/
private theorem uniform_bind_reveal_bind {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (i : ι) (S : α → PMF γ) (F : γ → (ι → α) → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun u =>
      (PMF.uniformOfFintype α).bind fun x => (S (u i)).bind fun p =>
        F p (Function.update u i x)) =
      (PMF.uniformOfFintype α).bind fun y => (S y).bind fun p =>
        (PMF.uniformOfFintype (ι → α)).bind fun u => F p u := by
  rw [uniform_bind_reveal_update i fun y u => (S y).bind fun p => F p u]
  exact congrArg _ (funext fun y => PMF.bind_comm _ _ _)

/-- Revealing and resampling two distinct coordinates, one after the other. -/
private theorem uniform_bind_reveal_bind_pair {ι α β γ γ' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {i j : ι} (hij : i ≠ j) (S : α → PMF γ) (S' : α → PMF γ')
    (F : γ → γ' → (ι → α) → PMF β) :
    ((PMF.uniformOfFintype (ι → α)).bind fun u =>
      (PMF.uniformOfFintype α).bind fun x => (S (u i)).bind fun p =>
        (PMF.uniformOfFintype α).bind fun x' => (S' (u j)).bind fun p' =>
          F p p' (Function.update (Function.update u i x) j x')) =
      (PMF.uniformOfFintype α).bind fun y => (S y).bind fun p =>
        (PMF.uniformOfFintype α).bind fun y' => (S' y').bind fun p' =>
          (PMF.uniformOfFintype (ι → α)).bind fun u => F p p' u := by
  symm
  -- Resample the coordinate `j`, then the coordinate `i`; the second leaves the first alone.
  conv_lhs =>
    enter [2, y, 2, p]
    rw [← uniform_bind_reveal_bind j]
  conv_lhs =>
    enter [2, y]
    rw [PMF.bind_comm]
  rw [← uniform_bind_reveal_update i]
  simp only [Function.update_of_ne hij.symm]

/-! ### The ideal game with nullifiers drawn ahead of time -/

section Mask

variable {V : VoleActTypes} [Inhabited V.Nf]

/-- The nullifier that a Client in state `c` keeps in store: `x`, or a fixed value when the
Client holds nothing. -/
def maskNf {w : ℕ} (c : IdealClient w (voleActTypes V)) (x : V.Nf) : V.Nf :=
  match c with
  | .idle => default
  | _ => x

private theorem maskNf_idle {w : ℕ} (x : V.Nf) :
    maskNf (IdealClient.idle : IdealClient w (voleActTypes V)) x = default := rfl

private theorem maskNf_issuing {w : ℕ} (pk : V.SPK) (ctx : V.Ctx) (c : Balance w) (req : V.Com)
    (x : V.Nf) :
    maskNf (IdealClient.issuing pk ctx c req : IdealClient w (voleActTypes V)) x = x := rfl

private theorem maskNf_live {w : ℕ} (pk : V.SPK) (ctx : V.Ctx) (bal : Balance w) (x : V.Nf) :
    maskNf (IdealClient.live pk ctx bal : IdealClient w (voleActTypes V)) x = x := rfl

private theorem maskNf_presenting {w : ℕ} (pk : V.SPK) (ctx : V.Ctx) (bal : ℕ) (pres : VPres V)
    (x : V.Nf) :
    maskNf (IdealClient.presenting pk ctx bal pres : IdealClient w (voleActTypes V)) x = x := rfl

private theorem maskNf_paired {w : ℕ} (pk : V.SPK) (ctx : V.Ctx) (bal : ℕ) (x : V.Nf) :
    maskNf (IdealClient.paired pk ctx bal : IdealClient w (voleActTypes V)) x = x := rfl

/-- The store of nullifiers `u`, with a fixed value at every Client that holds nothing. -/
def maskStore {w k : ℕ} (clients : Fin k → IdealClient w (voleActTypes V))
    (u : Fin k → V.Nf) : Fin k → V.Nf :=
  fun l => maskNf (clients l) (u l)

/-- The state of the ideal game with nullifiers drawn ahead of time: the state of the ideal
game, and for each Client the nullifier that its next presentation will reveal. -/
abbrev EagerState (w : ℕ) (V : VoleActTypes) (k : ℕ) : Type :=
  IdealState w (voleActTypes V) k × (Fin k → V.Nf)

/-- The states of the game with nullifiers drawn ahead of time that a state of the ideal game
stands for: the store is uniformly random, with a fixed value at every Client that holds
nothing. -/
noncomputable def fillStore [Fintype V.Nf] {w k : ℕ}
    (t : IdealState w (voleActTypes V) k) : PMF (EagerState w V k) :=
  (PMF.uniformOfFintype (Fin k → V.Nf)).map fun u => (t, maskStore t.clients u)

/-- Evaluating the masked store reads and masks the entry of that Client. -/
private theorem maskStore_apply {w k : ℕ} (cl : Fin k → IdealClient w (voleActTypes V))
    (u : Fin k → V.Nf) (l : Fin k) : maskStore cl u l = maskNf (cl l) (u l) := rfl

/-- Moving a Client to the state `c` and giving it the nullifier `x` sets its entry in the
store. -/
private theorem maskStore_update {w k : ℕ} (cl : Fin k → IdealClient w (voleActTypes V))
    (u : Fin k → V.Nf) (i : Fin k) (c : IdealClient w (voleActTypes V)) (x : V.Nf) :
    maskStore (Function.update cl i c) (Function.update u i x) =
      Function.update (maskStore cl u) i (maskNf c x) := by
  funext l
  by_cases h : l = i
  · subst h
    simp [maskStore]
  · simp [maskStore, h]

/-- Moving a Client to the state `c` keeps its entry in the store, or resets it. -/
private theorem maskStore_update_left {w k : ℕ} (cl : Fin k → IdealClient w (voleActTypes V))
    (u : Fin k → V.Nf) (i : Fin k) (c : IdealClient w (voleActTypes V)) :
    maskStore (Function.update cl i c) u =
      Function.update (maskStore cl u) i (maskNf c (u i)) := by
  rw [← maskStore_update, Function.update_eq_self]

/-- A Client that keeps its state keeps its entry in the store. -/
private theorem update_maskStore_self {w k : ℕ} (cl : Fin k → IdealClient w (voleActTypes V))
    (u : Fin k → V.Nf) (i : Fin k) (h : maskNf (cl i) (u i) = u i) :
    Function.update (maskStore cl u) i (u i) = maskStore cl u := by
  rw [← h, ← maskStore_apply, Function.update_eq_self]

end Mask

section Eager

variable {V : VoleActTypes} [Inhabited V.Ctx] [Inhabited V.Nf]

/-- A simulated presentation that reveals the nullifier `nf`: a commitment to the fixed message
and a simulated proof. The simulator of `voleAct` draws `nf` and then runs this. -/
noncomputable def simPresentWith {w : ℕ} (P : VoleActPrims w V) (pp : V.CK × V.CRS)
    (td : V.Trap) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) (nf : V.Nf) :
    ProbComp (VPres V) :=
  P.com.openGen >>= fun o =>
    P.nizk.simProve pp.2 td ⟨pp.1, pk, ctx, chal, nf, s, P.com.com pp.1 (dummyMsg w V) o⟩ >>=
      fun π => pure (nf, s, P.com.com pp.1 (dummyMsg w V) o, π)

variable [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The simulated issuance request of `voleAct` commits to `dummyMsg`. -/
private theorem voleAct_simIssueReq (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) (td : V.Trap) (pk : V.SPK) (ctx : V.Ctx) (c : Balance w) :
    (voleAct w b P).simIssueReq pp td pk ctx c =
      P.com.openGen >>= fun o => pure (P.com.com pp.1 (dummyMsg w V) o) := rfl

/-- The simulated presentation of `voleAct` draws a uniform nullifier and runs
`simPresentWith`. -/
private theorem voleAct_simPresent (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) (td : V.Trap) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) :
    (voleAct w b P).simPresent pp td pk ctx chal s =
      ProbComp.uniform V.Nf >>= fun nf => simPresentWith P pp td pk ctx chal s nf := rfl

variable [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-- The Clients' side of the protocol with the simulator of `voleAct`, except that the nullifier
of a presentation is drawn ahead of time: when the Credential is requested, or when the
presentation that it replaces is made. It is kept in a store until it is revealed.

A Client that is left without a Credential has its entry in the store reset, so that the store
holds nothing about it. -/
noncomputable def eagerOracle {k : ℕ} (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (pp : V.CK × V.CRS) (td : V.Trap) :
    (q : PrivQuery w (voleActTypes V) k) → StateT (EagerState w V k) ProbComp q.Reply
  | .issue i pk ctx c => fun st =>
    match st.1.clients i with
    | .idle =>
      ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
        pure (some (P.com.com pp.1 (dummyMsg w V) o),
          (⟨Function.update st.1.clients i (.issuing pk ctx c (P.com.com pp.1 (dummyMsg w V) o)),
            st.1.pair⟩, Function.update st.2 i nf))
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.1.clients i with
    | .issuing pk ctx c req =>
      if (voleAct w b P).validIssue pp pk ctx c req resp then
        pure (true, (⟨Function.update st.1.clients i (.live pk ctx c), st.1.pair⟩, st.2))
      else
        pure (false,
          (⟨Function.update st.1.clients i .idle, st.1.pair⟩, Function.update st.2 i default))
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.1.clients i with
    | .live pk ctx bal =>
      if s ≤ bal.val then
        ProbComp.uniform V.Nf >>= fun nf' =>
          simPresentWith P pp td pk ctx chal s (st.2 i) >>= fun pres =>
            pure (some pres,
              (⟨Function.update st.1.clients i (.presenting pk ctx (bal.val - s) pres),
                st.1.pair⟩, Function.update st.2 i nf'))
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.1.clients i with
    | .presenting pk ctx bal pres =>
      let cl := idealFinalize (voleAct w b P) pp pk ctx bal pres u
      pure (cl.isLive,
        (⟨Function.update st.1.clients i cl, st.1.pair⟩,
          Function.update st.2 i (maskNf cl (st.2 i))))
    | _ => pure (false, st)
  | .presentPair i j chal s => fun st =>
    match st.1.pair, st.1.clients i, st.1.clients j with
    | none, .live pk ctx bal, .live pk' ctx' bal' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val then
        ProbComp.uniform V.Nf >>= fun x =>
          simPresentWith P pp td pk ctx chal s (st.2 i) >>= fun pres =>
            ProbComp.uniform V.Nf >>= fun x' =>
              simPresentWith P pp td pk ctx chal s (st.2 j) >>= fun pres' =>
                if rule = .retire then
                  pure (some (pres, pres'),
                    (⟨Function.update (Function.update st.1.clients i .idle) j .idle, st.1.pair⟩,
                      Function.update (Function.update st.2 i default) j default))
                else
                  pure (some (pres, pres'),
                    (⟨Function.update
                        (Function.update st.1.clients i (.paired pk ctx (bal.val - s))) j
                        (.paired pk ctx (bal'.val - s)), some (i, j, pres, pres')⟩,
                      Function.update (Function.update st.2 i x) j x'))
      else pure (none, st)
    | _, _, _ => pure (none, st)
  | .updatePair u₁ u₂ => fun st =>
    match st.1.pair with
    | some (a, c, pres, pres') =>
      match st.1.clients a, st.1.clients c with
      | .paired pk ctx bal, .paired pk' ctx' bal' =>
        let ca := idealFinalize (voleAct w b P) pp pk ctx bal pres u₁
        let cb := idealFinalize (voleAct w b P) pp pk' ctx' bal' pres' u₂
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            (⟨Function.update (Function.update st.1.clients a ca) c cb, none⟩,
              Function.update (Function.update st.2 a (maskNf ca (st.2 a))) c
                (maskNf cb (st.2 c))))
        else if ca.isLive && cb.isLive && sameRefund (voleAct w b P).toActScheme u₁ u₂ then
          pure (true,
            (⟨Function.update (Function.update st.1.clients a ca) c cb, none⟩,
              Function.update (Function.update st.2 a (maskNf ca (st.2 a))) c
                (maskNf cb (st.2 c))))
        else
          pure (false,
            (⟨Function.update (Function.update st.1.clients a .idle) c .idle, none⟩,
              Function.update (Function.update st.2 a default) c default))
      | _, _ => pure (false, ({ st.1 with pair := none }, st.2))
    | none => pure (false, st)

/-- The ideal game with nullifiers drawn ahead of time. -/
noncomputable def eagerGame (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    (k : ℕ) (pp : V.CK × V.CRS) (td : V.Trap) :
    OracleGame (PrivQuery.Reply (w := w) (T := voleActTypes V) (k := k)) (EagerState w V k) Unit
      Bool where
  init := pure ((), (⟨fun _ => .idle, none⟩, fun _ => default))
  oracle := eagerOracle w b P rule pp td
  finish b _ := b

/-! ### Drawing nullifiers when they are revealed -/

/-- Every oracle procedure of `eagerGame` commutes with filling the nullifier store uniformly. -/
private theorem fillStore_bind_eagerOracle {k : ℕ} (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (pp : V.CK × V.CRS) (td : V.Trap) (q : PrivQuery w (voleActTypes V) k)
    (t : IdealState w (voleActTypes V) k) :
    ((fillStore t).bind fun s => ProbComp.eval (eagerOracle w b P rule pp td q s)) =
      (ProbComp.eval (privIdealOracle (voleAct w b P) rule pp td q t)).bind fun z =>
        (fillStore z.2).map fun s => (z.1, s) := by
  cases q with
  | issue i pk ctx c =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases h : t.clients i with _ | ⟨pk', ctx', c', req⟩ | ⟨pk', ctx', bal⟩ |
      ⟨pk', ctx', bal, pres⟩ | ⟨pk', ctx', bal⟩
    · simp only [voleAct_simIssueReq, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
      conv_rhs => rw [PMF.bind_comm, ← uniform_bind_update i]
      simp only [maskStore_update, maskNf_issuing]
    all_goals simp only [ProbComp.eval_pure, PMF.pure_bind]
  | issueDone i resp =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases h : t.clients i with _ | ⟨pk', ctx', c', req⟩ | ⟨pk', ctx', bal⟩ |
      ⟨pk', ctx', bal, pres⟩ | ⟨pk', ctx', bal⟩
    case issuing =>
      by_cases hv : (voleAct w b P).validIssue pp pk' ctx' c' req resp = true
      · simp only [ite_eq_left hv, ProbComp.eval_pure, PMF.pure_bind]
        refine congrArg _ (funext fun u => ?_)
        rw [maskStore_update_left, maskNf_live,
          update_maskStore_self _ _ _ (by rw [h, maskNf_issuing])]
      · simp only [ite_eq_right hv, ProbComp.eval_pure, PMF.pure_bind, maskStore_update_left,
          maskNf_idle]
    all_goals simp only [ProbComp.eval_pure, PMF.pure_bind]
  | present i chal s =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases h : t.clients i with _ | ⟨pk', ctx', c', req⟩ | ⟨pk', ctx', bal⟩ |
      ⟨pk', ctx', bal, pres⟩ | ⟨pk', ctx', bal⟩
    case live =>
      by_cases hs : s ≤ bal.val
      · simp only [ite_eq_left hs, voleAct_simPresent, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
        conv_rhs => rw [← uniform_bind_reveal_bind i]
        simp only [maskStore_update, maskStore_apply, h, maskNf_live, maskNf_presenting]
      · simp only [ite_eq_right hs, ProbComp.eval_pure, PMF.pure_bind]
    all_goals simp only [ProbComp.eval_pure, PMF.pure_bind]
  | update i u =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases h : t.clients i with _ | ⟨pk', ctx', c', req⟩ | ⟨pk', ctx', bal⟩ |
      ⟨pk', ctx', bal, pres⟩ | ⟨pk', ctx', bal⟩
    case presenting =>
      simp only [ProbComp.eval_pure, PMF.pure_bind, maskStore_update_left, maskStore_apply, h,
        maskNf_presenting]
    all_goals simp only [ProbComp.eval_pure, PMF.pure_bind]
  | presentPair i j chal s =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases hp : t.pair with _ | pr <;>
    rcases hi : t.clients i with _ | ⟨pk, ctx, c, req⟩ | ⟨pk, ctx, bal⟩ |
      ⟨pk, ctx, bal, pres⟩ | ⟨pk, ctx, bal⟩ <;>
    rcases hj : t.clients j with _ | ⟨pk', ctx', c', req'⟩ | ⟨pk', ctx', bal'⟩ |
      ⟨pk', ctx', bal', pres'⟩ | ⟨pk', ctx', bal'⟩ <;>
    try (simp only [ProbComp.eval_pure, PMF.pure_bind]; done)
    by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val
    · simp only [ite_eq_left hg, voleAct_simPresent, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_bind]
      by_cases hr : rule = .retire
      · simp only [ite_eq_left hr, ProbComp.eval_pure, PMF.pure_bind]
        conv_rhs => rw [← uniform_bind_reveal_bind_pair hg.1]
        simp only [maskStore_update, maskStore_apply, hi, hj, maskNf_live, maskNf_idle]
      · simp only [ite_eq_right hr, ProbComp.eval_pure, PMF.pure_bind]
        conv_rhs => rw [← uniform_bind_reveal_bind_pair hg.1]
        simp only [maskStore_update, maskStore_apply, hi, hj, maskNf_live, maskNf_paired]
    · simp only [ite_eq_right hg, ProbComp.eval_pure, PMF.pure_bind]
  | updatePair u₁ u₂ =>
    simp only [fillStore, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
      eagerOracle, privIdealOracle]
    rcases hp : t.pair with _ | ⟨a, d, p, p'⟩
    · simp only [ProbComp.eval_pure, PMF.pure_bind]
    rcases ha : t.clients a with _ | ⟨pk, ctx, c, req⟩ | ⟨pk, ctx, bal⟩ |
      ⟨pk, ctx, bal, pres⟩ | ⟨pk, ctx, bal⟩ <;>
    rcases hd : t.clients d with _ | ⟨pk', ctx', c', req'⟩ | ⟨pk', ctx', bal'⟩ |
      ⟨pk', ctx', bal', pres'⟩ | ⟨pk', ctx', bal'⟩ <;>
    try (simp only [ha, hd, ProbComp.eval_pure, PMF.pure_bind]; done)
    simp only [ha, hd]
    by_cases hr : rule = .individual
    · simp only [ite_eq_left hr, ProbComp.eval_pure, PMF.pure_bind, maskStore_update_left,
        maskStore_apply, ha, hd, maskNf_paired]
    · by_cases hacc : ((idealFinalize (voleAct w b P) pp pk ctx bal p u₁).isLive &&
          (idealFinalize (voleAct w b P) pp pk' ctx' bal' p' u₂).isLive &&
          sameRefund (voleAct w b P).toActScheme u₁ u₂) = true
      · simp only [ite_eq_right hr, ite_eq_left hacc, ProbComp.eval_pure, PMF.pure_bind,
          maskStore_update_left, maskStore_apply, ha, hd, maskNf_paired]
      · simp only [ite_eq_right hr, ite_eq_right hacc, ProbComp.eval_pure, PMF.pure_bind,
          maskStore_update_left, maskNf_idle]

/-- **Deferred sampling of nullifiers.** Drawing each Client's next nullifier ahead of time gives
the same outcome distribution as drawing it when it is revealed in the ideal game. -/
theorem eval_eagerGame_eq_privIdealGame (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) (pp : V.CK × V.CRS) (td : V.Trap)
    (A : Unit → ProbOracleComp (PrivQuery.Reply (w := w) (T := voleActTypes V) (k := k)) Bool) :
    ProbComp.eval ((eagerGame w b P rule k pp td).run A) =
      ProbComp.eval ((privIdealGame (voleAct w b P) rule k pp td).run A) := by
  refine OracleGame.eval_run_eq_of_kernel (eagerGame w b P rule k pp td)
    (privIdealGame (voleAct w b P) rule k pp td) fillStore ?_
    (fun q t => fillStore_bind_eagerOracle w b P rule pp td q t) (fun _ _ _ _ => rfl) A
  have hmask (u : Fin k → V.Nf) :
      maskStore (fun _ : Fin k => (IdealClient.idle : IdealClient w (voleActTypes V))) u =
        fun _ => default := rfl
  simp only [eagerGame, privIdealGame, ProbComp.eval_pure, PMF.pure_bind, fillStore, PMF.map_comp,
    Function.comp_def, hmask]
  exact (PMF.map_const _ _).symm

end Eager

/-! ### Game 2 is the eager ideal game -/

section Projection

variable {V : VoleActTypes}

/-- The balance of a stored VOLE-ACT Credential, as computed by `voleAct`. -/
private def credBalance (w : ℕ) (cred : VCred V) : Balance w :=
  if h : cred.t + cred.x < 2 ^ w then ⟨cred.t + cred.x, h⟩ else ⟨0, Nat.two_pow_pos w⟩

/-- The ideal state of a Client of game 2: its key, context, balance, and pending wire message,
with its signature, salt, commitment and nullifier dropped. -/
private def toIdealClient {w : ℕ} :
    RealClient w (voleActTypes V) → IdealClient w (voleActTypes V)
  | .idle => .idle
  | .issuing pk ctx c ist => .issuing pk ctx c ist.com
  | .live pk ctx cred => .live pk ctx (credBalance w cred)
  | .presenting pk ctx ps => .presenting pk ctx ps.t' ps.pres
  | .paired pk ctx ps => .paired pk ctx ps.t'

/-- The nullifier a Client of game 2 holds for its next presentation, or `default` when idle. -/
private def clientNf [Inhabited V.Nf] {w : ℕ} : RealClient w (voleActTypes V) → V.Nf
  | .idle => default
  | .issuing _ _ _ ist => ist.nf
  | .live _ _ cred => cred.nf
  | .presenting _ _ ps => ps.nf'
  | .paired _ _ ps => ps.nf'

/-- The pending pair of the ideal game, read off the two paired Clients' stored presentations. -/
private def toIdealPair {w k : ℕ} (cl : Fin k → RealClient w (voleActTypes V))
    (pr : Option (Fin k × Fin k)) : Option (Fin k × Fin k × VPres V × VPres V) :=
  match pr with
  | none => none
  | some (a, c) =>
    match cl a, cl c with
    | .paired _ _ ps, .paired _ _ ps' => some (a, c, ps.pres, ps'.pres)
    | _, _ => none

/-- The state of `eagerGame` that a state of game 2 represents. -/
private def toEagerState [Inhabited V.Nf] {w k : ℕ} (st : RealState w (voleActTypes V) k) :
    EagerState w V k :=
  (⟨toIdealClient ∘ st.clients, toIdealPair st.clients st.pair⟩, clientNf ∘ st.clients)

private theorem isLive_toIdealClient {w : ℕ} (c : RealClient w (voleActTypes V)) :
    (toIdealClient c).isLive = c.isLive := by
  cases c <;> rfl

private theorem toIdealClient_eq_live {w : ℕ} {c : RealClient w (voleActTypes V)} {pk : V.SPK}
    {ctx : V.Ctx} {bal : Balance w} (h : toIdealClient c = .live pk ctx bal) :
    ∃ cred, c = .live pk ctx cred := by
  cases c with
  | live pk' ctx' cred =>
    simp only [toIdealClient, IdealClient.live.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨cred, rfl⟩
  | _ => cases h

private theorem val_credBalance {w : ℕ} {cred : VCred V} (h : cred.t + cred.x < 2 ^ w) :
    (credBalance w cred).val = cred.t + cred.x := by
  simp only [credBalance, dite_eq_left h]

/-- A Client of game 2 is consistent with its ideal projection: a live Credential carries a valid
signature, respects `is_init`, and has its balance in range; a waiting Client stores the
presentation whose new commitment is `ps.com'`. -/
def ClientDummyOk [Inhabited V.Ctx] (w : ℕ) (b : Binding) (P : VoleActPrims w V) :
    RealClient w (voleActTypes V) → Prop
  | .idle => True
  | .issuing _ _ _ _ => True
  | .live pk ctx cred =>
    ∃ hx : cred.x < 2 ^ w,
      P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx ⟨cred.x, hx⟩) cred.sig = true ∧
        (cred.isInit = true → cred.t = 0) ∧ cred.t + cred.x < 2 ^ w
  | .presenting _ _ ps => ps.com' = ps.pres.2.2.1
  | .paired _ _ ps => ps.com' = ps.pres.2.2.1

/-- The invariant of game 2: every Client satisfies `ClientDummyOk`, and a pending pair names two
Clients that both await the update of a pair. -/
structure DummyOk [Inhabited V.Ctx] {k : ℕ} (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (st : RealState w (voleActTypes V) k) : Prop where
  /-- Every Client's stored state matches its ideal projection. -/
  clients : ∀ i, ClientDummyOk w b P (st.clients i)
  /-- Both Clients of a pending pair are in the `paired` state. -/
  paired : ∀ a c, st.pair = some (a, c) →
    (∃ pk ctx ps, st.clients a = .paired pk ctx ps) ∧
      (∃ pk ctx ps, st.clients c = .paired pk ctx ps)

private theorem clients_update [Inhabited V.Ctx] {w k : ℕ} {b : Binding} {P : VoleActPrims w V}
    {cl : Fin k → RealClient w (voleActTypes V)} (hcl : ∀ j, ClientDummyOk w b P (cl j))
    (i : Fin k) {v : RealClient w (voleActTypes V)} (hv : ClientDummyOk w b P v) :
    ∀ j, ClientDummyOk w b P (Function.update cl i v j) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hj] using hcl j

private theorem DummyOk.update [Inhabited V.Ctx] {w k : ℕ} {b : Binding} {P : VoleActPrims w V}
    {st : RealState w (voleActTypes V) k} (hst : DummyOk w b P st) (i : Fin k)
    {v : RealClient w (voleActTypes V)} (hv : ClientDummyOk w b P v)
    (hi : ∀ pk ctx ps, st.clients i ≠ .paired pk ctx ps) :
    DummyOk w b P { st with clients := Function.update st.clients i v } where
  clients := clients_update hst.clients i hv
  paired a c hp := by
    obtain ⟨⟨pka, ctxa, psa, ha⟩, ⟨pkc, ctxc, psc, hc⟩⟩ := hst.paired a c hp
    have hai : a ≠ i := fun h => hi pka ctxa psa (h ▸ ha)
    have hci : c ≠ i := fun h => hi pkc ctxc psc (h ▸ hc)
    exact ⟨⟨pka, ctxa, psa, (Function.update_of_ne hai _ _).trans ha⟩,
      ⟨pkc, ctxc, psc, (Function.update_of_ne hci _ _).trans hc⟩⟩

private theorem DummyOk.toIdealPair_update [Inhabited V.Ctx] {w k : ℕ} {b : Binding}
    {P : VoleActPrims w V} {st : RealState w (voleActTypes V) k} (hst : DummyOk w b P st)
    (i : Fin k) (v : RealClient w (voleActTypes V))
    (hi : ∀ pk ctx ps, st.clients i ≠ .paired pk ctx ps) :
    toIdealPair (Function.update st.clients i v) st.pair = toIdealPair st.clients st.pair := by
  cases hp : st.pair with
  | none => rfl
  | some ac =>
    obtain ⟨a, c⟩ := ac
    obtain ⟨⟨pka, ctxa, psa, ha⟩, ⟨pkc, ctxc, psc, hc⟩⟩ := hst.paired a c hp
    have hai : a ≠ i := fun h => hi pka ctxa psa (h ▸ ha)
    have hci : c ≠ i := fun h => hi pkc ctxc psc (h ▸ hc)
    simp only [toIdealPair, Function.update_of_ne hai, Function.update_of_ne hci]

private theorem DummyOk.pair_eq_none [Inhabited V.Ctx] {w k : ℕ} {b : Binding}
    {P : VoleActPrims w V} {st : RealState w (voleActTypes V) k} (hst : DummyOk w b P st)
    (h : toIdealPair st.clients st.pair = none) : st.pair = none := by
  cases hp : st.pair with
  | none => rfl
  | some ac =>
    obtain ⟨a, c⟩ := ac
    obtain ⟨⟨_, _, _, ha⟩, ⟨_, _, _, hc⟩⟩ := hst.paired a c hp
    simp only [hp, toIdealPair, ha, hc, reduceCtorEq] at h

private theorem update_clientNf_self [Inhabited V.Nf] {w k : ℕ}
    (cl : Fin k → RealClient w (voleActTypes V)) (i : Fin k) (x : V.Nf)
    (h : clientNf (cl i) = x) :
    Function.update (clientNf ∘ cl) i x = clientNf ∘ cl := by
  rw [← h]
  exact Function.update_eq_self i (clientNf ∘ cl)

end Projection

section DummyToEager

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn]

private theorem balance_hybrid_dummy (w : ℕ) (b : Binding) (P : VoleActPrims w V) (td : V.Trap)
    (cred : VCred V) :
    (hybridScheme w b P td true true).balance cred = credBalance w cred := rfl

private theorem sameRefund_hybrid_dummy (w : ℕ) (b : Binding) (P : VoleActPrims w V) (td : V.Trap)
    (u₁ u₂ : Option (ℕ × V.Salt × V.Sg)) :
    sameRefund (hybridScheme w b P td true true) u₁ u₂ =
      sameRefund (voleAct w b P).toActScheme u₁ u₂ := rfl

/-- In game 2, a live Client satisfying `ClientDummyOk` always produces a presentation when its
balance covers `s`: it draws a fresh nullifier and runs `simPresentWith` on its stored one. -/
private theorem eval_present_dummy {w : ℕ} {b : Binding} {P : VoleActPrims w V} (td : V.Trap)
    (pp : V.CK × V.CRS) {pk : V.SPK} {ctx : V.Ctx} (chal : V.Chal) {cred : VCred V} {s : ℕ}
    (hcred : ClientDummyOk w b P (.live pk ctx cred)) (hs : s ≤ (credBalance w cred).val) :
    ProbComp.eval
        ((hybridScheme w b P td true true).present pp pk ctx chal cred s) =
      (ProbComp.eval (ProbComp.uniform V.Nf)).bind fun nf' =>
        (ProbComp.eval (simPresentWith P pp td pk ctx chal s cred.nf)).bind fun pres =>
          PMF.pure (some (⟨nf', cred.t + cred.x - s, default, pres.2.2.1, pres⟩, pres)) := by
  obtain ⟨hx, hsig, hinit, hlt⟩ := hcred
  rw [val_credBalance hlt] at hs
  have hok : (True ∨ credOpens w b P pp.1 ctx cred) ∧ credOk w b P pk ctx cred s :=
    ⟨Or.inl trivial, ⟨by omega, hx, by omega, hsig, hinit, hs, by omega⟩⟩
  simp only [hybridScheme, dite_eq_left hok, ite_true, simPresentWith, spendStmt,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- In game 2, every presentation that succeeds stores a `VPresState` whose commitment matches its
wire presentation. -/
private theorem dummyOk_present {w : ℕ} {b : Binding} {P : VoleActPrims w V} (td : V.Trap)
    (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ)
    {ps : VPresState V} {pres : VPres V}
    (h : some (ps, pres) ∈ (ProbComp.eval
      ((hybridScheme w b P td true true).present pp pk ctx chal cred s)).support) :
    ps.com' = ps.pres.2.2.1 := by
  simp only [hybridScheme] at h
  split at h
  · supp_cases h
    rfl
  · supp_cases h

/-- Finalizing an update in game 2 projects to `idealFinalize`, updates the stored nullifier via
`maskNf`, and preserves `ClientDummyOk`. -/
private theorem realFinalize_dummy {w : ℕ} {b : Binding} {P : VoleActPrims w V} (td : V.Trap)
    (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx) {ps : VPresState V}
    (hps : ps.com' = ps.pres.2.2.1) (u : Option (ℕ × V.Salt × V.Sg)) :
    let rc := realFinalize (hybridScheme w b P td true true) pp pk ctx ps u
    let ic := idealFinalize (voleAct w b P) pp pk ctx ps.t' ps.pres u
    toIdealClient rc = ic ∧ clientNf rc = maskNf ic ps.nf' ∧ ClientDummyOk w b P rc := by
  cases u with
  | none => exact ⟨rfl, rfl, trivial⟩
  | some u =>
    dsimp only [realFinalize, idealFinalize, hybridScheme, voleAct]
    rw [hps]
    by_cases hlt : ps.t' + u.1 < 2 ^ w
    · have hu1 : u.1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
      by_cases hv : P.sig.verify pk
          (tagMsg b ps.pres.2.2.1 u.2.1 false ctx ⟨u.1, hu1⟩) u.2.2 = true
      · have hid : (if hu : u.1 < 2 ^ w then
            P.sig.verify pk (tagMsg b ps.pres.2.2.1 u.2.1 false ctx ⟨u.1, hu⟩) u.2.2
            else false) = true ∧ ps.t' + u.1 < 2 ^ w :=
          ⟨by rw [dite_eq_left hu1]; exact hv, hlt⟩
        simp only [dite_eq_left hlt, ite_eq_left hv, dite_eq_left hid, toIdealClient, credBalance,
          clientNf, maskNf_live, ClientDummyOk]
        exact ⟨trivial, trivial, hu1, hv, fun h => Bool.noConfusion h, hlt⟩
      · have hid : ¬((if hu : u.1 < 2 ^ w then
            P.sig.verify pk (tagMsg b ps.pres.2.2.1 u.2.1 false ctx ⟨u.1, hu⟩) u.2.2
            else false) = true ∧ ps.t' + u.1 < 2 ^ w) := by
          rintro ⟨h, -⟩
          rw [dite_eq_left hu1] at h
          exact hv h
        simp only [dite_eq_left hlt, ite_eq_right hv, dite_eq_right hid, toIdealClient, clientNf,
          maskNf_idle, ClientDummyOk, and_self]
    · have hid : ¬((if hu : u.1 < 2 ^ w then
          P.sig.verify pk (tagMsg b ps.pres.2.2.1 u.2.1 false ctx ⟨u.1, hu⟩) u.2.2
          else false) = true ∧ ps.t' + u.1 < 2 ^ w) := fun h => hlt h.2
      simp only [dite_eq_right hlt, dite_eq_right hid, toIdealClient, clientNf, maskNf_idle,
        ClientDummyOk, and_self]

variable [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-- `presentPair` in game 2 commutes with `toEagerState` under `DummyOk`. -/
private theorem map_toEagerState_presentPair {w k : ℕ} {b : Binding} {P : VoleActPrims w V}
    (td : V.Trap) (rule : PairRule) (pp : V.CK × V.CRS) (i j : Fin k) (chal : V.Chal) (s : ℕ)
    (st : RealState w (voleActTypes V) k) (hst : DummyOk w b P st) :
    (ProbComp.eval
        (privRealOracle (hybridScheme w b P td true true) rule pp
          (.presentPair i j chal s) st)).map (Prod.map id toEagerState) =
      ProbComp.eval (eagerOracle w b P rule pp td (.presentPair i j chal s) (toEagerState st)) := by
  have hi := hst.clients i
  have hj := hst.clients j
  simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
  split
  next pk ctx cred pk' ctx' cred' hp hci hcj =>
    rw [hci] at hi
    rw [hcj] at hj
    simp only [hp, hci, hcj, toIdealPair, toIdealClient, balance_hybrid_dummy]
    by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧
        s ≤ (credBalance w cred).val ∧ s ≤ (credBalance w cred').val
    · obtain ⟨hij, rfl, rfl, hb, hb'⟩ := hg
      rw [ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩, ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩]
      simp only [ProbComp.eval_bind, PMF.map_bind]
      rw [eval_present_dummy td pp chal hi hb, eval_present_dummy td pp chal hj hb']
      simp only [PMF.bind_bind, PMF.pure_bind, clientNf]
      refine congrArg _ (funext fun x => congrArg _ (funext fun pres =>
        congrArg _ (funext fun x' => congrArg _ (funext fun pres' => ?_))))
      by_cases hr : rule = .retire
      · simp only [ite_eq_left hr, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState,
          toIdealPair, Function.comp_update, toIdealClient, clientNf]
      · simp only [ite_eq_right hr, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState,
          toIdealPair, Function.comp_update, toIdealClient, clientNf, Function.update_of_ne hij,
          Function.update_self, val_credBalance hi.2.2.2, val_credBalance hj.2.2.2]
    · rw [ite_eq_right hg, ite_eq_right hg]
      simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState, hp, toIdealPair]
  next hneg =>
    split
    next pk ctx bal pk' ctx' bal' hp hci hcj =>
      obtain ⟨c, hc⟩ := toIdealClient_eq_live hci
      obtain ⟨c', hc'⟩ := toIdealClient_eq_live hcj
      exact (hneg _ _ _ _ _ _ (hst.pair_eq_none hp) hc hc').elim
    next => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]

/-- From a state satisfying `DummyOk`, every oracle procedure of game 2 commutes with
`toEagerState`. -/
private theorem map_toEagerState_privRealOracle {w k : ℕ} {b : Binding} {P : VoleActPrims w V}
    (td : V.Trap) (rule : PairRule) (pp : V.CK × V.CRS) (q : PrivQuery w (voleActTypes V) k)
    (st : RealState w (voleActTypes V) k) (hst : DummyOk w b P st) :
    (ProbComp.eval
        (privRealOracle (hybridScheme w b P td true true) rule pp q st)).map
          (Prod.map id toEagerState) =
      ProbComp.eval (eagerOracle w b P rule pp td q (toEagerState st)) := by
  cases q with
  | issue i pk ctx c =>
    simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
    cases hcl : st.clients i with
    | idle =>
      have hpr := fun v => hst.toIdealPair_update i v (by simp [hcl])
      simp only [toIdealClient, hybridScheme, ite_true, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, Prod.map, id, toEagerState,
        Function.comp_update, clientNf, hpr]
    | _ => simp only [toIdealClient, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]
  | issueDone i resp =>
    simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
    cases hcl : st.clients i with
    | issuing pk ctx c ist =>
      have hpr := fun v => hst.toIdealPair_update i v (by simp [hcl])
      simp only [toIdealClient, hybridScheme, voleAct]
      by_cases hv : P.sig.verify pk (tagMsg b ist.com resp.1 true ctx c) resp.2 = true
      · have hbal : (if h : 0 + c.val < 2 ^ w then (⟨0 + c.val, h⟩ : Balance w)
            else ⟨0, Nat.two_pow_pos w⟩) = c := by
          have hlt : 0 + c.val < 2 ^ w := by simpa only [Nat.zero_add] using c.isLt
          rw [dite_eq_left hlt]
          exact Fin.ext (Nat.zero_add _)
        simp only [ite_eq_left hv, hbal, ite_true, ProbComp.eval_pure, PMF.pure_map, Prod.map, id,
          toEagerState, Function.comp_update, toIdealClient, credBalance, clientNf, hpr,
          update_clientNf_self st.clients i ist.nf (by simp [hcl, clientNf])]
      · simp only [ite_eq_right hv, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState,
          Function.comp_update, toIdealClient, clientNf, hpr]
    | _ => simp only [toIdealClient, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]
  | present i chal s =>
    have hi := hst.clients i
    simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
    cases hcl : st.clients i with
    | live pk ctx cred =>
      rw [hcl] at hi
      have hpr := fun v => hst.toIdealPair_update i v (by simp [hcl])
      simp only [toIdealClient, balance_hybrid_dummy]
      by_cases hs : s ≤ (credBalance w cred).val
      · simp only [hs, ite_true, ProbComp.eval_bind, PMF.map_bind]
        rw [eval_present_dummy td pp chal hi hs]
        simp only [PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_map, Prod.map, id,
          toEagerState, Function.comp_update, toIdealClient, clientNf, hpr,
          val_credBalance hi.2.2.2]
      · simp only [hs, ite_false, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]
    | _ => simp only [toIdealClient, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]
  | update i u =>
    have hi := hst.clients i
    simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
    cases hcl : st.clients i with
    | presenting pk ctx ps =>
      rw [hcl] at hi
      have hpr := fun v => hst.toIdealPair_update i v (by simp [hcl])
      obtain ⟨hic, hnf, -⟩ := realFinalize_dummy (w := w) (b := b) (P := P) td pp pk ctx hi u
      have hlive : (realFinalize (hybridScheme w b P td true true) pp pk ctx ps u).isLive =
          (idealFinalize (voleAct w b P) pp pk ctx ps.t' ps.pres u).isLive := by
        rw [← isLive_toIdealClient, hic]
      simp only [toIdealClient]
      simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState,
        Function.comp_update, hpr, hic, hnf, hlive]
      rfl
    | _ => simp only [toIdealClient, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState]
  | presentPair i j chal s =>
    exact map_toEagerState_presentPair td rule pp i j chal s st hst
  | updatePair u₁ u₂ =>
    simp only [privRealOracle, eagerOracle, toEagerState, Function.comp_apply]
    cases hp : st.pair with
    | none =>
      simp only [toIdealPair, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState, hp]
    | some ac =>
      obtain ⟨a, c⟩ := ac
      obtain ⟨⟨pk, ctx, ps, ha⟩, ⟨pk', ctx', ps', hc⟩⟩ := hst.paired a c hp
      have hpsa : ps.com' = ps.pres.2.2.1 := by simpa only [ha, ClientDummyOk] using hst.clients a
      have hpsc : ps'.com' = ps'.pres.2.2.1 := by
        simpa only [hc, ClientDummyOk] using hst.clients c
      obtain ⟨hica, hnfa, -⟩ :=
        realFinalize_dummy (w := w) (b := b) (P := P) td pp pk ctx hpsa u₁
      obtain ⟨hicc, hnfc, -⟩ :=
        realFinalize_dummy (w := w) (b := b) (P := P) td pp pk' ctx' hpsc u₂
      have hlivea : (realFinalize (hybridScheme w b P td true true) pp pk ctx ps u₁).isLive =
          (idealFinalize (voleAct w b P) pp pk ctx ps.t' ps.pres u₁).isLive := by
        rw [← isLive_toIdealClient, hica]
      have hlivec :
          (realFinalize (hybridScheme w b P td true true) pp pk' ctx' ps' u₂).isLive =
          (idealFinalize (voleAct w b P) pp pk' ctx' ps'.t' ps'.pres u₂).isLive := by
        rw [← isLive_toIdealClient, hicc]
      simp only [toIdealPair, ha, hc, toIdealClient, sameRefund_hybrid_dummy, hlivea, hlivec]
      by_cases hr : rule = .individual
      · simp only [ite_eq_left hr, ProbComp.eval_pure, PMF.pure_map, Prod.map, id, toEagerState,
          toIdealPair, Function.comp_update, hica, hicc, hnfa, hnfc]
        rfl
      · by_cases hacc : ((idealFinalize (voleAct w b P) pp pk ctx ps.t' ps.pres u₁).isLive &&
            (idealFinalize (voleAct w b P) pp pk' ctx' ps'.t' ps'.pres u₂).isLive &&
            sameRefund (voleAct w b P).toActScheme u₁ u₂) = true
        · simp only [ite_eq_right hr, ite_eq_left hacc, ProbComp.eval_pure, PMF.pure_map, Prod.map,
            id, toEagerState, toIdealPair, Function.comp_update, hica, hicc, hnfa, hnfc]
          rfl
        · simp only [ite_eq_right hr, ite_eq_right hacc, ProbComp.eval_pure, PMF.pure_map, Prod.map,
            id, toEagerState, toIdealPair, Function.comp_update, toIdealClient, clientNf]

/-- Every oracle procedure of game 2 preserves `DummyOk`. -/
private theorem dummyOk_privRealOracle {w k : ℕ} {b : Binding} {P : VoleActPrims w V}
    (td : V.Trap) (rule : PairRule) (pp : V.CK × V.CRS) (q : PrivQuery w (voleActTypes V) k)
    (st : RealState w (voleActTypes V) k) (hst : DummyOk w b P st) :
    ∀ z ∈ (ProbComp.eval
        (privRealOracle (hybridScheme w b P td true true) rule pp q st)).support,
      DummyOk w b P z.2 := by
  intro z hz
  cases q with
  | issue i pk ctx c =>
    simp only [privRealOracle] at hz
    split at hz
    next hcl =>
      supp_cases hz with ⟨_, -, rfl⟩
      exact hst.update i trivial (by simp [hcl])
    next => supp_cases hz; exact hst
  | issueDone i resp =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx c ist hcl =>
      split at hz
      next cred hfin =>
        split at hz <;> supp_cases hz
        · simp only [hybridScheme, voleAct] at hfin
          split at hfin
          next hv =>
            cases hfin
            exact hst.update i
              ⟨c.isLt, hv, fun _ => rfl, by simpa only [Nat.zero_add] using c.isLt⟩
              (by simp [hcl])
          next => cases hfin
        · exact hst.update i trivial (by simp [hcl])
      next => supp_cases hz; exact hst.update i trivial (by simp [hcl])
    next => supp_cases hz; exact hst
  | present i chal s =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx cred hcl =>
      split at hz
      · supp_cases hz with ⟨o, ho, hz⟩
        rcases o with _ | ⟨ps, pres⟩ <;> supp_cases hz
        · exact hst.update i trivial (by simp [hcl])
        · exact hst.update i (dummyOk_present td pp pk ctx chal cred s ho) (by simp [hcl])
      · supp_cases hz; exact hst
    next => supp_cases hz; exact hst
  | update i u =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx ps hcl =>
      have hi : ps.com' = ps.pres.2.2.1 := by simpa only [hcl, ClientDummyOk] using hst.clients i
      supp_cases hz
      exact hst.update i (realFinalize_dummy td pp pk ctx hi u).2.2 (by simp [hcl])
    next => supp_cases hz; exact hst
  | presentPair i j chal s =>
    simp only [privRealOracle] at hz
    split at hz
    next pk ctx cred _ _ cred' hp _ _ =>
      split at hz
      next hg =>
        supp_cases hz with ⟨o, ho, o', ho', hz⟩
        rcases o with _ | ⟨ps, pres⟩ <;> rcases o' with _ | ⟨ps', pres'⟩ <;>
          simp only at hz
        · supp_cases hz
          exact ⟨clients_update (clients_update hst.clients i (v := .idle) trivial) j trivial,
            fun _ _ h => by simp [hp] at h⟩
        · supp_cases hz
          exact ⟨clients_update (clients_update hst.clients i (v := .idle) trivial) j trivial,
            fun _ _ h => by simp [hp] at h⟩
        · supp_cases hz
          exact ⟨clients_update (clients_update hst.clients i (v := .idle) trivial) j trivial,
            fun _ _ h => by simp [hp] at h⟩
        · split at hz <;> supp_cases hz
          · exact ⟨clients_update (clients_update hst.clients i (v := .idle) trivial) j trivial,
              fun _ _ h => by simp [hp] at h⟩
          · refine ⟨clients_update
              (clients_update hst.clients i (v := .paired pk ctx ps)
                (dummyOk_present td pp pk ctx chal cred s ho)) j
              (dummyOk_present td pp pk ctx chal cred' s ho'), ?_⟩
            intro a c h
            cases h
            exact ⟨⟨pk, ctx, ps, (Function.update_of_ne hg.1 _ _).trans (Function.update_self ..)⟩,
              ⟨pk, ctx, ps', Function.update_self ..⟩⟩
      next => supp_cases hz; exact hst
    next => supp_cases hz; exact hst
  | updatePair u₁ u₂ =>
    simp only [privRealOracle] at hz
    split at hz
    next a c _ =>
      split at hz
      next pk ctx ps pk' ctx' ps' ha hc =>
        have hpsa : ps.com' = ps.pres.2.2.1 := by simpa only [ha, ClientDummyOk] using hst.clients a
        have hpsc : ps'.com' = ps'.pres.2.2.1 := by
          simpa only [hc, ClientDummyOk] using hst.clients c
        have hfa := (realFinalize_dummy (w := w) (b := b) (P := P) td pp pk ctx hpsa u₁).2.2
        have hfc := (realFinalize_dummy (w := w) (b := b) (P := P) td pp pk' ctx' hpsc u₂).2.2
        split at hz
        · supp_cases hz
          exact ⟨clients_update (clients_update hst.clients a hfa) c hfc, fun _ _ h => by cases h⟩
        · split at hz <;> supp_cases hz
          · exact ⟨clients_update (clients_update hst.clients a hfa) c hfc,
              fun _ _ h => by cases h⟩
          · exact ⟨clients_update (clients_update hst.clients a (v := .idle) trivial) c trivial,
              fun _ _ h => by cases h⟩
      next => supp_cases hz; exact ⟨hst.clients, fun _ _ h => by cases h⟩
    next => supp_cases hz; exact hst

/-- Game 2 has the same outcome distribution as `eagerGame`. -/
theorem eval_hybrid_dummy_eq_eagerGame (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) (pp : V.CK × V.CRS) (td : V.Trap)
    (A : Unit → ProbOracleComp (PrivQuery.Reply (w := w) (T := voleActTypes V) (k := k)) Bool) :
    ProbComp.eval ((privRealGame (hybridScheme w b P td true true) rule k pp).run A) =
      ProbComp.eval ((eagerGame w b P rule k pp td).run A) := by
  rw [OracleGame.eval_run, OracleGame.eval_run,
    ← OracleGame.law_map_of_represent_of_invariant
      (privRealGame (hybridScheme w b P td true true) rule k pp)
      (eagerGame w b P rule k pp td) toEagerState (DummyOk w b P) ?_ ?_ ?_ A,
    PMF.map_comp]
  · rfl
  · simp only [privRealGame, eagerGame, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · intro ps hps
    simp only [privRealGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
    subst hps
    exact ⟨fun _ => trivial, fun _ _ h => by cases h⟩
  · intro q s hs
    exact ⟨map_toEagerState_privRealOracle td rule pp q s hs,
      dummyOk_privRealOracle td rule pp q s hs⟩

/-- **Game 2 to game 3: fresh nullifiers are free.** Once proofs are simulated, openings are
forgotten, and every commitment is to `dummyMsg`, the Clients answer every adversary with the
exact same outcome distribution as the simulator of `voleAct`. -/
theorem eval_hybrid_dummy_eq_ideal (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    (k : ℕ) (A : PrivAdversary w (voleActTypes V) k) :
    ProbComp.eval (hybridExperiment w b P rule k true true A) =
      ProbComp.eval (privIdealExperiment (voleAct w b P) rule k A) := by
  simp only [hybridExperiment, privIdealExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun ppt => ?_)
  exact (eval_hybrid_dummy_eq_eagerGame w b P rule k ppt.1 ppt.2 (fun _ => A ppt.1)).trans
    (eval_eagerGame_eq_privIdealGame w b P rule k ppt.1 ppt.2 (fun _ => A ppt.1))

end DummyToEager

end MoleSpec.Credential
