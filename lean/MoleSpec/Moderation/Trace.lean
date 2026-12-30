module

public import MoleSpec.Moderation.Security

/-!
# The moderation protocol: temporal trace properties

`MoleSpec.Moderation.Security` states correspondence properties on the final per-kind lists of
`State` and exempts any key index present in `a.corrupted` at the *end* of the run. This module
adds a lightweight, purely additive trace wrapper (`TraceState`, `tracedHandler`,
`Deployment.tracedReduction`) that leaves `State`, `handler`, and `Inv` untouched and records every
state-changing protocol action in a single newest-first `List (Event M R Nf T)`.

The wrapper issues **zero** extra authenticator queries (`Deployment.isQueryBounded_tracedReduction`
keeps the `2 * n` bound), and projecting out `TraceState.mem` recovers `Deployment.reduction`
identically (`eval_tracedExp_auth_eq`). Consequently, every trace-level correspondence theorem is
bounded directly by `auth.ufAdv (D.reduction A)` (or `auth.eufAdv (D.reduction A)`), while
establishing:

1. **Strict temporal precedence** (`AllPrec`): each triggered event is preceded by its justifying
   event in the strictly earlier suffix `rest` of the log.
2. **Earlier-only per-key corruption escape** (`KeyLeaked`): corrupting a Relying Party's key
   *after* a presentation, delivery, or update does **not** retroactively excuse an earlier
   violation, and corrupting a different key index of the same Moderator never excuses an event
   under an uncorrupted key. Note that `S9_trace_le` (`OriginUniquePrec`) checks `KeyLeaked` in the
   suffix before the second delivery `q`, so it excuses leaking `q'.rp`'s key *between* the first
   delivery `q'` and `q`.

Note on `finalize` idempotency: `emitEvents` emits `.update u` when `Deployment.applyUpdate`
records a new update (not when it echoes an already-recorded `(presentation, amount)` pair). When
`present` runs with `immediate = true`, `.present pr` is recorded strictly before the accompanying
default `.update`.

## Main definitions

* `MoleSpec.Moderation.AllPrec`: every element of a newest-first log satisfies a predicate relative
  to its strictly earlier suffix.
* `MoleSpec.Moderation.Event`, `MoleSpec.Moderation.KeyLeaked`, `MoleSpec.Moderation.TraceState`,
  `MoleSpec.Moderation.tracedHandler`, `MoleSpec.Moderation.Deployment.tracedReduction`,
  `MoleSpec.Moderation.tracedExp`.
* `MoleSpec.Moderation.TraceInv`: joint invariant relating `TraceState` and `AState`.

## Main results

* `MoleSpec.Moderation.Deployment.isQueryBounded_tracedReduction`,
  `MoleSpec.Moderation.eval_tracedExp_auth_eq`,
  `MoleSpec.Moderation.traceInv_of_mem_support`.
* `MoleSpec.Moderation.spend_context_trace_le`, `spend_context_exact_trace_le`, `S7_trace_le`,
  `S7_exact_trace_le`, `S7_payload_trace_le`, `S9_trace_le`, `S10b_trace_le`,
  `S10b_exact_trace_le`, `S10_trace_le`, `strict_revocation_trace_le`.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Strict precedence on newest-first logs -/

/-- `AllPrec P log` holds when every entry `e` of a newest-first list `log` satisfies `P e rest`
against the strictly earlier suffix `rest` following `e`. -/
def AllPrec {α : Type} (P : α → List α → Prop) : List α → Prop
  | [] => True
  | e :: rest => P e rest ∧ AllPrec P rest

/-- `AllPrec` is decidable whenever `P` is decidable. -/
instance instDecidableAllPrec {α : Type} (P : α → List α → Prop)
    [∀ e rest, Decidable (P e rest)] : ∀ l, Decidable (AllPrec P l)
  | [] => isTrue trivial
  | e :: rest =>
    letI := instDecidableAllPrec P rest
    inferInstanceAs (Decidable (P e rest ∧ AllPrec P rest))

namespace AllPrec

/-- `AllPrec` is monotone in its predicate. -/
theorem imp {α : Type} {P Q : α → List α → Prop} (h : ∀ e rest, P e rest → Q e rest) :
    ∀ {l : List α}, AllPrec P l → AllPrec Q l
  | [], _ => trivial
  | e :: _, ⟨he, hrest⟩ => ⟨h e _ he, imp h hrest⟩

/-- Every element of a list satisfying `AllPrec P` splits the list as `pre ++ e :: rest` with
`P e rest`. -/
theorem exists_of_mem {α : Type} {P : α → List α → Prop} :
    ∀ {l : List α} {e : α}, AllPrec P l → e ∈ l →
      ∃ pre rest, l = pre ++ e :: rest ∧ P e rest
  | [], _, _, hm => absurd hm List.not_mem_nil
  | x :: xs, e, ⟨hx, hxs⟩, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨[], xs, rfl, hx⟩
    · obtain ⟨pre, rest, rfl, he⟩ := exists_of_mem hxs hm
      exact ⟨x :: pre, rest, rfl, he⟩

end AllPrec

/-! ### Events and earlier-only key leakage -/

/-- Observable state-changing events of the moderation protocol, logged newest first. -/
inductive Event (M R Nf T : Type) where
  /-- A Relying Party issued a spend challenge. -/
  | challenge (c : Challenge M R T)
  /-- A Moderator accepted a presentation and issued its receipt. -/
  | present (pr : Presentation M R Nf T)
  /-- A Relying Party accepted a receipt and opened a session. -/
  | deliver (q : Session M R Nf T)
  /-- A Relying Party authorized a refund and issued a refund context. -/
  | authorize (g : Grant M R Nf T)
  /-- A Moderator recorded a new update for a presentation. -/
  | update (u : Update M R Nf T)
  /-- The adversary corrupted a Relying Party and learned its key. -/
  | corrupt (r : R)
  deriving DecidableEq

variable {I K P M R Nf T β : Type}

/-- Whether a single event corrupts a Relying Party holding key index `i`. -/
def Event.CorruptsKey (D : Deployment I M R) (i : I) : Event M R Nf T → Prop
  | .corrupt r => D.keyOf r = i
  | _ => False

/-- Decidability of `Event.CorruptsKey`. -/
instance [DecidableEq I] (D : Deployment I M R) (i : I) :
    ∀ e : Event M R Nf T, Decidable (e.CorruptsKey D i)
  | .corrupt r => inferInstanceAs (Decidable (D.keyOf r = i))
  | .challenge _ | .present _ | .deliver _ | .authorize _ | .update _ => isFalse id

/-- Key index `i` was leaked by a `corrupt` event inside the (earlier) event suffix `rest`. -/
def KeyLeaked (D : Deployment I M R) (i : I) (rest : List (Event M R Nf T)) : Prop :=
  ∃ e ∈ rest, e.CorruptsKey D i

/-- Decidability of `KeyLeaked`. -/
instance [DecidableEq I] (D : Deployment I M R) (i : I) (rest : List (Event M R Nf T)) :
    Decidable (KeyLeaked D i rest) :=
  inferInstanceAs (Decidable (∃ e ∈ rest, _))

/-- `KeyLeaked` holds iff some Relying Party with key index `i` appears as `.corrupt r` in
`rest`. -/
theorem keyLeaked_iff {D : Deployment I M R} {i : I} {rest : List (Event M R Nf T)} :
    KeyLeaked D i rest ↔ ∃ r, Event.corrupt r ∈ rest ∧ D.keyOf r = i := by
  constructor
  · rintro ⟨e, he, hc⟩
    cases e with
    | corrupt r => exact ⟨r, he, hc⟩
    | _ => exact hc.elim
  · rintro ⟨r, hr, hk⟩
    exact ⟨.corrupt r, hr, hk⟩

/-! ### Traced state, handler, and exact projection -/

/-- The honest parties' memory paired with a newest-first log of state-changing events. -/
structure TraceState (M R Nf T : Type) where
  /-- The underlying `Moderation.State`. -/
  mem : State M R Nf T := State.init
  /-- The chronological event log, most recent event first. -/
  log : List (Event M R Nf T) := []

/-- Initial traced state: empty memory and empty event log. -/
def TraceState.init : TraceState M R Nf T := {}

section Handler

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Events emitted (in newest-first order) when request `q` transitions memory from `s` to `s'`
with response `resp`. -/
def emitEvents (D : Deployment I M R) (s : State M R Nf T) :
    (q : Query M R Nf T) → q.Resp K → State M R Nf T → List (Event M R Nf T)
  | .challenge r _ _, (p, t), _ => [.challenge ⟨r, p, t⟩]
  | .present o p ctx nf imm, some rt, _ =>
    let pr : Presentation M R Nf T := ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩
    if imm then [.update ⟨pr, D.defaultRefund p, false⟩, .present pr] else [.present pr]
  | .present .., none, _ => []
  | .deliver r x, true, _ => [.deliver ⟨r, x⟩]
  | .deliver .., false, _ => []
  | .authorize r x amt, some t, _ => [.authorize ⟨r, x, amt, t⟩]
  | .authorize .., none, _ => []
  | .finalize x refund, some amt, s' =>
    if s'.updates.length = s.updates.length then []
    else match s.presentationOf x with
      | some pr => [.update ⟨pr, amt, refund.isSome⟩]
      | none => []
  | .finalize .., none, _ => []
  | .corrupt r, _, _ => [.corrupt r]
  | .forge .., _, _ => []

/-- Wrap `handler D` to prepend `emitEvents` onto `TraceState.log` without issuing any extra
authenticator queries. -/
def tracedHandler (D : Deployment I M R) (q : Query M R Nf T) :
    StateT (TraceState M R Nf T) (ProbOracleComp (AuthSpec I K M R Nf T)) (q.Resp K) :=
  fun ts => do
    let res ← handler D q ts.mem
    pure (res.1, ⟨res.2, emitEvents D ts.mem q res.1 res.2 ++ ts.log⟩)

/-- `tracedHandler` makes at most two authenticator queries per protocol request. -/
theorem tracedHandler_isQueryBounded (D : Deployment I M R) (q : Query M R Nf T)
    (ts : TraceState M R Nf T) :
    (tracedHandler (K := K) D q ts).IsQueryBounded 2 :=
  (handler_isQueryBounded D q ts.mem).bind (m := 0) fun _ => .pure _ 0

/-- The traced reduction: identical authenticator interaction to `Deployment.reduction`, returning
the final `TraceState` alongside the adversary's output. -/
def Deployment.tracedReduction (D : Deployment I M R) (A : Adversary K P M R Nf T β) :
    Auth.Adversary I K P (Msg M R Nf T) T (β × TraceState M R Nf T) :=
  fun pub => (ProbOracleComp.simulateState (tracedHandler D) (A pub)).run TraceState.init

/-- `D.tracedReduction A` preserves the `2 * n` authenticator query bound of `D.reduction A`. -/
theorem Deployment.isQueryBounded_tracedReduction (D : Deployment I M R)
    {A : Adversary K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (D.tracedReduction A pub).IsQueryBounded (2 * n) :=
  ProbOracleComp.simulateState_isQueryBounded (tracedHandler D) (tracedHandler_isQueryBounded D)
    (hA pub) TraceState.init

private theorem map_simulateState_tracedHandler (D : Deployment I M R)
    (program : ProbOracleComp (Spec K M R Nf T) β) (ts : TraceState M R Nf T) :
    (fun z => (z.1, z.2.mem)) <$>
        (ProbOracleComp.simulateState (tracedHandler D) program).run ts =
      (ProbOracleComp.simulateState (handler D) program).run ts.mem := by
  induction program generalizing ts with
  | pure a => rfl
  | liftBind q cont ih =>
    rcases q with n | q
    · change (fun z => (z.1, z.2.mem)) <$>
          (ProbOracleComp.simulateState (tracedHandler D)
            (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)).run ts =
        (ProbOracleComp.simulateState (handler D)
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)).run ts.mem
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, ← bind_pure_comp, bind_assoc, pure_bind]
      congr 1; funext x
      simpa only [← bind_pure_comp] using ih x ts
    · change (fun z => (z.1, z.2.mem)) <$>
          (ProbOracleComp.simulateState (tracedHandler D)
            (ProbOracleComp.query q >>= cont)).run ts =
        (ProbOracleComp.simulateState (handler D)
          (ProbOracleComp.query q >>= cont)).run ts.mem
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind]
      simp only [tracedHandler, StateT.run, ← bind_pure_comp, bind_assoc, pure_bind]
      congr 1; funext res
      simpa only [← bind_pure_comp, StateT.run] using
        ih res.1 ⟨res.2, emitEvents D ts.mem q res.1 res.2 ++ ts.log⟩

/-- Dropping the event log from `D.tracedReduction A` yields `D.reduction A` identically. -/
theorem Deployment.map_tracedReduction (D : Deployment I M R) (A : Adversary K P M R Nf T β)
    (pub : P) :
    (fun z => (z.1, z.2.mem)) <$> D.tracedReduction A pub = D.reduction A pub :=
  map_simulateState_tracedHandler D (A pub) TraceState.init

variable [DecidableEq I]

/-- A trace-level security experiment of the moderation protocol. -/
def tracedExp (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (bad : TraceState M R Nf T → AState I K M R Nf T → Bool) (A : Adversary K P M R Nf T β) :
    Experiment :=
  Auth.exp auth (fun out a => bad out.2 a) (D.tracedReduction A)

/-- **Exact projection to `D.reduction A`.** Any predicate that ignores `TraceState.log` has the
exact same distribution under `D.tracedReduction A` as under `D.reduction A`. -/
theorem eval_tracedExp_auth_eq (D : Deployment I M R)
    (auth : AuthScheme I K P (Msg M R Nf T) T)
    (win : β → State M R Nf T → AState I K M R Nf T → Bool) (A : Adversary K P M R Nf T β) :
    ProbComp.eval (Auth.exp auth (fun out a => win out.1 out.2.mem a) (D.tracedReduction A)) =
      ProbComp.eval (Auth.exp auth (fun out a => win out.1 out.2 a) (D.reduction A)) := by
  have hred : ∀ pub, D.reduction A pub = (fun z => (z.1, z.2.mem)) <$> D.tracedReduction A pub :=
    fun pub => (D.map_tracedReduction A pub).symm
  simp only [Auth.exp, OracleGame.run, Auth.game, hred, ProbOracleComp.runState_map,
    StateT.run_map]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- One-step transition law of the traced protocol. -/
noncomputable def tracedStep (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (q : Query M R Nf T) :
    StateT (TraceState M R Nf T × AState I K M R Nf T) PMF (q.Resp K) := fun st =>
  (ProbOracleComp.runWith (Auth.step auth) ((tracedHandler D q).run st.1) st.2).map
    fun ⟨⟨r, ts'⟩, a'⟩ => (r, ts', a')

/-- Invariant induction over every reachable final state of `D.tracedReduction A`. -/
theorem traced_law_invariant {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    (inv : TraceState M R Nf T → AState I K M R Nf T → Prop)
    (hinit : ∀ keys, inv TraceState.init (Auth.State.init keys))
    (hstep : ∀ (q : Query M R Nf T) ts a, inv ts a →
      ∀ resp s' a', Step D auth q ts.mem a resp s' a' →
        inv ⟨s', emitEvents D ts.mem q resp s' ++ ts.log⟩ a')
    (A : Adversary K P M R Nf T β) :
    ∀ z ∈ (Auth.law auth (D.tracedReduction A)).support, inv z.1.2 z.2 := by
  intro z hz
  obtain ⟨pk, -, hrun⟩ := Auth.mem_support_law.mp hz
  unfold Deployment.tracedReduction at hrun
  rw [ProbOracleComp.runWith_simulateState] at hrun
  obtain ⟨⟨out, ts, a⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  refine ProbOracleComp.runWith_invariant (tracedStep D auth) (fun st => inv st.1 st.2)
    (fun q st hst r st' hr => ?_) (A pk.1) _ (hinit pk.2) out (ts, a) hy
  simp only [tracedStep, tracedHandler, StateT.run, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hr
  obtain ⟨⟨⟨r', ts'⟩, a'⟩, ⟨⟨⟨resp, s'⟩, a₁⟩, hs, heq₁⟩, heq₂⟩ := hr
  simp only [Prod.mk.injEq] at heq₁ heq₂
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq₁
  obtain ⟨rfl, rfl⟩ := heq₂
  exact hstep q st.1 st.2 hst _ _ _ (step_iff.mpr hs)

end Handler

/-! ### Temporal correspondence predicates -/

section Predicates

variable (D : Deployment I M R)

/-- Event-level spend-context authenticity (up to shared key): every `.present pr` is strictly
preceded either by a leak of `D.keyOf pr.origin` or by a matching `.challenge c` under the same
key index. -/
def SpendContextPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .present pr =>
    KeyLeaked D (D.keyOf pr.origin) rest ∨
      ∃ e' ∈ rest, match e' with
        | .challenge c => D.keyOf c.rp = D.keyOf pr.origin ∧
            c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
        | _ => False
  | _ => True

/-- Event-level exact-origin spend-context authenticity: `c.rp = pr.origin`. -/
def SpendContextExactPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .present pr =>
    KeyLeaked D (D.keyOf pr.origin) rest ∨
      ∃ e' ∈ rest, match e' with
        | .challenge c => c.rp = pr.origin ∧
            c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
        | _ => False
  | _ => True

/-- Event-level tag-exact S7 (up to shared key): every `.deliver q` is strictly preceded either by
a leak of `D.keyOf q.rp` or by a `.present pr` with the same key index and exact receipt. -/
def ReceiptPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .deliver q =>
    KeyLeaked D (D.keyOf q.rp) rest ∨
      ∃ e' ∈ rest, match e' with
        | .present pr => D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt
        | _ => False
  | _ => True

/-- Event-level tag-exact, exact-origin S7: every `.deliver q` is strictly preceded either by a leak
of `D.keyOf q.rp` or by a `.present pr` for `q.rp` itself with exact receipt `q.receipt`. -/
def ReceiptExactPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .deliver q =>
    KeyLeaked D (D.keyOf q.rp) rest ∨
      ∃ e' ∈ rest, match e' with
        | .present pr => pr.origin = q.rp ∧ pr.receipt = q.receipt
        | _ => False
  | _ => True

/-- Event-level payload-level S7: every `.deliver q` is strictly preceded either by a leak of
`D.keyOf q.rp` or by a `.present pr` under the same key index with matching `spent` payload. -/
def ReceiptPayloadPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .deliver q =>
    KeyLeaked D (D.keyOf q.rp) rest ∨
      ∃ e' ∈ rest, match e' with
        | .present pr => D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent
        | _ => False
  | _ => True

/-- Event-level S9 (cross-Relying-Party receipt uniqueness): when `.deliver q` happens, no earlier
`.deliver q'` at a distinct Relying Party shares `q.receipt.spent` unless one of the two keys was
already leaked before `.deliver q`. -/
def OriginUniquePrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .deliver q =>
    ∀ e' ∈ rest, match e' with
      | .deliver q' => q'.rp ≠ q.rp → q'.receipt.spent = q.receipt.spent →
          KeyLeaked D (D.keyOf q.rp) rest ∨ KeyLeaked D (D.keyOf q'.rp) rest
      | _ => True
  | _ => True

/-- Event-level S10b (up to shared key): every RP-initiated `.update u` (`u.byRP = true`) is
strictly preceded either by a leak of `D.keyOf u.presentation.origin` or by a matching
`.authorize g` under the same key index. -/
def RefundPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .update u =>
    u.byRP = true →
      KeyLeaked D (D.keyOf u.presentation.origin) rest ∨
        ∃ e' ∈ rest, match e' with
          | .authorize g => D.keyOf g.rp = D.keyOf u.presentation.origin ∧
              g.receipt = u.presentation.receipt ∧ g.amount = u.amount
          | _ => False
  | _ => True

/-- Event-level exact-origin S10b: `g.rp = u.presentation.origin`. -/
def RefundExactPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .update u =>
    u.byRP = true →
      KeyLeaked D (D.keyOf u.presentation.origin) rest ∨
        ∃ e' ∈ rest, match e' with
          | .authorize g => g.rp = u.presentation.origin ∧
              g.receipt = u.presentation.receipt ∧ g.amount = u.amount
          | _ => False
  | _ => True

/-- Event-level S10 (positive updates require an earlier grant): every `.update u` with
`0 < u.amount.val` is strictly preceded either by a leak of `D.keyOf u.presentation.origin` or by
a matching `.authorize g` under the same key index. This checks each *individual* positive update
(up to shared key), not cumulative `State.credited` (unlike `S10_game_le` and
`S10_game_nonce_le`). -/
def PositiveUpdatePrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .update u =>
    0 < u.amount.val →
      KeyLeaked D (D.keyOf u.presentation.origin) rest ∨
        ∃ e' ∈ rest, match e' with
          | .authorize g => D.keyOf g.rp = D.keyOf u.presentation.origin ∧
              g.receipt = u.presentation.receipt ∧ g.amount = u.amount
          | _ => False
  | _ => True

/-- Event-level strict revocation: every `.update u` is either preceded by a leak of
`D.keyOf u.presentation.origin` or respects (`u.amount.val ≤ g.amount.val`) every earlier
`.authorize g` from `u.presentation.origin` for `u.presentation.receipt`. -/
def StrictRevocationPrec (e : Event M R Nf T) (rest : List (Event M R Nf T)) : Prop :=
  match e with
  | .update u =>
    KeyLeaked D (D.keyOf u.presentation.origin) rest ∨
      ∀ e' ∈ rest, match e' with
        | .authorize g => g.rp = u.presentation.origin → g.receipt = u.presentation.receipt →
            u.amount.val ≤ g.amount.val
        | _ => True
  | _ => True

section DecidableInstances

variable [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Decidability of `SpendContextPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (SpendContextPrec D e rest) := by
  cases e with
  | present pr =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .challenge c => D.keyOf c.rp = D.keyOf pr.origin ∧
            c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `SpendContextExactPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (SpendContextExactPrec D e rest) := by
  cases e with
  | present pr =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .challenge c => c.rp = pr.origin ∧
            c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `ReceiptPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (ReceiptPrec D e rest) := by
  cases e with
  | deliver q =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .present pr => D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `ReceiptExactPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (ReceiptExactPrec D e rest) := by
  cases e with
  | deliver q =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .present pr => pr.origin = q.rp ∧ pr.receipt = q.receipt
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `ReceiptPayloadPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (ReceiptPayloadPrec D e rest) := by
  cases e with
  | deliver q =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .present pr => D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `OriginUniquePrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (OriginUniquePrec D e rest) := by
  cases e with
  | deliver q =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .deliver q' => q'.rp ≠ q.rp → q'.receipt.spent = q.receipt.spent →
            KeyLeaked D (D.keyOf q.rp) rest ∨ KeyLeaked D (D.keyOf q'.rp) rest
        | _ => True) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (∀ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `RefundPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (RefundPrec D e rest) := by
  cases e with
  | update u =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .authorize g => D.keyOf g.rp = D.keyOf u.presentation.origin ∧
            g.receipt = u.presentation.receipt ∧ g.amount = u.amount
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ → _ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `RefundExactPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (RefundExactPrec D e rest) := by
  cases e with
  | update u =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .authorize g => g.rp = u.presentation.origin ∧
            g.receipt = u.presentation.receipt ∧ g.amount = u.amount
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ → _ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `PositiveUpdatePrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (PositiveUpdatePrec D e rest) := by
  cases e with
  | update u =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .authorize g => D.keyOf g.rp = D.keyOf u.presentation.origin ∧
            g.receipt = u.presentation.receipt ∧ g.amount = u.amount
        | _ => False) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ → _ ∨ ∃ e' ∈ rest, _))
  | _ => exact isTrue trivial

/-- Decidability of `StrictRevocationPrec`. -/
instance (e : Event M R Nf T) (rest : List (Event M R Nf T)) :
    Decidable (StrictRevocationPrec D e rest) := by
  cases e with
  | update u =>
    haveI : ∀ e' : Event M R Nf T, Decidable (match e' with
        | .authorize g => g.rp = u.presentation.origin → g.receipt = u.presentation.receipt →
            u.amount.val ≤ g.amount.val
        | _ => True) := fun e' => by cases e' <;> dsimp only <;> infer_instance
    exact inferInstanceAs (Decidable (_ ∨ ∀ e' ∈ rest, _))
  | _ => exact isTrue trivial

end DecidableInstances

end Predicates

/-! ### Trace invariant -/

section Invariant

variable [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Joint invariant connecting `TraceState` and the authenticator challenger's state `AState`,
carrying all temporal correspondence properties with strictly-earlier `KeyLeaked` escapes. -/
structure TraceInv (D : Deployment I M R) (ts : TraceState M R Nf T)
    (a : AState I K M R Nf T) : Prop where
  /-- The underlying memory invariant `Inv` holds. -/
  base : Inv D ts.mem a
  /-- Corrupted key indices equal the images of corrupted Relying Parties. -/
  cor_eq : a.corrupted = ts.mem.corrupted.map D.keyOf
  /-- Every recorded challenge appears in `ts.log`. -/
  mem_challenge : ∀ c ∈ ts.mem.challenges, Event.challenge c ∈ ts.log
  /-- Every recorded presentation appears in `ts.log`. -/
  mem_present : ∀ pr ∈ ts.mem.presented, Event.present pr ∈ ts.log
  /-- Every recorded session appears in `ts.log`. -/
  mem_deliver : ∀ q ∈ ts.mem.sessions, Event.deliver q ∈ ts.log
  /-- Every `.deliver` event in `ts.log` is a recorded session. -/
  deliver_mem : ∀ q, Event.deliver q ∈ ts.log → q ∈ ts.mem.sessions
  /-- Every recorded grant appears in `ts.log`. -/
  mem_authorize : ∀ g ∈ ts.mem.grants, Event.authorize g ∈ ts.log
  /-- Every `.authorize` event in `ts.log` is a recorded grant. -/
  authorize_mem : ∀ g, Event.authorize g ∈ ts.log → g ∈ ts.mem.grants
  /-- Every recorded update appears in `ts.log`. -/
  mem_update : ∀ u ∈ ts.mem.updates, Event.update u ∈ ts.log
  /-- Every corrupted Relying Party appears in `ts.log`. -/
  mem_corrupt : ∀ r ∈ ts.mem.corrupted, Event.corrupt r ∈ ts.log
  /-- Without a strong forgery, `SpendContextPrec` holds across `ts.log`. -/
  spend_prec : a.forged = false → AllPrec (SpendContextPrec D) ts.log
  /-- Under origin binding and without a strong forgery, `SpendContextExactPrec` holds. -/
  spend_exact_prec : (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
    a.forged = false → AllPrec (SpendContextExactPrec D) ts.log
  /-- Without a strong forgery, `ReceiptPrec` holds across `ts.log`. -/
  receipt_prec : a.forged = false → AllPrec (ReceiptPrec D) ts.log
  /-- Under origin binding and without a strong forgery, `ReceiptExactPrec` holds. -/
  receipt_exact_prec : (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
    a.forged = false → AllPrec (ReceiptExactPrec D) ts.log
  /-- Without an existential forgery, `ReceiptPayloadPrec` holds across `ts.log`. -/
  receipt_payload_prec : a.eufForged = false → AllPrec (ReceiptPayloadPrec D) ts.log
  /-- Under origin binding and without a strong forgery, `OriginUniquePrec` holds. -/
  origin_unique_prec : (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
    a.forged = false → AllPrec (OriginUniquePrec D) ts.log
  /-- Without a strong forgery, `RefundPrec` holds across `ts.log`. -/
  refund_prec : a.forged = false → AllPrec (RefundPrec D) ts.log
  /-- Under origin binding and without a strong forgery, `RefundExactPrec` holds. -/
  refund_exact_prec : (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
    a.forged = false → AllPrec (RefundExactPrec D) ts.log
  /-- Under `FIX_ZERO_DEFAULT` and without a strong forgery, `PositiveUpdatePrec` holds. -/
  pos_update_prec : D.fixes.zeroDefault = true →
    a.forged = false → AllPrec (PositiveUpdatePrec D) ts.log
  /-- Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, origin binding, and without a strong forgery,
  `StrictRevocationPrec` holds across `ts.log`. -/
  strict_rev_prec : D.fixes.zeroDefault = true → D.fixes.spendNonce = true →
    (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
    a.forged = false → AllPrec (StrictRevocationPrec D) ts.log

namespace TraceInv

/-- `TraceInv` holds initially. -/
theorem init (D : Deployment I M R) (keys : I → K) :
    TraceInv D (TraceState.init : TraceState M R Nf T) (Auth.State.init keys) where
  base := Inv.init D keys
  cor_eq := rfl
  mem_challenge := by simp [TraceState.init, State.init]
  mem_present := by simp [TraceState.init, State.init]
  mem_deliver := by simp [TraceState.init, State.init]
  deliver_mem := by simp [TraceState.init]
  mem_authorize := by simp [TraceState.init, State.init]
  authorize_mem := by simp [TraceState.init]
  mem_update := by simp [TraceState.init, State.init]
  mem_corrupt := by simp [TraceState.init, State.init]
  spend_prec _ := trivial
  spend_exact_prec _ _ := trivial
  receipt_prec _ := trivial
  receipt_exact_prec _ _ := trivial
  receipt_payload_prec _ := trivial
  origin_unique_prec _ _ := trivial
  refund_prec _ := trivial
  refund_exact_prec _ _ := trivial
  pos_update_prec _ _ := trivial
  strict_rev_prec _ _ _ _ := trivial

private theorem keyLeaked_of_mem_corrupted {D : Deployment I M R} {ts : TraceState M R Nf T}
    {a : AState I K M R Nf T} (h : TraceInv D ts a) {i : I} (hi : i ∈ a.corrupted) :
    KeyLeaked D i ts.log := by
  rw [h.cor_eq, List.mem_map] at hi
  obtain ⟨r, hr, rfl⟩ := hi
  exact keyLeaked_iff.mpr ⟨r, h.mem_corrupt r hr, rfl⟩

private theorem mem_append_cons {α β : Type} {f : α → β} {l : List α} {log : List β}
    (h : ∀ x ∈ l, f x ∈ log) (y : α) : ∀ x ∈ l ++ [y], f x ∈ f y :: log := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_cons_of_mem _ (h x hx)
  · rw [List.mem_singleton.mp hx]; exact List.mem_cons_self

private theorem of_unchanged {D : Deployment I M R} {ts : TraceState M R Nf T}
    {a a' : AState I K M R Nf T} (h : TraceInv D ts a) (hbase : Inv D ts.mem a')
    (hcor : a'.corrupted = ts.mem.corrupted.map D.keyOf)
    (hf : a'.forged = false → a.forged = false)
    (he : a'.eufForged = false → a.eufForged = false) :
    TraceInv D ts a' :=
  { h with
    base := hbase
    cor_eq := hcor
    spend_prec := fun h' => h.spend_prec (hf h')
    spend_exact_prec := fun ho h' => h.spend_exact_prec ho (hf h')
    receipt_prec := fun h' => h.receipt_prec (hf h')
    receipt_exact_prec := fun ho h' => h.receipt_exact_prec ho (hf h')
    receipt_payload_prec := fun h' => h.receipt_payload_prec (he h')
    origin_unique_prec := fun ho h' => h.origin_unique_prec ho (hf h')
    refund_prec := fun h' => h.refund_prec (hf h')
    refund_exact_prec := fun ho h' => h.refund_exact_prec ho (hf h')
    pos_update_prec := fun hz h' => h.pos_update_prec hz (hf h')
    strict_rev_prec := fun hz hn ho h' => h.strict_rev_prec hz hn ho (hf h') }

private theorem step_present_case {D : Deployment I M R}
    {auth : AuthScheme I K P (Msg M R Nf T) T} {ts : TraceState M R Nf T}
    {a a' : AState I K M R Nf T} (h : TraceInv D ts a) {o p ctx nf imm resp}
    {s' : State M R Nf T}
    (hstep : Step D auth (.present o p ctx nf imm) ts.mem a resp s' a') :
    TraceInv D ⟨s', emitEvents D ts.mem (.present o p ctx nf imm) resp s' ++ ts.log⟩ a' := by
  have hbase' := h.base.step hstep
  have hcor' := corrupted_eq_map_step h.cor_eq hstep
  rcases step_present hstep with ⟨rfl, rfl, rfl, -⟩ | ⟨hc, -, rt, -, rfl, rfl, rfl⟩
  · exact h
  · set pr : Presentation M R Nf T := ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩
    set a₁ := a.verified ⟨D.keyOf o, .spend p, ctx⟩ true
    have hf₀ : (a₁.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩).forged = false →
        a.forged = false := fun hf =>
      (Auth.State.of_forged_verified_eq_false (by simpa [a₁] using hf)).1
    have he₀ : (a₁.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩).eufForged = false →
        a.eufForged = false := fun he =>
      (Auth.State.of_eufForged_verified_eq_false (by simpa [a₁] using he)).1
    have hsp : (a₁.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩).forged = false →
        SpendContextPrec D (.present pr) ts.log := by
      intro hf
      by_cases hk : D.keyOf o ∈ a.corrupted
      · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
      · have hlog : (⟨D.keyOf o, .spend p, ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log := by
          have := Auth.State.mem_log_of_forged_verified_eq_false
            (a := a) (x := ⟨D.keyOf o, .spend p, ctx⟩) (by simpa [a₁] using hf)
            (by simpa using hk)
          simpa using this
        obtain ⟨c, hcm, hck, hcp, hcctx⟩ := h.base.log_spend _ hlog hk p rfl
        exact Or.inr ⟨.challenge c, h.mem_challenge c hcm, hck, hcp, hcctx⟩
    have hspe : (D.fixes.origin = true ∨ Function.Injective D.keyOf) →
        (a₁.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩).forged = false →
        SpendContextExactPrec D (.present pr) ts.log := by
      intro hfix hf
      by_cases hk : D.keyOf o ∈ a.corrupted
      · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
      · have hlog : (⟨D.keyOf o, .spend p, ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log := by
          have := Auth.State.mem_log_of_forged_verified_eq_false
            (a := a) (x := ⟨D.keyOf o, .spend p, ctx⟩) (by simpa [a₁] using hf)
            (by simpa using hk)
          simpa using this
        obtain ⟨c, hcm, hck, hcp, hcctx⟩ := h.base.log_spend _ hlog hk p rfl
        have hrp : c.rp = o := by
          rcases hfix with ho | hinj
          · have h₁ := h.base.challenge_origin ho c hcm
            rw [hcp, hc.2.1 ho] at h₁
            exact Option.some.inj h₁.symm
          · exact hinj hck
        exact Or.inr ⟨.challenge c, h.mem_challenge c hcm, hrp, hcp, hcctx⟩
    cases imm with
    | false =>
      exact
        { base := hbase', cor_eq := hcor'
          mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
          mem_present := mem_append_cons h.mem_present pr
          mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
          deliver_mem := fun q hq =>
            h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
          mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
          authorize_mem := fun g hg =>
            h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
          mem_update := fun u hu => .tail _ (h.mem_update u hu)
          mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
          spend_prec := fun hf => ⟨hsp hf, h.spend_prec (hf₀ hf)⟩
          spend_exact_prec := fun ho hf => ⟨hspe ho hf, h.spend_exact_prec ho (hf₀ hf)⟩
          receipt_prec := fun hf => ⟨trivial, h.receipt_prec (hf₀ hf)⟩
          receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho (hf₀ hf)⟩
          receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec (he₀ he)⟩
          origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho (hf₀ hf)⟩
          refund_prec := fun hf => ⟨trivial, h.refund_prec (hf₀ hf)⟩
          refund_exact_prec := fun ho hf => ⟨trivial, h.refund_exact_prec ho (hf₀ hf)⟩
          pos_update_prec := fun hz hf => ⟨trivial, h.pos_update_prec hz (hf₀ hf)⟩
          strict_rev_prec := fun hz hn ho hf =>
            ⟨trivial, h.strict_rev_prec hz hn ho (hf₀ hf)⟩ }
    | true =>
      exact
        { base := hbase', cor_eq := hcor'
          mem_challenge := fun c hcm => .tail _ (.tail _ (h.mem_challenge c hcm))
          mem_present := fun pr' hp => .tail _ (mem_append_cons h.mem_present pr pr' hp)
          mem_deliver := fun q hq => .tail _ (.tail _ (h.mem_deliver q hq))
          deliver_mem := fun q hq => by
            simp only [emitEvents, ↓reduceIte, List.cons_append, List.nil_append,
              List.mem_cons, reduceCtorEq, false_or] at hq
            exact h.deliver_mem q hq
          mem_authorize := fun g hg => .tail _ (.tail _ (h.mem_authorize g hg))
          authorize_mem := fun g hg => by
            simp only [emitEvents, ↓reduceIte, List.cons_append, List.nil_append,
              List.mem_cons, reduceCtorEq, false_or] at hg
            exact h.authorize_mem g hg
          mem_update := fun u hu => by
            rcases List.mem_append.mp hu with hu | hu
            · exact .tail _ (.tail _ (h.mem_update u hu))
            · rw [List.mem_singleton.mp hu]; exact .head _
          mem_corrupt := fun r' hr => .tail _ (.tail _ (h.mem_corrupt r' hr))
          spend_prec := fun hf => ⟨trivial, hsp hf, h.spend_prec (hf₀ hf)⟩
          spend_exact_prec := fun ho hf =>
            ⟨trivial, hspe ho hf, h.spend_exact_prec ho (hf₀ hf)⟩
          receipt_prec := fun hf => ⟨trivial, trivial, h.receipt_prec (hf₀ hf)⟩
          receipt_exact_prec := fun ho hf =>
            ⟨trivial, trivial, h.receipt_exact_prec ho (hf₀ hf)⟩
          receipt_payload_prec := fun he =>
            ⟨trivial, trivial, h.receipt_payload_prec (he₀ he)⟩
          origin_unique_prec := fun ho hf =>
            ⟨trivial, trivial, h.origin_unique_prec ho (hf₀ hf)⟩
          refund_prec := fun hf => ⟨fun hb => by simp at hb, trivial, h.refund_prec (hf₀ hf)⟩
          refund_exact_prec := fun ho hf =>
            ⟨fun hb => by simp at hb, trivial, h.refund_exact_prec ho (hf₀ hf)⟩
          pos_update_prec := fun hz hf =>
            ⟨fun hpos => by simp [Deployment.defaultRefund, hz] at hpos,
              trivial, h.pos_update_prec hz (hf₀ hf)⟩
          strict_rev_prec := fun hz hn ho hf =>
            ⟨Or.inr fun e' _ => by
              cases e' with
              | authorize _ => intro _ _; simp [Deployment.defaultRefund, hz]
              | _ => trivial,
              trivial, h.strict_rev_prec hz hn ho (hf₀ hf)⟩ }

private theorem step_deliver_case {D : Deployment I M R}
    {auth : AuthScheme I K P (Msg M R Nf T) T} {ts : TraceState M R Nf T}
    {a a' : AState I K M R Nf T} (h : TraceInv D ts a) {r x resp} {s' : State M R Nf T}
    (hstep : Step D auth (.deliver r x) ts.mem a resp s' a') :
    TraceInv D ⟨s', emitEvents D ts.mem (.deliver r x) resp s' ++ ts.log⟩ a' := by
  have hbase' := h.base.step hstep
  have hcor' := corrupted_eq_map_step h.cor_eq hstep
  rcases step_deliver hstep with ⟨rfl, rfl, rfl, -⟩ | ⟨hc, -, rfl, rfl, rfl⟩
  · exact h
  · have hf₀ : (a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true).forged = false →
        a.forged = false := fun hf => (Auth.State.of_forged_verified_eq_false hf).1
    have he₀ : (a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true).eufForged = false →
        a.eufForged = false := fun he => (Auth.State.of_eufForged_verified_eq_false he).1
    have hrec_of : ∀ (hf : (a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true).forged = false),
        D.keyOf r ∉ a.corrupted →
        ∃ pr ∈ ts.mem.presented, D.keyOf pr.origin = D.keyOf r ∧ pr.receipt = x := by
      intro hf hk
      have hlog : (⟨D.keyOf r, .receipt x.spent, x.tag⟩ : Issued I (Msg M R Nf T) T) ∈ a.log := by
        have := Auth.State.mem_log_of_forged_verified_eq_false hf (by simpa using hk)
        simpa using this
      exact h.base.log_receipt _ hlog hk x.spent rfl
    exact
      { base := hbase', cor_eq := hcor'
        mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
        mem_present := fun pr hp => .tail _ (h.mem_present pr hp)
        mem_deliver := mem_append_cons h.mem_deliver ⟨r, x⟩
        deliver_mem := fun q hq => by
          rcases List.mem_cons.mp hq with hq | hq
          · cases hq; exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (h.deliver_mem q hq)
        mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
        authorize_mem := fun g hg =>
          h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
        mem_update := fun u hu => .tail _ (h.mem_update u hu)
        mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
        spend_prec := fun hf => ⟨trivial, h.spend_prec (hf₀ hf)⟩
        spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho (hf₀ hf)⟩
        receipt_prec := fun hf => ⟨by
          by_cases hk : D.keyOf r ∈ a.corrupted
          · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
          · obtain ⟨pr, hpr, hpk, hpreq⟩ := hrec_of hf hk
            exact Or.inr ⟨.present pr, h.mem_present pr hpr, hpk, hpreq⟩,
          h.receipt_prec (hf₀ hf)⟩
        receipt_exact_prec := fun hfix hf => ⟨by
          by_cases hk : D.keyOf r ∈ a.corrupted
          · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
          · obtain ⟨pr, hpr, hpk, hpreq⟩ := hrec_of hf hk
            have hor : pr.origin = r := by
              rcases hfix with ho | hinj
              · have h₁ := h.base.presented_origin ho pr hpr
                rw [hpreq, hc.1 ho] at h₁
                exact Option.some.inj h₁.symm
              · exact hinj hpk
            exact Or.inr ⟨.present pr, h.mem_present pr hpr, hor, hpreq⟩,
          h.receipt_exact_prec hfix (hf₀ hf)⟩
        receipt_payload_prec := fun he => ⟨by
          by_cases hk : D.keyOf r ∈ a.corrupted
          · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
          · obtain ⟨y, hy, hyk, hyv⟩ :=
              (Auth.State.of_eufForged_verified_eq_false he).2 rfl hk
            obtain ⟨pr, hpr, hpk, hpreq⟩ :=
              h.base.log_receipt y hy (hyk.symm ▸ hk) x.spent hyv
            exact Or.inr ⟨.present pr, h.mem_present pr hpr, hpk.trans hyk, by rw [hpreq]⟩,
          h.receipt_payload_prec (he₀ he)⟩
        origin_unique_prec := fun hfix hf => ⟨by
          intro e' he'
          cases e' with
          | deliver q' =>
            intro hne hsp
            by_cases hk : D.keyOf r ∈ a.corrupted
            · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
            · by_cases hk' : D.keyOf q'.rp ∈ a.corrupted
              · exact Or.inr (h.keyLeaked_of_mem_corrupted hk')
              · exfalso
                have hq' := h.deliver_mem q' he'
                rcases hfix with ho | hinj
                · have h₁ := h.base.session_origin ho q' hq'
                  rw [hsp, hc.1 ho] at h₁
                  exact hne (Option.some.inj h₁.symm)
                · obtain ⟨pr, hpr, hpk, hpreq⟩ := hrec_of hf hk
                  obtain ⟨pr', hpr', hpk', hpreq'⟩ := h.base.session_auth (hf₀ hf) q' hq' hk'
                  have heq : pr' = pr := List.inj_on_of_nodup_map h.base.presented_nodup hpr' hpr
                    (by rw [hpreq', hpreq, hsp])
                  subst heq
                  exact hne (hinj (hpk'.symm.trans hpk))
          | _ => trivial,
          h.origin_unique_prec hfix (hf₀ hf)⟩
        refund_prec := fun hf => ⟨trivial, h.refund_prec (hf₀ hf)⟩
        refund_exact_prec := fun ho hf => ⟨trivial, h.refund_exact_prec ho (hf₀ hf)⟩
        pos_update_prec := fun hz hf => ⟨trivial, h.pos_update_prec hz (hf₀ hf)⟩
        strict_rev_prec := fun hz hn ho hf =>
          ⟨trivial, h.strict_rev_prec hz hn ho (hf₀ hf)⟩ }

private theorem step_finalize_case {D : Deployment I M R}
    {auth : AuthScheme I K P (Msg M R Nf T) T} {ts : TraceState M R Nf T}
    {a a' : AState I K M R Nf T} (h : TraceInv D ts a) {x refund resp} {s' : State M R Nf T}
    (hstep : Step D auth (.finalize x refund) ts.mem a resp s' a') :
    TraceInv D ⟨s', emitEvents D ts.mem (.finalize x refund) resp s' ++ ts.log⟩ a' := by
  have hbase' := h.base.step hstep
  have hcor' := corrupted_eq_map_step h.cor_eq hstep
  rcases step_finalize hstep with ⟨rfl, rfl, rfl, -⟩ | ⟨pr, hpr, rfl, hupd, rfl⟩ |
    ⟨pr, amt, t, hpr, rfl, -, -, hupd, rfl⟩
  · exact h
  · unfold Deployment.applyUpdate at hupd
    split_ifs at hupd
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      simpa [emitEvents] using h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      simpa [emitEvents] using h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      have hlen : (ts.mem.addUpdate ⟨pr, D.defaultRefund x.spent.params, false⟩).updates.length ≠
          ts.mem.updates.length := by simp [State.addUpdate]
      simp only [emitEvents, hlen, ↓reduceIte, hpr, Option.isSome_none, List.cons_append,
        List.nil_append]
      exact
        { base := hbase', cor_eq := hcor'
          mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
          mem_present := fun pr' hp => .tail _ (h.mem_present pr' hp)
          mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
          deliver_mem := fun q hq =>
            h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
          mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
          authorize_mem := fun g hg =>
            h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
          mem_update := mem_append_cons h.mem_update _
          mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
          spend_prec := fun hf => ⟨trivial, h.spend_prec hf⟩
          spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho hf⟩
          receipt_prec := fun hf => ⟨trivial, h.receipt_prec hf⟩
          receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho hf⟩
          receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec he⟩
          origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho hf⟩
          refund_prec := fun hf => ⟨fun hb => by simp at hb, h.refund_prec hf⟩
          refund_exact_prec := fun ho hf => ⟨fun hb => by simp at hb, h.refund_exact_prec ho hf⟩
          pos_update_prec := fun hz hf =>
            ⟨fun hpos => by simp [Deployment.defaultRefund, hz] at hpos, h.pos_update_prec hz hf⟩
          strict_rev_prec := fun hz hn ho hf =>
            ⟨Or.inr fun e' _ => by
              cases e' with
              | authorize _ => intro _ _; simp [Deployment.defaultRefund, hz]
              | _ => trivial,
              h.strict_rev_prec hz hn ho hf⟩ }
  · have hf₀ : (a.verified ⟨D.keyOf pr.origin, .refund amt x, t⟩ true).forged = false →
        a.forged = false := fun hf => (Auth.State.of_forged_verified_eq_false hf).1
    have he₀ : (a.verified ⟨D.keyOf pr.origin, .refund amt x, t⟩ true).eufForged = false →
        a.eufForged = false := fun he => (Auth.State.of_eufForged_verified_eq_false he).1
    unfold Deployment.applyUpdate at hupd
    split_ifs at hupd
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      simpa [emitEvents] using h.of_unchanged hbase' hcor' hf₀ he₀
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      simpa [emitEvents] using h.of_unchanged hbase' hcor' hf₀ he₀
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hupd
      obtain ⟨hprmem, hprrec⟩ := State.of_presentationOf_eq_some hpr
      have hlen : (ts.mem.addUpdate ⟨pr, amt, true⟩).updates.length ≠
          ts.mem.updates.length := by simp [State.addUpdate]
      simp only [emitEvents, hlen, ↓reduceIte, hpr, Option.isSome_some, List.cons_append,
        List.nil_append]
      have hgr_of :
          ∀ (hf : (a.verified ⟨D.keyOf pr.origin, .refund amt x, t⟩ true).forged = false),
            D.keyOf pr.origin ∉ a.corrupted →
            ∃ g ∈ ts.mem.grants, D.keyOf g.rp = D.keyOf pr.origin ∧
              g.receipt = pr.receipt ∧ g.amount = amt := by
        intro hf hk
        have hlog : (⟨D.keyOf pr.origin, .refund amt x, t⟩ :
            Issued I (Msg M R Nf T) T) ∈ a.log := by
          have := Auth.State.mem_log_of_forged_verified_eq_false hf (by simpa using hk)
          simpa using this
        obtain ⟨g, hg, hgk, hgr, hga, -⟩ := h.base.log_refund _ hlog hk amt x rfl
        exact ⟨g, hg, hgk, hgr.trans hprrec.symm, hga⟩
      have hgr_prec :
          ∀ (hf : (a.verified ⟨D.keyOf pr.origin, .refund amt x, t⟩ true).forged = false),
            KeyLeaked D (D.keyOf pr.origin) ts.log ∨
              ∃ e' ∈ ts.log, match e' with
                | .authorize g => D.keyOf g.rp = D.keyOf pr.origin ∧
                    g.receipt = pr.receipt ∧ g.amount = amt
                | _ => False := by
        intro hf
        by_cases hk : D.keyOf pr.origin ∈ a.corrupted
        · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
        · obtain ⟨g, hg, hgk, hgr, hga⟩ := hgr_of hf hk
          exact Or.inr ⟨.authorize g, h.mem_authorize g hg, hgk, hgr, hga⟩
      exact
        { base := hbase', cor_eq := hcor'
          mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
          mem_present := fun pr' hp => .tail _ (h.mem_present pr' hp)
          mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
          deliver_mem := fun q hq =>
            h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
          mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
          authorize_mem := fun g hg =>
            h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
          mem_update := mem_append_cons h.mem_update ⟨pr, amt, true⟩
          mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
          spend_prec := fun hf => ⟨trivial, h.spend_prec (hf₀ hf)⟩
          spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho (hf₀ hf)⟩
          receipt_prec := fun hf => ⟨trivial, h.receipt_prec (hf₀ hf)⟩
          receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho (hf₀ hf)⟩
          receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec (he₀ he)⟩
          origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho (hf₀ hf)⟩
          refund_prec := fun hf => ⟨fun _ => hgr_prec hf, h.refund_prec (hf₀ hf)⟩
          refund_exact_prec := fun hfix hf => ⟨fun _ => by
            by_cases hk : D.keyOf pr.origin ∈ a.corrupted
            · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
            · obtain ⟨g, hg, hgk, hgr, hga⟩ := hgr_of hf hk
              have hgrp : g.rp = pr.origin := by
                rcases hfix with ho | hinj
                · have h₁ := h.base.session_origin ho _ (h.base.session_of_mem_grants hg)
                  have h₂ := h.base.presented_origin ho pr hprmem
                  dsimp only at h₁
                  rw [hgr] at h₁
                  exact Option.some.inj (h₁.symm.trans h₂)
                · exact hinj hgk
              exact Or.inr ⟨.authorize g, h.mem_authorize g hg, hgrp, hgr, hga⟩,
            h.refund_exact_prec hfix (hf₀ hf)⟩
          pos_update_prec := fun hz hf => ⟨fun _ => hgr_prec hf, h.pos_update_prec hz (hf₀ hf)⟩
          strict_rev_prec := fun hz hn hfix hf => ⟨by
            by_cases hk : D.keyOf pr.origin ∈ a.corrupted
            · exact Or.inl (h.keyLeaked_of_mem_corrupted hk)
            · right
              intro e' he'
              cases e' with
              | authorize g =>
                intro hgrp hgr
                obtain ⟨g', hg', hg'k, hg'r, hg'a⟩ := hgr_of hf hk
                have hgeq : g = g' := h.base.grant_unique hn hfix
                  (h.authorize_mem g he') hg' (by rw [hgrp, hg'k]) (hgr.trans hg'r.symm)
                rw [hgeq, hg'a]
              | _ => trivial,
            h.strict_rev_prec hz hn hfix (hf₀ hf)⟩ }

/-- Every protocol request preserves `TraceInv`. -/
theorem step {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {ts : TraceState M R Nf T} {a a' : AState I K M R Nf T} (h : TraceInv D ts a)
    {q : Query M R Nf T} {resp : q.Resp K} {s' : State M R Nf T}
    (hstep : Step D auth q ts.mem a resp s' a') :
    TraceInv D ⟨s', emitEvents D ts.mem q resp s' ++ ts.log⟩ a' := by
  have hbase' := h.base.step hstep
  have hcor' := corrupted_eq_map_step h.cor_eq hstep
  cases q with
  | challenge r spend maxTopUp =>
    obtain ⟨t, -, rfl, rfl, rfl⟩ := step_challenge hstep
    exact
      { base := hbase', cor_eq := hcor'
        mem_challenge := mem_append_cons h.mem_challenge _
        mem_present := fun pr hp => .tail _ (h.mem_present pr hp)
        mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
        deliver_mem := fun q hq =>
          h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
        mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
        authorize_mem := fun g hg =>
          h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
        mem_update := fun u hu => .tail _ (h.mem_update u hu)
        mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
        spend_prec := fun hf => ⟨trivial, h.spend_prec hf⟩
        spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho hf⟩
        receipt_prec := fun hf => ⟨trivial, h.receipt_prec hf⟩
        receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho hf⟩
        receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec he⟩
        origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho hf⟩
        refund_prec := fun hf => ⟨trivial, h.refund_prec hf⟩
        refund_exact_prec := fun ho hf => ⟨trivial, h.refund_exact_prec ho hf⟩
        pos_update_prec := fun hz hf => ⟨trivial, h.pos_update_prec hz hf⟩
        strict_rev_prec := fun hz hn ho hf => ⟨trivial, h.strict_rev_prec hz hn ho hf⟩ }
  | present _ _ _ _ _ => exact h.step_present_case hstep
  | deliver _ _ => exact h.step_deliver_case hstep
  | authorize r x amt =>
    rcases step_authorize hstep with ⟨rfl, rfl, rfl, -⟩ | ⟨-, t, -, rfl, rfl, rfl⟩
    · exact h
    · exact
        { base := hbase', cor_eq := hcor'
          mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
          mem_present := fun pr hp => .tail _ (h.mem_present pr hp)
          mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
          deliver_mem := fun q hq =>
            h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
          mem_authorize := mem_append_cons h.mem_authorize ⟨r, x, amt, t⟩
          authorize_mem := fun g hg => by
            rcases List.mem_cons.mp hg with hg | hg
            · cases hg; exact List.mem_append_right _ (List.mem_singleton_self _)
            · exact List.mem_append_left _ (h.authorize_mem g hg)
          mem_update := fun u hu => .tail _ (h.mem_update u hu)
          mem_corrupt := fun r' hr => .tail _ (h.mem_corrupt r' hr)
          spend_prec := fun hf => ⟨trivial, h.spend_prec hf⟩
          spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho hf⟩
          receipt_prec := fun hf => ⟨trivial, h.receipt_prec hf⟩
          receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho hf⟩
          receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec he⟩
          origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho hf⟩
          refund_prec := fun hf => ⟨trivial, h.refund_prec hf⟩
          refund_exact_prec := fun ho hf => ⟨trivial, h.refund_exact_prec ho hf⟩
          pos_update_prec := fun hz hf => ⟨trivial, h.pos_update_prec hz hf⟩
          strict_rev_prec := fun hz hn ho hf => ⟨trivial, h.strict_rev_prec hz hn ho hf⟩ }
  | finalize _ _ => exact h.step_finalize_case hstep
  | corrupt r =>
    obtain ⟨-, rfl, rfl⟩ := step_corrupt hstep
    exact
      { base := hbase', cor_eq := hcor'
        mem_challenge := fun c hcm => .tail _ (h.mem_challenge c hcm)
        mem_present := fun pr hp => .tail _ (h.mem_present pr hp)
        mem_deliver := fun q hq => .tail _ (h.mem_deliver q hq)
        deliver_mem := fun q hq =>
          h.deliver_mem q ((List.mem_cons.mp hq).resolve_left (by simp))
        mem_authorize := fun g hg => .tail _ (h.mem_authorize g hg)
        authorize_mem := fun g hg =>
          h.authorize_mem g ((List.mem_cons.mp hg).resolve_left (by simp))
        mem_update := fun u hu => .tail _ (h.mem_update u hu)
        mem_corrupt := fun r' hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact .head _
          · exact .tail _ (h.mem_corrupt r' hr)
        spend_prec := fun hf => ⟨trivial, h.spend_prec hf⟩
        spend_exact_prec := fun ho hf => ⟨trivial, h.spend_exact_prec ho hf⟩
        receipt_prec := fun hf => ⟨trivial, h.receipt_prec hf⟩
        receipt_exact_prec := fun ho hf => ⟨trivial, h.receipt_exact_prec ho hf⟩
        receipt_payload_prec := fun he => ⟨trivial, h.receipt_payload_prec he⟩
        origin_unique_prec := fun ho hf => ⟨trivial, h.origin_unique_prec ho hf⟩
        refund_prec := fun hf => ⟨trivial, h.refund_prec hf⟩
        refund_exact_prec := fun ho hf => ⟨trivial, h.refund_exact_prec ho hf⟩
        pos_update_prec := fun hz hf => ⟨trivial, h.pos_update_prec hz hf⟩
        strict_rev_prec := fun hz hn ho hf => ⟨trivial, h.strict_rev_prec hz hn ho hf⟩ }
  | forge r v =>
    rcases step_forge hstep with ⟨rfl, rfl, rfl, -⟩ | ⟨-, t, -, rfl, rfl, rfl⟩
    · exact h
    · exact h.of_unchanged hbase' hcor' id id

end TraceInv

/-- `TraceInv` holds of every reachable final state of `D.tracedReduction A`. -/
theorem traceInv_of_mem_support {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {A : Adversary K P M R Nf T β} {z : (β × TraceState M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth (D.tracedReduction A)).support) : TraceInv D z.1.2 z.2 :=
  traced_law_invariant (TraceInv D) (TraceInv.init D)
    (fun _ _ _ h _ _ _ hstep => h.step hstep) A z hz

/-! ### Trace-level security bounds -/

section Theorems

variable (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
  (A : Adversary K P M R Nf T β)

/-- A trace property implied by `TraceInv` whenever `a.forged = false` fails with probability at
most `auth.ufAdv (D.reduction A)`. -/
theorem pr_tracedExp_le_ufAdv {Q : List (Event M R Nf T) → Prop} [∀ l, Decidable (Q l)]
    (h : ∀ ts (a : AState I K M R Nf T), TraceInv D ts a → a.forged = false → Q ts.log) :
    Pr[tracedExp D auth (fun ts _ => decide (¬Q ts.log)) A] ≤ auth.ufAdv (D.reduction A) := by
  have hle : Pr[tracedExp D auth (fun ts _ => decide (¬Q ts.log)) A] ≤
      Pr[Auth.exp auth (fun _ a => a.forged) (D.tracedReduction A)] :=
    Auth.pr_exp_mono fun z hz hbad => by
      by_contra hf
      exact of_decide_eq_true hbad (h _ _ (traceInv_of_mem_support hz) (by simpa using hf))
  refine hle.trans_eq ?_
  change (ProbComp.eval (Auth.exp auth (fun _ a => a.forged) (D.tracedReduction A)) true).toReal =
    (ProbComp.eval (Auth.exp auth (fun _ a => a.forged) (D.reduction A)) true).toReal
  rw [eval_tracedExp_auth_eq D auth (fun _ _ a => a.forged) A]

/-- A trace property implied by `TraceInv` whenever `a.eufForged = false` fails with probability at
most `auth.eufAdv (D.reduction A)`. -/
theorem pr_tracedExp_le_eufAdv {Q : List (Event M R Nf T) → Prop} [∀ l, Decidable (Q l)]
    (h : ∀ ts (a : AState I K M R Nf T), TraceInv D ts a → a.eufForged = false → Q ts.log) :
    Pr[tracedExp D auth (fun ts _ => decide (¬Q ts.log)) A] ≤ auth.eufAdv (D.reduction A) := by
  have hle : Pr[tracedExp D auth (fun ts _ => decide (¬Q ts.log)) A] ≤
      Pr[Auth.exp auth (fun _ a => a.eufForged) (D.tracedReduction A)] :=
    Auth.pr_exp_mono fun z hz hbad => by
      by_contra he
      exact of_decide_eq_true hbad (h _ _ (traceInv_of_mem_support hz) (by simpa using he))
  refine hle.trans_eq ?_
  change (ProbComp.eval (Auth.exp auth (fun _ a => a.eufForged)
      (D.tracedReduction A)) true).toReal =
    (ProbComp.eval (Auth.exp auth (fun _ a => a.eufForged) (D.reduction A)) true).toReal
  rw [eval_tracedExp_auth_eq D auth (fun _ _ a => a.eufForged) A]

/-- **Temporal spend-context authenticity (up to shared key)** with strict precedence and
earlier-only per-key `KeyLeaked` escape. -/
theorem spend_context_trace_le :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (SpendContextPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.spend_prec hf

/-- **Temporal spend-context authenticity (exact origin)** with strict precedence and earlier-only
per-key `KeyLeaked` escape. -/
theorem spend_context_exact_trace_le
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (SpendContextExactPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.spend_exact_prec hfix hf

/-- **Temporal S7 (tag-exact, up to shared key)** with strict precedence and earlier-only per-key
`KeyLeaked` escape. -/
theorem S7_trace_le :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (ReceiptPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.receipt_prec hf

/-- **Temporal S7 (tag-exact, exact origin)** with strict precedence and earlier-only per-key
`KeyLeaked` escape. -/
theorem S7_exact_trace_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (ReceiptExactPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.receipt_exact_prec hfix hf

/-- **Temporal S7 (payload-level)** requiring only `eufAdv`, with strict precedence and
earlier-only per-key `KeyLeaked` escape. -/
theorem S7_payload_trace_le :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (ReceiptPayloadPrec D) ts.log)) A] ≤
      auth.eufAdv (D.reduction A) :=
  pr_tracedExp_le_eufAdv D auth A fun _ _ h he => h.receipt_payload_prec he

/-- **Temporal S9 (cross-Relying-Party receipt uniqueness)** with earlier-only per-key `KeyLeaked`
escape (neither Relying Party's key leaked prior to the second delivery). -/
theorem S9_trace_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (OriginUniquePrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.origin_unique_prec hfix hf

/-- **Temporal S10b (up to shared key)** with strict precedence (`authorize` strictly before
`update`) and earlier-only per-key `KeyLeaked` escape. -/
theorem S10b_trace_le :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (RefundPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.refund_prec hf

/-- **Temporal S10b (exact origin)** with strict precedence and earlier-only per-key `KeyLeaked`
escape. -/
theorem S10b_exact_trace_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (RefundExactPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.refund_exact_prec hfix hf

/-- **Temporal S10 (positive updates require an earlier grant)** under `FIX_ZERO_DEFAULT`, with
strict precedence and earlier-only per-key `KeyLeaked` escape. Checks each *individual* positive
update (up to shared key), not cumulative `State.credited` (unlike `S10_game_le` and
`S10_game_nonce_le`). -/
theorem S10_trace_le (hz : D.fixes.zeroDefault = true) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (PositiveUpdatePrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.pos_update_prec hz hf

/-- **Temporal strict revocation** under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, and origin binding:
no individual recorded update exceeds any strictly earlier grant by `u.presentation.origin` for
`u.presentation.receipt` (per-update, not cumulative `State.credited`), unless that key was leaked
strictly before the update, except with probability at most `auth.ufAdv (D.reduction A)`. -/
theorem strict_revocation_trace_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[tracedExp D auth (fun ts _ => decide (¬AllPrec (StrictRevocationPrec D) ts.log)) A] ≤
      auth.ufAdv (D.reduction A) :=
  pr_tracedExp_le_ufAdv D auth A fun _ _ h hf => h.strict_rev_prec hz hn hfix hf

end Theorems

end Invariant

end MoleSpec.Moderation
