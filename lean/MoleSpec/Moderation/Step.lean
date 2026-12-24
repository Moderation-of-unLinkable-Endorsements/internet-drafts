module

public import MoleSpec.Moderation.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# The moderation protocol: steps and experiments

The adversary plays every Client and controls the network. It asks Relying Parties for spend
challenges, presents to Moderators, delivers receipts, has Relying Parties decide refunds, asks
Moderators for updates, and corrupts Relying Parties. `handler` says how the honest parties
answer each of these requests. An honest party authenticates and verifies values through the
interface of an authenticator, which it calls as an oracle: `handler` does not mention any
particular authenticator.

A security experiment for the protocol then needs no new game. Running the protocol in front of
an adversary `A` is itself a program that queries an authenticator: the *reduction*
`Deployment.reduction`. The experiment `exp` is the unforgeability game of the authenticator
played by that reduction, with the outcome decided by a predicate of the honest parties' final
memory. A property of the protocol that can only fail when a forgery is accepted is therefore
bounded by the unforgeability advantage of an explicit adversary, with nothing left to argue.

## Main definitions

* `MoleSpec.Moderation.Query`: the requests of the adversary.
* `MoleSpec.Moderation.handler`: how the honest parties answer.
* `MoleSpec.Moderation.Deployment.reduction`: the protocol and its adversary, as one adversary
  against the authenticator.
* `MoleSpec.Moderation.exp`: a security experiment of the protocol.
* `MoleSpec.Moderation.step`: the law of one request, on the joint state of the honest parties
  and the authenticator's challenger.

## Main results

* `MoleSpec.Moderation.Deployment.isQueryBounded_reduction`: the reduction makes at most two
  authenticator queries for each request of the adversary.
* `MoleSpec.Moderation.mem_support_law`: the reachable final states of an experiment are those
  reachable by the requests of the adversary.
* `MoleSpec.Moderation.law_invariant`: a property that every request preserves holds of every
  reachable final state.
* `MoleSpec.Moderation.pr_exp_le_ufAdv`, `MoleSpec.Moderation.pr_exp_le_eufAdv`,
  `MoleSpec.Moderation.pr_exp_eq_zero`, `MoleSpec.Moderation.pr_exp_eq_one`: an outcome that
  implies a strong (resp. existential) forgery is at most as likely as one; an outcome no
  reachable state produces has probability zero; an outcome every reachable state produces has
  probability one.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T β : Type}

/-! ### Requests -/

/-- The requests of the adversary to the honest Relying Parties and Moderators. -/
inductive Query (M R Nf T : Type) where
  /-- Ask the Relying Party `r` for a spend challenge with the given amounts
  ("Spend Challenge"). -/
  | challenge (r : R) (spend maxTopUp : U16)
  /-- Present, for the origin `origin`, the nullifier `nf` to the Moderator that the spend
  parameters `p` name, with the spend context `ctx` ("Presentation"). With `immediate` the
  Moderator returns an update together with the receipt. -/
  | present (origin : R) (p : SpendParams M R) (ctx : T) (nf : Nf) (immediate : Bool)
  /-- Deliver the receipt `x` to the Relying Party `r`, to open a session ("Presentation"). -/
  | deliver (r : R) (x : Receipt M R Nf T)
  /-- Have the Relying Party `r` decide the refund `amount` for a session it opened on the
  receipt `x`, and return the refund context (`{#rp-initiated-update}`). -/
  | authorize (r : R) (x : Receipt M R Nf T) (amount : U16)
  /-- Ask the Moderator for the update of the presentation with receipt `x`: with a refund and
  its refund context when a Relying Party started the update, and without when the Client
  did ("Update"). -/
  | finalize (x : Receipt M R Nf T) (refund : Option (U16 × T))
  /-- Corrupt the Relying Party `r`: learn the key it shares with its Moderator. (All Moderators
  remain honest in this layer; there is no `CorruptModerator` query.) -/
  | corrupt (r : R)
  /-- Have the corrupted Relying Party `r` authenticate any value `v` under its key (including
  `.receipt`, which is exact for a shared-key MAC and conservative — stronger for the adversary —
  for asymmetric signatures or per-issuer lookup; also covers keyless `Deploy.lookup`). -/
  | forge (r : R) (v : Msg M R Nf T)

/-- The answer to a request: a spend challenge; a receipt, if the presentation is accepted;
whether the session is opened; a refund context, if the refund is granted; the refund of the
update, if there is one; a key; an authenticator, if the Relying Party is corrupted. -/
@[reducible] def Query.Resp (K : Type) : Query M R Nf T → Type
  | .challenge .. => SpendParams M R × T
  | .present .. => Option T
  | .deliver .. => Bool
  | .authorize .. => Option T
  | .finalize .. => Option U16
  | .corrupt _ => K
  | .forge .. => Option T

/-- The interface of the protocol towards the adversary. -/
abbrev Spec (K M R Nf T : Type) : Query M R Nf T → Type := Query.Resp K

/-- The interface of the authenticator that the honest parties call. -/
abbrev AuthSpec (I K M R Nf T : Type) : Auth.Query I (Msg M R Nf T) T → Type :=
  Auth.Spec I K (Msg M R Nf T) T

/-- The state of the authenticator's challenger in an experiment of the protocol. -/
abbrev AState (I K M R Nf T : Type) : Type := Auth.State I K (Msg M R Nf T) T

/-- An adversary against the protocol: a program that receives the authenticator's public
parameters and makes requests. -/
abbrev Adversary (K P M R Nf T β : Type) : Type := P → ProbOracleComp (Spec K M R Nf T) β

/-! ### The honest parties -/

/-- An honest party issues an authenticator for a value under a key index. -/
def issue (i : I) (v : Msg M R Nf T) : ProbOracleComp (AuthSpec I K M R Nf T) T :=
  ProbOracleComp.query (spec := AuthSpec I K M R Nf T) (.issue i v)

/-- An honest party verifies a value against an authenticator under a key index. -/
def verify (i : I) (v : Msg M R Nf T) (t : T) : ProbOracleComp (AuthSpec I K M R Nf T) Bool :=
  ProbOracleComp.query (spec := AuthSpec I K M R Nf T) (.verify i v t)

/-- The key of an index is handed to the adversary. -/
def reveal (i : I) : ProbOracleComp (AuthSpec I K M R Nf T) K :=
  ProbOracleComp.query (spec := AuthSpec I K M R Nf T) (.corrupt i)

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- **The protocol.** How the honest Relying Parties and Moderators answer a request, reading
and updating their memory and calling the authenticator.

* `challenge`: the Relying Party authenticates the parameters of a new challenge.
* `present`: the Moderator makes its checks (`Deployment.PresentOk`), verifies the spend
  context, and returns a receipt.
* `deliver`: the Relying Party makes its checks (`Deployment.DeliverOk`), verifies the receipt,
  and opens a session.
* `authorize`: the Relying Party, for a session without a refund decision, authenticates the
  refund.
* `finalize`: the Moderator finds the presentation of the receipt. With a refund context it
  checks the refund against the spend parameters and verifies the refund context; without one
  it uses the default refund. Then it does its bookkeeping (`Deployment.applyUpdate`).
* `corrupt`, `forge`: the adversary learns a Relying Party's key, and has a corrupted Relying
  Party authenticate any value. -/
def handler (D : Deployment I M R) : (q : Query M R Nf T) →
    StateT (State M R Nf T) (ProbOracleComp (AuthSpec I K M R Nf T)) (q.Resp K)
  | .challenge r spend maxTopUp => fun s => do
    let p := D.nextParams s r spend maxTopUp
    let t ← issue (D.keyOf r) (.spend p)
    pure ((p, t), s.addChallenge ⟨r, p, t⟩)
  | .present o p ctx nf immediate => fun s =>
    if D.PresentOk s o p nf then do
      let ok ← verify (D.keyOf o) (.spend p) ctx
      if ok then do
        let rt ← issue (D.keyOf o) (.receipt ⟨p, ctx, nf⟩)
        pure (some rt, D.present s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ immediate)
      else pure (none, s)
    else pure (none, s)
  | .deliver r x => fun s =>
    if D.DeliverOk s r x then do
      let ok ← verify (D.keyOf r) (.receipt x.spent) x.tag
      if ok then pure (true, s.addSession ⟨r, x⟩) else pure (false, s)
    else pure (false, s)
  | .authorize r x amount => fun s =>
    if s.AuthorizeOk r x then do
      let t ← issue (D.keyOf r) (.refund amount x)
      pure (some t, s.addGrant ⟨r, x, amount, t⟩)
    else pure (none, s)
  | .finalize x refund => fun s =>
    match s.presentationOf x, refund with
    | none, _ => pure (none, s)
    | some pr, none => pure (D.applyUpdate s ⟨pr, D.defaultRefund x.spent.params, false⟩)
    | some pr, some (amount, t) =>
      if Deployment.CapOk amount x.spent.params then do
        let ok ← verify (D.keyOf pr.origin) (.refund amount x) t
        if ok then pure (D.applyUpdate s ⟨pr, amount, true⟩) else pure (none, s)
      else pure (none, s)
  | .corrupt r => fun s => do
    let k ← reveal (D.keyOf r)
    pure (k, s.addCorrupted r)
  | .forge r v => fun s =>
    if r ∈ s.corrupted then do
      let t ← issue (D.keyOf r) v
      pure (some t, s)
    else pure (none, s)

/-! ### Experiments -/

/-- **The reduction.** The adversary against the authenticator that runs the protocol adversary
`A` and plays the honest Relying Parties and Moderators for it, starting from empty memory. Its
queries are the calls of the honest parties, at most two for each request of `A`. It returns
the output of `A` with the honest parties' final memory. -/
def Deployment.reduction (D : Deployment I M R) (A : Adversary K P M R Nf T β) :
    Auth.Adversary I K P (Msg M R Nf T) T (β × State M R Nf T) :=
  fun pub => (ProbOracleComp.simulateState (handler D) (A pub)).run State.init

/-- Answering one request makes at most two queries to the authenticator (`present` verifies a
spend context and issues a receipt; every other request makes at most one query). -/
theorem handler_isQueryBounded (D : Deployment I M R) (q : Query M R Nf T) (s : State M R Nf T) :
    (handler (K := K) D q s).IsQueryBounded 2 := by
  have hq : ∀ {q' : Auth.Query I (Msg M R Nf T) T},
      (ProbOracleComp.query (spec := AuthSpec I K M R Nf T) q').IsQueryBounded 1 :=
    fun {_} => ProbOracleComp.IsQueryBounded.query _
  cases q with
  | challenge r spend maxTopUp =>
    exact (hq.bind fun _ => .pure _ 0).mono (by omega)
  | present o p ctx nf immediate =>
    simp only [handler]
    split_ifs
    · refine hq.bind (m := 1) fun ok => ?_
      split_ifs
      · exact hq.bind (m := 0) fun _ => .pure _ 0
      · exact .pure _ 1
    · exact .pure _ 2
  | deliver r x =>
    simp only [handler]
    split_ifs
    · exact (hq.bind fun ok => by split_ifs <;> exact .pure _ 0).mono (by omega)
    · exact .pure _ 2
  | authorize r x amount =>
    simp only [handler]
    split_ifs
    · exact (hq.bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 2
  | finalize x refund =>
    simp only [handler]
    cases s.presentationOf x with
    | none => exact .pure _ 2
    | some pr =>
      rcases refund with _ | ⟨amount, t⟩
      · exact .pure _ 2
      · dsimp only
        split_ifs
        · exact (hq.bind fun ok => by split_ifs <;> exact .pure _ 0).mono (by omega)
        · exact .pure _ 2
  | corrupt r =>
    exact (hq.bind fun _ => .pure _ 0).mono (by omega)
  | forge r v =>
    simp only [handler]
    split_ifs
    · exact (hq.bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 2

/-- **Query budget of the reduction.** Against an adversary that makes at most `n` protocol
requests, `D.reduction A` makes at most `2 * n` queries to the authenticator. -/
theorem Deployment.isQueryBounded_reduction (D : Deployment I M R) {A : Adversary K P M R Nf T β}
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (D.reduction A pub).IsQueryBounded (2 * n) :=
  ProbOracleComp.simulateState_isQueryBounded (handler D) (handler_isQueryBounded D) (hA pub)
    State.init

variable [DecidableEq I]

/-- A security experiment of the protocol with the authenticator `auth`: run the adversary `A`
against the honest parties, and output whether the predicate `bad` holds of the final memory of
the honest parties and the final state of the authenticator's challenger. -/
def exp (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (bad : State M R Nf T → AState I K M R Nf T → Bool) (A : Adversary K P M R Nf T β) :
    Experiment :=
  Auth.exp auth (fun out a => bad out.2 a) (D.reduction A)

/-- The law of one request on the joint state: the memory of the honest parties and the state
of the authenticator's challenger. -/
noncomputable def step (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (q : Query M R Nf T) :
    StateT (State M R Nf T × AState I K M R Nf T) PMF (q.Resp K) := fun st =>
  (ProbOracleComp.runWith (Auth.step auth) ((handler D q).run st.1) st.2).map
    fun ⟨⟨r, s'⟩, a'⟩ => (r, s', a')

/-- `Step D auth q s a resp s' a'`: the request `q`, made when the honest parties remember `s`
and the authenticator's challenger is in the state `a`, can be answered with `resp` and leave
the honest parties with `s'` and the challenger in `a'`. -/
def Step (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (q : Query M R Nf T) (s : State M R Nf T) (a : AState I K M R Nf T) (resp : q.Resp K)
    (s' : State M R Nf T) (a' : AState I K M R Nf T) : Prop :=
  (resp, s', a') ∈ (step D auth q (s, a)).support

/-- A request is answered by running its handler against the authenticator's challenger. -/
theorem step_iff {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {q : Query M R Nf T} {s s' : State M R Nf T} {a a' : AState I K M R Nf T}
    {resp : q.Resp K} :
    Step D auth q s a resp s' a' ↔
      ((resp, s'), a') ∈ (ProbOracleComp.runWith (Auth.step auth) (handler D q s) a).support := by
  simp only [Step, step, StateT.run, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨⟨r, t⟩, b⟩, h, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact h
  · exact fun h => ⟨((resp, s'), a'), h, rfl⟩

/-- The reachable final states of an experiment are the states that the requests of the
adversary reach from empty memory and fresh keys. -/
theorem mem_support_law {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {A : Adversary K P M R Nf T β} {z : (β × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth (D.reduction A)).support) :
    ∃ pk ∈ (ProbComp.eval auth.keyGen).support,
      (z.1.1, z.1.2, z.2) ∈ (ProbOracleComp.runWith (step D auth) (A pk.1)
        (State.init, Auth.State.init pk.2)).support := by
  obtain ⟨pk, hpk, hrun⟩ := Auth.mem_support_law.mp hz
  refine ⟨pk, hpk, ?_⟩
  unfold Deployment.reduction at hrun
  rw [ProbOracleComp.runWith_simulateState] at hrun
  obtain ⟨⟨out, s, a⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  exact hy

/-- **Invariants.** A property of the joint state that holds of empty memory and fresh keys and
that every request preserves holds of every reachable final state. -/
theorem law_invariant {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    (inv : State M R Nf T → AState I K M R Nf T → Prop)
    (hinit : ∀ keys, inv State.init (Auth.State.init keys))
    (hstep : ∀ (q : Query M R Nf T) s a, inv s a →
      ∀ resp s' a', Step D auth q s a resp s' a' → inv s' a')
    (A : Adversary K P M R Nf T β) :
    ∀ z ∈ (Auth.law auth (D.reduction A)).support, inv z.1.2 z.2 := by
  intro z hz
  obtain ⟨pk, -, hrun⟩ := mem_support_law hz
  exact ProbOracleComp.runWith_invariant (step D auth) (fun st => inv st.1 st.2)
    (fun q st hst r st' h => hstep q st.1 st.2 hst r st'.1 st'.2 h) (A pk.1) _ (hinit pk.2)
    z.1.1 (z.1.2, z.2) hrun

/-- An outcome that, on every reachable final state, implies that a forgery was accepted is at
most as likely as a forgery by the reduction. -/
theorem pr_exp_le_ufAdv {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {bad : State M R Nf T → AState I K M R Nf T → Bool} {A : Adversary K P M R Nf T β}
    (h : ∀ z ∈ (Auth.law auth (D.reduction A)).support,
      bad z.1.2 z.2 = true → z.2.forged = true) :
    Pr[exp D auth bad A] ≤ auth.ufAdv (D.reduction A) :=
  Auth.pr_exp_mono h

/-- An outcome that, on every reachable final state, implies that an existential (value-fresh)
forgery was accepted is at most as likely as an existential forgery by the reduction. -/
theorem pr_exp_le_eufAdv {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {bad : State M R Nf T → AState I K M R Nf T → Bool} {A : Adversary K P M R Nf T β}
    (h : ∀ z ∈ (Auth.law auth (D.reduction A)).support,
      bad z.1.2 z.2 = true → z.2.eufForged = true) :
    Pr[exp D auth bad A] ≤ auth.eufAdv (D.reduction A) :=
  Auth.pr_exp_mono h

/-- An outcome that, on every reachable final state, implies that two `issue` queries on distinct
`(key, value)` pairs returned the same tag is at most as likely as a tag collision by the
reduction. -/
theorem pr_exp_le_collAdv {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {bad : State M R Nf T → AState I K M R Nf T → Bool} {A : Adversary K P M R Nf T β}
    (h : ∀ z ∈ (Auth.law auth (D.reduction A)).support,
      bad z.1.2 z.2 = true → z.2.collided = true) :
    Pr[exp D auth bad A] ≤ auth.collAdv (D.reduction A) :=
  Auth.pr_exp_mono h

/-- An outcome that no reachable final state produces has probability zero. -/
theorem pr_exp_eq_zero {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {bad : State M R Nf T → AState I K M R Nf T → Bool} {A : Adversary K P M R Nf T β}
    (h : ∀ z ∈ (Auth.law auth (D.reduction A)).support, bad z.1.2 z.2 = false) :
    Pr[exp D auth bad A] = 0 :=
  Auth.pr_exp_eq_zero h

/-- An outcome that every reachable final state produces has probability one. -/
theorem pr_exp_eq_one {D : Deployment I M R} {auth : AuthScheme I K P (Msg M R Nf T) T}
    {bad : State M R Nf T → AState I K M R Nf T → Bool} {A : Adversary K P M R Nf T β}
    (h : ∀ z ∈ (Auth.law auth (D.reduction A)).support, bad z.1.2 z.2 = true) :
    Pr[exp D auth bad A] = 1 :=
  Auth.pr_exp_eq_one h

end MoleSpec.Moderation
