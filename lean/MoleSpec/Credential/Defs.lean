module

public import MoleSpec.Architecture
public import MoleSpec.Games

/-!
# Credentials: syntax and games

A Credential is what a Moderator issues to a Client after an Endorsement has been redeemed. It
carries a hidden balance of credits. A presentation reveals a nullifier and a spend amount and
proves that the balance covers the spend; the Moderator records the nullifier, and may answer
with a replacement Credential that carries the change and a refund (Moderator Protocol,
"Issuance", "Presentation" and "Update"; VOLE-ACT, `{#issuance}` and `{#spending}`).

This module fixes the syntax of such a scheme and the games in which its security and privacy
are stated. Balances are those of `MoleSpec.Balance`: natural numbers below `2 ^ w`, where a
spend of `s` followed by a refund of `r` turns `c` into `c - s + r`, provided `s ≤ c` and the
result is below `2 ^ w`. The Moderator Protocol's `balance_width` is `w`; the statements are
proved for every width and so for the 16-bit balances of `MoleSpec.U16`.

## Main definitions

* `MoleSpec.Credential.ActTypes`, `MoleSpec.Credential.ActScheme`: the carrier types and the
  algorithms of a Credential scheme: public parameters, Moderator keys, initial issuance,
  presentation, and the update that issues the replacement.
* `MoleSpec.Credential.ActScheme.Correct`: honest runs succeed and track the balance.
* `MoleSpec.Credential.ActPrivScheme`: a scheme together with a simulator of the Client's
  messages, used to state privacy.
* `MoleSpec.Credential.Ledger`, `MoleSpec.Credential.ModQuery`, `MoleSpec.Credential.modOracle`:
  the books a Moderator keeps, and its three operations as oracle procedures.
* `MoleSpec.Credential.consGame`: credit conservation at one Moderator.
* `MoleSpec.Credential.HonestQuery`, `MoleSpec.Credential.honestGame`: a Moderator serving honest
  Clients whose Credentials leak, the game for revocation.
* `MoleSpec.Credential.BinQuery`, `MoleSpec.Credential.binGame`: the Moderator that only tells
  Clients in good standing from blocked ones.

## Main results

* `MoleSpec.Credential.eval_run_binGame`: the two-valued game is the 16-bit game restricted to
  the balances `1` and `0` and the spend `1`, with the same outcome distribution.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Syntax -/

/-- The carrier types of a Credential scheme. They are bundled so that games and reductions
over the same messages share their types. -/
structure ActTypes : Type 1 where
  /-- Public parameters shared by every party, such as a common reference string. -/
  PP : Type
  /-- A Moderator's public key (`public_key` of a credential key). -/
  PK : Type
  /-- A Moderator's secret key. -/
  SK : Type
  /-- The credential context `ctx_cred`, derived from the `credential_context` of a credential
  key: the epoch or policy that Credentials are issued and presented under. -/
  Ctx : Type
  /-- The challenge a presentation answers (the `challenge_digest` of VOLE-ACT, `{#spending}`). -/
  Chal : Type
  /-- Nullifiers. -/
  Nf : Type
  /-- A Client's stored Credential. -/
  Cred : Type
  /-- A Client's state between an issuance request and its response. -/
  IssueState : Type
  /-- `IssuanceRequest`. -/
  IssueReq : Type
  /-- `IssuanceResponse`. -/
  IssueResp : Type
  /-- A Client's state between a presentation and its update. -/
  PresState : Type
  /-- `PresentationAndUpdate`: a presentation together with the request for a replacement. -/
  Pres : Type
  /-- `Update`: the Moderator's answer to a presentation. -/
  Upd : Type
  /-- The trapdoor of the simulator that states privacy. -/
  SimTrap : Type

/-- A Credential scheme with balances of bit width `w`.

The Moderator runs `keyGen`, `issue`, `verify` and `update`; the Client runs `issueReq`,
`finalizeIssue`, `present` and `finalizeUpdate`. The Moderator issues in two situations, which a
scheme must keep apart: `issue` grants the initial balance of a new Credential (`is_init` is
true), and `update` issues the replacement for a presented one and grants a refund (`is_init` is
false). Every operation is bound to a credential context. -/
structure ActScheme (w : ℕ) (T : ActTypes) where
  /-- Sample the public parameters. -/
  setup : ProbComp T.PP
  /-- Generate a Moderator's key pair. -/
  keyGen : T.PP → ProbComp (T.PK × T.SK)
  /-- The Client asks for a Credential of balance `c` (`IssueRequest`). -/
  issueReq : T.PP → T.PK → T.Ctx → Balance w → ProbComp (T.IssueState × T.IssueReq)
  /-- The Moderator issues a Credential of balance `c` (`IssueResponse`), or refuses. -/
  issue : T.PP → T.SK → T.Ctx → Balance w → T.IssueReq → ProbComp (Option T.IssueResp)
  /-- The Client completes issuance (`FinalizeIssue`), or rejects the response. -/
  finalizeIssue : T.PP → T.PK → T.Ctx → Balance w → T.IssueState → T.IssueResp → Option T.Cred
  /-- The Client presents its Credential, spending `s` credits, and asks for a replacement
  (`SpendRequest`), or reports that the Credential cannot be presented this way: it was not
  issued under this key and context, or its balance does not cover `s`. -/
  present : T.PP → T.PK → T.Ctx → T.Chal → T.Cred → ℕ →
    ProbComp (Option (T.PresState × T.Pres))
  /-- The Moderator checks a presentation and reads off its nullifier and spend amount. Whether
  the nullifier is fresh is for the caller to check and record (`{#spending}`). -/
  verify : T.PP → T.SK → T.Ctx → T.Chal → T.Pres → Option (T.Nf × ℕ)
  /-- The Moderator issues the replacement for a presented Credential with a refund of `r`
  credits (`SpendResponse`), or refuses. -/
  update : T.PP → T.SK → T.Ctx → T.Pres → ℕ → ProbComp (Option T.Upd)
  /-- The Client completes the update (`FinalizeSpend`), or rejects the response. -/
  finalizeUpdate : T.PP → T.PK → T.Ctx → T.PresState → T.Upd → Option T.Cred
  /-- The nullifier a Credential will reveal when it is presented. -/
  nullifier : T.Cred → T.Nf
  /-- The balance of a Credential. -/
  balance : T.Cred → Balance w
  /-- The refund an update announces. It is public: the Moderator chooses it and sends it in
  the clear. -/
  refundOf : T.Upd → ℕ

/-- A scheme is correct, for a notion `Valid` of a Credential in good order, when honest runs
succeed: issuance yields a valid Credential of the granted balance; a valid Credential can be
presented within its balance, and the presentation verifies, revealing the Credential's
nullifier and the amount; and
when the Moderator answers with a refund that `Balance.update` accepts, the Client obtains a
valid Credential of balance `c - s + r`. -/
structure ActScheme.Correct {w : ℕ} {T : ActTypes} (S : ActScheme w T)
    (Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop) : Prop where
  /-- Honest issuance completes for every `c : Balance w`, including `c = 0`. Allowing `c = 0`
  matches the Moderator Protocol's nonnegative `initial_balance` and the two-valued `blocked`
  standing, whereas `draft-authors-mole-vole-act.md` (`{#issuance}`) rejects `T_init = 0`. -/
  issue : ∀ {pp pk sk ctx c st req o}, pp ∈ (ProbComp.eval S.setup).support →
    (pk, sk) ∈ (ProbComp.eval (S.keyGen pp)).support →
    (st, req) ∈ (ProbComp.eval (S.issueReq pp pk ctx c)).support →
    o ∈ (ProbComp.eval (S.issue pp sk ctx c req)).support →
    ∃ resp cred, o = some resp ∧ S.finalizeIssue pp pk ctx c st resp = some cred ∧
      Valid pp pk sk ctx cred ∧ S.balance cred = c
  /-- An honest presentation within the balance is produced and verifies. -/
  present : ∀ {pp pk sk ctx chal cred s o}, Valid pp pk sk ctx cred →
    s ≤ (S.balance cred).val →
    o ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support →
    ∃ ps p, o = some (ps, p) ∧ S.verify pp sk ctx chal p = some (S.nullifier cred, s)
  /-- An honest update completes with the balance `c - s + r`. -/
  update : ∀ {pp pk sk ctx chal cred s r c' ps p o}, Valid pp pk sk ctx cred →
    some (ps, p) ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support →
    (S.balance cred).update s r = some c' →
    o ∈ (ProbComp.eval (S.update pp sk ctx p r)).support →
    ∃ u cred', o = some u ∧ S.refundOf u = r ∧ S.finalizeUpdate pp pk ctx ps u = some cred' ∧
      Valid pp pk sk ctx cred' ∧ S.balance cred' = c'

/-- A Credential scheme with a simulator, used to state privacy. The simulator produces the
Client's messages from what a Moderator sees anyway: the public key, the context, the challenge
and the amounts. It never sees a Credential or which Client is acting. Whether a response is
acceptable is decided from the public transcript. -/
structure ActPrivScheme (w : ℕ) (T : ActTypes) extends ActScheme w T where
  /-- Sample simulated public parameters together with a trapdoor. -/
  simSetup : ProbComp (T.PP × T.SimTrap)
  /-- Simulate an issuance request. -/
  simIssueReq : T.PP → T.SimTrap → T.PK → T.Ctx → Balance w → ProbComp T.IssueReq
  /-- Whether a Client would accept this issuance response to this request. -/
  validIssue : T.PP → T.PK → T.Ctx → Balance w → T.IssueReq → T.IssueResp → Bool
  /-- Simulate a presentation that spends `s`. -/
  simPresent : T.PP → T.SimTrap → T.PK → T.Ctx → T.Chal → ℕ → ProbComp T.Pres
  /-- Whether a Client would accept this update in answer to this presentation, as far as the
  public transcript decides it. The Client also rejects an update whose refund `refundOf`
  would take its balance out of range. -/
  validUpdate : T.PP → T.PK → T.Ctx → T.Pres → T.Upd → Bool

variable {w : ℕ} {T : ActTypes}

/-! ### The Moderator's books -/

/-- What a Moderator records under one key: per credential context, the credits it granted at
initial issuance, the number of completed initial issuances (including zero-balance ones), the
credits it refunded, and the credits spent in presentations it accepted; the nullifiers it
accepted; and the accepted presentations that still await their update. -/
structure Ledger (T : ActTypes) where
  /-- Credits granted at initial issuance, per context. -/
  granted : T.Ctx → ℕ
  /-- Number of completed initial issuances, per context, including issuances of balance zero. -/
  issuedCount : T.Ctx → ℕ
  /-- Credits refunded in updates, per context. -/
  refunded : T.Ctx → ℕ
  /-- Credits spent in accepted presentations, per context. -/
  spent : T.Ctx → ℕ
  /-- The nullifier store: the accepted nullifiers, each with its context. -/
  seen : List (T.Ctx × T.Nf)
  /-- The accepted presentations, in order. An entry is cleared once its update is issued, so
  that a presentation is answered at most once. -/
  pending : List (Option (T.Ctx × T.Pres))

namespace Ledger

/-- The books of a Moderator that has done nothing yet. -/
def empty : Ledger T := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, [], []⟩

variable [DecidableEq T.Ctx]

/-- Record an initial issuance of `c` credits, incrementing `issuedCount` even when `c = 0`. -/
def grant (l : Ledger T) (ctx : T.Ctx) (c : ℕ) : Ledger T :=
  { l with
    granted := Function.update l.granted ctx (l.granted ctx + c)
    issuedCount := Function.update l.issuedCount ctx (l.issuedCount ctx + 1) }

/-- Record an accepted presentation: its nullifier, its amount, and the pending update. -/
def accept (l : Ledger T) (ctx : T.Ctx) (nf : T.Nf) (s : ℕ) (pres : T.Pres) : Ledger T :=
  { l with
    spent := Function.update l.spent ctx (l.spent ctx + s)
    seen := (ctx, nf) :: l.seen
    pending := l.pending ++ [some (ctx, pres)] }

/-- Record the update of the presentation with handle `h`, with a refund of `r` credits. -/
def refund (l : Ledger T) (h : ℕ) (ctx : T.Ctx) (r : ℕ) : Ledger T :=
  { l with
    refunded := Function.update l.refunded ctx (l.refunded ctx + r)
    pending := l.pending.set h none }

/-- Credit is conserved in context `ctx` when the credits spent there do not exceed the credits
granted and refunded there. -/
def Conserved (l : Ledger T) (ctx : T.Ctx) : Prop := l.spent ctx ≤ l.granted ctx + l.refunded ctx

instance (l : Ledger T) (ctx : T.Ctx) : Decidable (l.Conserved ctx) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Whether the Moderator has accepted at least one presentation in context `ctx`, including a
presentation spending zero credits. -/
def HasAccepted (l : Ledger T) (ctx : T.Ctx) : Prop := ∃ nf, (ctx, nf) ∈ l.seen

instance (l : Ledger T) (ctx : T.Ctx) : Decidable (l.HasAccepted ctx) :=
  decidable_of_iff (∃ p ∈ l.seen, p.1 = ctx)
    ⟨fun ⟨⟨_, nf⟩, hp, hc⟩ => ⟨nf, hc ▸ hp⟩, fun ⟨nf, h⟩ => ⟨(ctx, nf), h, rfl⟩⟩

end Ledger

/-- The operations of a Moderator, as an adversary playing every Client may call them. -/
inductive ModQuery (w : ℕ) (T : ActTypes) where
  /-- Initial issuance (`is_init` is true): ask for a Credential of balance `c` in context
  `ctx`. In the protocol the Moderator grants its published `initial_balance`; here the
  adversary chooses the amount, and the Moderator's books record what was granted. -/
  | issue (ctx : T.Ctx) (c : Balance w) (req : T.IssueReq)
  /-- Presentation: submit `pres` in answer to a challenge `chal` that asks for `s` credits. -/
  | spend (ctx : T.Ctx) (chal : T.Chal) (s : ℕ) (pres : T.Pres)
  /-- Update (`is_init` is false): have the Moderator issue the replacement for the accepted
  presentation with handle `h`, with a refund of `r` credits. In the protocol the Moderator
  chooses the refund; here the adversary does, and the books record it. -/
  | refund (h : ℕ) (r : ℕ)

/-- The answer to a Moderator operation: the issuance response; the nullifier and the handle of
an accepted presentation; or the update. -/
abbrev ModQuery.Reply : ModQuery w T → Type
  | .issue .. => Option T.IssueResp
  | .spend .. => Option (T.Nf × ℕ)
  | .refund .. => Option T.Upd

/-- The state of one Moderator: its secret key and its books. -/
structure ModState (T : ActTypes) where
  /-- The Moderator's secret key. -/
  sk : T.SK
  /-- The Moderator's books. -/
  ledger : Ledger T

variable [DecidableEq T.Ctx] [DecidableEq T.Nf]

/-- A Moderator's operations as oracle procedures over its state.

A presentation is accepted when it verifies, states the amount the challenge asked for, and
reveals a nullifier that is not in the store for its context; the nullifier is then recorded in
the same step (VOLE-ACT, `{#spending}`: the check and the record are atomic). An update is
issued at most once per accepted presentation. -/
def modOracle (S : ActScheme w T) (pp : T.PP) :
    (q : ModQuery w T) → StateT (ModState T) ProbComp q.Reply
  | .issue ctx c req => fun st => do
    match ← S.issue pp st.sk ctx c req with
    | none => pure (none, st)
    | some resp => pure (some resp, { st with ledger := st.ledger.grant ctx c.val })
  | .spend ctx chal s pres => fun st =>
    match S.verify pp st.sk ctx chal pres with
    | none => pure (none, st)
    | some (nf, s') =>
      if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then
        pure (some (nf, st.ledger.pending.length),
          { st with ledger := st.ledger.accept ctx nf s pres })
      else pure (none, st)
  | .refund h r => fun st =>
    match st.ledger.pending[h]? with
    | some (some (ctx, pres)) => do
      match ← S.update pp st.sk ctx pres r with
      | none => pure (none, st)
      | some u => pure (some u, { st with ledger := st.ledger.refund h ctx r })
    | _ => pure (none, st)

/-- **The credit conservation game** at one Moderator, for public parameters `pp`. The
adversary receives the Moderator's public key and plays every Client. It names a credential
context at the end and wins when, in that context, the Moderator accepted presentations
spending more credits than it granted and refunded. -/
def consGame (S : ActScheme w T) (pp : T.PP) :
    OracleGame (ModQuery.Reply (w := w) (T := T)) (ModState T) T.PK T.Ctx where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, ⟨sk, Ledger.empty⟩)
  oracle := modOracle S pp
  finish ctx st := !decide (st.ledger.Conserved ctx)

/-! ### Honest Clients whose Credentials leak -/

/-- The operations of the game for revocation. One Moderator serves honest Clients. The
adversary directs them, sees every message, may take any Client's Credential, and may submit
presentations of its own.

Three restrictions apply to this oracle interface: the adversary has no raw `issue` query (even
with `c = 0`), because a raw issuance could choose an arbitrary nullifier and is accounted for in
aggregate by `consGame`; `submit` never issues an `update` (even with `r = 0`), so a maliciously
formed `s = 0` spend followed by an `r = 0` update is likewise left to `consGame`; and `present`
refuses to run when `Balance.update s r = none`. -/
inductive HonestQuery (w : ℕ) (T : ActTypes) where
  /-- A new honest Client obtains a Credential of balance `c` in context `ctx`. -/
  | issue (ctx : T.Ctx) (c : Balance w)
  /-- Honest Client `i` presents, spending `s`, and the Moderator answers with a refund `r`. -/
  | present (i : ℕ) (chal : T.Chal) (s r : ℕ)
  /-- Take the Credential of honest Client `i`. -/
  | reveal (i : ℕ)
  /-- Submit a presentation to the Moderator, in answer to a challenge asking for `s`. -/
  | submit (ctx : T.Ctx) (chal : T.Chal) (s : ℕ) (pres : T.Pres)

/-- The answer to an operation of the game for revocation: the transcript of an honest
issuance; the transcript of an honest presentation and update; a Credential; or whether the
submitted presentation was accepted. -/
abbrev HonestQuery.Reply : HonestQuery w T → Type
  | .issue .. => Option (T.IssueReq × T.IssueResp)
  | .present .. => Option (T.Pres × Option T.Upd)
  | .reveal .. => Option T.Cred
  | .submit .. => Bool

/-- An honest Credential as the game records it: its context, its nullifier and its balance. -/
structure Note (T : ActTypes) where
  /-- The context the Credential was issued in. -/
  ctx : T.Ctx
  /-- The nullifier the Credential reveals when presented. -/
  nf : T.Nf
  /-- The balance of the Credential. -/
  bal : ℕ

/-- The state of the game for revocation. -/
structure HonestState (T : ActTypes) where
  /-- The Moderator's public key. -/
  pk : T.PK
  /-- The Moderator's secret key. -/
  sk : T.SK
  /-- The nullifier store. -/
  seen : List (T.Ctx × T.Nf)
  /-- The honest Clients' Credentials, in order of creation. A Client that has none is `none`. -/
  clients : List (Option (T.Ctx × T.Cred))
  /-- Every Credential an honest Client has held. -/
  notes : List (Note T)
  /-- The submitted presentations the Moderator accepted: context, nullifier and amount. -/
  accepted : List (T.Ctx × T.Nf × ℕ)

/-- A presentation of `s` credits under the nullifier `nf` in context `ctx` is covered when
some honest Credential in `notes` with that context and nullifier has a balance of at least `s`.
In `honestGame` this is evaluated on the final `st.notes` at the end of the run, not when the
presentation was submitted. -/
def Covered (notes : List (Note T)) (ctx : T.Ctx) (nf : T.Nf) (s : ℕ) : Prop :=
  ∃ n ∈ notes, n.ctx = ctx ∧ n.nf = nf ∧ s ≤ n.bal

instance (notes : List (Note T)) (ctx : T.Ctx) (nf : T.Nf) (s : ℕ) :
    Decidable (Covered notes ctx nf s) :=
  inferInstanceAs (Decidable (∃ n ∈ notes, _))

/-- A presentation of `s` credits under the nullifier `nf` in context `ctx` spends from revoked
Credentials when `s` is positive, some honest Credential in `notes` with that context and
nullifier has balance zero, and every honest Credential in `notes` with that context and nullifier
has balance zero. Because `honestGame` evaluates this on the final `st.notes`, a nullifier
collision with a positive-balance honest Credential in the same context (even one issued later)
makes `SpendsRevoked` false; that is why bounds on `SpendsRevoked` carry no nullifier-collision
birthday term. -/
def SpendsRevoked (notes : List (Note T)) (ctx : T.Ctx) (nf : T.Nf) (s : ℕ) : Prop :=
  1 ≤ s ∧ (∃ n ∈ notes, n.ctx = ctx ∧ n.nf = nf) ∧
    ∀ n ∈ notes, n.ctx = ctx → n.nf = nf → n.bal = 0

instance (notes : List (Note T)) (ctx : T.Ctx) (nf : T.Nf) (s : ℕ) :
    Decidable (SpendsRevoked notes ctx nf s) :=
  inferInstanceAs (Decidable (_ ∧ (∃ n ∈ notes, _) ∧ ∀ n ∈ notes, _))

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- A presentation that spends from revoked Credentials is not covered. -/
theorem not_covered_of_spendsRevoked {notes : List (Note T)} {ctx : T.Ctx} {nf : T.Nf} {s : ℕ}
    (h : SpendsRevoked notes ctx nf s) : ¬Covered notes ctx nf s := by
  rintro ⟨n, hn, hctx, hnf, hs⟩
  have := h.2.2 n hn hctx hnf
  have := h.1
  omega

/-- Record that an honest Client holds the Credential `cred` in context `ctx`. -/
def HonestState.addNote (S : ActScheme w T) (st : HonestState T) (ctx : T.Ctx) (cred : T.Cred) :
    HonestState T :=
  { st with notes := ⟨ctx, S.nullifier cred, (S.balance cred).val⟩ :: st.notes }

/-- The operations of the game for revocation as oracle procedures.

An honest issuance runs the Client and the Moderator to completion. An honest presentation is
run only when `Balance.update` accepts the spend and the refund, that is, when the balance
covers the spend and the refund keeps the balance in range; the Moderator verifies it, checks
and records the nullifier, and issues the update with the refund the adversary names, which the
Client finalizes. When `Balance.update s r = none`, `present` refuses and leaves the state
unchanged. A Client whose run fails at any point is left without a Credential. A submitted
presentation is accepted as in `modOracle`, and no update is issued for it (even with `r = 0`).
There is no raw `issue` query (even with `c = 0`). -/
def honestOracle (S : ActScheme w T) (pp : T.PP) :
    (q : HonestQuery w T) → StateT (HonestState T) ProbComp q.Reply
  | .issue ctx c => fun st => do
    let (ist, req) ← S.issueReq pp st.pk ctx c
    match ← S.issue pp st.sk ctx c req with
    | none => pure (none, st)
    | some resp =>
      match S.finalizeIssue pp st.pk ctx c ist resp with
      | none => pure (some (req, resp), { st with clients := st.clients ++ [none] })
      | some cred =>
        pure (some (req, resp),
          { st with clients := st.clients ++ [some (ctx, cred)] }.addNote S ctx cred)
  | .present i chal s r => fun st =>
    match st.clients[i]? with
    | some (some (ctx, cred)) =>
      if ((S.balance cred).update s r).isSome then do
        let st := { st with clients := st.clients.set i none }
        match ← S.present pp st.pk ctx chal cred s with
        | none => pure (none, st)
        | some (ps, pres) =>
        match S.verify pp st.sk ctx chal pres with
        | none => pure (some (pres, none), st)
        | some (nf, s') =>
          if s' = s ∧ (ctx, nf) ∉ st.seen then do
            let st := { st with seen := (ctx, nf) :: st.seen }
            match ← S.update pp st.sk ctx pres r with
            | none => pure (some (pres, none), st)
            | some u =>
              match S.finalizeUpdate pp st.pk ctx ps u with
              | none => pure (some (pres, some u), st)
              | some cred' =>
                pure (some (pres, some u),
                  { st with clients := st.clients.set i (some (ctx, cred')) }.addNote S ctx cred')
          else pure (some (pres, none), st)
      else pure (none, st)
    | _ => pure (none, st)
  | .reveal i => fun st =>
    match st.clients[i]? with
    | some (some (_, cred)) => pure (some cred, st)
    | _ => pure (none, st)
  | .submit ctx chal s pres => fun st =>
    match S.verify pp st.sk ctx chal pres with
    | none => pure (false, st)
    | some (nf, s') =>
      if s' = s ∧ (ctx, nf) ∉ st.seen then
        pure (true, { st with
          seen := (ctx, nf) :: st.seen
          accepted := (ctx, nf, s) :: st.accepted })
      else pure (false, st)

/-- **The game for revocation** at one Moderator, for public parameters `pp`. The outcome is
decided at the end, evaluating `SpendsRevoked` or `Covered` against the *final* list `st.notes` of
Credentials honest Clients have held (so a later honest note colliding on `(ctx, nf)` with
positive balance, or balance at least `s`, falsifies the winning condition). With `zero` set, the
adversary wins when an accepted submission spends at least one credit under the nullifier of
honest Credentials in the same context that all have balance zero (fresh-nullifier forgeries are
excluded). With `zero` unset, it wins when an accepted submission is not covered by any honest
Credential in the same context and nullifier, covering fresh-nullifier forgeries and overspends. -/
def honestGame (S : ActScheme w T) (pp : T.PP) (zero : Bool) :
    OracleGame (HonestQuery.Reply (w := w) (T := T)) (HonestState T) T.PK Unit where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, ⟨pk, sk, [], [], [], []⟩)
  oracle := honestOracle S pp
  finish _ st :=
    if zero then decide (∃ a ∈ st.accepted, SpendsRevoked st.notes a.1 a.2.1 a.2.2)
    else decide (∃ a ∈ st.accepted, ¬Covered st.notes a.1 a.2.1 a.2.2)

/-! ### The two-valued specialization -/

/-- The operations of a Moderator that only tells Clients in good standing from blocked ones
(`MoleSpec.Standing`): every Credential is issued as `ok` or `blocked`, and every presentation
spends one credit. -/
inductive BinQuery (T : ActTypes) where
  /-- Initial issuance with a standing. -/
  | issue (ctx : T.Ctx) (st : Standing) (req : T.IssueReq)
  /-- Presentation. -/
  | present (ctx : T.Ctx) (chal : T.Chal) (pres : T.Pres)
  /-- Update: issue the replacement for the accepted presentation `h` with a standing. -/
  | replace (h : ℕ) (st : Standing)

/-- The 16-bit operation that a two-valued operation stands for: `ok` is the balance `1`,
`blocked` is the balance `0`, and a presentation spends `1`. -/
def BinQuery.toMod : BinQuery T → ModQuery 16 T
  | .issue ctx st req => .issue ctx st.toBalance req
  | .present ctx chal pres => .spend ctx chal 1 pres
  | .replace h st => .refund h st.toBalance.val

/-- The answer to a two-valued operation is the answer to the 16-bit operation it stands for. -/
abbrev BinQuery.Reply (q : BinQuery T) : Type := q.toMod.Reply

/-- What a two-valued Moderator records: per context, how many Credentials it issued as `ok`,
at initial issuance or as a replacement, and how many presentations it accepted. -/
structure BinLedger (T : ActTypes) where
  /-- The number of issuances with standing `ok`, per context. Issuances with standing
  `blocked` are not counted. -/
  okIssued : T.Ctx → ℕ
  /-- The number of accepted presentations, per context. -/
  presented : T.Ctx → ℕ
  /-- The nullifier store. -/
  seen : List (T.Ctx × T.Nf)
  /-- The accepted presentations awaiting their update. -/
  pending : List (Option (T.Ctx × T.Pres))

/-- The state of a two-valued Moderator: its secret key and its books. -/
structure BinState (T : ActTypes) where
  /-- The Moderator's secret key. -/
  sk : T.SK
  /-- The Moderator's books. -/
  ledger : BinLedger T

/-- One if the standing is `ok`, zero if it is `blocked`. -/
def okCount : Standing → ℕ
  | .ok => 1
  | .blocked => 0

/-- The numeric value of a standing's 16-bit balance is `okCount`. -/
@[simp] theorem val_toBalance (st : Standing) : st.toBalance.val = okCount st := by
  cases st <;> rfl

/-- The operations of a two-valued Moderator as oracle procedures, written directly in terms of
standings. -/
def binOracle (S : ActScheme 16 T) (pp : T.PP) :
    (q : BinQuery T) → StateT (BinState T) ProbComp q.Reply
  | .issue ctx sd req => fun st => do
    match ← S.issue pp st.sk ctx sd.toBalance req with
    | none => pure (none, st)
    | some resp =>
      pure (some resp, { st with ledger := { st.ledger with
        okIssued :=
          Function.update st.ledger.okIssued ctx (st.ledger.okIssued ctx + okCount sd) } })
  | .present ctx chal pres => fun st =>
    match S.verify pp st.sk ctx chal pres with
    | none => pure (none, st)
    | some (nf, s') =>
      if s' = 1 ∧ (ctx, nf) ∉ st.ledger.seen then
        pure (some (nf, st.ledger.pending.length), { st with ledger := { st.ledger with
          presented := Function.update st.ledger.presented ctx (st.ledger.presented ctx + 1)
          seen := (ctx, nf) :: st.ledger.seen
          pending := st.ledger.pending ++ [some (ctx, pres)] } })
      else pure (none, st)
  | .replace h sd => fun st =>
    match st.ledger.pending[h]? with
    | some (some (ctx, pres)) => do
      match ← S.update pp st.sk ctx pres (okCount sd) with
      | none => pure (none, st)
      | some u =>
        pure (some u, { st with ledger := { st.ledger with
          okIssued := Function.update st.ledger.okIssued ctx (st.ledger.okIssued ctx + okCount sd)
          pending := st.ledger.pending.set h none } })
    | _ => pure (none, st)

/-- **The two-valued conservation game.** The adversary plays every Client of a Moderator that
issues Credentials as `ok` or `blocked`. It names a context and wins when the Moderator accepted
more presentations there than it issued Credentials as `ok`. -/
def binGame (S : ActScheme 16 T) (pp : T.PP) :
    OracleGame (BinQuery.Reply (T := T)) (BinState T) T.PK T.Ctx where
  init := do
    let (pk, sk) ← S.keyGen pp
    pure (pk, ⟨sk, ⟨fun _ => 0, fun _ => 0, [], []⟩⟩)
  oracle := binOracle S pp
  finish ctx st := !decide (st.ledger.presented ctx ≤ st.ledger.okIssued ctx)

/-- The adversary against the 16-bit game that a two-valued adversary stands for: each
two-valued operation is replaced by the 16-bit operation `BinQuery.toMod`. -/
def binToMod {α : Type} (A : ProbOracleComp (BinQuery.Reply (T := T)) α) :
    ProbOracleComp (ModQuery.Reply (w := 16) (T := T)) α :=
  ProbOracleComp.simulate (fun q : BinQuery T => ProbOracleComp.query q.toMod) A

/-- The books of a two-valued Moderator, read off the books of a 16-bit one: the issuances as
`ok` are the credits granted and refunded, and the presentations are the credits spent. -/
def ModState.toBin (st : ModState T) : BinState T :=
  ⟨st.sk, ⟨fun ctx => st.ledger.granted ctx + st.ledger.refunded ctx, st.ledger.spent,
    st.ledger.seen, st.ledger.pending⟩⟩

/-- Adding `c` to the first of two per-context counts adds `c` to their sum. -/
private theorem update_add_left {α : Type} [DecidableEq α] (f g : α → ℕ) (a : α) (c : ℕ) :
    (fun x => Function.update f a (f a + c) x + g x) =
      Function.update (fun x => f x + g x) a (f a + g a + c) := by
  funext x
  by_cases hx : x = a
  · subst hx
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne hx]

/-- Adding `c` to the second of two per-context counts adds `c` to their sum. -/
private theorem update_add_right {α : Type} [DecidableEq α] (f g : α → ℕ) (a : α) (c : ℕ) :
    (fun x => f x + Function.update g a (g a + c) x) =
      Function.update (fun x => f x + g x) a (f a + g a + c) := by
  funext x
  by_cases hx : x = a
  · subst hx
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne hx]

/-- Each two-valued operation is the 16-bit operation it stands for, read through
`ModState.toBin`: an issuance or a replacement as `ok` grants or refunds one credit, one as
`blocked` grants or refunds none, and a presentation spends one. -/
private theorem map_toBin_modOracle (S : ActScheme 16 T) (pp : T.PP) (q : BinQuery T)
    (st : ModState T) :
    (ProbComp.eval (modOracle S pp q.toMod st)).map (Prod.map id ModState.toBin) =
      ProbComp.eval (binOracle S pp q st.toBin) := by
  cases q with
  | issue ctx sd req =>
    simp only [BinQuery.toMod, modOracle, binOracle, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none =>
      simp only [ProbComp.eval_pure, PMF.pure_map]
      rfl
    | some resp =>
      simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id, ModState.toBin, Ledger.grant,
        val_toBalance, update_add_left]
      rfl
  | present ctx chal pres =>
    have hsk : st.toBin.sk = st.sk := rfl
    simp only [BinQuery.toMod, modOracle, binOracle, hsk]
    cases S.verify pp st.sk ctx chal pres with
    | none =>
      simp only [ProbComp.eval_pure, PMF.pure_map]
      rfl
    | some ns =>
      obtain ⟨nf, s'⟩ := ns
      by_cases hc : s' = 1 ∧ (ctx, nf) ∉ st.ledger.seen
      · have hc' : s' = 1 ∧ (ctx, nf) ∉ st.toBin.ledger.seen := hc
        simp only [ite_eq_left hc, ite_eq_left hc', ProbComp.eval_pure, PMF.pure_map]
        rfl
      · have hc' : ¬(s' = 1 ∧ (ctx, nf) ∉ st.toBin.ledger.seen) := hc
        simp only [ite_eq_right hc, ite_eq_right hc', ProbComp.eval_pure, PMF.pure_map]
        rfl
  | replace h sd =>
    simp only [BinQuery.toMod, modOracle, binOracle, ModState.toBin, val_toBalance]
    rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
    · simp only [ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [ProbComp.eval_pure, PMF.pure_map]
      rfl
    · simp only [ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none =>
        simp only [ProbComp.eval_pure, PMF.pure_map]
        rfl
      | some u =>
        simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id, ModState.toBin, Ledger.refund,
          update_add_right]
        rfl

/-- **The two-valued Credential is an exact specialization of the 16-bit one.** Running a
two-valued adversary against the two-valued game gives the same outcome distribution as running
its translation against the 16-bit conservation game: `ok` is the balance `1`, `blocked` is the
balance `0`, every presentation spends `1`, and the books correspond under `ModState.toBin`. -/
theorem eval_run_binGame (S : ActScheme 16 T) (pp : T.PP)
    (A : T.PK → ProbOracleComp (BinQuery.Reply (T := T)) T.Ctx) :
    ProbComp.eval ((binGame S pp).run A) =
      ProbComp.eval ((consGame S pp).run fun pk => binToMod (A pk)) := by
  -- The translated adversary against the 16-bit game is the two-valued adversary against the
  -- 16-bit game seen through `BinQuery.toMod`.
  have hcomap := OracleGame.eval_run_comap (consGame S pp)
    (fun q : BinQuery T => ProbOracleComp.query q.toMod) A
  -- That game and the two-valued game differ only in how the books are represented.
  refine Eq.trans (Eq.symm ?_) hcomap
  refine OracleGame.eval_run_eq_of_represent _ (binGame S pp) ModState.toBin ?_ ?_ ?_ A
  · simp only [OracleGame.init_comap, consGame, binGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  · intro q st
    simp only [OracleGame.oracleLaw, OracleGame.comap, ProbOracleComp.runState_query]
    exact map_toBin_modOracle S pp q st
  · intro ctx st
    rfl

end MoleSpec.Credential
