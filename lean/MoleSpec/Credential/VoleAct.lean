module

public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.Prims

/-!
# VOLE-ACT as a Credential scheme

VOLE-ACT (`{#overview}`) builds a Credential from a signature scheme, a commitment and a
zero-knowledge proof. A Credential is a commitment to a nullifier, the credential context and a
credit `t`, together with the Moderator's signature on a tag that binds the commitment to a
refund `x`; the balance is `t + x`. To present, the Client reveals the nullifier, commits to a
fresh nullifier and the change `t' = t + x - s`, and proves in zero knowledge that it holds a
signed Credential, that the new commitment opens to the change, and that the amounts add up over
the integers. The Moderator answers by signing a tag on the new commitment.

This module writes that scheme against the primitives of `MoleSpec.Credential.Prims`, in the
salted form with proof-free issuance:

* The tag the Moderator signs is `(commitment, salt, is_init, ctx_cred, amount)`. The Moderator
  draws the salt afresh for every signature. The flag `is_init` tells an initial issuance from an
  update, and the amount is the initial balance for the former and the refund for the latter.
* An issuance request is a commitment with no proof. The initial balance is carried by the tag,
  and the presentation proves that a Credential signed with `is_init` set commits to the credit
  zero.
* The credential context is bound twice, in the commitment and in the tag.

Three of these bindings can be switched off with `Binding`, to obtain the weakened schemes that
`MoleSpec.Credential.Attacks` breaks; `Binding.full` is the scheme itself.

## Main definitions

* `MoleSpec.Credential.VoleActTypes`, `MoleSpec.Credential.VoleActPrims`: the carrier types and
  the three primitives.
* `MoleSpec.Credential.Binding`: which bindings the scheme enforces.
* `MoleSpec.Credential.SpendStmt`, `MoleSpec.Credential.SpendWit`,
  `MoleSpec.Credential.spendRel`: the statement, the witness and the relation of a presentation
  (VOLE-ACT, `{#spending}`, `SpendRelation`, constraints V1 to V4).
* `MoleSpec.Credential.voleAct`: the scheme, with its simulator.

## Main results

* `MoleSpec.Credential.spendRel_of_spendOk`: the witness an honest Client builds satisfies the
  relation.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Types and primitives -/

/-- The carrier types of VOLE-ACT. -/
structure VoleActTypes : Type 1 where
  /-- Commitment keys. -/
  CK : Type
  /-- Commitments. -/
  Com : Type
  /-- Commitment openings. -/
  Opn : Type
  /-- The Moderator's public signature keys. -/
  SPK : Type
  /-- The Moderator's secret signature keys. -/
  SSK : Type
  /-- Signatures. -/
  Sg : Type
  /-- Reference strings of the proof system. -/
  CRS : Type
  /-- Trapdoors of the proof system. -/
  Trap : Type
  /-- Proofs. -/
  Pi : Type
  /-- Credential contexts. -/
  Ctx : Type
  /-- Challenges. -/
  Chal : Type
  /-- Nullifiers. -/
  Nf : Type
  /-- The salts the Moderator draws for its signatures. -/
  Salt : Type

/-- What a commitment commits to: a nullifier, the credential context, and a credit. -/
abbrev ComMsg (V : VoleActTypes) : Type := V.Nf × V.Ctx × ℕ

/-- The tag the Moderator signs: a commitment, a salt, the flag `is_init`, the credential
context, and an amount, which is the initial balance when `is_init` is set and the refund
otherwise. -/
abbrev TagMsg (V : VoleActTypes) : Type := V.Com × V.Salt × Bool × V.Ctx × ℕ

/-- The statement of a presentation (`SpendRelation`, instance): the commitment key, the
Moderator's public key, the credential context, the challenge the proof is bound to, the
nullifier of the presented Credential, the amount spent, and the commitment to the change. -/
structure SpendStmt (V : VoleActTypes) where
  /-- The commitment key. -/
  ck : V.CK
  /-- The Moderator's public key. -/
  pk : V.SPK
  /-- The credential context. -/
  ctx : V.Ctx
  /-- The challenge. -/
  chal : V.Chal
  /-- The nullifier of the presented Credential. -/
  nf : V.Nf
  /-- The credits spent. -/
  s : ℕ
  /-- The commitment to the updated state. -/
  com' : V.Com

/-- The witness of a presentation (`SpendRelation`, witness): the presented Credential, and the
opening of the commitment to the change. -/
structure SpendWit (V : VoleActTypes) where
  /-- The credit of the presented Credential. -/
  t : ℕ
  /-- The opening of its commitment. -/
  opn : V.Opn
  /-- The salt of its tag. -/
  salt : V.Salt
  /-- The flag `is_init` of its tag. -/
  isInit : Bool
  /-- The amount of its tag: the refund it carries, or its initial balance. -/
  x : ℕ
  /-- The Moderator's signature on its tag. -/
  sig : V.Sg
  /-- The nullifier of the updated state. -/
  nf' : V.Nf
  /-- The credit of the updated state. -/
  t' : ℕ
  /-- The opening of the commitment to the updated state. -/
  opn' : V.Opn

/-- The three primitives of VOLE-ACT. -/
structure VoleActPrims (V : VoleActTypes) where
  /-- The commitment `Com` (`{#commitment}`). -/
  com : HashCommitment V.CK (ComMsg V) V.Com V.Opn
  /-- The signature scheme with which the Moderator certifies tags. -/
  sig : Signature.Scheme V.SPK V.SSK (TagMsg V) V.Sg
  /-- The proof system for the presentation relation. -/
  nizk : CRSNIZK V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi

/-- Which bindings the scheme enforces. Each field switches one binding on. -/
structure Binding where
  /-- The tag binds the flag `is_init`. -/
  init : Bool
  /-- The commitment and the tag bind the credential context. -/
  ctx : Bool
  /-- The amounts of a presentation add up over the integers and the change is in range. When
  this is off they only add up modulo `2 ^ w`. -/
  range : Bool
  deriving DecidableEq

/-- Every binding enforced: the scheme as specified. -/
def Binding.full : Binding := ⟨true, true, true⟩

variable {V : VoleActTypes} [Inhabited V.Ctx]

/-- The message committed to for a nullifier, a context and a credit. Without the context
binding the context is replaced by a fixed value. -/
def comMsg (b : Binding) (nf : V.Nf) (ctx : V.Ctx) (t : ℕ) : ComMsg V :=
  (nf, if b.ctx then ctx else default, t)

/-- The tag for a commitment, a salt, the flag `is_init`, a context and an amount. Without the
`is_init` binding the flag is replaced by a fixed value, and without the context binding the
context is. -/
def tagMsg (b : Binding) (c : V.Com) (salt : V.Salt) (isInit : Bool) (ctx : V.Ctx) (x : ℕ) :
    TagMsg V :=
  (c, salt, b.init && isInit, if b.ctx then ctx else default, x)

/-! ### The presentation relation -/

/-- **The presentation relation** (`SpendRelation`) for balances of width `w`:

* V1: the Moderator signed the tag of the presented state, whose commitment opens to the
  revealed nullifier, the context and the credit `t`;
* V2: the new commitment opens to the new nullifier, the context and the credit `t'`;
* a state signed with `is_init` set commits to the credit zero, so that its balance is the
  initial balance in its tag;
* V3 and V4: `t + x = t' + s` over the integers, and `t'` is below `2 ^ w`. Without the range
  binding the amounts are only compared modulo `2 ^ w`. -/
def spendRel (w : ℕ) (b : Binding) (P : VoleActPrims V) (wt : SpendWit V) (st : SpendStmt V) :
    Prop :=
  P.sig.verify st.pk
      (tagMsg b (P.com.com st.ck (comMsg b st.nf st.ctx wt.t) wt.opn) wt.salt wt.isInit st.ctx
        wt.x) wt.sig = true ∧
    st.com' = P.com.com st.ck (comMsg b wt.nf' st.ctx wt.t') wt.opn' ∧
    (wt.isInit = true → wt.t = 0) ∧
    if b.range then wt.t + wt.x = wt.t' + st.s ∧ wt.t' < 2 ^ w
    else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w

instance [DecidableEq V.Com] (w : ℕ) (b : Binding) (P : VoleActPrims V) (wt : SpendWit V)
    (st : SpendStmt V) : Decidable (spendRel w b P wt st) := by
  unfold spendRel
  infer_instance

/-! ### The scheme -/

/-- A Client's stored Credential (the token `(nf, t, r, x, s)` of VOLE-ACT, with its commitment
and the salt and flag of its tag). Its balance is `t + x`. -/
structure VCred (V : VoleActTypes) where
  /-- The nullifier. -/
  nf : V.Nf
  /-- The committed credit. -/
  t : ℕ
  /-- The opening of the commitment. -/
  opn : V.Opn
  /-- The commitment. -/
  com : V.Com
  /-- The salt of the tag. -/
  salt : V.Salt
  /-- The flag `is_init` of the tag. -/
  isInit : Bool
  /-- The amount of the tag. -/
  x : ℕ
  /-- The Moderator's signature on the tag. -/
  sig : V.Sg

/-- A Client's state between an issuance request and its response (`pending_token`): the
nullifier, the opening and the commitment it sent. -/
structure VIssueState (V : VoleActTypes) where
  /-- The nullifier of the Credential being issued. -/
  nf : V.Nf
  /-- The opening of the commitment. -/
  opn : V.Opn
  /-- The commitment sent to the Moderator. -/
  com : V.Com

/-- A presentation on the wire (`SpendRequest`): the nullifier, the amount, the commitment to
the updated state, and the proof. -/
abbrev VPres (V : VoleActTypes) : Type := V.Nf × ℕ × V.Com × V.Pi

/-- A Client's state between a presentation and its update (`pending_spend`): the updated
state it committed to, and the presentation it sent, which a Client keeps so that it can send it
again. -/
structure VPresState (V : VoleActTypes) where
  /-- The nullifier of the updated state. -/
  nf' : V.Nf
  /-- The credit of the updated state. -/
  t' : ℕ
  /-- The opening of the commitment to the updated state. -/
  opn' : V.Opn
  /-- The commitment to the updated state. -/
  com' : V.Com
  /-- The presentation sent to the Moderator. -/
  pres : VPres V

/-- The types of VOLE-ACT as a Credential scheme. The public parameters are a commitment key
and a reference string. A Moderator's secret key contains its public key, with which it verifies
presentations: VOLE-ACT is publicly verifiable. An issuance request is a commitment, and an
update is a refund, a salt and a signature. -/
abbrev voleActTypes (V : VoleActTypes) : ActTypes where
  PP := V.CK × V.CRS
  PK := V.SPK
  SK := V.SPK × V.SSK
  Ctx := V.Ctx
  Chal := V.Chal
  Nf := V.Nf
  Cred := VCred V
  IssueState := VIssueState V
  IssueReq := V.Com
  IssueResp := V.Salt × V.Sg
  PresState := VPresState V
  Pres := VPres V
  Upd := ℕ × V.Salt × V.Sg
  SimTrap := V.Trap

/-- The part of the check before a presentation that does not involve the opening: the
Moderator's signature on the Credential's tag is valid for this key and context, a state signed
with `is_init` set has credit zero, the balance covers `s`, and the change is in range. -/
def credOk (w : ℕ) (b : Binding) (P : VoleActPrims V) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Prop :=
  P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx cred.x) cred.sig = true ∧
    (cred.isInit = true → cred.t = 0) ∧ s ≤ cred.t + cred.x ∧ cred.t + cred.x - s < 2 ^ w

instance (w : ℕ) (b : Binding) (P : VoleActPrims V) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Decidable (credOk w b P pk ctx cred s) := by
  unfold credOk
  infer_instance

/-- An honest Client presents a Credential for `s` credits only if its commitment is the
commitment to its nullifier, this context and its credit, and `credOk` holds (`SpendRequest`,
steps 2 to 5: the token was issued by this Moderator for this context, the balance suffices, and
the change does not overflow). -/
def spendOk (w : ℕ) (b : Binding) (P : VoleActPrims V) (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Prop :=
  cred.com = P.com.com ck (comMsg b cred.nf ctx cred.t) cred.opn ∧ credOk w b P pk ctx cred s

instance [DecidableEq V.Com] (w : ℕ) (b : Binding) (P : VoleActPrims V) (ck : V.CK)
    (pk : V.SPK) (ctx : V.Ctx) (cred : VCred V) (s : ℕ) :
    Decidable (spendOk w b P ck pk ctx cred s) := by
  unfold spendOk
  infer_instance

/-- The statement of the presentation of `cred` for `s` credits with new commitment `c'`. -/
def spendStmt (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ)
    (c' : V.Com) : SpendStmt V :=
  ⟨ck, pk, ctx, chal, cred.nf, s, c'⟩

/-- The witness of the presentation of `cred` for `s` credits with new nullifier `nf'` and new
opening `o'`. -/
def spendWit (cred : VCred V) (s : ℕ) (nf' : V.Nf) (o' : V.Opn) : SpendWit V :=
  ⟨cred.t, cred.opn, cred.salt, cred.isInit, cred.x, cred.sig, nf', cred.t + cred.x - s, o'⟩

/-- The witness an honest Client builds satisfies the presentation relation. -/
theorem spendRel_of_spendOk {w : ℕ} {b : Binding} {P : VoleActPrims V} {ck : V.CK} {pk : V.SPK}
    {ctx : V.Ctx} {cred : VCred V} {s : ℕ} (h : spendOk w b P ck pk ctx cred s) (chal : V.Chal)
    (nf' : V.Nf) (o' : V.Opn) :
    spendRel w b P (spendWit cred s nf' o')
      (spendStmt ck pk ctx chal cred s
        (P.com.com ck (comMsg b nf' ctx (cred.t + cred.x - s)) o')) := by
  obtain ⟨hcom, hsig, hinit, hs, hlt⟩ := h
  refine ⟨?_, rfl, hinit, ?_⟩
  · simpa only [spendWit, spendStmt, ← hcom] using hsig
  · simp only [spendWit, spendStmt]
    split
    · exact ⟨by omega, hlt⟩
    · rw [Nat.sub_add_cancel hs]

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The message that simulated commitments commit to. -/
def dummyMsg (V : VoleActTypes) [Inhabited V.Ctx] [Inhabited V.Nf] : ComMsg V :=
  (default, default, 0)

/-- **VOLE-ACT** with balances of width `w`, with the bindings `b`, over the primitives `P`,
together with its simulator.

* `setup` samples the commitment key and the reference string.
* Issuance (`{#issuance}`, proof-free): the Client commits to a fresh nullifier, the context
  and the credit zero; the Moderator draws a salt and signs the tag with `is_init` set and the
  initial balance; the Client checks the signature.
* Presentation (`{#spending}`): the Client checks `spendOk`, draws a new nullifier and opening,
  commits to the change, and proves `spendRel`. The Moderator verifies the proof and reads off
  the nullifier and the amount.
* Update: the Moderator draws a salt and signs the tag of the new commitment with `is_init`
  unset and the refund; the Client checks the signature and that the new balance is in range.
* The simulator commits to `dummyMsg`, draws a fresh nullifier for every presentation, and
  simulates the proof. It judges responses by the signature checks alone. -/
noncomputable def voleAct (w : ℕ) (b : Binding) (P : VoleActPrims V) :
    ActPrivScheme w (voleActTypes V) where
  setup := P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs => pure (ck, crs)
  keyGen _ := P.sig.keyGen >>= fun keys => pure (keys.1, (keys.1, keys.2))
  issueReq pp _ ctx _ :=
    ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
      pure (⟨nf, o, P.com.com pp.1 (comMsg b nf ctx 0) o⟩, P.com.com pp.1 (comMsg b nf ctx 0) o)
  issue _ sk ctx c req :=
    ProbComp.uniform V.Salt >>= fun salt =>
      P.sig.sign sk.2 (tagMsg b req salt true ctx c.val) >>= fun σ => pure (some (salt, σ))
  finalizeIssue _ pk ctx c ist resp :=
    if P.sig.verify pk (tagMsg b ist.com resp.1 true ctx c.val) resp.2 then
      some ⟨ist.nf, 0, ist.opn, ist.com, resp.1, true, c.val, resp.2⟩
    else none
  present pp pk ctx chal cred s :=
    if spendOk w b P pp.1 pk ctx cred s then
      ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
        P.nizk.prove pp.2
          (spendStmt pp.1 pk ctx chal cred s
            (P.com.com pp.1 (comMsg b nf' ctx (cred.t + cred.x - s)) o'))
          (spendWit cred s nf' o') >>= fun π =>
          pure (some
            (⟨nf', cred.t + cred.x - s, o',
                P.com.com pp.1 (comMsg b nf' ctx (cred.t + cred.x - s)) o',
                (cred.nf, s, P.com.com pp.1 (comMsg b nf' ctx (cred.t + cred.x - s)) o', π)⟩,
              (cred.nf, s, P.com.com pp.1 (comMsg b nf' ctx (cred.t + cred.x - s)) o', π)))
    else pure none
  verify pp sk ctx chal pres :=
    if P.nizk.verify pp.2 ⟨pp.1, sk.1, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩ pres.2.2.2 then
      some (pres.1, pres.2.1)
    else none
  update _ sk ctx pres r :=
    ProbComp.uniform V.Salt >>= fun salt =>
      P.sig.sign sk.2 (tagMsg b pres.2.2.1 salt false ctx r) >>= fun σ =>
        pure (some (r, salt, σ))
  finalizeUpdate _ pk ctx ps u :=
    if P.sig.verify pk (tagMsg b ps.com' u.2.1 false ctx u.1) u.2.2 = true ∧
        ps.t' + u.1 < 2 ^ w then
      some ⟨ps.nf', ps.t', ps.opn', ps.com', u.2.1, false, u.1, u.2.2⟩
    else none
  nullifier cred := cred.nf
  balance cred :=
    if h : cred.t + cred.x < 2 ^ w then ⟨cred.t + cred.x, h⟩ else ⟨0, Nat.two_pow_pos w⟩
  refundOf u := u.1
  simSetup := P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct => pure ((ck, ct.1), ct.2)
  simIssueReq pp _ _ _ _ := P.com.openGen >>= fun o => pure (P.com.com pp.1 (dummyMsg V) o)
  validIssue _ pk ctx c req resp := P.sig.verify pk (tagMsg b req resp.1 true ctx c.val) resp.2
  simPresent pp td pk ctx chal s :=
    ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
      P.nizk.simProve pp.2 td ⟨pp.1, pk, ctx, chal, nf, s, P.com.com pp.1 (dummyMsg V) o⟩ >>=
        fun π => pure (nf, s, P.com.com pp.1 (dummyMsg V) o, π)
  validUpdate _ pk ctx pres u :=
    P.sig.verify pk (tagMsg b pres.2.2.1 u.2.1 false ctx u.1) u.2.2

end MoleSpec.Credential
