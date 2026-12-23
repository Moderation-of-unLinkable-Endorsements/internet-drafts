module

public import MoleSpec.Credential.Security
public import MoleSpec.Credential.VoleAct
import CslibFrontier.Tactic.SuppCases

/-!
# Credit conservation for VOLE-ACT

This module bounds `actConservationAdv` for VOLE-ACT with all bindings enabled (`Binding.full`),
for every balance width `w` (in particular `w = 16`, `MoleSpec.U16`).

The proof runs in two stages:

1. **Offline accounting (`sum_spent_le_of_wits`, `ConsLog.Sound.conserved`).** Suppose every
   accepted presentation comes with a valid witness of `spendRel w .full P`, no two openings of
   one commitment disagree, every presented tag was signed by the Moderator, and the update tags
   answer distinct accepted presentations. Distinctness of `(ctx, nf)` across accepted
   presentations and commitment binding make the presented tags pairwise distinct, so the sum of
   their balances `t + x` is at most the sum of the values of all signed tags. Because `is_init`
   forces `t = 0` on initial issuances and binding matches each update tag's `t` to its parent
   presentation's change `t'`, summing `t + x = t' + s` over every context cancels the change
   terms and leaves `spent ≤ granted + refunded`.
2. **Online reductions (`actConservationAdv_voleAct_le`).** First replace the honest reference
   string by a simulated one, paying `CRSNIZK.crsAdvantage` for `consCrsDist`. Then run the
   Moderator around the signing oracle of `sigGame` while recording `ConsLog` (`consLogRed`). On
   every run, `ConsInv` holds, so a violation of conservation implies that either an accepted
   proof escapes the extractor (`consKsReduction`), an extracted witness carries a signature on an
   unsigned tag (`consSigReduction`, making at most one signing query per query of the adversary),
   or two extracted openings collide (`consBindReduction`).

The extraction, forgery-search, collision-search, and reference-string-hop helpers in this module
are also shared with `MoleSpec.Credential.Discharge.Revocation`.

## Main definitions

* `MoleSpec.Credential.ConsLog`, `MoleSpec.Credential.ConsLog.Sound`: the Moderator's transcript
  and its consistency with `Ledger`.
* `MoleSpec.Credential.consCrsDist`, `MoleSpec.Credential.consKsReduction`,
  `MoleSpec.Credential.consSigReduction`, `MoleSpec.Credential.consBindReduction`: the four
  explicit reductions.

## Main results

* `MoleSpec.Credential.sum_spent_le_of_wits`: the offline conservation inequality.
* `MoleSpec.Credential.ConsLog.Sound.conserved`: a consistent transcript with no escape, forgery,
  or collision conserves credit in every context.
* `MoleSpec.Credential.actConservationAdv_voleAct_le`: the concrete bound on
  `actConservationAdv` for VOLE-ACT.
* `MoleSpec.Credential.isQueryBounded_consSigReduction`: `consSigReduction` makes at most as many
  signing queries as the adversary makes Moderator queries.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Lists -/

/-- The sum of a function with natural values over a list is monotone in the list, up to
reordering. -/
private theorem sum_map_le_of_subperm {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂)
    (f : α → ℕ) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hperm, hsub⟩ := h
  rw [← (hperm.map f).sum_eq]
  exact (hsub.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- Clearing the entry `some a` of a list of optional values removes one copy of `g a` from the
images of its entries. -/
private theorem perm_filterMap_set_none {α β : Type} (g : α → β) (a : α) :
    ∀ (l : List (Option α)) (h : ℕ), l[h]? = some (some a) →
      (g a :: (l.set h none).filterMap (Option.map g)).Perm (l.filterMap (Option.map g))
  | [], h, hl => by simp at hl
  | x :: l, 0, hl => by
    obtain rfl : x = some a := by simpa using hl
    simp
  | x :: l, h + 1, hl => by
    have ih := perm_filterMap_set_none g a l h (by simpa using hl)
    cases x with
    | none => simpa using ih
    | some b =>
      simp only [List.set_cons_succ, List.filterMap_cons, Option.map_some]
      exact (List.Perm.swap _ _ _).trans (ih.cons _)

variable {V : VoleActTypes}

/-! ### The transcript of a Moderator -/

/-- What the Moderator of the reduction remembers: its public key, its books, the tags it had
signed, newest first, and the statements and proofs of the presentations it accepted, newest
first. -/
structure ConsLog (V : VoleActTypes) where
  /-- The Moderator's public key. -/
  pk : V.SPK
  /-- The Moderator's books. -/
  ledger : Ledger (voleActTypes V)
  /-- The tags the Moderator had signed. -/
  tags : List (TagMsg V)
  /-- The statements and proofs of the accepted presentations. -/
  spends : List (SpendStmt V × V.Pi)

/-- The amount of a signed tag, counted when the tag has the flag `isInit` and the context
`ctx`. -/
def tagCredit [DecidableEq V.Ctx] (isInit : Bool) (ctx : V.Ctx) (τ : TagMsg V) : ℕ :=
  if τ.2.2.1 = isInit ∧ τ.2.2.2.1 = ctx then τ.2.2.2.2 else 0

/-- The context and the commitment of every tag signed in an update. -/
def refundKeys (tags : List (TagMsg V)) : List (V.Ctx × V.Com) :=
  (tags.filter fun τ => !τ.2.2.1).map fun τ => (τ.2.2.2.1, τ.1)

/-- The context and the new commitment of every accepted presentation that awaits its
update. -/
def pendingKeys (pending : List (Option (V.Ctx × VPres V))) : List (V.Ctx × V.Com) :=
  pending.filterMap (Option.map fun cp => (cp.1, cp.2.2.2.1))

/-! ### Extracted witnesses -/

/-- A commitment together with a message and an opening for it. -/
abbrev Opening (V : VoleActTypes) : Type := V.Com × ComMsg V × V.Opn

/-- The tag of the Credential that a witness presents: the tag on which the witness holds a
signature. -/
def inTag (P : VoleActPrims V) (p : SpendStmt V × SpendWit V) : TagMsg V :=
  (P.com.com p.1.ck (p.1.nf, p.1.ctx, p.2.t) p.2.opn, p.2.salt, p.2.isInit, p.1.ctx, p.2.x)

/-- The opening of the commitment of the Credential that a witness presents. -/
def inOpening (P : VoleActPrims V) (p : SpendStmt V × SpendWit V) : Opening V :=
  (P.com.com p.1.ck (p.1.nf, p.1.ctx, p.2.t) p.2.opn, (p.1.nf, p.1.ctx, p.2.t), p.2.opn)

/-- The opening of the new commitment of a presentation that its witness names. -/
def outOpening (p : SpendStmt V × SpendWit V) : Opening V :=
  (p.1.com', (p.2.nf', p.1.ctx, p.2.t'), p.2.opn')

/-- Every opening that a list of statements with witnesses names. -/
def openings (P : VoleActPrims V) (wits : List (SpendStmt V × SpendWit V)) : List (Opening V) :=
  wits.map (inOpening P) ++ wits.map outOpening

/-- The statements whose proofs the extractor opens, each with the valid witness found. -/
def extractWits [Inhabited V.Ctx] [DecidableEq V.Com] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (spends : List (SpendStmt V × V.Pi)) : List (SpendStmt V × SpendWit V) :=
  spends.filterMap fun x =>
    (E crs td x.1 x.2).bind fun wt => if spendRel w .full P wt x.1 then some (x.1, wt) else none

/-- An extracted witness satisfies the presentation relation, and its statement was accepted
with some proof. -/
theorem of_mem_extractWits [Inhabited V.Ctx] [DecidableEq V.Com] {w : ℕ} {P : VoleActPrims V}
    {E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi} {crs : V.CRS} {td : V.Trap}
    {spends : List (SpendStmt V × V.Pi)} {p : SpendStmt V × SpendWit V}
    (hp : p ∈ extractWits w P E crs td spends) :
    (∃ π, (p.1, π) ∈ spends) ∧ spendRel w .full P p.2 p.1 := by
  obtain ⟨x, hx, hpx⟩ := List.mem_filterMap.mp hp
  obtain ⟨wt, -, hwt⟩ := Option.bind_eq_some_iff.mp hpx
  split at hwt
  · rename_i hrel
    obtain rfl : (x.1, wt) = p := Option.some.inj hwt
    exact ⟨⟨x.2, hx⟩, hrel⟩
  · exact absurd hwt (by simp)

/-- If every accepted proof verifies and none escapes the extractor, the extractor finds a
valid witness for every accepted statement, in order. -/
theorem map_fst_extractWits [Inhabited V.Ctx] [DecidableEq V.Com] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap) :
    ∀ spends : List (SpendStmt V × V.Pi),
      (∀ x ∈ spends, P.nizk.verify crs x.1 x.2 = true) →
      (spends.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2) = false →
      (extractWits w P E crs td spends).map Prod.fst = spends.map Prod.fst
  | [], _, _ => rfl
  | x :: spends, hverify, hks => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hks
    have ih := map_fst_extractWits w P E crs td spends
      (fun y hy => hverify y (List.mem_cons_of_mem _ hy)) hks.2
    have hx := hks.1
    simp only [Escapes, hverify x List.mem_cons_self, Bool.true_and, Bool.not_eq_false',
      Option.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨wt, hwt, hrel⟩ := hx
    simp only [extractWits, List.filterMap_cons, hwt, Option.bind_some, ite_eq_left hrel,
      List.map_cons] at ih ⊢
    rw [ih]

/-! ### Forgeries and collisions among the extracted witnesses -/

/-- The first extracted witness, if any, that presents a Credential whose tag is not among the
signed tags, as that tag with the signature the witness holds on it. -/
def findForgery [DecidableEq V.Com] [DecidableEq V.Salt] [DecidableEq V.Ctx] (P : VoleActPrims V)
    (tags : List (TagMsg V)) (wits : List (SpendStmt V × SpendWit V)) :
    Option (TagMsg V × V.Sg) :=
  (wits.map fun p => (inTag P p, p.2.sig)).find? fun c => decide (c.1 ∉ tags)

/-- Without a forgery, every extracted witness presents a signed tag. -/
theorem mem_of_findForgery_eq_none [DecidableEq V.Com] [DecidableEq V.Salt] [DecidableEq V.Ctx]
    {P : VoleActPrims V} {tags : List (TagMsg V)} {wits : List (SpendStmt V × SpendWit V)}
    (h : findForgery P tags wits = none) : ∀ p ∈ wits, inTag P p ∈ tags := by
  intro p hp
  have := List.find?_eq_none.mp h (inTag P p, p.2.sig) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  simpa using this

/-- A forgery is the tag of an extracted witness with the signature the witness holds, and the
tag is not a signed tag. -/
theorem of_findForgery_eq_some [DecidableEq V.Com] [DecidableEq V.Salt] [DecidableEq V.Ctx]
    {P : VoleActPrims V} {tags : List (TagMsg V)} {wits : List (SpendStmt V × SpendWit V)}
    {c : TagMsg V × V.Sg} (h : findForgery P tags wits = some c) :
    (∃ p ∈ wits, c = (inTag P p, p.2.sig)) ∧ c.1 ∉ tags := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact ⟨⟨p, hp, rfl⟩, by simpa using List.find?_some h⟩

/-- The first pair of openings, if any, of one commitment to two different messages. -/
def findCollision [DecidableEq V.Com] [DecidableEq V.Nf] [DecidableEq V.Ctx]
    (os : List (Opening V)) : Option (Commitment.BindingCollision (ComMsg V) V.Com V.Opn) :=
  ((os.product os).find? fun ab => decide (ab.1.1 = ab.2.1 ∧ ab.1.2.1 ≠ ab.2.2.1)).map fun ab =>
    ⟨ab.1.1, ab.1.2.1, ab.1.2.2, ab.2.2.1, ab.2.2.2⟩

/-- Without a collision, two openings of one commitment are to the same message. -/
theorem eq_of_findCollision_eq_none [DecidableEq V.Com] [DecidableEq V.Nf] [DecidableEq V.Ctx]
    {os : List (Opening V)} (h : findCollision os = none) :
    ∀ a ∈ os, ∀ b ∈ os, a.1 = b.1 → a.2.1 = b.2.1 := by
  intro a ha b hb hab
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) (a, b)
    (List.mem_product.mpr ⟨ha, hb⟩)
  simpa [hab] using this

/-- A collision among openings that are all valid under the key `ck` wins the binding
experiment for `ck`. -/
theorem isBindingCollision_of_findCollision [DecidableEq V.Com] [DecidableEq V.Nf]
    [DecidableEq V.Ctx] (P : VoleActPrims V) (hM : ∃ m₀ m₁ : ComMsg V, m₀ ≠ m₁) (ck : V.CK)
    {os : List (Opening V)} {c : Commitment.BindingCollision (ComMsg V) V.Com V.Opn}
    (hvalid : ∀ o ∈ os, P.com.com ck o.2.1 o.2.2 = o.1) (h : findCollision os = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  obtain ⟨ab, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_of_find?_eq_some hfind)
  have hab := List.find?_some hfind
  simp only [decide_eq_true_eq] at hab
  simp only [Commitment.Scheme.isBindingCollision, HashCommitment.toScheme, hvalid _ ha,
    hvalid _ hb, hab.1, Bool.and_eq_true, decide_eq_true_eq, and_true]
  exact hab.2

/-! ### The accounting -/

/-- The value of the signed tags of a context, when a tag signed in an update is worth its
refund plus `credit` of its commitment: the credits granted, the credits refunded, and `credit`
of the commitments of the updates. -/
private theorem sum_map_tagValue [DecidableEq V.Ctx] (ctx : V.Ctx) (credit : V.Com → ℕ) :
    ∀ tags : List (TagMsg V),
      (tags.map fun τ =>
          if τ.2.2.2.1 = ctx then τ.2.2.2.2 + (if τ.2.2.1 = true then 0 else credit τ.1)
          else 0).sum =
        (tags.map (tagCredit true ctx)).sum + (tags.map (tagCredit false ctx)).sum +
          ((refundKeys tags).map fun k => if k.1 = ctx then credit k.2 else 0).sum
  | [] => rfl
  | (c, salt, isInit, ctx', x) :: tags => by
    have ih := sum_map_tagValue ctx credit tags
    simp only [refundKeys] at ih
    cases isInit <;> by_cases hctx : ctx' = ctx <;>
      simp [refundKeys, tagCredit, hctx, ih] <;> omega

/-- **The accounting behind conservation.** Take presentations with witnesses of the
presentation relation such that the nullifiers of each context are pairwise distinct, no two
openings named by the witnesses open one commitment to different messages, every witness
presents a signed tag, and the tags signed in updates answer distinct presentations, each
carrying the context and the new commitment of its presentation. Then in every context the
credits spent do not exceed the amounts of the tags signed there. -/
theorem sum_spent_le_of_wits [Inhabited V.Ctx] [DecidableEq V.Ctx] {w : ℕ}
    {P : VoleActPrims V} {wits : List (SpendStmt V × SpendWit V)} {tags : List (TagMsg V)}
    (hrel : ∀ p ∈ wits, spendRel w .full P p.2 p.1)
    (hnf : (wits.map fun p => (p.1.ctx, p.1.nf)).Nodup)
    (hbind : ∀ a ∈ openings P wits, ∀ b ∈ openings P wits, a.1 = b.1 → a.2.1 = b.2.1)
    (hforge : ∀ p ∈ wits, inTag P p ∈ tags)
    (href : (refundKeys tags).Subperm (wits.map fun p => (p.1.ctx, p.1.com')))
    (ctx : V.Ctx) :
    (wits.map fun p => if p.1.ctx = ctx then p.1.s else 0).sum ≤
      (tags.map (tagCredit true ctx)).sum + (tags.map (tagCredit false ctx)).sum := by
  classical
  have hin (p) (hp : p ∈ wits) : inOpening P p ∈ openings P wits :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hout (p) (hp : p ∈ wits) : outOpening p ∈ openings P wits :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  -- The credit a commitment carries: the credit `t'` of the first presentation that names it
  -- as its new commitment. Every presentation that names it has that credit.
  let credit : V.Com → ℕ := fun c =>
    ((wits.find? fun p => decide (p.1.com' = c)).map fun p => p.2.t').getD 0
  have hcredit (p) (hp : p ∈ wits) : credit p.1.com' = p.2.t' := by
    cases hfind : wits.find? fun q => decide (q.1.com' = p.1.com') with
    | none => simpa using List.find?_eq_none.mp hfind p hp
    | some q =>
      have hq : q.1.com' = p.1.com' := by simpa using List.find?_some hfind
      have hmsg := hbind _ (hout q (List.mem_of_find?_eq_some hfind)) _ (hout p hp) hq
      simp only [credit, hfind, Option.map_some, Option.getD_some]
      exact congrArg (fun m : ComMsg V => m.2.2) hmsg
  -- The value of a tag in the context: its amount, plus the credit of its commitment if it
  -- was signed in an update.
  let value : TagMsg V → ℕ := fun τ =>
    if τ.2.2.2.1 = ctx then τ.2.2.2.2 + (if τ.2.2.1 = true then 0 else credit τ.1) else 0
  -- A witness presents a Credential of balance `t + x`, the value of its tag.
  have hvalue (p) (hp : p ∈ wits) :
      value (inTag P p) = if p.1.ctx = ctx then p.2.t + p.2.x else 0 := by
    simp only [value, inTag]
    by_cases hctx : p.1.ctx = ctx
    · simp only [ite_eq_left hctx]
      cases hinit : p.2.isInit with
      | true =>
        have := (hrel p hp).2.2.1 hinit
        simp only [ite_true]
        omega
      | false =>
        -- The tag was signed in an update, which answered a presentation `q` with the same
        -- new commitment: the witness presents the Credential that `q` committed to.
        have hmem : (p.1.ctx, P.com.com p.1.ck (p.1.nf, p.1.ctx, p.2.t) p.2.opn) ∈
            refundKeys tags :=
          List.mem_map.mpr ⟨inTag P p,
            List.mem_filter.mpr ⟨hforge p hp, by simp [inTag, hinit]⟩, rfl⟩
        obtain ⟨q, hq, hkey⟩ := List.mem_map.mp (href.subset hmem)
        have hcom : q.1.com' = P.com.com p.1.ck (p.1.nf, p.1.ctx, p.2.t) p.2.opn :=
          congrArg Prod.snd hkey
        have hmsg := hbind _ (hout q hq) _ (hin p hp) hcom
        have ht : q.2.t' = p.2.t := congrArg (fun m : ComMsg V => m.2.2) hmsg
        simp only [Bool.false_eq_true, ite_false, ← hcom, hcredit q hq, ht]
        omega
    · simp only [ite_eq_right hctx]
  -- The witnesses present pairwise distinct tags, all of them signed.
  have hnodup : (wits.map (inTag P)).Nodup := by
    refine List.Nodup.map_on (fun p hp q hq hpq => ?_) (List.Nodup.of_map _ hnf)
    have hcom : (inTag P p).1 = (inTag P q).1 := congrArg Prod.fst hpq
    have hmsg := hbind _ (hin p hp) _ (hin q hq) hcom
    exact List.inj_on_of_nodup_map hnf hp hq
      (Prod.ext (congrArg (fun m : ComMsg V => m.2.1) hmsg)
        (congrArg (fun m : ComMsg V => m.1) hmsg))
  have hsubset : wits.map (inTag P) ⊆ tags := fun τ hτ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hforge p hp
  have hle : ((wits.map (inTag P)).map value).sum ≤ (tags.map value).sum :=
    sum_map_le_of_subperm (List.subperm_of_subset hnodup hsubset) value
  -- The updates answer distinct presentations, so the credits of their commitments add up to
  -- at most the credits `t'` of the presentations.
  have hrefund : ((refundKeys tags).map fun k => if k.1 = ctx then credit k.2 else 0).sum ≤
      (wits.map fun p => if p.1.ctx = ctx then p.2.t' else 0).sum := by
    refine (sum_map_le_of_subperm href _).trans (le_of_eq ?_)
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp_apply, hcredit p hp]
  -- Each presentation spends `s` and leaves `t'` out of a balance `t + x`.
  have hsplit : (wits.map fun p => if p.1.ctx = ctx then p.1.s else 0).sum +
      (wits.map fun p => if p.1.ctx = ctx then p.2.t' else 0).sum =
        ((wits.map (inTag P)).map value).sum := by
    rw [← List.sum_map_add, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have := (hrel p hp).2.2.2.1
    simp only [Function.comp_apply, hvalue p hp]
    split <;> omega
  have htags : (tags.map value).sum = _ := sum_map_tagValue ctx credit tags
  omega

/-! ### The transcript is consistent with the books -/

namespace ConsLog

section Transitions

variable [DecidableEq V.Ctx]

/-- The transcript after an initial issuance of `c` credits in context `ctx` on the request
`req`, signed with the salt `salt`. -/
def issue (ρ : ConsLog V) (ctx : V.Ctx) (c : ℕ) (req : V.Com) (salt : V.Salt) : ConsLog V :=
  { ρ with
    ledger := ρ.ledger.grant ctx c
    tags := (req, salt, true, ctx, c) :: ρ.tags }

/-- The statement the Moderator verifies for a presentation. -/
def stmt (ρ : ConsLog V) (ck : V.CK) (ctx : V.Ctx) (chal : V.Chal) (pres : VPres V) :
    SpendStmt V :=
  ⟨ck, ρ.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩

/-- The Moderator accepts a presentation when its proof verifies, it states the amount asked
for, and its nullifier is fresh in its context. -/
def Accepts (ρ : ConsLog V) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) (ctx : V.Ctx)
    (chal : V.Chal) (s : ℕ) (pres : VPres V) : Prop :=
  P.nizk.verify crs (ρ.stmt ck ctx chal pres) pres.2.2.2 = true ∧ pres.2.1 = s ∧
    (ctx, pres.1) ∉ ρ.ledger.seen

instance [DecidableEq V.Nf] (ρ : ConsLog V) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) (pres : VPres V) :
    Decidable (ρ.Accepts P ck crs ctx chal s pres) := by
  unfold Accepts
  infer_instance

/-- The transcript after an accepted presentation. -/
def spend (ρ : ConsLog V) (ck : V.CK) (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) (pres : VPres V) :
    ConsLog V :=
  { ρ with
    ledger := ρ.ledger.accept ctx pres.1 s pres
    spends := (ρ.stmt ck ctx chal pres, pres.2.2.2) :: ρ.spends }

/-- The transcript after the update of the presentation `pres` with handle `h`, with a refund
of `r` credits, signed with the salt `salt`. -/
def refund (ρ : ConsLog V) (h : ℕ) (ctx : V.Ctx) (pres : VPres V) (r : ℕ) (salt : V.Salt) :
    ConsLog V :=
  { ρ with
    ledger := ρ.ledger.refund h ctx r
    tags := (pres.2.2.1, salt, false, ctx, r) :: ρ.tags }

/-- **The transcript explains the books.** In every context, the credits granted and refunded
are the amounts of the tags signed at issuance and in updates, and the credits spent are the
amounts of the accepted statements. The nullifier store lists the nullifiers of the accepted
statements, without repetition. The presentations that await their update, together with the
tags signed in updates, account for the accepted statements, each exactly once, with its
context and new commitment. Every accepted statement is for the key `ck` and the Moderator's
public key, and its proof verifies under `crs`. -/
structure Sound (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) (ρ : ConsLog V) : Prop where
  /-- The credits granted are the amounts of the tags signed at issuance. -/
  granted : ∀ ctx, ρ.ledger.granted ctx = (ρ.tags.map (tagCredit true ctx)).sum
  /-- The credits refunded are the amounts of the tags signed in updates. -/
  refunded : ∀ ctx, ρ.ledger.refunded ctx = (ρ.tags.map (tagCredit false ctx)).sum
  /-- The credits spent are the amounts of the accepted statements. -/
  spent : ∀ ctx,
    ρ.ledger.spent ctx = (ρ.spends.map fun x => if x.1.ctx = ctx then x.1.s else 0).sum
  /-- The nullifier store lists the nullifiers of the accepted statements. -/
  seen : ρ.ledger.seen = ρ.spends.map fun x => (x.1.ctx, x.1.nf)
  /-- No nullifier is accepted twice in one context. -/
  nodup : ρ.ledger.seen.Nodup
  /-- Pending presentations and signed updates account for the accepted statements. -/
  pending : (pendingKeys ρ.ledger.pending ++ refundKeys ρ.tags).Perm
    (ρ.spends.map fun x => (x.1.ctx, x.1.com'))
  /-- Every accepted statement is for the right keys, and its proof verifies. -/
  valid : ∀ x ∈ ρ.spends, x.1.ck = ck ∧ x.1.pk = ρ.pk ∧ P.nizk.verify crs x.1 x.2 = true

variable {P : VoleActPrims V} {ck : V.CK} {crs : V.CRS} {ρ : ConsLog V}

/-- The transcript of a Moderator that has done nothing yet explains its books. -/
theorem sound_empty (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) (pk : V.SPK) :
    Sound P ck crs (⟨pk, Ledger.empty, [], []⟩ : ConsLog V) where
  granted _ := rfl
  refunded _ := rfl
  spent _ := rfl
  seen := rfl
  nodup := List.nodup_nil
  pending := List.Perm.refl _
  valid _ hx := absurd hx List.not_mem_nil

/-- An initial issuance keeps the transcript consistent with the books. -/
theorem Sound.issue (hρ : ρ.Sound P ck crs) (ctx : V.Ctx) (c : ℕ) (req : V.Com)
    (salt : V.Salt) : (ρ.issue ctx c req salt).Sound P ck crs where
  granted ctx' := by
    simp only [ConsLog.issue, Ledger.grant, Function.update_apply, List.map_cons, List.sum_cons,
      tagCredit, hρ.granted]
    by_cases h : ctx' = ctx
    · subst h
      simp only [and_self, ite_true]
      omega
    · simp only [h, Ne.symm h, and_false, ite_false, Nat.zero_add]
  refunded ctx' := by
    simp only [ConsLog.issue, Ledger.grant, List.map_cons, List.sum_cons, tagCredit, hρ.refunded,
      Bool.true_eq_false, false_and, ite_false, Nat.zero_add]
  spent := hρ.spent
  seen := hρ.seen
  nodup := hρ.nodup
  pending := hρ.pending
  valid := hρ.valid

/-- An accepted presentation keeps the transcript consistent with the books. -/
theorem Sound.spend (hρ : ρ.Sound P ck crs) {ctx : V.Ctx} {chal : V.Chal} {s : ℕ}
    {pres : VPres V} (hacc : ρ.Accepts P ck crs ctx chal s pres) :
    (ρ.spend ck ctx chal s pres).Sound P ck crs where
  granted := hρ.granted
  refunded := hρ.refunded
  spent ctx' := by
    simp only [ConsLog.spend, Ledger.accept, Function.update_apply, List.map_cons, List.sum_cons,
      ConsLog.stmt, hρ.spent, hacc.2.1]
    by_cases h : ctx' = ctx
    · subst h
      simp only [ite_true]
      omega
    · simp only [h, Ne.symm h, ite_false, Nat.zero_add]
  seen := congrArg (List.cons (ctx, pres.1)) hρ.seen
  nodup := List.nodup_cons.mpr ⟨hacc.2.2, hρ.nodup⟩
  pending := by
    simp only [ConsLog.spend, Ledger.accept, pendingKeys, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, Option.map_some, List.map_cons, ConsLog.stmt,
      List.append_assoc, List.singleton_append]
    exact List.perm_middle.trans (hρ.pending.cons _)
  valid x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rfl, rfl, hacc.1⟩
    · exact hρ.valid x hx

/-- An update keeps the transcript consistent with the books. -/
theorem Sound.refund (hρ : ρ.Sound P ck crs) {h : ℕ} {ctx : V.Ctx} {pres : VPres V}
    (hpend : ρ.ledger.pending[h]? = some (some (ctx, pres))) (r : ℕ) (salt : V.Salt) :
    (ρ.refund h ctx pres r salt).Sound P ck crs where
  granted ctx' := by
    simp only [ConsLog.refund, Ledger.refund, List.map_cons, List.sum_cons, tagCredit,
      hρ.granted, Bool.false_eq_true, false_and, ite_false, Nat.zero_add]
  refunded ctx' := by
    simp only [ConsLog.refund, Ledger.refund, Function.update_apply, List.map_cons,
      List.sum_cons, tagCredit, hρ.refunded]
    by_cases h : ctx' = ctx
    · subst h
      simp only [and_self, ite_true]
      omega
    · simp only [h, Ne.symm h, and_false, ite_false, Nat.zero_add]
  spent := hρ.spent
  seen := hρ.seen
  nodup := hρ.nodup
  pending := by
    have hset := perm_filterMap_set_none (fun cp : V.Ctx × VPres V => (cp.1, cp.2.2.2.1))
      (ctx, pres) ρ.ledger.pending h hpend
    simp only [ConsLog.refund, Ledger.refund, pendingKeys, refundKeys, List.filter_cons,
      Bool.not_false, ite_true, List.map_cons]
    exact List.perm_middle.trans ((hset.append_right _).trans hρ.pending)
  valid := hρ.valid

end Transitions

/-! ### What the trapdoor finds in a transcript -/

section Events

variable [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims V}
  {E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi} {ck : V.CK} {crs : V.CRS}
  {td : V.Trap} {ρ : ConsLog V}

/-- Whether some accepted proof escapes the extractor. -/
def escapes (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : ConsLog V) : Bool :=
  ρ.spends.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2

/-- A tag with a signature, found in an extracted witness, that the Moderator never signed. -/
def forgery (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : ConsLog V) : Option (TagMsg V × V.Sg) :=
  findForgery P ρ.tags (extractWits w P E crs td ρ.spends)

/-- Two openings of one commitment to different messages, found among the extracted
witnesses. -/
def collision (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : V.Trap)
    (ρ : ConsLog V) : Option (Commitment.BindingCollision (ComMsg V) V.Com V.Opn) :=
  findCollision (openings P (extractWits w P E crs td ρ.spends))

/-- **Conservation, offline.** If the transcript explains the books, no accepted proof escapes
the extractor, no extracted witness holds a signature on a tag that was never signed, and no two
extracted openings collide, then credit is conserved in every context. -/
theorem Sound.conserved (hρ : ρ.Sound P ck crs) (hks : ρ.escapes w P E crs td = false)
    (hforge : ρ.forgery w P E crs td = none) (hbind : ρ.collision w P E crs td = none)
    (ctx : V.Ctx) : ρ.ledger.Conserved ctx := by
  -- The extractor finds a witness for every accepted statement, so what the books say about
  -- the accepted statements holds of the statements with witnesses.
  have hfst := map_fst_extractWits w P E crs td ρ.spends (fun x hx => (hρ.valid x hx).2.2) hks
  have hmap {α : Type} (f : SpendStmt V → α) :
      (extractWits w P E crs td ρ.spends).map (fun p => f p.1) = ρ.spends.map fun x => f x.1 := by
    have := congrArg (List.map f) hfst
    simpa only [List.map_map, Function.comp_def] using this
  have hle := sum_spent_le_of_wits (ctx := ctx) (tags := ρ.tags)
    (fun p hp => (of_mem_extractWits hp).2)
    (by rw [hmap fun st => (st.ctx, st.nf), ← hρ.seen]; exact hρ.nodup)
    (eq_of_findCollision_eq_none hbind) (mem_of_findForgery_eq_none hforge)
    (by
      rw [hmap fun st => (st.ctx, st.com')]
      exact (List.sublist_append_right _ _).subperm.trans hρ.pending.subperm)
  rw [hmap fun st => if st.ctx = ctx then st.s else 0, ← hρ.spent, ← hρ.granted,
    ← hρ.refunded] at hle
  exact hle

omit [DecidableEq V.Nf] in
/-- A forgery found in a consistent transcript is a valid signature, under the Moderator's
key, on a tag the Moderator never signed. -/
theorem Sound.verify_forgery (hρ : ρ.Sound P ck crs) {c : TagMsg V × V.Sg}
    (hc : ρ.forgery w P E crs td = some c) :
    P.sig.verify ρ.pk c.1 c.2 = true ∧ c.1 ∉ ρ.tags := by
  obtain ⟨⟨p, hp, rfl⟩, hnot⟩ := of_findForgery_eq_some hc
  obtain ⟨⟨π, hπ⟩, hrel⟩ := of_mem_extractWits hp
  refine ⟨?_, hnot⟩
  rw [← (hρ.valid _ hπ).2.1]
  exact hrel.1

omit [DecidableEq V.Salt] in
/-- A collision found in a consistent transcript wins the binding experiment for the
commitment key of the transcript. -/
theorem Sound.isBindingCollision_collision (hρ : ρ.Sound P ck crs)
    (hM : ∃ m₀ m₁ : ComMsg V, m₀ ≠ m₁)
    {c : Commitment.BindingCollision (ComMsg V) V.Com V.Opn}
    (hc : ρ.collision w P E crs td = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  refine isBindingCollision_of_findCollision P hM ck (fun o ho => ?_) hc
  rcases List.mem_append.mp ho with ho | ho
  · -- The opening of a presented Credential is the commitment recomputed.
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨⟨π, hπ⟩, -⟩ := of_mem_extractWits hp
    have hck : p.1.ck = ck := (hρ.valid _ hπ).1
    simp only [inOpening, hck]
  · -- The opening of a new commitment is valid by the presentation relation.
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨⟨π, hπ⟩, hrel⟩ := of_mem_extractWits hp
    rw [← (hρ.valid _ hπ).1]
    exact hrel.2.1.symm

end Events

end ConsLog

/-! ### Shared helpers for the extraction reductions -/

section Shared

/-- With every binding on, a tag is the tuple of its parts. -/
theorem tagMsg_full [Inhabited V.Ctx] (c : V.Com) (salt : V.Salt) (isInit : Bool) (ctx : V.Ctx)
    (x : ℕ) : tagMsg .full c salt isInit ctx x = (c, salt, isInit, ctx, x) := rfl

/-- With every binding on, a commitment message is the tuple of its parts. -/
theorem comMsg_full [Inhabited V.Ctx] (nf : V.Nf) (ctx : V.Ctx) (t : ℕ) :
    comMsg (V := V) .full nf ctx t = (nf, ctx, t) := rfl

/-- The commitment message space of VOLE-ACT has at least two distinct messages, because the
credit is a natural number (`0 ≠ 1`). -/
theorem comMsg_nontrivial (V : VoleActTypes) [Inhabited V.Nf] [Inhabited V.Ctx] :
    ∃ m₀ m₁ : ComMsg V, m₀ ≠ m₁ :=
  ⟨(default, default, 0), (default, default, 1), by simp⟩

/-- A fallback candidate forgery, returned by a reduction when no forgery was found. -/
def dummyForgery [Inhabited V.Ctx] [Inhabited V.Nf] [Inhabited V.Opn] [Inhabited V.Sg]
    (P : VoleActPrims V) (ck : V.CK) (salt : V.Salt) : TagMsg V × V.Sg :=
  ((P.com.com ck (dummyMsg V) default, salt, false, default, 0), default)

/-- A fallback candidate collision, returned by a reduction when no collision was found. -/
def dummyCollision [Inhabited V.Ctx] [Inhabited V.Nf] [Inhabited V.Opn] (P : VoleActPrims V)
    (ck : V.CK) : Commitment.BindingCollision (ComMsg V) V.Com V.Opn :=
  ⟨P.com.com ck (dummyMsg V) default, dummyMsg V, default, dummyMsg V, default⟩

/-- The signing game with a trivial output, used to execute a reduction and read its transcript
without choosing a fallback forgery. -/
def sigTraceGame {PK SK M Sg : Type} (S : Signature.Scheme PK SK M Sg) :
    OracleGame (fun _ : M => Sg) ((PK × SK) × List M) PK Unit where
  init := S.keyGen >>= fun keys => pure (keys.1, (keys, []))
  oracle m := fun st => S.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2))
  finish _ _ := false

/-- **Switching to a simulated reference string.** Replacing `N.setup` by the reference-string
marginal of `N.simSetup` raises the success probability of an experiment by at most
`N.crsAdvantage` of the distinguisher that samples the commitment key and runs the experiment. -/
theorem pr_le_crsAdvantage_add {CRS Trap X W Pi CK : Type} (N : CRSNIZK CRS Trap X W Pi)
    (keyGen : ProbComp CK) (E : CK → CRS → Experiment) :
    Pr[keyGen >>= fun ck => N.setup >>= fun crs => E ck crs] ≤
      (N.crsAdvantage (fun crs => keyGen >>= fun ck => E ck crs) : ℝ) +
        Pr[keyGen >>= fun ck => N.simSetup >>= fun ct => E ck ct.1] := by
  have hreal : ProbComp.eval (keyGen >>= fun ck => N.setup >>= fun crs => E ck crs) =
      ProbComp.eval (N.setup >>= fun crs => keyGen >>= fun ck => E ck crs) := by
    simp only [ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hsim : ProbComp.eval (keyGen >>= fun ck => N.simSetup >>= fun ct => E ck ct.1) =
      ProbComp.eval
        ((Prod.fst <$> N.simSetup) >>= fun crs => keyGen >>= fun ck => E ck crs) := by
    simp only [bind_map_left, ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hadv : (N.crsAdvantage (fun crs => keyGen >>= fun ck => E ck crs) : ℝ) =
      |Pr[N.setup >>= fun crs => keyGen >>= fun ck => E ck crs] -
        Pr[(Prod.fst <$> N.simSetup) >>= fun crs => keyGen >>= fun ck => E ck crs]| :=
    Experiment.coe_advantage _ _
  have hle := le_abs_self (Pr[N.setup >>= fun crs => keyGen >>= fun ck => E ck crs] -
    Pr[(Prod.fst <$> N.simSetup) >>= fun crs => keyGen >>= fun ck => E ck crs])
  rw [hreal, hsim, hadv]
  linarith

/-- A private sample taken by an adversary before interacting with a game commutes with the game's
initialization. -/
theorem eval_run_sample_bind {Query σ Pub Out α : Type} {spec : Query → Type}
    (G : OracleGame spec σ Pub Out) (setup : ProbComp α)
    (B : α → Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G.run fun pub => ProbOracleComp.sample setup >>= fun a => B a pub) =
      ProbComp.eval (setup >>= fun a => G.run (B a)) := by
  simp only [OracleGame.run, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

/-- A three-way union bound over events of one game, averaged over a setup and expressed as real
probabilities. -/
theorem pr_bind_le_three {α : Type} (setup : ProbComp α) {X Y₀ Y₁ Y₂ : α → Experiment}
    (h : ∀ a, ProbComp.eval (X a) true ≤
      ProbComp.eval (Y₀ a) true + ProbComp.eval (Y₁ a) true + ProbComp.eval (Y₂ a) true) :
    Pr[setup >>= X] ≤ Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] := by
  let Y : Fin 3 → α → Experiment := fun | 0 => Y₀ | 1 => Y₁ | 2 => Y₂
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 3))
    (eval_bind_true_le_sum Finset.univ setup (X := X) (Y := Y) fun a _ => by
      simpa only [Fin.sum_univ_three, Y] using h a)
  simpa only [Fin.sum_univ_three, Y] using hsum

/-- A three-way union bound over `Finalize` predicates of one game. -/
theorem eval_run_true_le_three {Query σ Pub Out : Type} {spec : Query → Type}
    (G : OracleGame spec σ Pub Out) (f g₀ g₁ g₂ : Out → σ → Bool)
    (A : Pub → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₀ z.1 z.2 = true ∨ g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true) :
    ProbComp.eval ((G.withFinish f).run A) true ≤
      ProbComp.eval ((G.withFinish g₀).run A) true +
        ProbComp.eval ((G.withFinish g₁).run A) true +
        ProbComp.eval ((G.withFinish g₂).run A) true := by
  let g : Fin 3 → Out → σ → Bool := fun | 0 => g₀ | 1 => g₁ | 2 => g₂
  have hsum := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin 3)) G f g A
    fun z hz hf => by
      rcases h z hz hf with h₀ | h₁ | h₂
      · exact ⟨0, Finset.mem_univ _, h₀⟩
      · exact ⟨1, Finset.mem_univ _, h₁⟩
      · exact ⟨2, Finset.mem_univ _, h₂⟩
  simpa only [Fin.sum_univ_three, g] using hsum

/-- The joint setup of the extraction reductions: a commitment key, a simulated reference string
with its trapdoor, and a spare salt for the fallback forgery. -/
noncomputable def extractSetup [Fintype V.Salt] [Nonempty V.Salt] (P : VoleActPrims V) :
    ProbComp (V.CK × (V.CRS × V.Trap) × V.Salt) :=
  P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
    ProbComp.uniform V.Salt >>= fun salt => pure (ck, ct, salt)

/-- Dropping the spare salt of `extractSetup` leaves the commitment key and simulated reference
string. -/
theorem eval_extractSetup_bind [Fintype V.Salt] [Nonempty V.Salt] (P : VoleActPrims V)
    (f : V.CK → V.CRS × V.Trap → Experiment) :
    ProbComp.eval (extractSetup P >>= fun s => f s.1 s.2.1) =
      ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct => f ck ct) := by
  simp only [extractSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]

end Shared

/-! ### The Moderator around a signing oracle -/

section Online

variable [DecidableEq V.Ctx] [DecidableEq V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The operations of the VOLE-ACT Moderator, with every signature obtained from a signing oracle
and every signed tag and accepted presentation recorded in `ConsLog`. -/
noncomputable def consHandler (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) :
    (q : ModQuery w (voleActTypes V)) →
      StateT (ConsLog V) (ProbOracleComp (fun _ : TagMsg V => V.Sg)) q.Reply
  | .issue ctx c req => fun ρ =>
    ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
    ProbOracleComp.query (spec := fun _ : TagMsg V => V.Sg)
      (req, salt, true, ctx, c.val) >>= fun σ =>
    pure (some (salt, σ), ρ.issue ctx c.val req salt)
  | .spend ctx chal s pres => fun ρ =>
    if ρ.Accepts P ck crs ctx chal s pres then
      pure (some (pres.1, ρ.ledger.pending.length), ρ.spend ck ctx chal s pres)
    else pure (none, ρ)
  | .refund h r => fun ρ =>
    match ρ.ledger.pending[h]? with
    | some (some (ctx, pres)) =>
      ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
      ProbOracleComp.query (spec := fun _ : TagMsg V => V.Sg)
        (pres.2.2.1, salt, false, ctx, r) >>= fun σ =>
      pure (some (r, salt, σ), ρ.refund h ctx pres r salt)
    | _ => pure (none, ρ)

/-- The reduction that plays the VOLE-ACT Moderator around a signing oracle, returning `out` of
the adversary's context and the final transcript. -/
noncomputable def consLogRed (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS) {Out' : Type}
    (out : V.Ctx → ConsLog V → Out') :
    Reduction (ModQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg V => V.Sg)
      (ConsLog V) V.SPK V.SPK V.Ctx Out' where
  init pk := pure (pk, ⟨pk, Ledger.empty, [], []⟩)
  handler := consHandler w P ck crs
  out := out

/-- Run `A` against the VOLE-ACT Moderator and return its output together with the transcript and
the signing game's state. -/
noncomputable def consTrace (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ProbComp (V.Ctx × ConsLog V × ((V.SPK × V.SSK) × List (TagMsg V))) :=
  ((consLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig)).exec A

/-- Each query to `consHandler` makes at most one signing query. -/
theorem isQueryBounded_consHandler (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (q : ModQuery w (voleActTypes V)) (ρ : ConsLog V) :
    (consHandler w P ck crs q ρ).IsQueryBounded 1 := by
  cases q with
  | issue ctx c req =>
    exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  | spend ctx chal s pres =>
    simp only [consHandler]
    split <;> exact OracleComp.IsCostBounded.pure _ 1
  | refund h r =>
    simp only [consHandler]
    split
    · exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1

/-- The conservation game wrapped around `sigGame` via `consLogRed`. -/
noncomputable abbrev consLogGame [DecidableEq V.Com] [DecidableEq V.Salt] (w : ℕ)
    (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog V → TagMsg V × V.Sg) :
    OracleGame (ModQuery.Reply (w := w) (T := voleActTypes V))
      (ConsLog V × ((V.SPK × V.SSK) × List (TagMsg V))) V.SPK V.Ctx :=
  (consLogRed w P ck crs out).game (sigGame P.sig)

/-- Drop the transcript and signing log to recover the Moderator's state. -/
def consRep (st : ConsLog V × ((V.SPK × V.SSK) × List (TagMsg V))) : ModState (voleActTypes V) :=
  ⟨(st.1.pk, st.2.1.2), st.1.ledger⟩

/-- The invariant of `consLogGame`: the reduction stores the signing game's public key and exact
list of signed tags, and its transcript explains the Moderator's books. -/
structure ConsInv (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (st : ConsLog V × ((V.SPK × V.SSK) × List (TagMsg V))) : Prop where
  /-- The reduction holds the public key of the signing game. -/
  pk_eq : st.1.pk = st.2.1.1
  /-- The signing game's log equals the transcript's signed tags. -/
  signed_eq : st.2.2 = st.1.tags
  /-- The transcript explains the Moderator's books. -/
  sound : st.1.Sound P ck crs

variable [DecidableEq V.Com] [DecidableEq V.Salt]

private theorem oracle_consLogGame {w : ℕ} {P : VoleActPrims V} {ck : V.CK} {crs : V.CRS}
    {out : V.Ctx → ConsLog V → TagMsg V × V.Sg} (q : ModQuery w (voleActTypes V))
    (st : ConsLog V × ((V.SPK × V.SSK) × List (TagMsg V))) :
    (consLogGame w P ck crs out).oracle q st = (fun x => (x.1.1, x.1.2, x.2)) <$>
      ((consHandler w P ck crs q st.1).runState (sigGame P.sig).oracle).run st.2 := rfl

omit [DecidableEq V.Nf] [Fintype V.Salt] [Nonempty V.Salt] in
private theorem run_sigGame_oracle (P : VoleActPrims V) (m : TagMsg V)
    (st : (V.SPK × V.SSK) × List (TagMsg V)) :
    ((sigGame P.sig).oracle m).run st =
      P.sig.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2)) := rfl

/-- `ConsInv` holds on every run of `consLogGame`. -/
theorem consInv_law (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog V → TagMsg V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ∀ z ∈ ((consLogGame w P ck crs out).law A).support, ConsInv P ck crs z.2 := by
  refine OracleGame.forall_mem_support_law _ _ ?_ ?_ A
  · intro ps hps
    simp only [consLogGame, Reduction.game, consLogRed, sigGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨keys, -, rfl⟩
    exact ⟨rfl, rfl, ConsLog.sound_empty P ck crs keys.1⟩
  · intro q st h z hz
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
        pure_bind] at hz
      supp_cases hz with ⟨salt, σ, -, rfl⟩
      exact ⟨h.pk_eq, congrArg (List.cons _) h.signed_eq, h.sound.issue ctx c.val req salt⟩
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler] at hz
      by_cases hacc : st.1.Accepts P ck crs ctx chal s pres
      · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact ⟨h.pk_eq, h.signed_eq, h.sound.spend hacc⟩
      · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
    | refund hd r =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler] at hz
      rcases hpend : st.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
      · simp only [hpend, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
          pure_bind] at hz
        supp_cases hz with ⟨salt, σ, -, rfl⟩
        exact ⟨h.pk_eq, congrArg (List.cons _) h.signed_eq, h.sound.refund hpend r salt⟩

variable [Inhabited V.Ctx] [Fintype V.Nf] [Inhabited V.Nf]

/-- **The bridge.** Dropping the transcript and signing log turns `consLogGame` into `consGame`
for VOLE-ACT with full bindings. -/
theorem map_consRep_law (w : ℕ) (P : VoleActPrims V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog V → TagMsg V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ((consLogGame w P ck crs out).law A).map (Prod.map id consRep) =
      (consGame (voleAct w .full P).toActScheme (ck, crs)).law A := by
  refine OracleGame.law_map_of_represent _ _ consRep ?_ ?_ A
  · simp only [consLogGame, Reduction.game, consLogRed, sigGame, consGame, voleAct, bind_assoc,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q st
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, tagMsg_full, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, consRep, ConsLog.Accepts, ConsLog.stmt]
      by_cases hv : P.nizk.verify crs ⟨ck, st.1.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
          pres.2.2.2 = true
      · simp only [hv, true_and, ite_true]
        by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ st.1.ledger.seen
        · simp only [hc, not_false_eq_true, and_self, ite_true, ProbOracleComp.runState_pure,
            StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
          rfl
        · simp only [hc, ite_false, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
      · simp only [hv, Bool.false_eq_true, false_and, ite_false, ProbOracleComp.runState_pure,
          StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | refund hd r =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, tagMsg_full, consRep]
      rcases st.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
          pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rfl

/-! ### The four reductions and the conservation bound -/

/-- **Reference-string distinguisher for conservation.** Given `crs`, sample a commitment key and
run the conservation game of VOLE-ACT against `A`. -/
noncomputable def consCrsDist (w : ℕ) (P : VoleActPrims V)
    (A : ConsAdversary w (voleActTypes V)) : V.CRS → Experiment := fun crs =>
  P.com.keyGen >>= fun ck => (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs))

/-- **Knowledge-soundness reduction for conservation.** Given `crs`, sample a commitment key, run
the Moderator and `A`, and output the statements and proofs of all accepted presentations. -/
noncomputable def consKsReduction (w : ℕ) (P : VoleActPrims V)
    (A : ConsAdversary w (voleActTypes V)) : V.CRS → ProbComp (List (SpendStmt V × V.Pi)) :=
  fun crs =>
    P.com.keyGen >>= fun ck =>
      consTrace w P ck crs (A (ck, crs)) >>= fun z => pure z.2.1.spends

/-- **Signature-forgery reduction for conservation.** Given the Moderator's public key, sample a
commitment key, a simulated reference string with its trapdoor, and a fallback salt; play the
Moderator around the signing oracle; extract witnesses from all accepted presentations; and output
the first unsigned tag with its signature (or `dummyForgery` if none exists). -/
noncomputable def consSigReduction [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) : Signature.Forger V.SPK (TagMsg V) V.Sg := fun pk =>
  ProbOracleComp.sample (extractSetup P) >>= fun s =>
    (consLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).adv
        (A (s.1, s.2.1.1)) pk

/-- **Commitment-binding reduction for conservation.** Given a commitment key, sample a simulated
reference string with its trapdoor, run the Moderator and `A`, extract witnesses from all accepted
presentations, and output the first colliding pair of openings (or `dummyCollision` if none
exists). -/
noncomputable def consBindReduction [Inhabited V.Opn] (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg V) V.Com V.Opn) := fun ck =>
  P.nizk.simSetup >>= fun ct =>
    consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
      pure ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck))

omit [Fintype V.Nf] in
/-- The signature-forgery reduction for conservation makes at most as many signing queries as `A`
makes Moderator queries. -/
theorem isQueryBounded_consSigReduction [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims V) (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction w P E A pk).IsQueryBounded q := by
  have h := (ProbOracleComp.IsQueryBounded.sample
      (spec := fun _ : TagMsg V => V.Sg) (extractSetup P)).bind fun s =>
    (consLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).isQueryBounded_adv
        (isQueryBounded_consHandler w P s.1 s.2.1.1) (hA (s.1, s.2.1.1)) pk
  rw [Nat.zero_add, Nat.one_mul] at h
  exact h

/-- **Credit conservation of VOLE-ACT.** For every balance width `w`, every extractor `E`, and
every adversary `A`, the conservation advantage of `voleAct w .full P` is at most the sum of four
primitive advantages: reference-string indistinguishability, knowledge soundness, existential
unforgeability of the signature scheme, and commitment binding. -/
theorem actConservationAdv_voleAct_le [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims V) (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actConservationAdv (voleAct w .full P).toActScheme A ≤
      (P.nizk.crsAdvantage (consCrsDist w P A) : ℝ) +
        ksAdv P.nizk E (spendRel w .full P) (consKsReduction w P A) +
        sigUfAdv P.sig (consSigReduction w P E A) +
        bindAdv P.com (comMsg_nontrivial V) (consBindReduction w P E A) := by
  let hM := comMsg_nontrivial V
  -- Step 1: replace the honest reference string by a simulated one.
  have hsetup : consExperiment (voleAct w .full P).toActScheme A =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs =>
        (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)) := by
    simp only [consExperiment, voleAct, bind_assoc, pure_bind]
  have hcrs := pr_le_crsAdvantage_add P.nizk P.com.keyGen
    (fun ck crs => (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)))
  -- Step 2: under a simulated reference string, split a conservation failure into escape,
  -- forgery, or commitment collision.
  let out (s : V.CK × (V.CRS × V.Trap) × V.Salt) : V.Ctx → ConsLog V → TagMsg V × V.Sg :=
    fun _ ρ => (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)
  let G (s : V.CK × (V.CRS × V.Trap) × V.Salt) := consLogGame w P s.1 s.2.1.1 (out s)
  let Y₀ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => st.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))
  let Y₁ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    (G s).run (A (s.1, s.2.1.1))
  let Y₂ (s : V.CK × (V.CRS × V.Trap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => (P.com.toScheme hM).isBindingCollision s.1
      ((st.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))).run (A (s.1, s.2.1.1))
  have hsplit : Pr[extractSetup P >>= fun s =>
      (consGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))] ≤
      Pr[extractSetup P >>= Y₀] + Pr[extractSetup P >>= Y₁] + Pr[extractSetup P >>= Y₂] := by
    refine pr_bind_le_three (extractSetup P) fun s => ?_
    have hbridge : ProbComp.eval
        ((consGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))) =
        ProbComp.eval (((G s).withFinish fun ctx st =>
          !decide (st.1.ledger.Conserved ctx)).run (A (s.1, s.2.1.1))) := by
      rw [OracleGame.eval_run, OracleGame.eval_run, OracleGame.law_withFinish,
        ← map_consRep_law w P s.1 s.2.1.1 (out s) (A (s.1, s.2.1.1)), PMF.map_comp]
      rfl
    rw [hbridge]
    refine eval_run_true_le_three (G s) _ _ (G s).finish _ (A (s.1, s.2.1.1)) fun z hz hfail => ?_
    have hinv := consInv_law w P s.1 s.2.1.1 (out s) (A (s.1, s.2.1.1)) z hz
    have hnot : ¬z.2.1.ledger.Conserved z.1 := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hfail
    cases hks : z.2.1.escapes w P E s.2.1.1 s.2.1.2 with
    | true => exact Or.inl rfl
    | false =>
      cases hfg : z.2.1.forgery w P E s.2.1.1 s.2.1.2 with
      | some c =>
        obtain ⟨hv, hfresh⟩ := hinv.sound.verify_forgery hfg
        refine Or.inr (Or.inl ?_)
        simp only [G, consLogGame, Reduction.game, consLogRed, sigGame, out, hfg, Option.getD_some,
          ← hinv.pk_eq, hinv.signed_eq, hv, hfresh, not_false_eq_true, decide_true, Bool.and_self]
      | none =>
        cases hcol : z.2.1.collision w P E s.2.1.1 s.2.1.2 with
        | some c =>
          refine Or.inr (Or.inr ?_)
          simpa only [Option.getD_some] using hinv.sound.isBindingCollision_collision hM hcol
        | none => exact (hnot (hinv.sound.conserved hks hfg hcol z.1)).elim
  -- Step 3: identify each averaged event with the corresponding primitive experiment.
  have hX := eval_extractSetup_bind P fun ck ct =>
    (consGame (voleAct w .full P).toActScheme (ck, ct.1)).run (A (ck, ct.1))
  have hY₀ : ProbComp.eval (extractSetup P >>= Y₀) =
      ProbComp.eval (ksExperiment P.nizk E (spendRel w .full P) (consKsReduction w P A)) := by
    have hdrop := eval_extractSetup_bind P fun ck ct =>
      consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure (z.2.1.escapes w P E ct.1 ct.2)
    have heq : Y₀ = fun s => consTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure (z.2.1.escapes w P E s.2.1.1 s.2.1.2) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [ksExperiment, consKsReduction, ConsLog.escapes, bind_assoc, pure_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hY₁ : ProbComp.eval (extractSetup P >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (consSigReduction w P E A)) := by
    unfold consSigReduction
    rw [eval_run_sample_bind]
    refine congrArg ProbComp.eval (congrArg _ (funext fun s => ?_))
    exact Reduction.run_game _ _ _
  have hY₂ : ProbComp.eval (extractSetup P >>= Y₂) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment (consBindReduction w P E A)) := by
    have hdrop := eval_extractSetup_bind P fun ck ct =>
      consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision ck
          ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck)))
    have heq : Y₂ = fun s => consTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision s.1
          ((z.2.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, consBindReduction,
      bind_assoc, pure_bind]
  rw [actConservationAdv, hsetup]
  rw [hX, hY₀, hY₁, hY₂] at hsplit
  unfold consCrsDist ksAdv sigUfAdv bindAdv
  dsimp only [hM] at hsplit
  linarith

end Online

end MoleSpec.Credential
