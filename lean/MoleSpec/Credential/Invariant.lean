module

public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.MultiModerator
import CslibFrontier.Tactic.SuppCases

/-!
# Credentials: what a Moderator's books always satisfy

Some properties of a Moderator hold on every run of every game, against every adversary and for
every scheme, because the Moderator's own bookkeeping enforces them. They are stated here as
invariants of the oracle procedures and lifted to runs with
`MoleSpec.OracleGame.forall_mem_support_law`.

The main one is `S5`: a Moderator accepts each nullifier at most once in each credential
context. Its probability of failure is exactly zero. It is the property VOLE-ACT asks of the
caller of `SpendResponse` (`{#spending}`: a request whose nullifier is already recorded must be
rejected, and the check and the record must be atomic).

## Main definitions

* `MoleSpec.Credential.Ledger.WellFormed`: the nullifier store has no repetition, and it has one
  entry per accepted presentation.

## Main results

* `MoleSpec.Credential.wellFormed_modOracle`: every operation of a Moderator preserves
  `Ledger.WellFormed`.
* `MoleSpec.Credential.wellFormed_consGame`: the single-Moderator conservation game keeps
  well-formed books on every run.
* `MoleSpec.Credential.s5_single_use`: `S5`. At every Moderator's oracle-enforced `modOracle`
  ledger in the many-Moderator `consGame` (including after `corrupt` leaks `sk`, since `multiGame`
  still runs `modOracle`; a real-world malicious Moderator need not enforce its own nullifier
  store), every nullifier is accepted at most once per context, on every run.
* `MoleSpec.Credential.s5_single_use_prob`: for every fixed `pp`, the `ENNReal`
  `PMF.toOuterMeasure` probability that some Moderator's modeled `consGame` ledger accepts a
  nullifier twice in one context is zero.
* `MoleSpec.Credential.s5_single_use_pr`: the same property as a `Pr[...] = 0` bound averaged over
  `S.setup` in the many-Moderator `consGame`.
* `MoleSpec.Credential.nodup_seen_honestGame`: the same nullifier-store uniqueness for the
  single-Moderator game for revocation.
* `MoleSpec.Credential.honestGame_finish_zero_imp`: in the game for revocation, an accepted
  presentation that spends from revoked Credentials is one that no honest Credential covers.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability

variable {w : ℕ} {T : ActTypes} [DecidableEq T.Ctx] [DecidableEq T.Nf]

/-- The books of a Moderator are well formed when the nullifier store has no repetition and has
exactly one entry for each accepted presentation. -/
structure Ledger.WellFormed (l : Ledger T) : Prop where
  /-- No nullifier is recorded twice in the same context. -/
  nodup_seen : l.seen.Nodup
  /-- Each accepted presentation recorded one nullifier. -/
  length_seen : l.seen.length = l.pending.length

/-- The number of presentations a Moderator accepted under the nullifier `nf` in context
`ctx`. -/
def Ledger.accepted (l : Ledger T) (ctx : T.Ctx) (nf : T.Nf) : ℕ := l.seen.count (ctx, nf)

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- The empty books are well formed. -/
theorem Ledger.wellFormed_empty : (Ledger.empty : Ledger T).WellFormed :=
  ⟨List.nodup_nil, rfl⟩

/-- In well-formed books every nullifier was accepted at most once per context. -/
theorem Ledger.WellFormed.accepted_le_one {l : Ledger T} (h : l.WellFormed) (ctx : T.Ctx)
    (nf : T.Nf) : l.accepted ctx nf ≤ 1 :=
  List.nodup_iff_count_le_one.mp h.nodup_seen (ctx, nf)

/-- Every operation of a Moderator keeps its books well formed. -/
theorem wellFormed_modOracle (S : ActScheme w T) (pp : T.PP) (q : ModQuery w T) (st : ModState T)
    (h : st.ledger.WellFormed) :
    ∀ z ∈ (ProbComp.eval (modOracle S pp q st)).support, z.2.ledger.WellFormed := by
  intro z hz
  cases q with
  | issue ctx c req =>
    -- An issuance changes only the credits granted and the issuance count.
    simp only [modOracle] at hz
    supp_cases hz with ⟨o, -, hz⟩
    cases o with
    | none =>
      supp_cases hz
      exact h
    | some resp =>
      supp_cases hz
      exact ⟨h.nodup_seen, h.length_seen⟩
  | spend ctx chal s pres =>
    -- An accepted presentation records a nullifier that was not in the store, and one pending
    -- update.
    simp only [modOracle] at hz
    split at hz
    · supp_cases hz
      exact h
    · split at hz
      next hc =>
        supp_cases hz
        exact ⟨List.nodup_cons.mpr ⟨hc.2, h.nodup_seen⟩, by
          simp [Ledger.accept, h.length_seen]⟩
      next =>
        supp_cases hz
        exact h
  | refund hd r =>
    -- An update clears a pending entry in place.
    simp only [modOracle] at hz
    split at hz
    · supp_cases hz with ⟨o, -, hz⟩
      cases o with
      | none =>
        supp_cases hz
        exact h
      | some u =>
        supp_cases hz
        exact ⟨h.nodup_seen, by simp [Ledger.refund, h.length_seen]⟩
    · supp_cases hz
      exact h

/-- The conservation game starts from well-formed books. -/
private theorem wellFormed_init_consGame (S : ActScheme w T) (pp : T.PP) :
    ∀ ps ∈ (ProbComp.eval (consGame S pp).init).support, ps.2.ledger.WellFormed := by
  intro ps hps
  simp only [consGame] at hps
  supp_cases hps with ⟨ks, -, rfl⟩
  exact Ledger.wellFormed_empty

/-- The books of the Moderator of the conservation game are well formed on every run. -/
theorem wellFormed_consGame (S : ActScheme w T) (pp : T.PP)
    (A : T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) T.Ctx) :
    ∀ z ∈ ((consGame S pp).law A).support, z.2.ledger.WellFormed :=
  OracleGame.forall_mem_support_law (consGame S pp) (fun st => st.ledger.WellFormed)
    (wellFormed_init_consGame S pp) (fun q s hs => wellFormed_modOracle S pp q s hs) A

/-- **`S5`: a nullifier is used once.** In the `n`-Moderator `consGame` with corruption, at every
Moderator's oracle-enforced `modOracle` ledger and on every run, each nullifier was accepted at
most once in each context. This holds even after `corrupt` leaks `sk` because `multiGame` keeps
running `modOracle`; it does not constrain a real-world malicious Moderator that ignores its own
nullifier store. It holds for every fixed `pp`, every scheme and every adversary, with no error. -/
theorem s5_single_use (S : ActScheme w T) (pp : T.PP) (n : ℕ)
    (A : (Fin n → T.PK) → ProbOracleComp
      (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := T)) T.SK) (Fin n × T.Ctx)) :
    ∀ z ∈ ((multiGame n (consGame S pp) (·.sk)).law A).support,
      ∀ m ctx nf, (z.2.inst m).ledger.accepted ctx nf ≤ 1 := by
  intro z hz m ctx nf
  have hwf := forall_mem_support_law_multiGame n (consGame S pp) (·.sk)
    (fun st => st.ledger.WellFormed) (wellFormed_init_consGame S pp)
    (fun q s hs => wellFormed_modOracle S pp q s hs) A z hz m
  exact hwf.accepted_le_one ctx nf

/-- `S5` as an `ENNReal` `PMF.toOuterMeasure` probability for a fixed `pp`: in the `n`-Moderator
`consGame`, the event that some Moderator's oracle-enforced ledger accepted some nullifier twice
in one context has measure zero (including after `sk` leakage via `corrupt`). -/
theorem s5_single_use_prob (S : ActScheme w T) (pp : T.PP) (n : ℕ)
    (A : (Fin n → T.PK) → ProbOracleComp
      (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := T)) T.SK) (Fin n × T.Ctx)) :
    ((multiGame n (consGame S pp) (·.sk)).law A).toOuterMeasure
      {z | ∃ m ctx nf, 1 < (z.2.inst m).ledger.accepted ctx nf} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro z hz ⟨m, ctx, nf, hlt⟩
  exact absurd (s5_single_use S pp n A z hz m ctx nf) (not_le.mpr hlt)

/-- `S5` as a real experiment probability averaged over `S.setup`: in the `n`-Moderator `consGame`,
the probability that some Moderator's oracle-enforced ledger contains a duplicate `(ctx, nf)`
entry is zero. -/
theorem s5_single_use_pr (S : ActScheme w T) (n : ℕ)
    (A : T.PP → (Fin n → T.PK) → ProbOracleComp
      (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := T)) T.SK) (Fin n × T.Ctx)) :
    Pr[S.setup >>= fun pp =>
      ((multiGame n (consGame S pp) (·.sk)).withFinish fun _ st =>
        decide (∃ m : Fin n, ¬(st.inst m).ledger.seen.Nodup)).run (A pp)] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨pp, -, hb⟩ := hb
  rw [OracleGame.eval_run, OracleGame.law_withFinish, PMF.mem_support_map_iff] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  simp only [OracleGame.withFinish, decide_eq_false_iff_not, not_exists, not_not]
  intro m
  exact (forall_mem_support_law_multiGame n (consGame S pp) (·.sk)
    (fun st => st.ledger.WellFormed) (wellFormed_init_consGame S pp)
    (fun q s hs => wellFormed_modOracle S pp q s hs) (A pp) z hz m).nodup_seen

/-- Every operation of the game for revocation keeps the nullifier store free of repetition.
Only an honest presentation and a submitted one extend the store, each with a nullifier that was
not in it. -/
private theorem nodup_seen_honestOracle (S : ActScheme w T) (pp : T.PP) (q : HonestQuery w T)
    (st : HonestState T) (h : st.seen.Nodup) :
    ∀ z ∈ (ProbComp.eval (honestOracle S pp q st)).support, z.2.seen.Nodup := by
  intro z hz
  cases q with
  | issue ctx c =>
    -- An honest issuance does not touch the store.
    simp only [honestOracle] at hz
    supp_cases hz with ⟨ir, -, o, -, hz⟩
    split at hz
    · supp_cases hz
      exact h
    · split at hz <;> supp_cases hz <;> exact h
  | present i chal s r =>
    simp only [honestOracle] at hz
    split at hz
    · split at hz
      · supp_cases hz with ⟨o, -, hz⟩
        split at hz
        · supp_cases hz
          exact h
        · split at hz
          · supp_cases hz
            exact h
          · split at hz
            next hc =>
              -- The presentation is accepted: its nullifier is new, and the update that
              -- follows does not touch the store.
              have h' := List.nodup_cons.mpr ⟨hc.2, h⟩
              supp_cases hz with ⟨o', -, hz⟩
              split at hz
              · supp_cases hz
                exact h'
              · split at hz <;> supp_cases hz <;> exact h'
            next =>
              supp_cases hz
              exact h
      · supp_cases hz
        exact h
    · supp_cases hz
      exact h
  | reveal i =>
    -- Taking a Credential does not touch the store.
    simp only [honestOracle] at hz
    split at hz <;> supp_cases hz <;> exact h
  | submit ctx chal s pres =>
    simp only [honestOracle] at hz
    split at hz
    · supp_cases hz
      exact h
    · split at hz
      next hc =>
        -- The presentation is accepted: its nullifier is new.
        supp_cases hz
        exact List.nodup_cons.mpr ⟨hc.2, h⟩
      next =>
        supp_cases hz
        exact h

/-- The nullifier store of the game for revocation has no repetition, on every run. -/
theorem nodup_seen_honestGame (S : ActScheme w T) (pp : T.PP) (zero : Bool)
    (A : T.PK → ProbOracleComp (HonestQuery.Reply (w := w) (T := T)) Unit) :
    ∀ z ∈ ((honestGame S pp zero).law A).support, z.2.seen.Nodup := by
  refine OracleGame.forall_mem_support_law (honestGame S pp zero) (fun st => st.seen.Nodup)
    (fun ps hps => ?_) (fun q s hs => nodup_seen_honestOracle S pp q s hs) A
  simp only [honestGame] at hps
  supp_cases hps with ⟨ks, -, rfl⟩
  exact List.nodup_nil

/-- In the game for revocation, winning with `zero` set implies winning without it: a
presentation that spends from revoked Credentials is not covered by an honest Credential. -/
theorem honestGame_finish_zero_imp (S : ActScheme w T) (pp : T.PP) (u : Unit)
    (st : HonestState T) :
    (honestGame S pp true).finish u st = true → (honestGame S pp false).finish u st = true := by
  simp only [honestGame, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_iff]
  rintro ⟨a, ha, hrev⟩
  exact ⟨a, ha, not_covered_of_spendsRevoked hrev⟩

end MoleSpec.Credential
