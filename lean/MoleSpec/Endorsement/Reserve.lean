module

public import MoleSpec.Endorsement.Schedule
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reserving a verification coordinate

The Moderator Protocol (`#moderator-configuration-format`) gives `L ≤ 65535` and each real
show has `show_index < L`. Thus the final 16-bit index is always available for an internal key
check, even after the Client has spent its entire allowance. No extra presentation is sent.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib.Crypto.AnonymousToken.MintPresent

variable {C : IhatCarriers} [DecidableEq C.PK] {M R : Type} {u v : ℕ}
  {S : IhatScheme C} {H : Binding C M R} (P : Schedule S H u v)

/-- Reserve an unused PRF coordinate for any target handle. The context here is an arbitrary
public input; it is never used as a Moderator origin or transmitted. -/
def Schedule.reserve (b : Bool) (j : Fin u) : Layout P b (v + 1) := by
  let x : Fin u × Domain C := (j, P.epoch j, ⟨65535, by decide⟩)
  have fresh : x ∉ Set.range (P.coords b) := by
    rintro ⟨i, h⟩
    have he : (P.index b i).val = 65535 :=
      congrArg (fun a : Fin u × Domain C => a.2.2.val) h
    exact (Nat.ne_of_lt (lt_of_lt_of_le (P.inRange b i) (P.valid i).presentationLimit_le)) he
  refine ⟨⟨_, Fin.cons_injective_of_injective fresh (P.coords b).injective⟩, Fin.succ, ?_⟩
  intro i
  exact Fin.cons_succ (α := fun _ : Fin (v + 1) => Fin u × Domain C) x (P.coords b) i

/-- The verification point belongs to the requested token slot. -/
theorem Schedule.reserve_slot (b : Bool) (j : Fin u) :
    ((P.reserve b j).query 0).1 = j := by simp [reserve]

end MoleSpec.Endorsement
