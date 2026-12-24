module

public import MoleSpec.Endorsement.Schedule
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reserving a verification coordinate

The Moderator Protocol (`{#moderator-configuration-format}`) gives `L ≤ 65535` and each real
show has `show_index < L`. Thus the final 16-bit index `65535` is always distinct from every
scheduled show, even after the Client has spent its entire allowance. No extra presentation is
sent.

## PRF domain requirement

`Schedule.reserve` queries `deriveAt` at `(P.epoch j, 65535)`. This index exceeds every valid wire
show index (`≤ 65534`) and is disallowed by `S.cfg.maxShowsCap` whenever `maxShowsCap = some c`
with `c ≤ 65535` (so `65535` is not `< c`; `none` is unbounded); it also places the *issuance*
context `P.epoch j` in the `ctx_red` slot. Discharging a bound that
uses `Schedule.reserve` (such as `H1_discharge`) therefore requires `deriveNf` to be a PRF across
the full `Domain C = C.Context × Fin 65536`, including index `65535` (for example, a scheme with
`maxShowsCap = some 256` that encodes `show_index` in a single octet would not satisfy this).
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib.Crypto.AnonymousToken.MintPresent

variable {C : IhatCarriers} [DecidableEq C.PK] {M R : Type} {u v : ℕ}
  {S : IhatScheme C} {H : Binding C M R} (P : Schedule S H u v)

/-- Reserve the unused PRF coordinate `(P.epoch j, 65535)` for target handle `j`. The point is
never transmitted as a presentation, but it puts an issuance context in the `ctx_red` slot and
uses index `65535` (above every valid show index `≤ 65534`, and outside `S.cfg.maxShowsCap`
whenever `maxShowsCap = some c` with `c ≤ 65535`, so `65535` is not `< c`), so callers discharging
through `deriveAt` require PRF security on the full `C.Context × Fin 65536` domain including
`65535`. -/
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
