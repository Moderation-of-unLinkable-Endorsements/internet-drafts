module

public import MoleSpec.Moderation.Defs
public import MoleSpec.Moderation.Step
public import MoleSpec.Moderation.Frame
public import MoleSpec.Moderation.Invariant
public import MoleSpec.Moderation.Security
public import MoleSpec.Moderation.Necessity

/-!
# The moderation protocol

Spend challenges, presentations, receipts and updates between Client, Moderator and Relying
Party, parameterized by a multi-Moderator, multi-Relying-Party `Deployment` (with possibly shared
platform keys `keyOf`), adaptive Relying Party corruption, 16-bit amounts, and the four protocol
rules in `Fixes` (`spendNonce`, `origin`, `zeroDefault`, `oneUpdate`).

* `MoleSpec.Moderation.Defs`: `Fixes`, `Deployment`, `SpendParams`, `Spent`, `Receipt`, `Msg`,
  `State`, and the honest parties' checks and update bookkeeping.
* `MoleSpec.Moderation.Step`: `Query`, `handler`, the stateful reduction `Deployment.reduction`
  (with its `2 * n` query bound), `exp`, `Step`, and `law_invariant`.
* `MoleSpec.Moderation.Frame`: exact step characterizations (`step_challenge` through
  `step_forge`), monotonicity (`Step.mono`), and per-field frame lemmas.
* `MoleSpec.Moderation.Invariant`: the joint-state invariant `Inv` and exact corruption tracking
  (`corrupted_eq_map_of_mem_support`).
* `MoleSpec.Moderation.Security`: `S5`, spend-context authenticity, `S7`, `S8`, `S9`, `S10`
  (under `FIX_ZERO_DEFAULT + FIX_ONE_UPDATE`, and under `FIX_ZERO_DEFAULT + FIX_SPEND_NONCE` with
  origin binding), `S10b`, and 16-bit refund cap and conservation bounds.
* `MoleSpec.Moderation.Necessity`: probability-one counterexamples when any rule in `Fixes`,
  role separation, or strong unforgeability is dropped, plus concrete `Witness` instantiations.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Moderation: reduction, invariant and security
`MoleSpec.Moderation.Deployment.isQueryBounded_reduction,
`MoleSpec.Moderation.Step.mono,
`MoleSpec.Moderation.inv_of_mem_support,
`MoleSpec.Moderation.corrupted_eq_map_of_mem_support,
`MoleSpec.Moderation.Deployment.CapOk.exists_update_le,
`MoleSpec.Moderation.S5_game_eq_zero,
`MoleSpec.Moderation.spend_context_game_le,
`MoleSpec.Moderation.S7_game_le,
`MoleSpec.Moderation.S8_game_eq_zero,
`MoleSpec.Moderation.S9_game_le,
`MoleSpec.Moderation.S9_game_eq_zero,
`MoleSpec.Moderation.S10_game_le,
`MoleSpec.Moderation.S10_game_nonce_le,
`MoleSpec.Moderation.S10b_game_le,
`MoleSpec.Moderation.refund_cap_game_eq_zero,
`MoleSpec.Moderation.credited_cap_game_eq_zero,
`MoleSpec.Moderation.credited_cap_nonce_game_le,
`MoleSpec.Moderation.refund_conservation_game_eq_zero,
-- MoleSpec.Moderation: necessity and sharpness
`MoleSpec.Moderation.replay_game_eq_one,
`MoleSpec.Moderation.crossRP_game_eq_one,
`MoleSpec.Moderation.finalize_game_eq_one,
`MoleSpec.Moderation.double_refund_game_eq_one,
`MoleSpec.Moderation.double_refund_credited_cap_eq_one,
`MoleSpec.Moderation.double_refund_conservation_eq_one,
`MoleSpec.Moderation.crossRP_double_refund_game_eq_one,
`MoleSpec.Moderation.role_confusion_game_eq_one,
`MoleSpec.Moderation.role_confusion_S10_eq_one,
`MoleSpec.Moderation.malleable_sig_game_eq_one,
-- MoleSpec.Moderation: consistency witnesses
`MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero,
`MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero,
`MoleSpec.Moderation.Witness.replay_eq_one,
`MoleSpec.Moderation.Witness.crossRP_eq_one,
`MoleSpec.Moderation.Witness.finalize_eq_one,
`MoleSpec.Moderation.Witness.double_refund_eq_one,
`MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one,
`MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one,
`MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv,
`MoleSpec.Moderation.Witness.role_confusion_eq_one,
`MoleSpec.Moderation.Witness.role_confusion_S10_eq_one,
`MoleSpec.Moderation.Witness.malleable_sig_eq_one
```
-/
