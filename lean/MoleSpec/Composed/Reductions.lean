module

public import MoleSpec.Composed.Reductions.Endorsement
public import MoleSpec.Composed.Reductions.Credential
public import MoleSpec.Composed.Reductions.Auth
public import MoleSpec.Composed.Reductions.Revocation

/-!
# The composed protocol: explicit single-layer reductions

Every security bound of the composed three-layer MOLE protocol is proved by an explicit, computable
single-layer reduction that wraps an arbitrary composed adversary `A` and simulates the other
layers internally with explicit randomness via `ProbComp` and `ProbOracleComp.sample`. There are no
unformalized hybrid or "standard reduction" steps.

For each oracle reduction we prove **exact distribution equality** (or exact equality to the
multi-Moderator game followed by lossless single-position planting) and an **explicit query-count
upper bound** (plus output-length upper bounds for the Endorsement reductions). The binding
reduction `Config.bindingRedAt` is oracle-free (`ProbComp`), so it carries no query-count lemma.

* `MoleSpec.Composed.Reductions.Endorsement`:
  * `Config.ihatGrantAdv`, `Config.ihatAdv`: simulate `act` and `auth` internally, forwarding only
    `Query.endorse` to `IHAT.omufExperiment`. At most `q` issuance queries and at most `q` returned
    redemption attempts/proofs for a `q`-query adversary `A`.
  * `Config.bindingRedAt`: oracle-free `Endorsement.Binder` running stages 1 and 2 of a
    `ComposedBinder` from a fixed `JInv`-satisfying post-stage-0 snapshot `(st₀, aux₀, T)`
    (embedded as non-uniform advice), returning the **most recently** accepted redemption under a
    well-formed policy whose nullifier matches the target and whose projected field differs.
* `MoleSpec.Composed.Reductions.Credential`:
  * `eval_run_multiGame_at_le`: lossless single-position planting for `Credential.multiGame` (no
    factor-`M` loss for a fixed target `m`).
  * `Config.actMultiAdv`, `Config.actAdv`: under `FIX_ONE_UPDATE`, simulate `ihat` and `auth`
    internally, reducing to `Credential.multiConsExperiment` and `Credential.actConservationAdv`
    with at most `2 * q` queries.
* `MoleSpec.Composed.Reductions.Auth`:
  * `Config.authAdv`: simulates `ihat` and `act` internally, forwarding authenticator operations to
    `Auth.game` with exact equality for every terminal predicate `win` of the authenticator state
    (transferring `ufAdv`, `eufAdv`, `ufRoleAdv`, `roleSepAdv`, and `bindAdv`). At most
    `max 2 cfg.maxRps * q` queries (`issue`, `verify`, and `corrupt` combined).
* `MoleSpec.Composed.Reductions.Revocation`:
  * `revActBad`, `Config.revActMultiAdv`, `Config.revActAdv`, `Config.revAuthAdv`: the matching
    single-layer reductions for `Config.revGame`, reducing to `Credential.actHonestZeroForgeAdv` /
    `Credential.actHonestForgeAdv` (at most `q` queries) and `AuthScheme.ufAdv` (at most
    `max 2 cfg.maxRps * q` queries).
-/
