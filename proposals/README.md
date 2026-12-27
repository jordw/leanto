# proposals/: proposed specs

`Specs/` is human-owned: agents do not edit it. A spec an agent proposes goes
here instead, as a module in the same `Spec` namespace a spec in `Specs/`
would use (Leanto/Specs.lean), with its proof in `Proofs/` like any other.
`bin/test` and `Proofs/Axioms.lean` check these exactly as they check
`Specs/` (`leanto check Specs proposals Proofs`: proved, no `sorry`,
standard axioms only), so a proposal stays proved until someone adopts or
drops it.

To adopt one: move its definitions into the `Specs/` module it extends,
delete the proposal file, and point the proof's import at that module.

The open proposals:

| Proposal | Extends | Proof |
|---|---|---|
| `Examples.Money.Spec.*` rounding, conversion, split, ledger (`proposals/MoneyArith.lean`) | `Examples.Money` | `Proofs/MoneyArith.lean` |
| `Examples.Validators.Spec.*` integer fields, frames (`proposals/ValidatorsWire.lean`) | `Examples.Validators` | `Proofs/ValidatorsWire.lean` |
| `Examples.Raft.Spec.*` single-step transitions (`proposals/RaftTransitions.lean`) | `Examples.Raft` | `Proofs/RaftTransitions.lean` |
| `Examples.Paxos.Spec.*` single-step rules (`proposals/PaxosTransitions.lean`) | `Examples.Paxos` | `Proofs/PaxosTransitions.lean` |
| `Examples.Cart.Spec.*` subtotal, tiers (`proposals/Cart.lean`) | `Examples.Cart` | `Proofs/Cart.lean` |
| `Examples.Consent.Spec.*` (`proposals/Consent.lean`) | `Examples.Consent` | `Proofs/Consent.lean` |

Adopted (2026-12-05):

- `Spec.stableAgreement` (was `PaxosStable.lean`): `Specs/Paxos.lean`,
  proved in `Proofs/PaxosStable.lean`.
- `Spec.electionSafetyUnderKit`:
  `Specs/Raft.lean`, proved in `Proofs/RaftKit.lean`.
- apps/refund's `Spec.providerCallsIdempotent` and
  `Spec.providerCallsBounded`:
  `apps/refund/Specs/Refund.lean`.

Adopted (2026-12-27):

- apps/refund's `Spec.notRefundedMeansDeclined`, `Spec.reconciledMeansAbsent`,
  `Spec.refundedMeansRecorded` and `Spec.reconcilingOnlyAsks`:
  `apps/refund/Specs/Refund.lean`, proved in `apps/refund/Proofs/Settled.lean`.

`kitIsSpec` is on hold until the kit design settles.
