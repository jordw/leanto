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

| Proposal | Extends | Proof |
|---|---|---|
| `PaxosStable.lean`: `Spec.stableAgreement` | `Specs/Paxos.lean` | `Proofs/PaxosStable.lean` |
