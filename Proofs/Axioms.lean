import Lean
import Proofs.Paxos
import Proofs.Raft
import Proofs.Semver

/-!
# Axiom check

`lake build` fails if a proved spec depends on `sorryAx` or on any axiom
beyond Lean's standard three.
-/

open Lean Elab Command

/-- Fails unless the constant uses only `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms n
  let bad := axs.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless bad.isEmpty do
    throwError "{n} depends on non-standard axioms: {bad.toList}"

#assert_standard_axioms Examples.Paxos.agreement
#assert_standard_axioms Examples.Raft.electionSafety
#assert_standard_axioms Examples.Semver.totalPreorder
#assert_standard_axioms Examples.Semver.reflexive
#assert_standard_axioms Examples.Semver.antisymmetric
#assert_standard_axioms Examples.Semver.transitive
#assert_standard_axioms Examples.Semver.eqIffSamePrecedence
#assert_standard_axioms Examples.Semver.prereleaseBelowRelease
#assert_standard_axioms Examples.Semver.numRoundTrip
#assert_standard_axioms Examples.Semver.identRoundTrip
