import Lean
import Proofs.Paxos
import Proofs.Raft
import Proofs.Semver
import Proofs.ORSet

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
#assert_standard_axioms Examples.ORSet.mergeComm
#assert_standard_axioms Examples.ORSet.mergeAssoc
#assert_standard_axioms Examples.ORSet.mergeIdem
#assert_standard_axioms Examples.ORSet.mergeRespects
#assert_standard_axioms Examples.ORSet.containsRespects
#assert_standard_axioms Examples.ORSet.elementsIff
#assert_standard_axioms Examples.ORSet.addWins
#assert_standard_axioms Examples.ORSet.observedRemove
#assert_standard_axioms Examples.ORSet.tagsFresh
#assert_standard_axioms Examples.ORSet.addWinsInRuns
