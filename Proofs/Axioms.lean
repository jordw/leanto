import Lean
import Proofs.Paxos
import Proofs.Raft
import Proofs.FeatureFlags
import Proofs.Money
import Proofs.Validators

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
#assert_standard_axioms Examples.FeatureFlags.bucketBelow100
#assert_standard_axioms Examples.FeatureFlags.monotone
#assert_standard_axioms Examples.FeatureFlags.nobodyAtZero
#assert_standard_axioms Examples.FeatureFlags.everybodyFrom100
#assert_standard_axioms Examples.Money.parseExact
#assert_standard_axioms Examples.Money.roundTrip
#assert_standard_axioms Examples.Money.rejectsNoDigits
#assert_standard_axioms Examples.Money.separatorsExact
#assert_standard_axioms Examples.Validators.luhnCheckDigitValid
#assert_standard_axioms Examples.Validators.luhnDetectsSubstitution
#assert_standard_axioms Examples.Validators.ibanCheckDigitsValid
