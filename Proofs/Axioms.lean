import Lean
import Proofs.Paxos
import Proofs.Raft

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
