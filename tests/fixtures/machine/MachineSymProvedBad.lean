import tests.fixtures.machine.MachineSym

/-! Machines whose `provedSymmetry` names do not validate
(`tests/machine/symproved.sh`): `leanto check` must refuse each of
them rather than skip its runtime audit on trust.

* `symBogus` names a theorem that does not exist.
* `symWrongProof` names a real symmetry proof, but of a different
  machine (`symGood`, not `symBuggy`).
* `symWrongType` names a declaration whose type is not an
  `IsSymmetryOn` at all. -/

namespace Fixtures.MachineSymProvedBad

open Leanto
open Fixtures.MachineSym

@[leanto_machine] def symBogus : Machine St In :=
  { symGood with provedSymmetry := some "Fixtures.MachineSymProvedBad.missing" }

@[leanto_machine] def symWrongProof : Machine St In :=
  { symBuggy with provedSymmetry := some "Fixtures.MachineSym.symGood_symmetry" }

@[leanto_machine] def symWrongType : Machine St In :=
  { symGood with provedSymmetry := some "Fixtures.MachineSym.atMostOne" }

end Fixtures.MachineSymProvedBad
