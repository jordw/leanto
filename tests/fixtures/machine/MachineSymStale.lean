import tests.fixtures.machine.MachineSym

/-! A machine whose `provedSymmetry` names a declaration under a namespace
that a stale build output also declares (`tests/machine/symstale.sh`).

The namespace `Fixtures.MachineSymStaleOld` is what this module's
declarations had before a module move; the test plants an `.olean` of that
old module name (declaring `marker` too) in the build tree. `leanto check`
must not import it on the strength of the name: the machine is refused,
naming the stale module. -/

namespace Fixtures.MachineSymStaleOld

open Leanto
open Fixtures.MachineSym

def marker : Nat := 1

@[leanto_machine] def symStale : Machine St In :=
  { symGood with provedSymmetry := some "Fixtures.MachineSymStaleOld.symGood_symmetry" }

end Fixtures.MachineSymStaleOld
