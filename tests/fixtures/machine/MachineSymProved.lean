import tests.fixtures.machine.MachineSym

/-! A machine whose symmetry is proved, named in `provedSymmetry`
(`tests/machine/symproved.sh`).

`symGoodProved` is `Fixtures.MachineSym.symGood` with the proved
symmetry `symGoodProved_symmetry` named: `leanto check` validates
that theorem (exactly `symGoodProved.IsSymmetryOn wellFormed canon`,
standard axioms only) and skips the runtime `symAudit` audit,
printing `symmetry proved: …` in the OK text. The proof below is
`symGood_symmetry` transported across the `provedSymmetry` field
(`Machine.IsSymmetryOn.withProvedSymmetry`): naming a proof changes
no obligation. -/

namespace Fixtures.MachineSymProved

open Leanto
open Fixtures.MachineSym

@[leanto_machine] def symGoodProved : Machine St In :=
  { symGood with
    provedSymmetry := some "Fixtures.MachineSymProved.symGoodProved_symmetry" }

/-- `canon` is a symmetry of `symGoodProved` on well-formed states:
`symGood_symmetry`, for the machine value with the proof named. -/
def symGoodProved_symmetry : symGoodProved.IsSymmetryOn wellFormed canon :=
  symGood_symmetry.withProvedSymmetry (m := symGood)
    (some "Fixtures.MachineSymProved.symGoodProved_symmetry")

/-- End to end: the quotient certificate plus the proved symmetry give
every invariant on every reachable state of the unreduced machine,
with no runtime audit. -/
theorem symGoodProved_invariants {s : St} (hr : symGoodProved.Reachable s)
    (hcert : symGoodProved.certifiedBy canon = true) :
    symGoodProved.AllInvariants s :=
  symGoodProved.invariant_of_certifiedBy_on symGoodProved_symmetry hcert hr

end Fixtures.MachineSymProved
