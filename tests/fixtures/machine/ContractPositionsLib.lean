import tests.fixtures.machine.ContractKits

/-!
Helpers for tests.fixtures.machine.ContractPositions that are **not** under its `--proofs`
modules, as a helper of the function's own module or of a kit's module is in
a real project: the contract cannot unfold them, so it must read their `Prop`
arguments as hypotheses (Leanto.Contract.Kits.propArgIsHyp).
-/

namespace Fixtures.ContractPositionsLib

/-- `p → q`: `p` is a hypothesis, though it is passed as an argument. -/
def OutImplies (p q : Prop) : Prop := p → q

/-- Looks like an environment assumption by its name. -/
def reliableNetwork : Bool := true

end Fixtures.ContractPositionsLib

/-! Definitions in a kit's namespace beside, not inside, `NetKit.Faults`: a
hypothesis bounded by one assumes what it says, not what `Faults.spec` says. -/
namespace Fixtures.ContractKits.NetKit

def strict : Faults := Faults.none

def quiet (f : Faults) : Prop := f.loss = false

end Fixtures.ContractKits.NetKit
