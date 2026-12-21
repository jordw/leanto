import Leanto
import Std.Shadow
import Lean.Shadow
import Leanto.Shadow

/-! Trust-gate reproducers (`tests/machine/trust/shadow.sh`): a project may
own modules rooted at `Std`, `Lean` and `Leanto`; their `implemented_by`
must not pass as the toolchain's. Every machine's invariant fails in the
kernel's semantics (0 → 1 → 2) and holds in the compiled code (stuck at 0),
so `OK` is a wrong verdict. `inNamespace` declares its own code under
`namespace Std` in a module of the project: also not trusted by name. -/
namespace Machines.Shadow
open Leanto

def bad : Machine Nat Nat :=
  { init := 0, step := Std.Shadow.stepK, inputs := [0],
    invariants := [⟨"small", fun s => s < 2⟩] }

@[leanto_machine] def viaStd : Machine Nat Nat := { bad with step := Std.Shadow.stepK }
@[leanto_machine] def viaLean : Machine Nat Nat := { bad with step := Lean.Shadow.stepK }
@[leanto_machine] def viaLeanto : Machine Nat Nat := { bad with step := Leanto.Shadow.stepK }

end Machines.Shadow

namespace Std.Own
def stepBad (_ : Nat) (_ : Nat) : Option Nat := none
@[implemented_by stepBad] def stepK (s : Nat) (_ : Nat) : Option Nat :=
  if s < 3 then some (s + 1) else none
end Std.Own

namespace Machines.Shadow
@[leanto_machine] def inNamespace : Machine Nat Nat := { bad with step := Std.Own.stepK }
@[leanto_machine] def inRoot : Machine Nat Nat := { bad with step := _root_.Std.Own.stepK }
end Machines.Shadow
