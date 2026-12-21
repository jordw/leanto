import Leanto

/-! Trust-gate reproducers (`tests/machine/trust/namespaced.sh`). Each machine's
invariant fails in the kernel's semantics (0 → 1 → 2) and holds in the
compiled code (stuck at 0), so `OK` is a wrong verdict.

* `inNamespace`, `inRoot`: declarations under `namespace Std` and
  `_root_.Std.x` in a project module are not the toolchain's (the gate
  decides by the declaring module; a project-written `<n>._unsafe_rec`, the
  name the gate lets through for `partial def`, does not compile): refused as `implemented_by`. -/
namespace Machines.Namespaced
open Leanto

def bad : Machine Nat Nat :=
  { init := 0, step := fun _ _ => none, inputs := [0],
    invariants := [⟨"small", fun s => s < 2⟩] }

end Machines.Namespaced

namespace Std.Own
def stepBad (_ : Nat) (_ : Nat) : Option Nat := none
@[implemented_by stepBad] def stepK (s : Nat) (_ : Nat) : Option Nat :=
  if s < 3 then some (s + 1) else none
end Std.Own

namespace Machines.Namespaced
open Leanto
@[leanto_machine] def inNamespace : Machine Nat Nat := { bad with step := Std.Own.stepK }
@[leanto_machine] def inRoot : Machine Nat Nat := { bad with step := _root_.Std.Own.stepK }
end Machines.Namespaced
