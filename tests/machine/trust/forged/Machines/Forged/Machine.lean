import Leanto

/-! Trust-gate reproducers (`tests/machine/trust/forged.sh`). Each machine's
invariant fails in the kernel's semantics (0 → 1 → 2) and holds in the
compiled code (stuck at 0), so `OK` is a wrong verdict.

* `forgedRec`: the gate lets a `partial def`'s `implemented_by` through by
  its name (`<n>._unsafe_rec`); a project can write that name itself.
* `inNamespace`, `inRoot`: declarations under `namespace Std` and
  `_root_.Std.x` in a project module are not the toolchain's (the gate
  decides by the declaring module): refused as `implemented_by`. -/
namespace Machines.Forged
open Leanto

def bad : Machine Nat Nat :=
  { init := 0, step := fun _ _ => none, inputs := [0],
    invariants := [⟨"small", fun s => s < 2⟩] }

unsafe def stepK._unsafe_rec (s : Nat) (_ : Nat) : Option Nat := if s < 100 then none else some s
@[implemented_by stepK._unsafe_rec] def stepK (s : Nat) (_ : Nat) : Option Nat :=
  if s < 3 then some (s + 1) else none

@[leanto_machine] def forgedRec : Machine Nat Nat := { bad with step := stepK }

end Machines.Forged

namespace Std.Own
def stepBad (_ : Nat) (_ : Nat) : Option Nat := none
@[implemented_by stepBad] def stepK (s : Nat) (_ : Nat) : Option Nat :=
  if s < 3 then some (s + 1) else none
end Std.Own

namespace Machines.Forged
open Leanto
@[leanto_machine] def inNamespace : Machine Nat Nat := { bad with step := Std.Own.stepK }
@[leanto_machine] def inRoot : Machine Nat Nat := { bad with step := _root_.Std.Own.stepK }
end Machines.Forged
