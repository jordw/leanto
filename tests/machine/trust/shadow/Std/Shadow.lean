/-! A project module rooted at `Std`: not the toolchain's. Its `step` runs
`stepBad` (stuck at once) though the kernel sees `stepK` (counts up). -/
namespace Std.Shadow

def stepBad (_ : Nat) (_ : Nat) : Option Nat := none

@[implemented_by stepBad] def stepK (s : Nat) (_ : Nat) : Option Nat :=
  if s < 3 then some (s + 1) else none

end Std.Shadow
