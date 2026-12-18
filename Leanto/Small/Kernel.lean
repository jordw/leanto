import Lean

/-!
# Adding a proof

Every theorem `leanto gen` proves goes through `addThm`, which has the kernel check it: most of
a gen's time, since the proofs work by evaluation. `LEANTO_KERNEL=skip` (`bin/test` without `--verify`, for
iterating) builds the same theorem but skips the kernel's check; the generated code is the
same, a run like that never stamps, and the gen cache neither serves nor stores it.
-/
namespace Leanto.Small.Kernel
open Lean

/-- Add a proved theorem: checked by the kernel, unless `LEANTO_KERNEL=skip`. -/
def addThm (t : TheoremVal) : CoreM Unit := do
  if (← IO.getEnv "LEANTO_KERNEL") == some "skip" then
    withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t)
  else
    addDecl (.thmDecl t)

end Leanto.Small.Kernel
