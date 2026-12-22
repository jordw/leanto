import Lean

/-!
# Adding a proof

Every theorem `leanto gen` proves goes through `addThm`, which has the kernel check it: most of
a gen's time, since the proofs work by evaluation. `LEANTO_KERNEL=skip` (`bin/test` without `--verify`, for
iterating) builds the same theorem but skips the kernel's check; the generated code is the
same, CI's runs always check, and the gen cache neither serves nor stores it.
-/
namespace Leanto.Core.Kernel
open Lean

/-- Add a proved theorem: checked by the kernel, unless `LEANTO_KERNEL=skip`. -/
def addThm (t : TheoremVal) : CoreM Unit := do
  if (← IO.getEnv "LEANTO_KERNEL") == some "skip" then
    withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t)
  else
    addDecl (.thmDecl t)

/-- An axiom that `n` rests on, other than Lean's three. `seen` holds the constants already found to
rest on none: a gen audits every theorem it adds, and each rests on those before it, so walking them
all again each time (`collectAxioms`) is quadratic. -/
partial def badAxiom (seen : IO.Ref NameHashSet) (n : Name) : CoreM (Option Name) := do
  if (← seen.get).contains n then return none
  seen.modify (·.insert n)
  let env ← getEnv
  -- of an imported constant, Lean has recorded the axioms
  if (env.getModuleIdxFor? n).isSome then
    return (← collectAxioms n).find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
  let some c := env.checked.get.find? n | throwError "no constant {n}"
  if c matches .axiomInfo _ then return some n
  let used := c.type.getUsedConstants ++ (c.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) ++
    (match c with | .inductInfo v => v.ctors.toArray | _ => #[])
  for d in used do
    if let some a ← badAxiom seen d then return some a
  return none

end Leanto.Core.Kernel
