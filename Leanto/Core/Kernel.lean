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

/-- For `leanto lint`, which writes nothing and says that nothing was checked: whether a proof can be made is all that it asks. -/
initialize onlyMake : IO.Ref Bool ← IO.mkRef false

def skipped : IO Bool := return (← onlyMake.get) || (← IO.getEnv "LEANTO_KERNEL") == some "skip"

/-- Add a proved theorem: checked by the kernel, unless `LEANTO_KERNEL=skip`. -/
def addThm (t : TheoremVal) : CoreM Unit := do
  if ← skipped then
    withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t)
  else
    addDecl (.thmDecl t)

/-- Adds proved theorems of which none rests on another: the kernel checks each, as `addThm` has it do, up to `width` of them side by
side (each at work takes memory of its own, for a large model over half a GB). One is added only when the kernel has accepted it, in this
same environment; if it doesn't accept one, `addThm` says why. -/
def addThms (ts : List TheoremVal) (width : Nat := 4) : CoreM Unit := do
  if ts.length < 2 || (← skipped) then ts.forM addThm; return
  let env := (← getEnv).toKernelEnv
  let opts := debug.skipKernelTC.set (← getOptions) false
  let todo ← IO.mkRef ts.zipIdx
  let next : IO (Option (TheoremVal × Nat)) := todo.modifyGet fun | [] => (none, []) | t :: ts => (some t, ts)
  let rec work (n : Nat) (done : List Nat) : IO (List Nat) := do
    let n + 1 := n | return done
    let some (t, i) ← next | return done
    match env.addDecl opts (.thmDecl t) with
    | .ok _ => work n (i :: done)
    | .error _ => work n done
  let workers ← (List.range (min width ts.length)).mapM fun _ => IO.asTask (prio := .dedicated) (work ts.length [])
  let mut accepted : Std.HashSet Nat := {}
  for w in workers do for n in ← IO.ofExcept w.get do accepted := accepted.insert n
  for (t, i) in ts.zipIdx do
    -- (not later, on a thread of its own: an error is thrown here)
    withOptions (Elab.async.set · false) do
      if accepted.contains i then withOptions (debug.skipKernelTC.set · true) <| addDecl (.thmDecl t) else addThm t

/-- An axiom that `n` rests on, other than Lean's three. `seen` holds the constants already found to
rest on none: a gen audits every theorem it adds, and each rests on those before it, so walking them
all again each time (`collectAxioms`) is quadratic. -/
partial def badAxiom (seen : IO.Ref NameHashSet) (n : Name) : CoreM (Option Name) := do
  let met ← IO.mkRef #[]
  let bad ← try walk met n catch e => forget met; throw e
  if bad.isSome then forget met
  return bad
where
  -- of what was met on the way to a bad axiom, some rests on it: none of it is kept as good
  forget (met : IO.Ref (Array Name)) : CoreM Unit := do
    let ns ← met.get
    seen.modify fun s => ns.foldl (·.erase ·) s
  walk (met : IO.Ref (Array Name)) (n : Name) : CoreM (Option Name) := do
    if (← seen.get).contains n then return none
    -- (kept already, for a type and its constructors name each other)
    seen.modify (·.insert n)
    met.modify (·.push n)
    let env ← getEnv
    -- of an imported constant, Lean has recorded the axioms
    if (env.getModuleIdxFor? n).isSome then
      return (← collectAxioms n).find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
    let some c := env.checked.get.find? n | throwError "no constant {n}"
    if c matches .axiomInfo _ then return some n
    let used := c.type.getUsedConstants ++ (c.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) ++
      (match c with | .inductInfo v => v.ctors.toArray | _ => #[])
    for d in used do
      if let some a ← walk met d then return some a
    return none

end Leanto.Core.Kernel
