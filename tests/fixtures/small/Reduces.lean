import Leanto.Cli.Gen
/-!
# The kernel can work out the comparison of a file

That a file's tree agrees with those that the proofs are about is proved by evaluation, and the kernel doesn't evaluate a
function that Lean compiled by well-founded recursion. So the comparison uses none, which this checks also where the kernel's check of
each proof is skipped.
-/
open Lean Elab Command

namespace Small.Reduces

-- of names that are written out it does work out the characters
example : "a_é".toList = ['a', '_', 'é'] := by decide +kernel
/-- What the kernel can work out all the same; of the order of strings, only that they are equal is asked. -/
def known (n : Name) : Bool := (`Nat).isPrefixOf n || [``String.decEq, ``String.ofList, ``String.toList, ``Char.ofNat, ``String.instLinearOrderPackage].contains n
/-- Those of the functions that `todo` evaluate that are by well-founded recursion. -/
partial def stuck (env : Environment) (todo : List Name) (seen : NameSet := {}) (out : List Name := []) : List Name :=
  match todo with
  | [] => out
  | n :: todo =>
    if seen.contains n || known n then stuck env todo seen out else
    match env.find? n with
    | some (.defnInfo d) =>
      let used := d.value.getUsedConstants.toList
      stuck env (used ++ todo) (seen.insert n) (if used.any fun u => (`WellFounded).isPrefixOf u then n :: out else out)
    | _ => stuck env todo (seen.insert n) out

/-- One that is. -/
def halves (n : Nat) : Nat := if n = 0 then 0 else halves (n / 2) + 1
termination_by n

run_cmd do
  let env ← getEnv
  -- (that it finds one)
  if (stuck env [``halves]).isEmpty then throwError "well-founded recursion isn't seen"
  for c in [``Leanto.Backend.Tree.fnWritten, ``Leanto.Backend.Go.Tree.fnAgrees, ``Leanto.Backend.Go.Tree.unit, ``Leanto.Backend.Go.Tree.areWrappers,
      ``Leanto.Backend.Rust.Tree.fnAgrees, ``Leanto.Backend.Rust.Tree.unit, ``Leanto.Backend.Rust.Tree.areWrappers, ``Leanto.Backend.TypeScript.fnWritten,
      ``Leanto.Backend.Dyn.Tree.fnAgrees, ``Leanto.Backend.Dyn.Tree.unit, ``Leanto.Backend.Dyn.Tree.areWrappers, ``Leanto.Backend.Python.Tree.badArg, ``Leanto.Backend.Python.Tree.how,
      ``Leanto.Backend.Python.Tree.wr, ``Leanto.Backend.Python.Tree.classesOk,
      ``Leanto.Backend.Ruby.Tree.badArg, ``Leanto.Backend.Ruby.Tree.how, ``Leanto.Backend.Ruby.Tree.wr, ``Leanto.Backend.Ruby.Tree.classesOk,
      ``Leanto.Backend.Java.Tree.badArg, ``Leanto.Backend.Java.Tree.how, ``Leanto.Backend.Java.Tree.wr, ``Leanto.Backend.Java.Tree.classesOk] do
    unless env.contains c do throwError "no {c}"
    let l := stuck env [c]
    unless l.isEmpty do throwError "{c} uses {l}"

end Small.Reduces
