import Leanto.Cli.Gen
/-!
# The kernel can work out the comparison of a file

That a file's text agrees with the trees that the proofs are about is proved by evaluation, and the kernel doesn't evaluate a
function that Lean compiled by well-founded recursion. So the comparison uses none, which this checks also where the kernel's check of
each proof is skipped.
-/
open Lean Elab Command

namespace Small.Reduces

/-- Those of leanto that `todo` evaluate, by well-founded recursion. -/
partial def stuck (env : Environment) (todo : List Name) (seen : NameSet := {}) (out : List Name := []) : List Name :=
  match todo with
  | [] => out
  | n :: todo =>
    if seen.contains n || !(`Leanto).isPrefixOf n then stuck env todo seen out else
    match env.find? n with
    | some (.defnInfo d) =>
      let used := d.value.getUsedConstants.toList
      stuck env (used ++ todo) (seen.insert n) (if used.any fun u => (`WellFounded).isPrefixOf u then n :: out else out)
    | _ => stuck env todo (seen.insert n) out

run_cmd do
  let env ← getEnv
  -- (that it finds one)
  if (stuck env [``Leanto.Backend.Go.join]).isEmpty then throwError "well-founded recursion isn't seen"
  for c in [``Leanto.Backend.Tree.fnWritten, ``Leanto.Backend.Go.Tree.fnAgrees, ``Leanto.Backend.Go.Tree.unit, ``Leanto.Backend.Go.Tree.areWrappers,
      ``Leanto.Backend.Rust.Tree.fnAgrees, ``Leanto.Backend.Rust.Tree.unit, ``Leanto.Backend.Rust.Tree.areWrappers, ``Leanto.Backend.TypeScript.fnWritten] do
    unless env.contains c do throwError "no {c}"
    let l := stuck env [c]
    unless l.isEmpty do throwError "{c} uses {l}"

end Small.Reduces
