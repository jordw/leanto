import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
import tests.fixtures.small.MutateRust
/-!
# A Rust file that calls another model's file is proved with that file

As ImportsTS.lean, for the two files of one crate.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Rust

namespace Small.ImportsRust

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.score, ``Small.Fixtures.Models.A.bumped, ``Small.Fixtures.Models.A.label, ``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(Leanto.Cli.Gen.rust, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.rust] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      let said ← e.toMessageData.toString
      unless ["the file isn't what was proved", "Api's file has no function for it"].any fun w => (said.splitOn w).length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  -- B's file with one thing in its function `n` changed
  let edit (n what : String) : CommandElabM DepBuild := do
    let [r] := b.results | throwError "expected one file"
    let .rs t := r.source | throwError "expected a tree"
    let some g := t.items.findSome? (fun | .fn g => if g.fn.name == n then some g else none | _ => none) | throwError "no {n}:\n{t.text}"
    let some (_, h) := (Small.rustMutants g.fn).find? (·.1 == what) | throwError "{what}: nothing of {n}\n{g.text}"
    let t' : RsFile := { t with items := t.items.map fun | .fn g => if g.fn.name == n then .fn { g with fn := h } else .fn g | i => i }
    return { b with results := [{ r with files := r.files.map fun (at_, s) => (at_, if s == t.text then t'.text else s), source := .rs t' }] }
  refused "what B's total calls doesn't add" (← edit "total_foldl" "+ as -")
  refused "B's total gives something else" (← edit "total_foldl" "the left of +")
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.rust.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.rust.file
/-- info: 'Small.Fixtures.Models.A.score.rust.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.rust.file
end Small.ImportsRust
