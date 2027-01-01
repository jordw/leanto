import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Python file that calls another model's file is proved with that file

As ImportsTS.lean, for two modules.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Python

namespace Small.ImportsPy

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.score, ``Small.Fixtures.Models.A.bumped, ``Small.Fixtures.Models.A.label, ``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(Leanto.Cli.Gen.py, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.py] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      unless ((← e.toMessageData.toString).splitOn "the file isn't what was proved").length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  let edit (was new : String) : CommandElabM DepBuild := do
    let [{ size, files := (at_, text) :: files, pub, .. }] := b.results | throwError "expected one file"
    unless (text.splitOn was).length == 2 do throwError "not once in B's file: {was}\n{text}"
    return { b with results := [{ size, files := (at_, text.replace was new) :: files, pub }] }
  refused "B's total starts from 1" (← edit "_total_foldl(0, " "_total_foldl(1, ")
  refused "what B's total calls doesn't add" (← edit "init + a[0]" "init * a[0]")
  refused "B's class asks for something else" (← edit "\"DecisionCore.amount\", \"an int, not negative\", self.amount)\n        if self.votes is not None" "\"DecisionCore.amount\", \"an int, not negative\", self.amount)\n        if self.votes is None")
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.python.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.python.file
/-- info: 'Small.Fixtures.Models.A.score.python.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.python.file
end Small.ImportsPy
