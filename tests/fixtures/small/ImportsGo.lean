import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Go file that calls another model's file is proved with that file

As ImportsTS.lean, for two packages.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Go

namespace Small.ImportsGo

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.score, ``Small.Fixtures.Models.A.bumped, ``Small.Fixtures.Models.A.label, ``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(Leanto.Cli.Gen.go, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.go] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      unless ((← e.toMessageData.toString).splitOn "the file isn't what was proved").length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  let edit (was new : String) : CommandElabM DepBuild := do
    let [{ size, files := (at_, text) :: files, pub, .. }] := b.results | throwError "expected one file"
    unless (text.splitOn was).length == 2 do throwError "not once in B's file: {was}\n{text}"
    return { b with results := [{ size, files := (at_, text.replace was new) :: files, pub }] }
  refused "B's total starts from 1" (← edit "totalFoldl(rt.NatOf(0), " "totalFoldl(rt.NatOf(1), ")
  refused "what B's total calls doesn't add" (← edit "init2.Add(a.Head)" "init2.Mul(a.Head)")
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.golang.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.golang.file
/-- info: 'Small.Fixtures.Models.A.score.golang.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.golang.file
end Small.ImportsGo
