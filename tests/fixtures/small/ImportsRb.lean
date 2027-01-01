import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Ruby file that calls another model's file is proved with that file

As ImportsTS.lean, for two modules.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Ruby

namespace Small.ImportsRb

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.score, ``Small.Fixtures.Models.A.bumped, ``Small.Fixtures.Models.A.label, ``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(Leanto.Cli.Gen.rb, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.rb] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      unless ((← e.toMessageData.toString).splitOn "the file isn't what was proved").length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  let edit (was new : String) : CommandElabM DepBuild := do
    let [{ size, files := (at_, text) :: files, pub, .. }] := b.results | throwError "expected one file"
    unless (text.splitOn was).length == 2 do throwError "not once in B's file: {was}\n{text}"
    return { b with results := [{ size, files := (at_, text.replace was new) :: files, pub }] }
  refused "B's total starts from 1" (← edit "total_foldl(0, " "total_foldl(1, ")
  refused "what B's total calls doesn't add" (← edit "init + a.head" "init * a.head")
  refused "B's class asks for something else" (← edit "Rt.optional(votes, Rt::Cons, " "Rt.optional(votes, Rt::Set, ")
  refused "B's method can't be called" (← edit "                # One more on the amount.\n                def unchecked_bump" "                private\n\n                def unchecked_bump")
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.ruby.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.ruby.file
/-- info: 'Small.Fixtures.Models.A.score.ruby.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.ruby.file
end Small.ImportsRb
