import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Java file that calls another model's file is proved with that file

As ImportsTS.lean, for two classes.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Java

namespace Small.ImportsJava

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.score, ``Small.Fixtures.Models.A.bumped, ``Small.Fixtures.Models.A.label, ``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(Leanto.Cli.Gen.java, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let (twEnv, twinOf, twinTypes) ← match ← HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => throwError "{e}"
  setEnv twEnv
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.java] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      unless ((← e.toMessageData.toString).splitOn "the file isn't what was proved").length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  let edit (was new : String) : CommandElabM DepBuild := do
    let [{ size, files := (at_, text) :: files, pub, .. }] := b.results | throwError "expected one file"
    unless (text.splitOn was).length == 2 do throwError "not once in B's file: {was}\n{text}"
    return { b with results := [{ size, files := (at_, text.replace was new) :: files, pub }] }
  refused "B's total starts from 1" (← edit "totalFoldl(BigInteger.ZERO, " "totalFoldl(BigInteger.ONE, ")
  refused "what B's total calls doesn't add" (← edit "init.add(a.head()" "init.multiply(a.head()")
  refused "B's record asks for something else" (← edit "Rt.badNat(amount)) throw Rt.refused(\"DecisionCore" "!Rt.badNat(amount)) throw Rt.refused(\"DecisionCore")
  refused "B's method can't be called" (← edit "public static DecisionCore bumpUnchecked" "private static DecisionCore bumpUnchecked")
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.java.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.java.file
/-- info: 'Small.Fixtures.Models.A.score.java.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.java.file
end Small.ImportsJava
