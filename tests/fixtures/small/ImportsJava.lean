import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
import tests.fixtures.small.MutateJava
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
      let said ← e.toMessageData.toString
      unless ["the file isn't what was proved", "Api's file has no function for it"].any fun w => (said.splitOn w).length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  -- B's file with what it has changed
  let edit (new : Ast.Item → Option Ast.Item) : CommandElabM DepBuild := do
    let [r] := b.results | throwError "expected one file"
    let .java t := r.source | throwError "expected a tree"
    let t' := { t with has := t.has.map fun i => (new i).getD i }
    unless t'.text != t.text do throwError "nothing changed in B's file:\n{t.text}"
    return { b with results := [{ r with files := r.files.map fun (at_, s) => (at_, if s == t.text then t'.text else s), source := .java t' }] }
  let mutant (n what : String) : Ast.Item → Option Ast.Item
    | .method m => if m.name == n then ((Small.javaMutants m).lookup what).map .method else none | _ => none
  refused "B's total starts from 1" (← edit (mutant "totalUnchecked" "BigInteger.ZERO renamed"))
  refused "what B's total calls doesn't add" (← edit (mutant "totalFoldl" ".add renamed"))
  refused "B's record asks for something else" (← edit fun
    | .record d m "DecisionCore" gs fs of [.ctor ns cm n ps (.ifS q a b :: ss)] => some (.record d m "DecisionCore" gs fs of [.ctor ns cm n ps (.ifS (.un "!" q) a b :: ss)]) | _ => none)
  refused "B's method can't be called" (← edit fun | .method m => if m.name == "bumpUnchecked" then some (.method { m with mods := "private static" }) else none | _ => none)
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.java.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.java.file
/-- info: 'Small.Fixtures.Models.A.score.java.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.java.file
end Small.ImportsJava
