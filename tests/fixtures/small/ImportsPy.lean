import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Python file that calls another model's file is proved with that file

As ImportsTS.lean, for two modules.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Python Leanto.Backend.Check.Code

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
      let said ← e.toMessageData.toString
      unless ["the file isn't what was proved", "Api's file has no function for it"].any fun w => (said.splitOn w).length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  -- B's file with its function or class `n` changed
  let edit (n : String) (new : List S → List S) : CommandElabM DepBuild := do
    let [r] := b.results | throwError "expected one file"
    let .py t := r.source | throwError "expected a tree"
    let t' : PyFile := { t with items := t.items.map fun
      | .func d g ps r => if g.name == n then .func d { g with body := new g.body } ps r else .func d g ps r
      | .record d m ps fs cs => .record d m ps fs (if m == n then new cs else cs)
      | i => i }
    unless t'.text != t.text do throwError "nothing changed in {n} of B's file:\n{t.text}"
    return { b with results := [{ r with files := r.files.map fun (at_, s) => (at_, if s == t.text then t'.text else s), source := .py t' }] }
  let all (h : X → X) (b : List S) : List S := b.map (mapS (mapX h))
  refused "B's total starts from 1" (← edit "_total_core" (all fun | .call f [.int 0 s, x] => .call f [.int 1 s, x] | e => e))
  refused "what B's total calls doesn't add" (← edit "_total_foldl" (all fun | .bin "+" a b => .bin "*" a b | e => e))
  refused "B's class asks for something else" (← edit "DecisionCore" (all fun | .bin "<" a b => .bin "<=" a b | e => e))
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.python.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.python.file
/-- info: 'Small.Fixtures.Models.A.score.python.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.python.file
end Small.ImportsPy
