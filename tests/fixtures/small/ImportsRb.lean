import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A Ruby file that calls another model's file is proved with that file

As ImportsTS.lean, for two modules.
-/
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.Ruby Leanto.Backend.Check.Code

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
  let with_ (r : Output) (t : RbFile) : DepBuild :=
    { b with results := [{ r with files := r.files.map fun (at_, s) => (at_, if some s == r.source.print then t.text else s), source := .rb t }] }
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [Leanto.Cli.Gen.rb] { deps, cross := [b] } { mod, roots, twinOf, twinTypes } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      let said ← e.toMessageData.toString
      unless ["the file isn't what was proved", "Api's file has no function for it"].any fun w => (said.splitOn w).length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  -- B's file with its method or class `n` changed
  let edit (n : String) (new : List S → List S) (init : X → X := id) : CommandElabM DepBuild := do
    let [r] := b.results | throwError "expected one file"
    let .rb t := r.source | throwError "expected a tree"
    let fn (g : Fun) : Fun := if g.name == n then { g with body := new g.body } else g
    let t' : RbFile := { t with fns := t.fns.map fun (d, g) => (d, fn g), hidden := t.hidden.map fn, items := t.items.map fun
      | .cls c => .cls (if c.name == n then { c with inits := c.inits.map (mapX init) } else c) | i => i }
    unless t'.text != t.text do throwError "nothing changed in {n} of B's file:\n{t.text}"
    return with_ r t'
  let all (h : X → X) (b : List S) : List S := b.map (mapS (mapX h))
  refused "B's total starts from 1" (← edit "unchecked_total" (all fun | .call f [.int 0 s, x] => .call f [.int 1 s, x] | e => e))
  refused "what B's total calls doesn't add" (← edit "total_foldl" (all fun | .bin "+" a b => .bin "*" a b | e => e))
  refused "B's class asks for something else" (← edit "DecisionCore" id fun | .cls "Rt::Cons" => .cls "Rt::Set" | e => e)
  let [r] := b.results | throwError "expected one file"
  let .rb t := r.source | throwError "expected a tree"
  refused "B's method can't be called" (with_ r { t with fns := t.fns.filter (·.2.name != "unchecked_bump"), hidden := t.hidden ++ (t.fns.map (·.2)).filter (·.name == "unchecked_bump") })
  refused "A calls another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "there is no such file" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- info: 'Small.Fixtures.Models.A.scoreOf.ruby.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.scoreOf.ruby.file
/-- info: 'Small.Fixtures.Models.A.score.ruby.file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Small.Fixtures.Models.A.score.ruby.file
end Small.ImportsRb
