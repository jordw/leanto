import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A TypeScript file that calls another model's file is proved with that file

`scoreOf` of model A calls `total` of model B, in B's file. Its theorem is about both files as the trees that they are printed from, so it is refused
when B's file has another function than the one that was proved, doesn't export it, or isn't the file that A's imports.
-/
open Leanto.Backend.Check.Read (X Fun mapX mapS)
open Lean Meta Elab Command Leanto.Cli.Gen Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.TypeScript

namespace Small.ImportsTS
attribute [local instance] jsLang

elab "#imports" : command => do
  let env ← getEnv
  let roots := [``Small.Fixtures.Models.A.scoreOf]
  let mod := `tests.fixtures.small.Fixtures.Models.A.Api
  let deps ← liftTermElabM <| computeDeps mod roots
  let [dep] := deps | throwError "expected one model, not {repr deps}"
  let b ← match ← (buildDep [(ts, ".")] {} env dep).run with
    | .ok b => pure b
    | .error e => throwError "{e}"
  let genA (b : DepBuild) : TermElabM Unit := do discard <| build [ts] { deps, cross := [b] } { mod, roots } .all (calls := true)
  let refused (what : String) (b : DepBuild) : CommandElabM Unit := liftTermElabM <| withoutModifyingEnv do
    let ok ← try genA b; pure true catch e =>
      let said (s : String) : MetaM Bool := return ((← e.toMessageData.toString).splitOn s).length > 1
      unless (← said "the file isn't what was proved") || (← said "Api's file has no function for it") do throw e
      pure false
    if ok then throwError "accepted: {what}"
  -- B's file with its function `f` changed
  let edit (f : String) (new : Bool → Fun → Bool × Fun) : CommandElabM DepBuild := do
    let [r] := b.results | throwError "expected one file"
    let .ts t := r.source | throwError "expected a tree"
    let t' : TsFile := { t with items := t.items.map fun
      | .func d e gs g ps r => if g.name == f then let (e, g) := new e g; .func d e gs g ps r else .func d e gs g ps r
      | i => i }
    unless t'.text != t.text do throwError "nothing changed in {f} of B's file:\n{t.text}"
    return { b with results := [{ r with files := r.files.map fun (at_, s) => (at_, if s == t.text then t'.text else s), source := .ts t' }] }
  let body (h : X → X) (e : Bool) (g : Fun) : Bool × Fun := (e, { g with body := g.body.map (mapS (mapX h)) })
  refused "B's total starts from 1" (← edit "totalCore" (body fun | .int 0 s => .int 1 s | e => e))
  refused "what B's total calls doesn't add" (← edit "total_foldl" (body fun | .bin "+" a b => .bin "*" a b | e => e))
  refused "B doesn't export its total" (← edit "totalCore" fun _ g => (false, g))
  refused "A imports another file" { b with module := `tests.fixtures.small.Fixtures.Models.C.Api }
  refused "A has no such import" { b with results := [] }
  liftTermElabM <| genA b
#imports

/-- So a call of A's function, in A's file with B's, gives what Lean's gives. -/
theorem scoreOf (n : Nat) : Calls («leanto».core.tests.fixtures.small.Fixtures.Models.A.Api.js.file.at fun _ _ => none) "scoreOf" [.big n] (.big (Small.Fixtures.Models.A.scoreOf n)) := by
  obtain ⟨_, ⟨_, r, s⟩, c⟩ := Small.Fixtures.Models.A.scoreOf.typescript.file n [.big n] ⟨_, .cons .nat .nil, .cons .big .nil⟩
  cases r; cases s; exact c

/-- info: 'Small.ImportsTS.scoreOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scoreOf
end Small.ImportsTS
