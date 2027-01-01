import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.Models.A.Api
/-!
# A TypeScript file that calls another model's file is proved with that file

`scoreOf` of model A calls `total` of model B, in B's file. Its theorem is about both files as they were read, so it is refused
when B's file has another function than the one that was proved, doesn't export it, or isn't the file that A's imports.
-/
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
      unless ((← e.toMessageData.toString).splitOn "the file isn't what was proved").length > 1 do throw e
      pure false
    if ok then throwError "accepted: {what}"
  let edit (was new : String) : CommandElabM DepBuild := do
    let [{ size, files := (at_, text) :: files, pub, .. }] := b.results | throwError "expected one file"
    unless (text.splitOn was).length == 2 do throwError "not once in B's file: {was}\n{text}"
    return { b with results := [{ size, files := (at_, text.replace was new) :: files, pub }] }
  refused "B's total starts from 1" (← edit "total_foldl(0n, d.votes)" "total_foldl(1n, d.votes)")
  refused "what B's total calls doesn't add" (← edit "init = init + a.head" "init = init * a.head")
  refused "B doesn't export its total" (← edit "export function totalCore(" "function totalCore(")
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
