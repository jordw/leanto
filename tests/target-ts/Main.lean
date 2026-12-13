import Leanto.Cli
import Leanto.Backend.TS
import Lean.Data.Json

/-!
# The TypeScript syntax tree, checked against the printer and against TypeScript

`leanto-target-ts` (tests/target-ts/run.sh, lane ts; proofs-0.8, link 3):

* `compare <Module>...`: every module is printed twice by the backend, once
  with every function body printed the way it was before the syntax tree and
  once with the bodies the translator takes printed from their trees
  (`Leanto/Backend/TSLower.lean`). The two texts must be equal byte for byte;
  the counts say how many functions go through the tree.
* `dump <out> <Module>...`: writes the tree-printed `.ts` files under `<out>`,
  with, beside each, `<file>.ast.json`: the trees of its functions, which
  `check.mjs` compares with what TypeScript's own parser reads from the text.
-/

open Lean (Json Name)

namespace TargetTS

/-- The modules of the closure of `mods` (as `leanto gen` lowers them). -/
unsafe def lowerAll (mods : List String) : IO (Option (Array Leanto.IR.Module)) := do
  Lean.enableInitializersExecution
  let mut out : Array Leanto.IR.Module := #[]
  for m in mods do
    let some ms ← Leanto.Cli.lowerModule m.toName | return none
    out := ms.foldl (init := out) fun acc x =>
      if acc.any (·.name == x.name) then acc else acc.push x
  return some out

/-- The first byte where two texts differ, with a little context. -/
def firstDiff (a b : String) : String :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  let rec go (i : Nat) : List String → List String → String
    | x :: xs, y :: ys => if x == y then go (i + 1) xs ys else s!"line {i + 1}:\n  old: {x}\n  new: {y}"
    | [], [] => "equal"
    | x :: _, [] => s!"line {i + 1}: old has more: {x}"
    | [], y :: _ => s!"line {i + 1}: new has more: {y}"
  go 0 la lb

end TargetTS

open TargetTS in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "compare" :: mods =>
    let some ms ← lowerAll mods | return 1
    let old := Leanto.Backend.TS.generateWith ms false false
    let new := Leanto.Backend.TS.generateWith ms true true
    let mut bad := 0
    let mut fns := 0
    for ((p, t, _), (_, t', ds)) in old.zip new do
      fns := fns + ds.size
      if t != t' then
        bad := bad + 1
        IO.eprintln s!"{p}: the tree-printed text differs\n{firstDiff t t'}"
    let total := ms.foldl (fun n m => n + m.fns.length) 0
    IO.println s!"{old.size} files, {fns} of {total} functions printed from a tree, {bad} files differ"
    return if bad == 0 then 0 else 1
  | "dump" :: out :: mods =>
    let some ms ← lowerAll mods | return 1
    for (p, t, ds) in Leanto.Backend.TS.generateWith ms true true do
      let path : System.FilePath := out / p
      if let some d := path.parent then IO.FS.createDirAll d
      IO.FS.writeFile path t
      IO.FS.writeFile (path.toString ++ ".ast.json") (Json.arr (ds.map (·.2))).compress
    return 0
  | _ =>
    IO.eprintln "usage: leanto-target-ts compare <Module>... | dump <out> <Module>..."
    return 2
