import Leanto.IR
import Leanto.Backend.TS
import Leanto.Backend.TSCodec
import Leanto.Vectors.Plan

/-!
# The TypeScript replay test of `leanto vectors`

`replayTest` is the file `<Module>.test.ts` next to `<Module>.jsonl` (the
vectors, Leanto/Vectors/Plan.lean): `node --test` runs it against the TypeScript
`leanto gen` wrote. Per function, one `test`: each vector's arguments are
decoded with the generated codecs (the codecs of `TSCodec.codecOf`, the same
expressions the codec files use), the codecs must give the arguments back,
the generated function is called, and its result must encode to Lean's
result. A vector for a function the file does not replay fails too.

The test names no value: its expectations are the JSON lines, which Lean wrote.
-/

namespace Leanto.Backend.TSVectors

open Lean (Name)
open Leanto.IR

/-- A function's TypeScript name in its module's file. -/
def fnIdent (idents : Std.HashMap Name (Std.HashMap Name String)) (m : Name) (f : FnDecl) : String :=
  ((idents.getD m {}).getD f.name "?")

/-- The file: imports from `genDir` (the relative path from the test file to
the TypeScript tree `leanto gen` wrote, e.g. `../gen/ts`), the replay helper, a
test per function, and one that rejects a vector for an unreplayed function.
`fns` are the functions to replay, with their module; `stem` names the vector
file `./<stem>.jsonl`; `header` is the file's first comment's text. -/
def replayTest (stem : String) (header : String) (genDir : String) (mods : Array Module)
    (fns : Array (Name × FnDecl)) : String := Id.run do
  let mods := TS.renameTyVars mods
  let types := TSCodec.codecTypes mods
  let idents : Std.HashMap Name (Std.HashMap Name String) :=
    mods.foldl (fun acc m => acc.insert m.name (TS.fnIdents m)) {}
  -- each function's codecs. The context's module is none of the modules
  -- (`codecRef` imports every codec, even one of the function's own module:
  -- this file is not a module of the generated tree)
  let codecsOf (f : FnDecl) : TSCodec.CM (List String × String) := do
    let args ← f.params.mapM fun (_, t) => TSCodec.codecOf t
    let ret ← TSCodec.codecOf f.ret
    return (args, ret)
  let act : TSCodec.CM (List (List String × String)) :=
    fns.toList.mapM fun (_, f) => codecsOf f
  let (rows, st) := (act.run { module := `Leanto.Vectors.Replay, types }).run {}
  let pre := if genDir.startsWith "." then genDir else "./" ++ genDir
  -- the imports, one per module, in name order
  let byModule (xs : List (Name × String)) : List (Name × List String) :=
    (xs.map (·.1)).eraseDups.map fun m => (m, (xs.filter (·.1 == m)).map (·.2) |>.eraseDups)
  let fnImports := byModule (fns.toList.map fun (m, f) => (m, fnIdent idents m f))
  let fnLines := fnImports.map fun (m, ids) =>
    s!"import \{ {", ".intercalate ids} } from \"{pre}/{TS.modulePath m}\";"
  let codecLines := st.codecImports.toList.map fun (m, ids) =>
    s!"import \{ {", ".intercalate ids.toList.eraseDups} } from \"{pre}/{TSCodec.codecPath m}\";"
  let mut out := s!"// {header}\n"
  out := out ++ "import { test } from \"node:test\";\n"
  out := out ++ "import assert from \"node:assert/strict\";\n"
  out := out ++ "import { readFileSync } from \"node:fs\";\n"
  out := out ++ s!"import * as rt from \"{pre}/runtime.ts\";\n"
  for l in fnLines ++ (codecLines.toArray.qsort (· < ·)).toList do out := out ++ l ++ "\n"
  out := out ++ "\n"
  out := out ++ "interface Vector { readonly fn: string; readonly args: readonly rt.Json[]; readonly result: rt.Json }\n\n"
  out := out ++ s!"// The format and the draws this test was generated for (proposals/vectors.md).\n"
  out := out ++ s!"const FILE_VERSION = {Leanto.Vectors.Plan.fileVersion};\n"
  out := out ++ s!"const DIST = {Leanto.Vectors.Plan.dist};\n"
  out := out ++ s!"const lines: string[] = readFileSync(new URL(\"./{stem}.jsonl\", import.meta.url), \"utf8\")\n"
  out := out ++ "  .split(\"\\n\").filter((line) => line !== \"\");\n"
  out := out ++ "const header = JSON.parse(lines[0] ?? \"null\") as { leanto_vectors?: number; dist?: number } | null;\n"
  out := out ++ "const vectors: readonly Vector[] = lines.slice(1).map((line) => JSON.parse(line) as Vector);\n\n"
  out := out ++ "test(\"the vector file's header is one this test replays\", () => {\n"
  out := out ++ "  assert.equal(header?.leanto_vectors, FILE_VERSION, `the vector file: format version ${String(header?.leanto_vectors)}, this test replays ${FILE_VERSION}: regenerate with leanto vectors`);\n"
  out := out ++ "  assert.equal(header?.dist, DIST, `the vector file: draws version ${String(header?.dist)}, this test replays ${DIST}: regenerate with leanto vectors`);\n"
  out := out ++ "});\n\n"
  out := out ++ "// The vectors of `fn`: each argument decodes with its codec and encodes back to the same JSON,\n"
  out := out ++ "// and the generated function's result encodes to Lean's result.\n"
  out := out ++ "function replay(fn: string, args: readonly rt.Codec<any>[], ret: rt.Codec<any>, call: (...xs: any[]) => unknown): void {\n"
  out := out ++ "  const mine = vectors.filter((v) => v.fn === fn);\n"
  out := out ++ "  assert.notEqual(mine.length, 0, `${fn}: no vectors`);\n"
  out := out ++ "  mine.forEach((v, i) => {\n"
  out := out ++ "    const where = `${fn}, vector ${i}: ${JSON.stringify(v)}`;\n"
  out := out ++ "    assert.equal(v.args.length, args.length, where);\n"
  out := out ++ "    const xs = args.map((c, k) => c.decode(v.args[k]));\n"
  out := out ++ "    args.forEach((c, k) => assert.deepStrictEqual(c.encode(xs[k]), v.args[k], where));\n"
  out := out ++ "    assert.deepStrictEqual(ret.encode(call(...xs)), v.result, where);\n"
  out := out ++ "  });\n"
  out := out ++ "}\n\n"
  for ((m, f), (args, ret)) in fns.toList.zip rows do
    let name := TS.jsonString (f.name.toString (escape := false))
    out := out ++ s!"test({name}, () => replay({name}, [{", ".intercalate args}], {ret}, {fnIdent idents m f}));\n"
  let names := fns.toList.map fun (_, f) => TS.jsonString (f.name.toString (escape := false))
  out := out ++ "\ntest(\"every vector has a replay\", () => {\n"
  out := out ++ s!"  const named = new Set<string>([{", ".intercalate names}]);\n"
  out := out ++ "  for (const v of vectors) assert.ok(named.has(v.fn), `${v.fn}: no replay in this file`);\n"
  out := out ++ "});\n"
  return out

end Leanto.Backend.TSVectors
