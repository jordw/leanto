import Lean
import Leanto.Host
import Leanto.Backend.TS

/-!
# The TypeScript runtime as a file or as an npm package

`TS.generate` writes `runtime.ts` at the output root and imports it with a
relative path (`import * as rt from "../runtime.ts";`). `leanto gen --to ts
--ts-runtime package` instead imports the npm package `Host.tsRuntimePackage`
(`@leanto/runtime`, built from runtime/ts by runtime/ts/pack.sh), and writes
no `runtime.ts`: two generated trees (two `leanto gen` roots, or two
projects) then share one runtime, so its values and classes (`rt.DecodeError`,
the `rt.mapOf` maps) are the same on both sides.

The package's version is leanto's own (`Host.version`), checked below when
leanto is compiled. Generated code checks it against the installed package:
every file that imports the package calls `rt.requireVersion("<version>")`
after its imports, whose parameter type is the runtime's own version, so a
mismatch fails `tsc`, and throws when the code is loaded without one.

Like `TSImports`, this is a pass over the printed files; TS.lean is
unchanged.
-/

namespace Leanto.Backend.TSPackage

open Lean

/-- Where generated TypeScript gets its runtime. -/
inductive RuntimeMode where
  /-- `runtime.ts` written at the output root, imported by relative path
  (the default: generated code needs nothing installed). -/
  | file
  /-- The npm package `Host.tsRuntimePackage`, at exactly `Host.version`. -/
  | package
  deriving BEq, Inhabited

def RuntimeMode.ofString? : String → Option RuntimeMode
  | "file" => some .file
  | "package" => some .package
  | _ => none

def packageJson : String := include_str "../../runtime/ts/package.json"

/-- Problems with the runtime's version and name: what the package build and
`rt.requireVersion` rely on. Empty when all is well. -/
def selfCheck : List String := Id.run do
  let mut errs := []
  let versionLine := s!"export const VERSION = \"{Host.version}\";"
  unless (TS.runtimeSource.splitOn "\n").contains versionLine do
    errs := errs ++ [s!"runtime/ts/runtime.ts must say `{versionLine}` (leanto's version, Leanto/Host.lean)"]
  match Json.parse packageJson with
  | .error e => errs := errs ++ [s!"runtime/ts/package.json: not JSON ({e})"]
  | .ok j =>
    unless (j.getObjValAs? String "name").toOption == some Host.tsRuntimePackage do
      errs := errs ++ [s!"runtime/ts/package.json: \"name\" must be \"{Host.tsRuntimePackage}\" (Host.tsRuntimePackage)"]
    unless (j.getObjValAs? String "version").toOption == some Host.version do
      errs := errs ++ [s!"runtime/ts/package.json: \"version\" must be \"{Host.version}\" (leanto's version, Leanto/Host.lean)"]
  return errs

-- leanto does not build when the runtime, its package and leanto disagree
-- on the version (bump all three together: CONTRIBUTING.md, "Releasing").
open Elab Command in
run_cmd do
  unless selfCheck.isEmpty do throwError (String.intercalate "\n" selfCheck)

/-- The statement every file importing the package starts with. -/
def versionCheck : String := s!"rt.requireVersion(\"{Host.version}\");"

/-- Import the runtime from the package: rewrite the `import * as rt from …`
line (whatever `--ts-imports` style it is in) and check the version after the
last import. -/
def usePackage (src : String) : String := Id.run do
  let lines := src.splitOn "\n"
  let isRt (l : String) := l.startsWith "import * as rt from \""
  unless lines.any isRt do return src
  let lastImport := (lines.zipIdx.filter (·.1.startsWith "import ")).getLast?.map (·.2) |>.getD 0
  let mut out := #[]
  for (l, i) in lines.zipIdx do
    out := out.push (if isRt l then s!"import * as rt from \"{Host.tsRuntimePackage}\";" else l)
    if i == lastImport then out := out.push versionCheck
  return "\n".intercalate out.toList

/-- Apply `mode` to the generated files (after `TSImports`/`TSCodec`). -/
def apply (mode : RuntimeMode) (files : Array (String × String)) : Array (String × String) :=
  match mode with
  | .file => files
  | .package =>
    (files.filter (·.1 != "runtime.ts")).map fun (p, src) =>
      (p, if p.endsWith ".ts" then usePackage src else src)

end Leanto.Backend.TSPackage
