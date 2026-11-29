import Lean
import Leanto.IR
import Leanto.Backend.TS

/-!
# TypeScript import specifiers

`TS.generate` writes imports as `./Billing.ts` (and `../runtime.ts`). Apps
resolve modules differently, so `leanto gen --to ts --ts-imports <style>`
rewrites every specifier: `.ts` (the default), `.js` or bare. TS.lean itself
is unchanged; this is a pass over its output.
-/

namespace Leanto.Backend.TSImports

open Leanto.IR

/-- How generated files name the files they import. -/
inductive ImportStyle where
  /-- `./Billing.ts`: Vite, Bun, Deno, Node's type stripping, and `tsc` with
  `allowImportingTsExtensions` (no emit). -/
  | ts
  /-- `./Billing.js`: `tsc` emitting ESM (`module`/`moduleResolution`
  `node16`/`nodenext`), then run by Node. -/
  | js
  /-- `./Billing`: bundlers (`moduleResolution: "bundler"`). -/
  | bare
  deriving BEq, Inhabited

def ImportStyle.ofString? : String → Option ImportStyle
  | "ts" => some .ts
  | "js" => some .js
  | "bare" => some .bare
  | _ => none

/-- A `.ts` specifier in style `s`. -/
def ImportStyle.apply (s : ImportStyle) (spec : String) : String :=
  if !spec.endsWith ".ts" then spec else
  match s with
  | .ts => spec
  | .js => (spec.dropEnd 3).toString ++ ".js"
  | .bare => (spec.dropEnd 3).toString

/-- Rewrite the specifier of every `import … from "….ts";` line. -/
def restyleImports (s : ImportStyle) (src : String) : String :=
  if s == .ts then src else
  "\n".intercalate <| (src.splitOn "\n").map fun line =>
    if line.startsWith "import " && line.endsWith ".ts\";" then
      match line.splitOn " from \"" with
      | [pre, spec] => s!"{pre} from \"{s.apply (spec.dropEnd 2).toString}\";"
      | _ => line
    else line

/-- All TypeScript files, imports in style `style`. -/
def generate (mods : Array Module) (style : ImportStyle := .ts) : Array (String × String) :=
  (TS.generate mods).map fun (p, src) => (p, if p.endsWith ".ts" then restyleImports style src else src)

end Leanto.Backend.TSImports
