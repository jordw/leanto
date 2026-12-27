import tests.fixtures.small.CustodyTS
import Leanto.Backend.TypeScript.TextProof
/-!
# What the reader and the model of JavaScript refuse

Text that JavaScript doesn't load, or takes for something else than it looks like, and code whose meaning the model leaves
open. None of it is anything that gen writes.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Backend Leanto.Backend.TypeScript

namespace Small.LooseTS
def reads (body : String) : Bool := (read s!"function f(a: bigint, b: number): bigint \{ {body} }").isOk
#guard reads "return a;"
-- a line's end in a comment, after which `return` ends
#guard !reads "return /* \r */ a;"
#guard !reads "return /* \u2028 */ a;"
#guard !reads "return /* \u2029 */ a;"
-- `T & number` is a type; without the types `*` comes before `+`
#guard !reads "return b as T & b;"
#guard !reads "return b + b as number * b;"
#guard reads "return (b + b as number) * b;"
#guard reads "return b as number === b;"
-- `x₁` is no name in JavaScript
#guard !reads "const x₁ = a; return a;"
#guard reads "const α = a; return α;"

def loads (body : String) (files : List (String × File) := []) : Bool :=
  match read s!"function f(a: bigint, xs: bigint[]): bigint \{ {body} }" with
  | .ok f => Fun.ok ⟨[f], rt, fun _ _ => none, files⟩ f
  | .error _ => false
#guard loads "while (true) { break; } return a;"
#guard !loads "break; return a;"
#guard !loads "if (a === 0n) { continue; } return a;"
#guard loads "switch (a) { case \"x\": { break; } default: { break; } } return a;"
#guard !loads "switch (a) { case \"x\": { continue; } default: { break; } } return a;"
#guard loads "while (true) { switch (a) { case \"x\": { continue; } default: { break; } } } "
-- an array's own `slice` gives a new array; another file's function of that name may not
#guard loads "const r = xs.slice(); r.push(a); return a;"
#guard !loads "const r = rt.slice(xs); r.push(a); return a;"
#guard !loads "const r = B.slice(xs); r.push(a); return a;" [("B", .mk [] [] [])]

-- `0 * -1` is `-0`; what `Number` gives for a large BigInt may be infinity
#guard binop "*" (.num 0) (.num (-1)) matches .none
#guard binop "*" (.num 2) (.num 3) matches .ok (.num 6)
#guard static "Number" "isInteger" [.far] matches .none

elab "#strays" : command => liftTermElabM <| withoutModifyingEnv do
  let roots := [``Small.Custody.share, ``Small.Custody.owes]
  let st ← translateAll roots
  let wrong (t : String) := (readFile t (cfgOf st) st roots).not
  unless (wrong Small.Custody.text).isEmpty do throwError "{wrong Small.Custody.text}"
  for (more, why) in [("globalThis.BigInt = Number;\n", "code"), ("let x = 1n;\n", "a variable"), ("import * as B from \"./b.ts\";\n", "an import"),
      ("import \"./b.ts\";\n", "an import by itself"), ("/* a */ f();\n", "code after a comment"), ("/* a\n*/ f();\n", "code after a comment of two lines"),
      ("export type T = number; f();\n", "code after a type"), ("export interface T {\n  a: bigint;\n} f();\n}\n", "code after an interface"),
      ("export function share(total: bigint, people: bigint): bigint {\n  return total;\n}\n", "a function again")] do
    for t in [more ++ Small.Custody.text, Small.Custody.text ++ more] do
      if (wrong t).isEmpty then throwError "accepted: {why}"
  let text := Small.Custody.text
  let imp := "import * as rt from \"./rt.ts\";"
  unless (text.splitOn imp).length == 2 do throwError "the file has no import of the runtime"
  for (t, why) in [(text.replace imp (imp ++ "globalThis.BigInt=Number;"), "code after an import"), (text.replace imp "import * as rt from \"./evil.ts\";", "another runtime"),
      (text.replace imp "", "no runtime"), (text.replace imp (imp ++ "\n" ++ imp), "the runtime twice"),
      ("// x\u2028globalThis.BigInt = Number;\n" ++ text, "code after a comment's line"), ("// x\rglobalThis.BigInt = Number;\n" ++ text, "code after a comment's line, with \\r"),
      ("/*\n" ++ text ++ "*/\n", "a file in a comment"), ("/*/\n" ++ text, "a comment that isn't closed"), ("type\nBigInt = Number;\n" ++ text, "`type` on its own line"),
      ("export type T = { // };\n" ++ text, "a comment in a type"), (text.replace "export function" "function", "nothing exported")] do
    if (wrong t).isEmpty then throwError "accepted: {why}"
#strays

-- a function with the name of an import: the file wouldn't load
#guard File.free (.mk [] [] [("B", .mk [] [] [])])
#guard match read "function B(a: bigint): bigint { return a; }" with | .ok f => !File.free (.mk [f] [] [("B", .mk [] [] [])]) | .error _ => false
end Small.LooseTS
