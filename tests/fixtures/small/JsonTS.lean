import Leanto.Backend.TypeScript.TSSyntax
/-!
# A tree of TypeScript's syntax as JSON

What TypeScript's parser finds is put in the same form (ts/tree.mts): for ReadTS.lean and tests/printer/TS.lean.
-/
namespace Small.JsonTS
open Lean Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (X S Fun)

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .int n "n" => .arr #["big", toString n]
  | .int n _ | .chr n => .arr #["num", toString n]
  | .str s => .arr #["str", s]
  | .sym "null" => .arr #["null"]
  -- (a variable to TypeScript's parser)
  | .sym "undefined" => .arr #["id", "undefined"]
  | .sym b => .arr #["bool", b == "true"]
  | .obj _ fs => .arr #["obj", .arr (fs.map fun
    | (_, .dots e) => .arr #[.null, xj e]
    | (f, e) => .arr #[f, xj e]).toArray]
  | .arr es => .arr #["arr", .arr (es.map xj).toArray]
  | .dots e => .arr #["dots", xj e]
  | .mem e f => .arr #["mem", xj e, f]
  | .idx e i => .arr #["idx", xj e, xj i]
  | .call f es => .arr #["call", xj f, .arr (es.map xj).toArray]
  | .un o e => .arr #[if o == "-" then "neg" else if o == "!" then "not" else o, xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .cond c a b => .arr #["cond", xj c, xj a, xj b]
  -- (ReadTS.lean erases these before: an engine doesn't see them)
  | .cast "" e => .arr #["nonnull", xj e]
  -- (without spaces, as the parser's is compared)
  | .cast t e => .arr #["as", String.ofList (t.toList.filter (· != ' ')), xj e]
  | _ => .null
partial def sj (s : S) : Json :=
  let l (b : List S) : Json := .arr (b.map sj).toArray
  match s with
  | .decl x t (some e) => .arr #[t, x, xj e]
  | .decl x t none => .arr #[t, x]
  | .set x e => .arr #["set", x, xj e]
  | .ret e => .arr #["return", xj e]
  | .cont => .arr #["continue"]
  | .brk => .arr #["break"]
  | .block b => .arr #["block", l b]
  | .ifS c a b => .arr #["if", xj c, l a, if b.isEmpty then .null else l b]
  | .switch k cs d => .arr #["switch", xj k, .arr (cs.map fun (ns, _, b) => .arr #[.arr (ns.map fun | .str n => .str n | n => xj n).toArray, l b]).toArray, l (d.getD [])]
  | .loop b => .arr #["while", l b]
  | .whileS (.sym "true") b => .arr #["while", l b]
  | .whileS c b => .arr #["while", xj c, l b]
  | .run (.call (.mem (.id x) "push") [e]) => .arr #["push", x, xj e]
  | .setAt x i e => .arr #["setAt", x, xj i, xj e]
  | .run e => .arr #["expr", xj e]
  | _ => .null
def fj (f : Fun) : Json := .arr #[f.name, .arr (f.args.map .str).toArray, .arr (f.body.map sj).toArray]

end Small.JsonTS
