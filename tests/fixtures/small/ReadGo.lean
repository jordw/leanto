import Leanto.Backend.Go.GoText
/-!
# What leanto reads Go as, for a comparison with Go's own parser (go/read/main.go)

`lean --run ReadGo.lean random <n>`: functions of random words that are nearly Go, one JSON line each, `{"text", "tree"}`: the
text, and the tree that it was read as, or `null`. `lean --run ReadGo.lean files <file>…`: the same of the functions of generated files.
-/
open Lean Leanto.Backend.Go Leanto.Backend.Check.Read

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .int n s => .arr #["int", toString n ++ s]
  | .chr n => .arr #["chr", toString n]
  | .str s => .arr #["str", s]
  | .un o e => .arr #["un", o, xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .call f es => .arr #["call", xj f, .arr (es.map xj).toArray]
  | .mem e f => .arr #["mem", xj e, f]
  | .idx e i => .arr #["idx", xj e, xj i]
  | .dots e => .arr #["dots", xj e]
  | .obj c fs => .arr #["obj", c, .arr (fs.map fun (f, e) => .arr #[.str f, xj e]).toArray]
  | .isA e cs y => .arr #["isA", xj e, .arr (cs.map .str).toArray, match y with | some y => .str y | none => .null]
  | .cast t e => .arr #["cast", t, xj e]
  | _ => .arr #["other"]
partial def sj (s : S) : Json :=
  let l (b : List S) : Json := .arr (b.map sj).toArray
  match s with
  | .decl x t e => .arr #["decl", x, t, match e with | some e => xj e | none => .null]
  | .set x e => .arr #["set", x, xj e]
  | .setF x f e => .arr #["setF", x, f, xj e]
  | .ret e => .arr #["ret", xj e]
  | .cont => .arr #["cont"]
  | .block b => .arr #["block", l b]
  | .ifS q a b => .arr #["if", xj q, l a, l b]
  | .switch e cs d => .arr #["switch", xj e, .arr (cs.map fun (ls, _, b) => .arr #[.arr (ls.map xj).toArray, l b]).toArray, match d with | some d => l d | none => .null]
  | .loop b => .arr #["loop", l b]
  | .run e => .arr #["run", xj e]
  | _ => .arr #["other"]
def fj (f : Fun) : Json := .arr #[f.name, .arr (f.params.map fun (x, t) => .arr #[.str x, .str t]).toArray, .arr (f.body.map sj).toArray]

/-! ## Functions at random -/

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick (xs : List String) : G String := return xs[← upto xs.length]!
def sep (n : Nat) (s : String) (g : G String) : G String := do return s.intercalate (← (List.range (← upto n)).mapM fun _ => g)

def names := ["a", "b", "x1", "_y", "head", "type2", "ok", "naïve", "T", "Node"]
def types := ["uint8", "string", "T", "*T", "[]T", "[][]uint8", "rt.Nat", "*rt.List[rt.Nat]", "[]*rt.List[T]", "rt.Pair[string, *T]", "func(T) uint8", "func(uint8, []T) *T", "Set[T]"]
def literals := ["0", "7", "42", "0x1F", "0xff", "1_000", "010", "0o7", "1.5", "5u", "18446744073709551615", "'a'", "'\\n'", "'\\\\'", "'\\''", "'é'", "'\\U0001F600'", "'\\r'", "'ab'",
  "\"\"", "\"a\"", "\"\\\"\"", "\"\\\\\"", "\"\\n\\t\"", "\"é😀\"", "\"\\U0001F600\"", "\"//\"", "\"\\u00e9\"", "\"\\x41\"", "\"'\"", "`a`"]
def ops := ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&", "^", ">>", "+", "&&", "==", "/", "%", "<<", "|", "&^", "<-", "="]
/-- Nothing, a space, or now and then the line's end. -/
def gap : G String := do return match ← upto 40 with | 0 => "\n" | 1 | 2 | 3 | 4 | 5 | 6 => "" | _ => " "
partial def expr (d : Nat) : G String := do
  let e := expr (d - 1)
  match ← upto (if d == 0 then 5 else 26) with
  | 0 | 1 | 2 | 3 => pick names
  | 4 => pick literals
  | 5 => return s!"({← e})"
  | 6 | 7 => return s!"{← pick ["!", "-", "*", "&", "!", "-"]}{← e}"
  | 8 | 9 => return s!"{← e}.{← pick names}"
  | 10 => return s!"{← e}[{← e}]"
  | 11 | 12 => return s!"{← e}({← sep 4 ", " e})"
  | 13 => return s!"append({← e}, {← e}...)"
  | 14 => return s!"{← e}.({← pick types})"
  | 15 => return s!"{← pick ["T", "Node", "Set[T]", "rt.Pair[string, *T]", "[]T", "&T", "rt.B"]}\{{← sep 3 ", " (do return s!"{← pick names}: {← e}")}}"
  | 16 => return s!"rt.{← pick ["NatOf", "Some[T]", "ToList[*T]", "Is[T]", "Is[*rt.Some[T]]", "Is", "X"]}({← e})"
  | _ => return s!"{← e}{← gap}{← pick ops}{← gap}{← e}"
partial def stmts (d : Nat) (n : Nat := 4) : G String := do
  let mut out := ""
  for _ in List.range (← upto n) do out := out ++ (← stmt d) ++ (if (← upto 60) == 0 then "; " else "\n")
  return out
where
  block (d : Nat) : G String := do return s!"\{\n{← stmts (d - 1) 3}}"
  ifS (d : Nat) : G String := do
    let q ← match ← upto 3 with | 0 => pure s!"{← pick ("_" :: names)}, ok := {← expr 1}.({← pick types}); ok" | _ => expr 2
    let more ← match ← upto 9 with
      | 0 | 1 => do pure s!" else {← ifS (d - 1)}"
      | 2 | 3 => do pure s!" else {← block d}"
      | 4 => do pure s!"\nelse {← block d}"
      | _ => pure ""
    return s!"if {q} {← block d}{more}"
  stmt (d : Nat) : G String := do
    match ← upto (if d == 0 then 8 else 13) with
    | 0 | 1 => return s!"return {← expr 3}"
    | 2 => return s!"var {← pick names} {← pick types}"
    | 3 => return s!"var {← pick names} {← pick types} = {← expr 3}"
    | 4 => return s!"{← pick names} := {← expr 3}"
    | 5 => return s!"{← pick ("_" :: names)} = {← expr 3}"
    | 6 => return s!"{← pick names}.{← pick names} = {← expr 3}"
    | 7 => pick ["continue", "continue", "continue", "break", "return", "a++", "f(a)", "a += 1", "go f()"]
    | 8 => return s!"for {← block d}"
    | 9 => block d
    | 10 => ifS d
    | 11 =>
      let on ← match ← upto 3 with | 0 => pure s!"{← pick names} := {← expr 1}.(type)" | 1 => pure s!"{← expr 1}.(type)" | _ => expr 1
      let ofType := on.endsWith ".(type)"
      let labels ← (List.range (← upto 3)).mapM fun _ => do
        return s!"case {← pick (if ofType then types else names)}{← pick ["", "", ", " ++ (← pick names)]}:\n{← stmts (d - 1) 3}"
      return s!"switch {on} \{\n{String.join labels}{← pick ["default:\n" ++ (← stmts (d - 1) 3), "default:\n", "default:\n", ""]}}"
    | _ => ifS d
def function (i : Nat) : G String := do
  let ps ← sep 4 ", " do return s!"{← pick names} {← pick types}"
  return s!"func f{i}({ps}) {← pick types} \{\n{← stmts 3}}"

def line (text : String) : IO Unit :=
  IO.println (Json.mkObj [("text", .str text), ("tree", match Read.readFn text with | .ok f => fj f | .error _ => .null)]).compress
/-- The functions of a file: each from its line to the next that is `}`. -/
partial def functions : List String → List String
  | [] => []
  | l :: ls => if l.startsWith "func " && !l.startsWith "func (" then
      let n := (ls.takeWhile (· != "}")).length + 1
      "\n".intercalate (l :: ls.take n) :: functions (ls.drop n)
    else functions ls
def main : List String → IO UInt32
  | ["random", n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let (text, g') := (function i).run g
      g := g'
      line text
    return 0
  | "files" :: files => do
    for file in files do
      for t in functions ((← IO.FS.readFile file).splitOn "\n") do line t
    return 0
  | _ => do IO.eprintln "random <n>, or files <file>…"; return 1
