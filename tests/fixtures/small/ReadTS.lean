import Leanto.Backend.TypeScript.TSRead
/-!
# What leanto reads TypeScript as, for a comparison with TypeScript's own parser (ts/read.test.mts)

`lean --run ReadTS.lean random <n>`: functions made at random, one JSON line each, `{"text", "tree"}`: the text the
printer writes and the tree it was written from, which must read back. `random-rt`: with what only rt.ts has, where text
that could be types is refused. `lean --run ReadTS.lean files of <file>…`: the functions in generated files that `read` can
read, and the tree it reads.
-/
open Lean Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (X S Fun mapS)

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .int n "n" => .arr #["big", toString n]
  | .int n _ | .chr n => .arr #["num", toString n]
  | .str s => .arr #["str", s]
  | .sym "null" => .arr #["null"]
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
  | .cast _ e => xj e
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
  | .switch k cs d => .arr #["switch", xj k, .arr (cs.map fun (ns, _, b) => .arr #[.arr (ns.map fun | .str n => .str n | _ => .null).toArray, l b]).toArray, l (d.getD [])]
  | .loop b => .arr #["while", l b]
  | .whileS c b => .arr #["while", xj c, l b]
  | .run (.call (.mem (.id x) "push") [e]) => .arr #["push", x, xj e]
  | .setAt x i e => .arr #["setAt", x, xj i, xj e]
  | _ => .null
def fj (f : Fun) : Json := .arr #[f.name, .arr (f.args.map .str).toArray, .arr (f.body.map sj).toArray]

/-! ## Text that is another function, or that this doesn't read -/

def one (e : X) : Fun := ⟨"f", [("a", "")], [.ret e]⟩
def reads (e : X) (text : String) : Bool := (readBack (one e) s!"function f(a: T): T \{\n  return {text};\n}") matches .ok _
def a : X := .id "a"
def b : X := .id "b"
def c : X := .id "c"
#guard reads (.bin "*" (.bin "+" a b) c) "(a + b) * c"
#guard !reads (.bin "*" (.bin "+" a b) c) "a + b * c"
#guard reads (.bin "-" (.bin "-" a b) c) "a - b - c"
#guard !reads (.bin "-" a (.bin "-" b c)) "a - b - c"
-- what only rt.ts has
#guard reads (.bin "%" (.bin "/" a b) c) "a / b % c"
#guard !reads (.bin "/" a (.bin "*" b c)) "a / b * c"
#guard !reads (.bin "/" a b) "a % b"
#guard reads (.bin "&" (.bin ">>>" a b) c) "a >>> b & c"
#guard !reads (.bin ">>" a b) "a >>> b"
#guard reads (.bin "===" (.un "typeof" a) b) "typeof a === b"
#guard reads (.int 255) "0xff"
#guard !reads (.bin "<" a b) "a <= b"
#guard !reads (.bin "<" a b) "b < a"
#guard !reads (.un "!" (.bin "&&" a b)) "!a && b"
#guard !reads (.str "a\"") "\"a\\u0021\""
#guard reads (.str "😀") "\"\\ud83d\\ude00\""
#guard !reads (.int 5 "n") "5"
-- `return` ends at the line's end
#guard !reads a "\na"
-- what this doesn't know is refused, not guessed
#guard ["a == b", "a ?? b", "a?.b", "a--b", "a = b", "a, b", "a ** b", "`a`", "'a'", "0x1g", "1.5", "010", "9007199254740993", "() => a",
  "new a()", "typeof", "{ __proto__: a }", "f(a < b, c > (a))", "a < (b > (c) ? a : b)", "a // b", "\"\\ud800\""].all fun t =>
  (read s!"function f(a: T): T \{\n  return {t};\n}") matches .error _
-- and the printer writes nothing that is refused for its types
#guard (X.text (clear (.call (.id "f") [.bin "<" a b, .bin ">" c (.cond a b c)]))).1 == "f(a < b, !(c <= (a ? b : c)))"
#guard (X.text (clear (.bin "&&" (.bin "<" a b) (.bin ">" c (.cond a b c))))).1 == "a < b && c > (a ? b : c)"

/-! ## Functions at random -/

/-- With whether to use what only rt.ts has. -/
abbrev G := ReaderT Bool (StateM StdGen)
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick {α} [Inhabited α] (xs : List α) : G α := return xs[← upto xs.length]!
def some' {α} (n : Nat) (g : G α) : G (List α) := do (List.range (← upto n)).mapM fun _ => g

def maybe {α} (g : G α) : G (Option α) := do if (← upto 2) == 0 then return none else return some (← g)

def names := ["a", "b", "x1", "_y", "$z", "head", "of", "type", "as", "rt", "naïve"]
def fieldNames := names ++ ["default", "new", "tag", "toString"]
def strings := ["", "a", "\"", "\\", "\n\t\r", "é", "😀", "\u2028", "\x00\x1f\x7f", "*/", "//", "\\u0041", "${x}", "'"]
def types := ["T", "const", "rt.Chars", "readonly T[]", "A<B<C>>", "A<B<C<D>>>", "readonly (A | null)[]", "{ readonly tag: \"x\" }", "readonly [A, B]", "A | B<C>"]
def ops := ["||", "&&", "===", "!==", "<", "<=", ">", ">=", "+", "-", "*", "/", "%"]
def rtOps := ops ++ ["^", "&", ">>", ">>>"]

mutual
partial def expr (d : Nat) : G X := do
  let e := expr (d - 1)
  let rt ← read
  let k ← upto (if d == 0 then 7 else if rt then 25 else 24)
  match k with
  | 0 | 1 => return .id (← pick names)
  | 2 => return .int (← pick [0, 7, 2 ^ 80]) "n"
  | 3 => let n ← pick [0, 42, 47, 97, 2 ^ 53 - 1]; return if (← upto 2) == 0 then .chr n else .int n
  | 4 => return .str (← pick strings)
  | 5 => return X.bool ((← upto 2) == 0)
  | 6 => return .sym "null"
  | 7 => return .obj "" (← some' 4 do
      if (← upto 4) == 0 then return ("", .dots (← e))
      let f ← pick fieldNames
      -- `f` alone is a variable's name too
      return (f, ← e))
  | 8 => return .arr (← some' 4 do if (← upto 3) == 0 then return .dots (← e) else e)
  | 9 | 10 => return .mem (← base d) (← pick fieldNames)
  | 11 => return .idx (← base d) (← e)
  | 12 | 13 => return .call (← base d) (← some' 4 e)
  | 14 => return .un "-" (← e)
  | 15 => return .un "!" (← e)
  | 16 | 17 => return .cond (← e) (← e) (← e)
  | 18 => return .cast "" (← base d)
  | 24 => return .un "typeof" (← e)
  | _ => return .bin (← pick (if rt then rtOps else ops)) (← e) (← e)
/-- What `.f` and the like can follow: `5.f` is no number. -/
partial def base (d : Nat) : G X := do match ← expr (d - 1) with | .int _ "" | .chr _ => return .id "n" | e => return e
end
/-- What the printer may write a type after. -/
def typed : X → Bool
  | .obj .. | .arr _ | .str _ | .sym "null" | .cond .. => true
  | _ => false
/-- An expression that is given a name: the printer may write its type, or those of its branches. -/
partial def value (d : Nat) : G X := do
  match ← upto 8 with
  | 0 => let e ← expr d; let ty ← pick types; return if typed e then .cast ty e else e
  | 1 => return .cond (← expr d) (← value (d - 1)) (← value (d - 1))
  | _ => expr d

partial def stmt (d : Nat) : G S := do
  let b := some' 3 (stmt (d - 1))
  let rt ← read
  match ← upto (if d == 0 then 5 else if rt then 15 else 11) with
  | 0 => return .decl (← pick names) "const" (some (← value 4))
  | 1 => return .decl (← pick names) "let" none
  | 2 => return .set (← pick names) (← value 4)
  | 3 => return .ret (← expr 4)
  | 4 => if (← upto 2) == 0 then return .cont else return .brk
  | 5 => return .block (← b)
  | 6 | 7 => return .ifS (← expr 3) (← b) ((← maybe b).getD [])
  | 8 | 9 => return .switch (← expr 2) (← some' 3 (do return (((← pick strings) :: (← some' 3 (pick strings))).map .str, none, ← b))) (some (← b))
  | 10 => return .loop (← b)
  | 11 => return .decl (← pick names) "let" (some (← value 4))
  | 12 => return .whileS (← expr 3) (← b)
  | 13 => return pushS (← pick names) (← expr 3)
  | _ => return .setAt (← pick names) (← expr 2) (← expr 3)

def function (i : Nat) : G (Fun × String) := do
  let ps ← some' 4 (pick names)
  let b := (← some' 4 (stmt 3)).map (mapS clear)
  return (Fun.mk s!"f{i}" (ps.map (·, "")) b, ← pick (types.filter (· != "const")))

def line (text : String) (tree : Json) (read : Bool) : IO Unit :=
  IO.println (Json.mkObj [("text", .str text), ("tree", tree), ("read", .bool read)]).compress

def main : List String → IO UInt32
  | [kind, n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let ((f, ty), g') := ((function i).run (kind == "random-rt")).run g
      g := g'
      let head := s!"export function {f.name}({", ".intercalate (f.args.map (· ++ s!": {ty}"))}): {ty}"
      let text := s!"{head} \{\n{"\n".intercalate (f.body.flatMap S.lines)}\n}"
      let ok := match readBack f text with | .ok () => true | .error _ => false
      line text (fj { f with body := f.body.map (mapS erase) }) ok
    return 0
  | "files" :: _ :: files => do
    for file in files do
      let mut cur : List String := []
      for l in (← IO.FS.readFile file).splitOn "\n" do
        if l.startsWith "function " || l.startsWith "export function " then cur := [l]
        else if !cur.isEmpty then cur := l :: cur
        if (l == "}" && !cur.isEmpty) || (cur.length == 1 && l.endsWith "}") then
          let text := "\n".intercalate cur.reverse
          cur := []
          match read text with
          | .ok f => line text (fj f) true
          | .error _ => line text .null false
    return 0
  | _ => do IO.eprintln "random <n>, random-rt <n>, or files of <file>…"; return 1
