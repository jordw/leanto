import Leanto.Backend.TypeScript.TSSyntax
/-!
# What leanto reads TypeScript as, for a comparison with TypeScript's own parser (ts/read.test.mts)

`lean --run ReadTS.lean random <n>`: functions made at random, one JSON line each, `{"text", "tree"}`: the text the
printer writes and the tree it was written from, which must read back. `random-rt`: with what only rt.ts has, where text
that could be types is refused. `lean --run ReadTS.lean files of <file>…`: the functions in generated files that `read` can
read, and the tree it reads.
-/
open Lean Leanto.Backend.TypeScript

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .big n => .arr #["big", toString n]
  | .num n _ => .arr #["num", toString n]
  | .str s => .arr #["str", s]
  | .bool b => .arr #["bool", b]
  | .null => .arr #["null"]
  | .obj fs => .arr #["obj", .arr (fs.map fun (f, e) => .arr #[match f with | some f => .str f | none => .null, xj e]).toArray]
  | .arr es => .arr #["arr", .arr (es.map xj).toArray]
  | .dots e => .arr #["dots", xj e]
  | .mem e f => .arr #["mem", xj e, f]
  | .idx e i => .arr #["idx", xj e, xj i]
  | .call f es => .arr #["call", xj f, .arr (es.map xj).toArray]
  | .neg e => .arr #["neg", xj e]
  | .not e => .arr #["not", xj e]
  | .typeof e => .arr #["typeof", xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .cond c a b => .arr #["cond", xj c, xj a, xj b]
  | .as e _ | .bang e => xj e
partial def sj (s : S) : Json :=
  let l (b : List S) : Json := .arr (b.map sj).toArray
  match s with
  | .const x e => .arr #["const", x, xj e]
  | .decl x => .arr #["let", x]
  | .set x e => .arr #["set", x, xj e]
  | .ret e => .arr #["return", xj e]
  | .cont => .arr #["continue"]
  | .brk => .arr #["break"]
  | .block b => .arr #["block", l b]
  | .ifS c a b => .arr #["if", xj c, l a, match b with | some b => l b | none => .null]
  | .switch k cs d => .arr #["switch", xj k, .arr (cs.map fun (ns, b) => .arr #[.arr (ns.map .str).toArray, l b]).toArray, l d]
  | .loop b => .arr #["while", l b]
  | .letE x e => .arr #["let", x, xj e]
  | .whileS c b => .arr #["while", xj c, l b]
  | .push x e => .arr #["push", x, xj e]
  | .setAt x i e => .arr #["setAt", x, xj i, xj e]
def fj (f : Func) : Json := .arr #[f.name, .arr (f.params.map .str).toArray, .arr (f.body.map sj).toArray]

/-! ## Text that is another function, or that this doesn't read -/

def one (e : X) : Func := ⟨"f", ["a"], [.ret e]⟩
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
#guard reads (.bin "===" (.typeof a) b) "typeof a === b"
#guard reads (.num 255 false) "0xff"
#guard !reads (.bin "<" a b) "a <= b"
#guard !reads (.bin "<" a b) "b < a"
#guard !reads (.not (.bin "&&" a b)) "!a && b"
#guard !reads (.str "a\"") "\"a\\u0021\""
#guard reads (.str "😀") "\"\\ud83d\\ude00\""
#guard !reads (.big 5) "5"
-- `return` ends at the line's end
#guard !reads a "\na"
-- what this doesn't know is refused, not guessed
#guard ["a == b", "a ?? b", "a?.b", "a--b", "a = b", "a, b", "a ** b", "`a`", "'a'", "0x1g", "1.5", "010", "9007199254740993", "() => a",
  "new a()", "typeof", "{ __proto__: a }", "f(a < b, c > (a))", "a < (b > (c) ? a : b)", "a // b", "\"\\ud800\""].all fun t =>
  (read s!"function f(a: T): T \{\n  return {t};\n}") matches .error _
-- and the printer writes nothing that is refused for its types
#guard (X.clear (.call (.id "f") [.bin "<" a b, .bin ">" c (.cond a b c)])).text.1 == "f(a < b, !(c <= (a ? b : c)))"
#guard (X.clear (.bin "&&" (.bin "<" a b) (.bin ">" c (.cond a b c)))).text.1 == "a < b && c > (a ? b : c)"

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
  | 2 => return .big (← pick [0, 7, 2 ^ 80])
  | 3 => return .num (← pick [0, 42, 47, 97, 2 ^ 53 - 1]) ((← upto 2) == 0)
  | 4 => return .str (← pick strings)
  | 5 => return .bool ((← upto 2) == 0)
  | 6 => return .null
  | 7 => return .obj (← some' 4 do
      if (← upto 4) == 0 then return (none, ← e)
      let f ← pick fieldNames
      -- `f` alone is a variable's name too
      return (some f, ← e))
  | 8 => return .arr (← some' 4 do if (← upto 3) == 0 then return .dots (← e) else e)
  | 9 | 10 => return .mem (← base d) (← pick fieldNames)
  | 11 => return .idx (← base d) (← e)
  | 12 | 13 => return .call (← base d) (← some' 4 e)
  | 14 => return .neg (← e)
  | 15 => return .not (← e)
  | 16 | 17 => return .cond (← e) (← e) (← e)
  | 18 => return .bang (← base d)
  | 24 => return .typeof (← e)
  | _ => return .bin (← pick (if rt then rtOps else ops)) (← e) (← e)
/-- What `.f` and the like can follow: `5.f` is no number. -/
partial def base (d : Nat) : G X := do match ← expr (d - 1) with | .num .. => return .id "n" | e => return e
end
/-- What the printer may write a type after. -/
def typed : X → Bool
  | .obj _ | .arr _ | .str _ | .null | .cond .. => true
  | _ => false
/-- An expression that is given a name: the printer may write its type, or those of its branches. -/
partial def value (d : Nat) : G X := do
  match ← upto 8 with
  | 0 => let e ← expr d; let ty ← pick types; return if typed e then .as e ty else e
  | 1 => return .cond (← expr d) (← value (d - 1)) (← value (d - 1))
  | _ => expr d

partial def stmt (d : Nat) : G S := do
  let b := some' 3 (stmt (d - 1))
  let rt ← read
  match ← upto (if d == 0 then 5 else if rt then 15 else 11) with
  | 0 => return .const (← pick names) (← value 4)
  | 1 => return .decl (← pick names)
  | 2 => return .set (← pick names) (← value 4)
  | 3 => return .ret (← expr 4)
  | 4 => if (← upto 2) == 0 then return .cont else return .brk
  | 5 => return .block (← b)
  | 6 | 7 => return .ifS (← expr 3) (← b) (← maybe b)
  | 8 | 9 => return .switch (← expr 2) (← some' 3 (do return ((← pick strings) :: (← some' 3 (pick strings)), ← b))) (← b)
  | 10 => return .loop (← b)
  | 11 => return .letE (← pick names) (← value 4)
  | 12 => return .whileS (← expr 3) (← b)
  | 13 => return .push (← pick names) (← expr 3)
  | _ => return .setAt (← pick names) (← expr 2) (← expr 3)

def function (i : Nat) : G (Func × String) := do
  let ps ← some' 4 (pick names)
  let b := (← some' 4 (stmt 3)).map S.clear
  return (Func.mk s!"f{i}" ps b, ← pick (types.filter (· != "const")))

def line (text : String) (tree : Json) (read : Bool) : IO Unit :=
  IO.println (Json.mkObj [("text", .str text), ("tree", tree), ("read", .bool read)]).compress

def main : List String → IO UInt32
  | [kind, n] => do
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let ((f, ty), g') := ((function i).run (kind == "random-rt")).run g
      g := g'
      let head := s!"export function {f.name}({", ".intercalate (f.params.map (· ++ s!": {ty}"))}): {ty}"
      let text := s!"{head} \{\n{"\n".intercalate (f.body.flatMap S.lines)}\n}"
      let ok := match readBack f text with | .ok () => true | .error _ => false
      line text (fj { f with body := f.body.map S.erase }) ok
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
