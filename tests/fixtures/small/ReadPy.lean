import Leanto.Backend.Python.PyText
/-!
# What leanto reads Python as, for a comparison with Python's own parser (py/read.py)

`lean --run ReadPy.lean random <n>`: functions and classes of random words that are nearly Python, one JSON line each,
`{"text", "tree"}`: the text, and the tree that it was read as, or `null`. `lean --run ReadPy.lean files <file>…`: whole generated files,
and those with one character changed: the trees of all that is in one, if leanto takes it.
-/
open Lean Leanto.Backend.Python Leanto.Backend.Check.Read

partial def xj : X → Json
  | .id x => .arr #["id", x]
  | .int n s => .arr #["int", toString n ++ s]
  | .str s => .arr #["str", s]
  | .un o e => .arr #["un", o, xj e]
  | .bin o a b => .arr #["bin", o, xj a, xj b]
  | .call f es => .arr #["call", xj f, .arr (es.map xj).toArray]
  | .mem e f => .arr #["mem", xj e, f]
  | .idx e i => .arr #["idx", xj e, xj i]
  | .slice e i j => .arr #["slice", xj e, xj i, xj j]
  | .tup es => .arr #["tup", .arr (es.map xj).toArray]
  | .cond q a b => .arr #["cond", xj q, xj a, xj b]
  | .isNull e => .arr #["isNull", xj e]
  | .obj c fs => .arr #["obj", c, .arr (fs.map fun (f, e) => .arr #[.str f, xj e]).toArray]
  | .isA e cs y => .arr #["isA", xj e, .arr (cs.map .str).toArray, match y with | some y => .str y | none => .null]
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
def fj (f : Fun) : Json := .arr #["def", f.name, .arr (f.params.map fun (x, t) => .arr #[.str x, .str t]).toArray, .arr (f.body.map sj).toArray]
def cj (c : Leanto.Backend.Dyn.Cls) : Json := .arr #["class", c.name, .arr (c.params.map .str).toArray, .arr (c.checks.map sj).toArray]

/-! ## Functions at random -/

abbrev G := StateM StdGen
def upto (n : Nat) : G Nat := do let (k, g) := randNat (← get) 0 (n - 1); set g; return k
def pick (xs : List String) : G String := return xs[← upto xs.length]!
def sep (n : Nat) (s : String) (g : G String) : G String := do return s.intercalate (← (List.range (← upto n)).mapM fun _ => g)

def names := ["a", "b", "x1", "_y", "head", "type2", "v", "naïve", "T", "Node", "match", "type"]
def types := ["int", "str", "T", "tuple[T, ...]", "tuple[int, str]", "rt.List[int]", "rt.List[T] | None", "Callable[[T, int], bool]", "Set[T]"]
def literals := ["0", "7", "42", "0x1F", "0xff", "1_000", "010", "0o7", "1.5", "5.", "18446744073709551615", "None", "True", "False", "0b1", "1j", "00",
  "\"\"", "\"a\"", "\"\\\"\"", "\"\\\\\"", "\"\\n\\t\"", "\"é😀\"", "\"\\U0001F600\"", "\"#\"", "\"\\x41\"", "\"'\"", "'a'", "b\"a\"", "f\"a\"", "\"a\" \"b\"", "\"\"\"a\"\"\"", "\"\\d\"", "\"\\r\""]
def ops := ["or", "and", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&", "^", ">>", "+", "and", "==", "//", "%", "/", "**", "<<", "|", "@", "is", "in", "not in", "is not", ":="]
/-- A space, or now and then none or the line's end. -/
def gap : G String := do return match ← upto 40 with | 0 => "\n" | 1 => "" | 2 => "  " | 3 => " # a\n" | _ => " "
partial def expr (d : Nat) : G String := do
  let e := expr (d - 1)
  match ← upto (if d == 0 then 5 else 32) with
  | 0 | 1 | 2 | 3 => pick names
  | 4 => pick literals
  | 5 | 6 => return s!"({← e})"
  | 7 | 8 => return s!"{← pick ["not ", "-", "not ", "- ", "+", "~"]}{← e}"
  | 9 => return s!"{← e}.{← pick names}"
  | 10 => return s!"{← e}[{← e}]"
  | 11 => return s!"{← e}[{← e}:{← e}]"
  | 12 | 13 => return s!"{← e}({← sep 4 ", " e})"
  | 14 => return s!"({← sep 4 ", " e}{← pick ["", ","]})"
  | 15 => return s!"isinstance({← e}, {← pick ["T", "(T, Node)", "rt.Some", "(T,)", "int", "()", "T | Node"]})"
  | 16 | 17 => return s!"type({← e}) {← pick ["is", "is not", "=="]} {← pick ["int", "tuple", "T", "rt.Some", "T or b", "(T)", "T == b"]}"
  | 18 | 19 => return s!"{← e} {← pick ["is", "is not", "=="]} None"
  | 20 | 21 => return s!"{← e} {← pick ["in", "not in"]} {← pick ["(\"a\", \"b\")", "(\"a\",)", "(\"a\")", "()", "a"]}"
  | 22 | 23 => return s!"{← e} if {← e} else {← e}"
  | 24 => return s!"rt.{← pick ["chars", "push", "bad_list", "type"]}({← e}, lambda {← pick ["v", "a", "v, a", ""]}: {← e})"
  | 25 | 26 => return s!"{← pick ["0", "1", "a"]} <= {← e} <= {← pick ["7", "255", "b", "a.b", "-1"]}"
  | _ => return s!"{← e}{← gap}{← pick ops}{← gap}{← e}"
def pad (ls : List String) : List String := ls.map ("    " ++ ·)
partial def stmts (d : Nat) (n : Nat := 3) : G (List String) := do
  let ls := (← (List.range (1 + (← upto n))).mapM fun _ => stmt d).flatten
  -- (now and then further in or out than it should be)
  if (← upto 40) == 0 then return ls.map (" " ++ ·) else return ls
where
  ifS (d : Nat) (word : String) : G (List String) := do
    let more ← match ← upto 6 with
      | 0 | 1 => ifS (d - 1) "elif"
      | 2 | 3 => do pure ("else:" :: pad (← stmts (d - 1)))
      | _ => pure []
    if (← upto 30) == 0 then return s!"{word} {← expr 2}: {← pick ["pass", "return a", "a = b"]}" :: more
    return s!"{word} {← expr 2}:" :: pad (← stmts (d - 1)) ++ more
  stmt (d : Nat) : G (List String) := do
    match ← upto (if d == 0 then 8 else 12) with
    | 0 | 1 | 2 => return [s!"return {← expr 3}"]
    | 3 => return [s!"{← pick names}: {← pick types} = {← expr 3}"]
    | 4 | 5 => return [s!"{← pick names} = {← expr 3}"]
    | 6 => return [s!"raise {← expr 2}"]
    | 7 => return [← pick ["continue", "pass", "a: int", "break", "return", "a += 1", "f(a)", "a.b = 1", "a = b = c", "a, b = c", "del a", "a; b", "yield a", "# a"]]
    | 8 | 9 => return "while True:" :: pad (← stmts (d - 1))
    | _ => ifS d "if"
def function (i : Nat) : G String := do
  if (← upto 8) == 0 then
    let fields ← (List.range (← upto 4)).mapM fun _ => return s!"{← pick names}: {← pick (types ++ ["int = 0"])}"
    let checks ← if (← upto 2) == 0 then (do return "" :: "def __post_init__(self) -> None:" :: pad (← stmts 2)) else pure []
    let b := (if fields.isEmpty then ["pass"] else fields) ++ checks
    return "\n".intercalate (s!"class C{i}{← pick ["", "", "[A]", "[A, B]", "(T)"]}:" :: pad b)
  let ps ← sep 4 ", " do return s!"{← pick names}: {← pick types}"
  let doc ← pick ["", "", "", "    \"\"\"a \\\"\"\" b\n    c\"\"\"\n", "    \"\"\"a\"\"\" + b\n", "    \"\"\"a\n"]
  return s!"def f{i}({ps}) -> {← pick types}:\n{doc}{"\n".intercalate (pad (← stmts 3))}"

/-- The trees of a file, if leanto takes all of it. -/
def file (src : String) : Json :=
  let f := readFile "" "." [] src
  if !f.not.isEmpty then .null else .arr ((f.fns.map fj ++ f.classes.map cj).toArray)
def line (src : String) (tree : Json) : IO Unit := IO.println (Json.mkObj [("text", .str src), ("tree", tree)]).compress
def main : List String → IO UInt32
  | ["random", n] => do
    -- the characters that a name may have, which Python has to take as they are
    IO.println (Json.mkObj [("kept", .str (String.ofList (((List.range 0x110000).filter fun n => 0x80 ≤ n && n.isValidChar && keptChar (Char.ofNat n)).map Char.ofNat)))]).compress
    let mut g := mkStdGen 1
    for i in List.range n.toNat! do
      let (src, g') := (function i).run g
      g := g'
      line src (if src.startsWith "class" then match run Read.lang Read.cls src with | .ok c => cj c | .error _ => .null
        else match Read.readFn (noDoc src) with | .ok f => fj f | .error _ => .null)
    return 0
  | "files" :: n :: files => do
    let mut g := mkStdGen 1
    for f in files do
      let src ← IO.FS.readFile f
      line src (file src)
      -- a part of it, for time, with one character or line changed
      let ls := src.splitOn "\n"
      for _ in List.range n.toNat! do
        let make : G String := do
          let i ← upto ls.length
          let part := (ls.drop i).dropWhile fun l => !(l.startsWith "def " || l.startsWith "@")
          let part := part.take (20 + (← upto 20))
          match ← upto 4 with
          | 0 => let k ← upto part.length; return "\n".intercalate (part.take k ++ part.drop (k + 1))
          | 1 => let k ← upto part.length; return "\n".intercalate (part.take k ++ (← pick [" ", "    ", "x = 1\n", "# a\n", "\t", "    x = 1\n", "\\\n"] ) :: part.drop k)
          | _ =>
            let cs := ("\n".intercalate part).toList
            let k ← upto cs.length
            return String.ofList (cs.take k ++ (← pick ["", "(", ")", "\"", " ", "\n", ":", "0", "a", "=", ",", "\\", "#", "\r", ";", "not ", "."]).toList ++ cs.drop (k + 1))
        let (t, g') := make.run g
        g := g'
        line t (file t)
    return 0
  | _ => do IO.eprintln "random <n>, or files <n> <file>…"; return 1
