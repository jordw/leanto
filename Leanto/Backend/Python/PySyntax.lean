import Leanto.Backend.Check.Kids
/-!
# A Python file as a tree, and how it is written

What `leanto gen` writes is the text of a `PyFile`. The bodies of its functions are the trees of Check/Read.lean. `X.text` and `S.lines` add
only layout and parentheses: an operand that isn't closed by itself is in parentheses, whatever the operators.
-/
namespace Leanto.Backend.Python
open Check.Read

/-! ## Words -/

def keywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally",
   "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"]
/-- Letters that Python takes as they are written: of others it may take two names for one (NFKC). -/
def keptChar (c : Char) : Bool :=
  let n := c.toNat
  n < 0x80 || (0xc0 ≤ n && n ≤ 0x17f && ![0xd7, 0xf7, 0x132, 0x133, 0x13f, 0x140, 0x149, 0x17f].contains n) || (0x391 ≤ n && n ≤ 0x3c9 && n != 0x3a2) ||
    (0x400 ≤ n && n ≤ 0x481) || (0x4e00 ≤ n && n ≤ 0x9fa5)
def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || (c.toNat ≥ 0x80 && keptChar c)
/-- (`__debug__` is no word of Python's, and nothing may give it a value.) -/
def isName (x : String) : Bool := !x.isEmpty && x.all inWord && !x.front.isDigit && !keywords.contains x && x != "__debug__"

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- In decimal Python takes 4300 digits of a number, and can be told to take as few as 640: a longer one is written in hexadecimal, of which it
takes any number. -/
def intText (n : Nat) : String := if n < 10 ^ 640 then toString n else "0x" ++ hex n
def quote (s : String) : String :=
  let full (n : Nat) : String := let h := hex n; "".pushn '0' (8 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if 32 ≤ c.toNat && c.toNat < 127 then c.toString else "\\U" ++ full c.toNat) ++ "\""

/-! ## Types -/

inductive PyTy where
  /-- `int`, `rt.List[int]`; names with points between them -/
  | name (n : String) (args : List PyTy)
  /-- `Literal["a", "b"]` -/
  | lits (ls : List String)
  /-- `tuple[T, ...]` -/
  | many (t : PyTy)
  | union (ts : List PyTy)
  /-- `collections.abc.Callable[[A, B], R]` -/
  | fn (ps : List PyTy) (r : PyTy)
  deriving Inhabited, BEq, Repr

def PyTy.simple (x : String) : PyTy := .name x []
def PyTy.orNone (t : PyTy) : PyTy := .union [t, .simple "None"]
partial def PyTy.text : PyTy → String
  | .name n as => n ++ if as.isEmpty then "" else s!"[{", ".intercalate (as.map text)}]"
  | .lits ls => s!"Literal[{", ".intercalate (ls.map quote)}]"
  | .many t => s!"tuple[{t.text}, ...]"
  | .union ts => " | ".intercalate (ts.map text)
  | .fn ps r => s!"collections.abc.Callable[[{", ".intercalate (ps.map text)}], {r.text}]"
def PyTy.kids : PyTy → List PyTy | .name _ as => as | .lits _ => [] | .many t => [t] | .union ts => ts | .fn ps r => r :: ps
partial def PyTy.has (p : PyTy → Bool) (t : PyTy) : Bool := p t || t.kids.any (PyTy.has p)

/-! ## Expressions

`isinstance(e, C)`, and of Python's own types `type(e) is int`, are `.isA`; `e is None` is `.isNull`; `lambda x: e` is an `.obj "lambda"` with the one
field `x`; and `e in (a, b)` a call of `in`. -/

/-- The types of which a value is asked by `type`. (`True` is an instance of `int`.) -/
def ofType : List String := ["int", "bool", "str", "tuple"]
/-- What is the same with and without parentheses on its left. -/
def leftmost : List String := ["||", "&&", "+"]
def word : String → String | "||" => "or" | "&&" => "and" | o => o
def X.closed : X → Bool
  | .id _ | .int .. | .str _ | .mem .. | .idx .. | .slice .. | .tup _ | .arr _ | .new .. => true
  | .call (.id "in") (_ :: _) => false
  | .call .. => true
  | .isA _ [t] _ => !ofType.contains t
  | .isA .. => true
  | _ => false
mutual
/-- An expression's text, by itself. -/
partial def X.text (e : X) : String :=
  let args (es : List X) : String := ", ".intercalate (es.map X.text)
  match e with
  | .id x => x
  | .int n _ => intText n
  | .str s => quote s
  | .isNull e => s!"{X.inner e} is None"
  | .un "!" (.isNull e) => s!"{X.inner e} is not None"
  | .un "!" (.call (.id "in") (x :: es)) => s!"{X.inner x} not in {X.text (.tup es)}"
  | .call (.id "in") (x :: es) => s!"{X.inner x} in {X.text (.tup es)}"
  | .un "!" (.isA e [t] y) => if ofType.contains t then s!"type({X.text e}) is not {t}" else s!"not {X.text (.isA e [t] y)}"
  | .isA e [t] _ => if ofType.contains t then s!"type({X.text e}) is {t}" else s!"isinstance({X.text e}, {t})"
  | .isA e ts _ => s!"isinstance({X.text e}, ({", ".intercalate ts}))"
  | .un "!" e => s!"not {X.inner e}"
  | .un o e => s!"{o}{X.inner e}"
  -- (the bits of a number, as they are)
  | .bin "&" a (.int n _) => s!"{X.inner a} & 0x{hex n}"
  | .bin o a b =>
    let left := match a with | .bin p _ _ => if p == o && leftmost.contains o then X.text a else X.inner a | _ => X.inner a
    s!"{left} {word o} {X.inner b}"
  | .cond q a b => s!"{X.inner a} if {X.inner q} else {X.inner b}"
  | .mem e f => s!"{X.head e}.{f}"
  | .idx e i => s!"{X.head e}[{X.text i}]"
  | .slice e i j => s!"{X.head e}[{X.inner i} : {X.inner j}]"
  | .tup [e] => s!"({X.text e},)"
  | .tup es => s!"({args es})"
  | .arr es => s!"[{args es}]"
  -- (of arguments, in the runtime)
  | .kw f e => s!"{f}={X.text e}"
  | .obj "lambda" [(y, q)] => s!"lambda {y}: {X.text q}"
  | .new c es => s!"{c}({args es})"
  | .call f es => s!"{X.head f}({args es})"
  -- (a form that Python hasn't is no text that can be read)
  | _ => "?"
/-- Beside an operator. -/
partial def X.inner (e : X) : String := if X.closed e then X.text e else s!"({X.text e})"
/-- Before `.f`, `[i]` or `(a)`. (`5.f` is no member of 5.) -/
partial def X.head (e : X) : String := match e with | .int .. => s!"({X.text e})" | e => X.inner e
end

/-! ## Statements -/

/-- The lines `b`, further in. -/
def inner (b : List String) : List String := if b.isEmpty then ["    pass"] else b.map fun l => if l.isEmpty then l else "    " ++ l
/-- Without blocks, which Python hasn't. -/
partial def flat (ss : List S) : List S := ss.flatMap fun
  | .block b => flat b | .loop b => [.loop (flat b)] | .ifS q a b => [.ifS q (flat a) (flat b)] | s => [s]
mutual
partial def S.lines : S → List String
  | .decl x t none => [s!"{x}: {t}"]
  | .decl x t (some e) => [s!"{x}: {t} = {X.text e}"]
  | .set x e => [s!"{x} = {X.text e}"]
  | .ret e => [s!"return {X.text e}"]
  | .run (.call (.id "raise") [e]) => [s!"raise {X.text e}"]
  | .cont => ["continue"]
  | .block b => b.flatMap S.lines
  | .loop b => "while True:" :: inner (b.flatMap S.lines)
  | .ifS q a b => s!"if {X.text q}:" :: inner (a.flatMap S.lines) ++ S.orElse b
  | _ => ["?"]
/-- What an `if` has after it. (An `if` by itself is an `elif`: Python takes a hundred levels of lines further in, and no more.) -/
partial def S.orElse : List S → List String
  | [] => []
  | [.ifS q a b] => s!"elif {X.text q}:" :: inner (a.flatMap S.lines) ++ S.orElse b
  | b => "else:" :: inner (b.flatMap S.lines)
end

/-! ## Files -/

inductive PyItem where
  /-- `type T[A] = …`, after a comment -/
  | alias (doc : List String) (name : String) (params : List String) (t : PyTy)
  /-- a class with fields, and the checks that run when one is made -/
  | record (doc : List String) (name : String) (params : List String) (fields : List (String × PyTy)) (checks : List S)
  /-- a function, the types of its parameters and of what it gives; the comment is in it -/
  | func (doc : List String) (f : Fun) (params : List PyTy) (result : PyTy)
  deriving Inhabited
structure PyFile where
  /-- how it names the package that has rt.py -/
  rt : String := "."
  /-- `from ..a import b as c`: `c`, `..a` and `b` -/
  imports : List (String × String × String) := []
  /-- `__all__` -/
  all : List String := []
  items : List PyItem := []
  /-- the types of variables in it, which are there as their text -/
  notes : List PyTy := []
  deriving Inhabited

def comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
/-- What a function does, as the string that it begins with. -/
def docstring (ls : List String) : List String :=
  match ls.map fun l => (l.replace "\\" "\\\\").replace "\"\"\"" "\\\"\\\"\\\"" with
  | [] => []
  | [l] => [s!"\"\"\"{l}{if l.endsWith "\"" then " " else ""}\"\"\""]
  | l :: ls => s!"\"\"\"{l}" :: ls ++ ["\"\"\""]
def generic (n : String) (ps : List String) : String := PyTy.text (.name n (ps.map .simple))
def PyItem.lines : PyItem → List String
  | .alias d n ps t => comment d ++ [s!"type {generic n ps} = {t.text}"]
  | .record d n ps fs cs => comment d ++ ["@rt.record", s!"class {generic n ps}:"] ++ inner (fs.map (fun (f, t) => s!"{f}: {t.text}") ++
      if cs.isEmpty then [] else ["", "def __post_init__(self) -> None:"] ++ inner (cs.flatMap S.lines))
  | .func d f ts r => s!"def {f.name}({", ".intercalate ((f.args.zip ts).map fun (x, t) => s!"{x}: {t.text}")}) -> {r.text}:" ::
      inner (docstring d ++ f.body.flatMap S.lines)
def PyItem.types : PyItem → List PyTy
  | .alias _ _ _ t => [t] | .record _ _ _ fs _ => fs.map (·.2) | .func _ _ ts r => r :: ts
def PyFile.types (f : PyFile) : List PyTy := f.items.flatMap PyItem.types ++ f.notes

def PyFile.text (f : PyFile) : String :=
  let uses (p : PyTy → Bool) : Bool := f.types.any (PyTy.has p)
  let all := f.all.map quote
  "\n".intercalate <|
    ["# Generated by leanto. Do not edit.", "# The checks of what other code passes in do not trust its types.",
     "# pyright: reportUnnecessaryIsInstance=false, reportUnnecessaryComparison=false, reportUnknownArgumentType=false, reportUnknownMemberType=false, reportUnknownVariableType=false",
     "# This is the text that was proved, which a linter's changes would not be.", "# ruff: noqa"] ++
    (if f.imports.isEmpty then [] else ["# The functions of other generated files are called behind those checks.", "# pyright: reportPrivateUsage=false"]) ++
    ["from __future__ import annotations", ""] ++
    (if uses (· matches .fn ..) then ["import collections.abc", ""] else []) ++
    (if uses (· matches .lits _) then ["from typing import Literal", ""] else []) ++
    [s!"from {f.rt} import rt"] ++ f.imports.map (fun (g, p, m) => s!"from {p} import {m} as {g}") ++ [""] ++
    (if all.length ≤ 3 then [s!"__all__ = [{", ".intercalate all}]"] else "__all__ = [" :: all.map (s!"    {·},") ++ ["]"]) ++
    f.items.flatMap (fun i => ["", ""] ++ i.lines) ++ [""]

/-! ## What the file means

Types and comments do nothing when it runs: to Python a file is its functions and classes, and what it imports. -/

/-- Without the annotations that have no value. (One makes the name a variable of the function's, which one that has a value somewhere is
anyway: `odd`.) -/
partial def runs (ss : List S) : List S := ss.filterMap fun
  | .decl _ _ none => none
  | .loop b => some (.loop (runs b))
  | .ifS q a b => some (.ifS q (runs a) (runs b))
  | s => some s
def PyFile.functions (f : PyFile) : List Fun := f.items.filterMap fun | .func _ g _ _ => some { g with body := runs (flat g.body) } | _ => none
/-- The classes: their names, fields and checks. -/
def PyFile.classes (f : PyFile) : List (String × List String × List S) := f.items.filterMap fun
  | .record _ n _ fs cs => some (n, fs.map (·.1), runs (flat cs)) | _ => none
/-- Whether something in it has a name in `g`. -/
def PyFile.names? (f : PyFile) (g : String) : Bool :=
  let at_ (x : String) : Bool := x.startsWith (g ++ ".")
  let x : X → List Unit := fun | .id x | .new x _ => if at_ x then [()] else [] | .isA _ ts _ => if ts.any at_ then [()] else [] | _ => []
  f.types.any (PyTy.has fun | .name n _ => at_ n | _ => false) ||
    f.items.any fun | .func _ g _ _ => !(g.body.flatMap (S.all (fun _ => []) x)).isEmpty | .record _ _ _ _ cs => !(cs.flatMap (S.all (fun _ => []) x)).isEmpty | _ => false
/-- The names that it declares. -/
def PyFile.names (f : PyFile) : List String := f.items.map fun | .alias _ n .. | .record _ n .. => n | .func _ g .. => g.name

/-! ## What can be written

The printer writes names, operators and types as they are in the tree: here is which of them it can write, so that what Python reads is the tree. -/

/-- `x`, or `rt.x`, or `g.x` with the import `g`. -/
def isPath (imports : List String) (x : String) : Bool := match x.splitOn "." with
  | [x] => isName x || ["True", "False", "None"].contains x | [g, x] => (g == "rt" || imports.contains g) && isName g && isName x | _ => false
def odd1 (imports : List String) (e : X) : List String :=
  let path (x : String) : List String := if isPath imports x then [] else [x]
  let name (x : String) : List String := if isName x then [] else [x]
  match e with
  | .id x => path x
  | .int _ s => if s.isEmpty then [] else ["a number's suffix"]
  | .str _ | .isNull _ | .cond .. | .idx .. | .slice .. | .tup _ => []
  | .un o _ => if ["!", "-"].contains o then [] else [o]
  | .bin o .. => if ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "^", "&", ">>", "+", "-", "*", "//", "%"].contains o then [] else [o]
  | .mem _ f => name f
  -- (one of Python's own types is asked by `type`, which is not what `isinstance` of several classes asks; and `y` is nowhere in the text)
  | .isA _ ts y => (if ts.isEmpty then ["a class that isn't named"] else ts.flatMap path) ++
      (if ts.length > 1 && ts.any ofType.contains then ["one of Python's types among several"] else []) ++ (if y.isSome then ["a name for what is asked"] else [])
  | .new c _ => path c
  | .call (.id "in") es => if es.length < 2 then ["in"] else []
  | .call .. => []
  | .obj "lambda" [(y, _)] => name y
  | _ => ["a form that Python hasn't"]
def oddS (notes : List String) (s : S) : List String :=
  let name (x : String) : List String := if isName x then [] else [x]
  match s with
  | .decl x t _ => name x ++ if notes.contains t then [] else [s!"the type {t}"]
  | .set x _ => name x
  | .ret _ | .cont | .block _ | .loop _ | .ifS .. | .run (.call (.id "raise") [_]) => []
  | _ => ["a form that Python hasn't"]
partial def PyTy.odd (imports : List String) (t : PyTy) : List String :=
  (match t with
    | .name n _ => if isPath imports n then [] else [n]
    | .lits [] => ["no literal"]
    | .union [] => ["a union of nothing"]
    | _ => []) ++ t.kids.flatMap (PyTy.odd imports)
/-- The names that statements give a value, and those that they only annotate. -/
def given (b : List S) : List String × List String :=
  (b.flatMap (S.all (fun | .set x _ | .decl x _ (some _) => [x] | _ => []) fun _ => []), b.flatMap (S.all (fun | .decl x _ none => [x] | _ => []) fun _ => []))
/-- Those that are there again. -/
def repeated (l : List String) : List String := (l.zipIdx.filter fun (x, i) => (l.take i).contains x).map fun (x, _) => s!"{x}, again"
/-- The same of all that is in it. (`in` and `raise` are words, not names.) -/
partial def oddX (imports : List String) (e : X) : List String :=
  odd1 imports e ++ (match e with | .call (.id "in") es => es | e => e.kids).flatMap (oddX imports)
partial def oddAll (imports notes : List String) (s : S) : List String :=
  oddS notes s ++ (match s with | .run (.call (.id "raise") es) => es | s => s.kids.1).flatMap (oddX imports) ++ s.kids.2.flatMap (oddAll imports notes)
/-- A class takes a name in it that starts with two underscores, and doesn't end with them, for another: `__x` is `_C__x`. -/
def mangled (x : String) : Bool := x.startsWith "__" && !x.endsWith "__"
/-- Those in the checks of a class. -/
def mangledIn (cs : List S) : List String :=
  cs.flatMap (S.all (fun | .set x _ | .decl x _ _ => if mangled x then [x] else [] | _ => []) fun
    | .id x | .new x _ => (x.splitOn ".").filter mangled
    | .mem _ f => if mangled f then [f] else []
    | .isA _ ts _ => (ts.flatMap (·.splitOn ".")).filter mangled
    | .obj "lambda" [(y, _)] => if mangled y then [y] else []
    | _ => [])
/-- Whether `continue` is in no loop. -/
partial def stray : S → Bool
  | .cont => true | .block b => b.any stray | .ifS _ a b => a.any stray || b.any stray
  | _ => false
/-! ### How deep Python goes

Python stops at 99 levels of indentation, 199 brackets inside one another and 20 loops, and its compiler, which goes down the tree, some
thousands of nodes deep (fewest of lambdas, near 3000). -/

partial def X.depth (e : X) : Nat := 1 + e.kids.foldl (fun n e => max n (X.depth e)) 0
partial def S.depth (s : S) : Nat := 1 + max (s.kids.1.foldl (fun n e => max n (X.depth e)) 0) (s.kids.2.foldl (fun n s => max n (S.depth s)) 0)
partial def S.loops : S → Nat
  | .loop b => 1 + b.foldl (fun n s => max n (S.loops s)) 0
  | s => s.kids.2.foldl (fun n s => max n (S.loops s)) 0
/-- How many brackets are open at most in a line that this printer wrote: none of those in a string counts. -/
def brackets (l : String) : Nat :=
  (l.toList.foldl (fun (open_, most, str, escaped) c =>
    if str then (open_, most, escaped || c != '"', !escaped && c == '\\')
    else if c == '"' then (open_, most, true, false)
    else if c == '(' || c == '[' || c == '{' then (open_ + 1, max most (open_ + 1), false, false)
    else if c == ')' || c == ']' || c == '}' then (open_ - 1, most, false, false)
    else (open_, most, false, false)) ((0, 0, false, false) : Nat × Nat × Bool × Bool)).2.1
/-- (A union of several is one node after another.) -/
partial def PyTy.depth (t : PyTy) : Nat :=
  (match t with | .union ts => ts.length | _ => 1) + t.kids.foldl (fun n t => max n (PyTy.depth t)) 0
def PyItem.tooDeep (i : PyItem) : List String :=
  -- (without the comments and the string that says what it does, which are no code)
  let (bare, body) : PyItem × List S := match i with
    | .alias _ n ps t => (.alias [] n ps t, [])
    | .record _ n ps fs cs => (.record [] n ps fs cs, flat cs)
    | .func _ g ts r => (.func [] g ts r, flat g.body)
  (if body.any (S.depth · > 2000) || i.types.any (PyTy.depth · > 2000) then ["a tree too deep"] else
    let ls := bare.lines
    (if ls.any fun l => (l.toList.takeWhile (· == ' ')).length > 4 * 99 then ["statements too far in"] else []) ++
    (if ls.any (brackets · > 199) then ["brackets too deep"] else [])) ++
  (if body.any (S.loops · > 20) then ["loops too deep"] else [])
/-- What keeps the file from being written, or from being loaded. -/
def PyFile.odd (f : PyFile) : List String :=
  let gs := f.imports.map (·.1); let names := f.names
  let notes := f.notes.map PyTy.text
  let body (b : List S) : List String := b.flatMap (oddAll gs notes) ++ if b.any stray then ["continue in no loop"] else []
  let name (x : String) : List String := if isName x then [] else [x]
  let line (ls : List String) : List String := if ls.any (·.any fun c => c == '\n' || c == '\r' || c == '\x0c' || c == '\x00') then ["a comment's line"] else []
  let path (p : String) : Bool := let r := p.toList.dropWhile (· == '.'); r.length < p.length && (r.isEmpty || ((String.ofList r).splitOn ".").all isName)
  repeated names ++ repeated gs ++ (names ++ gs).flatMap name ++ (names.filter fun n => gs.contains n || ["rt", "type", "isinstance", "collections", "Literal"].contains n) ++
    ((f.rt :: f.imports.map (·.2.1)).filter (!path ·)) ++ f.imports.flatMap (fun (_, _, m) => name m) ++ f.all.filter (!names.contains ·) ++ f.types.flatMap (PyTy.odd gs) ++
    f.items.flatMap PyItem.tooDeep ++ f.items.flatMap fun
      | .alias d _ ps _ => line d ++ ps.flatMap name ++ repeated ps
      -- (a name that starts with two is another in a class)
      | .record d _ ps fs cs => line d ++ ps.flatMap name ++ repeated ps ++ repeated (fs.map (·.1)) ++ body cs ++ mangledIn cs ++
          fs.flatMap fun (x, _) => name x ++ if x.startsWith "__" || x == "self" then [x] else []
      | .func d g ts _ =>
        let (given, noted) := given g.body
        line d ++ g.args.flatMap name ++ repeated g.args ++ (if g.args.length == ts.length then [] else [s!"{g.name}'s parameters"]) ++ body g.body ++
          (noted.filter fun x => !given.contains x || g.args.contains x) ++ repeated noted

end Leanto.Backend.Python
