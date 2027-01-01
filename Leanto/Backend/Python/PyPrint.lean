import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Python.PyOps
import Leanto.Backend.Check.World
import Leanto.Backend.Python.PyRead
import Leanto.Backend.Python.PyFile
/-!
# Trees of Python to text, and modules

What an expression or a statement becomes is decided in PyTree.lean, which the proofs are about; here its trees are laid out as text.
gen reads the text back and has it compared with the tree (PyText.lean).

* `null` is `None`; a list that is not empty is the pair `(head, tail)`; an object of fields is an
  instance of a class with those fields;
* an object with a `tag` (`Shape.union`) is an instance of its constructor's class, and a test of the
  tag is a test of the class; a constructor's name (`Shape.enum`) is a string;
* `{ ...e, f: v }` calls the class with every field;
* what other code passes in is checked: an object's fields when it is made, and a public function's
  arguments; a value that holds one of Lean's passes as it is.

A function has one scope: each of its variables has a name of its own.
-/
namespace Leanto.Backend.Python
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind freeName paren)
open Leanto.Backend.Ruby (snake constant called)
open Leanto.Backend.Dyn.Layout (lines)
open Check.Read (X S)

/-! ## Names -/

def keywords : List String :=
  ["and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for",
   "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
   "with", "yield", "match", "case", "type", "self", "cls"]
/-- Names that generated code uses. -/
def reserved : List String := keywords ++ ["rt", "int", "str", "bool", "tuple", "len", "isinstance", "Literal", "annotations"]
def typeName (s : String) : String := let s := constant s; if reserved.contains s || ["True", "False", "None", "Final", "Any"].contains s then s ++ "_" else s
def safe (s : String) : String := let s := snake s; if reserved.contains s then s ++ "_" else s

def quote (s : String) : String :=
  let hex (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "".pushn '0' (8 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if 32 ≤ c.toNat && c.toNat < 127 then c.toString else "\\U" ++ hex c.toNat) ++ "\""

def inner (b : List String) : List String := if b.isEmpty then ["    pass"] else b.map fun l => if l.isEmpty then l else "    " ++ l

/-- `head(a, b)`, on one line if that is not long. -/
def call := Dyn.Layout.call "    " ",\n"

/-- The class of constructor `k` of a type that has several. -/
def classOf (d : Data) (k : String) : String := d.base ++ constant k

/-- The Python of a type. -/
partial def text (types : List (String × Data)) (t : Ty) : String :=
  match t with
  | .nat | .int | .char | .u _ => "int" | .str => "str"
  | .arr t => s!"tuple[{text types t}, ...]"
  | t@(.fn ..) => let (as, r) := t.uncurry; s!"collections.abc.Callable[[{", ".intercalate (as.map (text types))}], {text types r}]"
  | .data l => if l == "Bool" then "bool" else
    match types.lookup l with
    | none => "object"
    | some d => match d.kind, d.shape, d.ctors with
      | .list, _, [_, (_, (_, t) :: _)] => s!"rt.List[{text types t}]"
      | _, .opt, [_, (_, [(_, t)])] => s!"{text types t} | None"
      | .opt, .nul, [_, (_, [(_, t)])] => s!"rt.Some[{text types t}] | None"
      | _, .pair, [(_, fs)] => s!"tuple[{", ".intercalate (fs.map fun (_, t) => text types t)}]"
      | .map, _, _ => "rt.Map" ++ d.args
      | _, _, _ => d.base ++ d.args

/-! ## Expressions -/

/-- The tree that the proofs are about says no variable's type; that some are declared with one is all that the text needs besides, and
which calls make an object. -/
def wrText : Dyn.Tree.Wr := { Tree.wr with
  made := .new
  -- (what a number of fixed width has to be is written as one comparison)
  host := fun t f es => match Tree.wr.host t f es with
    | .call g [x, .obj c [(v, .bin o a (.un _ q))], s] => .call g [x, .obj c [(v, .bin o a (.un "within" q))], s] | x => x
  copy := fun c d ts x new => .new d.base (ts.map fun (f, _) => (new.lookup f).getD (Tree.part c d x f)) }
def howText (types : List (String × Data)) : Dyn.Tree.How := { Tree.how with declares := true, typed := some (text types) }

/-- 0 `if else`, 1 `or`, 2 `and`, 3 `not`, 4 comparisons, 5 `^`, 6 `&`, 7 `>>`, 8 `+`, 9 `*`, 10 a sign, 12 anything closed. -/
abbrev Text := String × Nat
def level : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" | "<" | "<=" | ">" | ">=" => 4 | "^" => 5 | "&" => 6 | ">>" => 7 | "+" | "-" => 8 | _ => 9

/-- An expression of the tree as text, and how tightly it binds. A form that Python.Tree doesn't write has no text that can be read,
so that a file with it is refused. -/
partial def expr (e : X) : Text :=
  let on (p : Nat) (e : X) : String := paren p (expr e)
  let args (es : List X) : List String := es.map fun e => (expr e).1
  let isType (t : String) : Bool := ["int", "bool", "tuple"].contains t
  match e with
  | .id x => (x, 12)
  | .int n _ => (toString n, 12)
  | .str s => (quote s, 12)
  | .un "-" e => (s!"-{on 12 e}", 10)
  | .isNull e => (s!"{on 5 e} is None", 4)
  | .un "!" (.isNull e) => (s!"{on 5 e} is not None", 4)
  | .isA e [t] _ => if isType t then (s!"type({(expr e).1}) is {t}", 4) else (s!"isinstance({(expr e).1}, {t})", 12)
  | .isA e ts _ => (s!"isinstance({(expr e).1}, ({", ".intercalate ts}))", 12)
  | .un "!" (.isA e [t] y) => if isType t then (s!"type({(expr e).1}) is not {t}", 4) else (s!"not {(expr (.isA e [t] y)).1}", 3)
  | .un "within" (.bin "&&" (.bin "<=" a b) (.bin "<=" _ c)) => (s!"not {on 5 a} <= {on 5 b} <= {on 5 c}", 3)
  | .un _ e => (s!"not {on 3 e}", 3)
  | .bin "||" a b =>
    -- `and` binds tighter, but not for every reader
    let side (e : X) : Text := let s := expr e; if s.2 == 2 then (s!"({s.1})", 12) else s
    (s!"{paren 1 (side a)} or {paren 2 (side b)}", 1)
  | .bin "&&" a b => (s!"{on 2 a} and {on 3 b}", 2)
  | .bin "&" a (.int n _) => match [8, 16, 32, 64].find? (2 ^ · == n + 1) with
    | some w => (s!"{on 12 a} & {Ruby.mask w}", 6)
    | none => (s!"{on 7 a} & {n}", 6)
  | .bin "^" a b => (s!"{on 7 a} ^ {on 7 b}", 5)
  | .bin o a b =>
    -- (comparisons do not chain)
    let p := level o
    (s!"{on (if p == 4 then 5 else p) a} {o} {on (p + 1) b}", p)
  | .cond q a b => (s!"{on 1 a} if {on 1 q} else {on 0 b}", 0)
  | .mem e f => (s!"{on 12 e}.{f}", 12)
  | .idx e i => (s!"{on 12 e}[{(expr i).1}]", 12)
  | .slice e i j => (s!"{on 12 e}[{(expr i).1} : {(expr j).1}]", 12)
  | .tup es => (call "" (args es), 12)
  | .obj "lambda" [(y, q)] => (s!"lambda {y}: {(expr q).1}", 0)
  | .call (.id "in") (x :: es) => (s!"{on 5 x} in ({", ".intercalate (args es)})", 4)
  | .new c es => (call c (args es), 12)
  | .call f es => (call (on 12 f) (args es), 12)
  | _ => ("?", 12)

/-! ## Statements -/

/-- What a variable is called for: one that is a part of another (PyParts.lean), its field. -/
def wanted (x : String) : String := match x.splitOn ":" with
  | [_] => snake x
  | k :: _ => match (k.splitOn ".").getLast? with | some f => if (f.toList.head?.map Char.isDigit).getD true then "part" else safe f | none => "part"
  | [] => "part"
def localsOf := Dyn.Layout.localsOf Tree.how wanted

/-- `t` is a type of ours at types of ours, which can be enumerations. -/
def ofOurs (t : String) : Bool :=
  (((t.replace "rt." "rt_").splitOn "[").drop 1).any fun s => (s.split fun c => !(c.isAlphanum || c == '_')).any fun w => (w.front).isUpper

/-- A type checker would not see that a variable with this value is to be a `t`. -/
partial def vague (t : String) : X → Bool
  | .id "None" | .tup (_ :: _) => true
  -- (of a class at one of our enumerations, pyright makes one at any strings)
  | .new c _ => !(t == c || (t.startsWith (c ++ "[") && t.endsWith "]")) || ofOurs t
  | .str _ => t != "str"
  | .cond _ a b => vague t a || vague t b
  -- (pyright takes a tuple made of one of our enumerations' values to be of any strings)
  | .call (.id "rt.array") _ => !["tuple[int, ...]", "tuple[str, ...]", "tuple[bool, ...]"].contains t
  | _ => false

/-- What a type checker is to be told of the variables' types: `"T"` in a `decl` whose first value doesn't say it, and `""` in the others. One name can
be that of variables of several types, in branches of their own (`all`), and a type checker takes the first value's for it: it is of any of them,
then. (On a line of its own: mypy doesn't look at which of them a first value is.) A name is declared once. -/
partial def annotated (all : List (String × List String)) : List S → StateM (List String) (List S)
  | [] => return []
  | s :: rest => do
    let several (x : String) : List String := let ts := (all.lookup x).getD []; if ts.length > 1 then ts else []
    let old (x : String) : StateM (List String) Bool := modifyGet fun seen => (seen.contains x, x :: seen)
    let value (x t : String) (e : X) : StateM (List String) (List S) := do
      if ← old x then return [.set x e]
      match several x with
        | [] => return [if t != "" && vague t e then .decl x t (some e) else .set x e]
        | ts => return [.decl x (" | ".intercalate ts) none, .set x e]
    let now ← match s with
      | .decl x t none => do
        if ← old x then pure [] else pure [.decl x (match several x with | [] => t | ts => " | ".intercalate ts) none]
      | .decl x t (some e) => value x t e
      | .set x e => value x "" e
      | .block b => return .block (← annotated all b) :: (← annotated all rest)
      | .loop b => return .loop (← annotated all b) :: (← annotated all rest)
      | .ifS q a b => return .ifS q (← annotated all a) (← annotated all b) :: (← annotated all rest)
      | s => pure [s]
    return now ++ (← annotated all rest)

/-- `else:` and the lines `b`; when `b` is one `if`, `elif …`. -/
def elseLines (b : List String) : List String :=
  match b with
  | h :: _ =>
    if h.startsWith "if " && b.tail.all (fun l => l.startsWith " " || l.startsWith "elif " || l == "else:") then ("el" ++ h) :: b.tail
    else "else:" :: inner b
  | [] => []

/-- The lines of some statements. -/
partial def stmts : List S → List String
  | .decl x t none :: rest => s!"{x}: {t}" :: stmts rest
  | .decl x t (some e) :: rest => lines s!"{x}: {t} = {(expr e).1}" ++ stmts rest
  | .set x e :: rest => lines s!"{x} = {(expr e).1}" ++ stmts rest
  | .ret e :: _ => lines s!"return {(expr e).1}"
  | .cont :: _ => ["continue"]
  | .block b :: rest => stmts b ++ stmts rest
  | .loop b :: rest => "while True:" :: inner (stmts b) ++ stmts rest
  | .ifS q a b :: rest => s!"if {(expr q).1}:" :: inner (stmts a) ++ elseLines (stmts b) ++ stmts rest
  | _ => []

/-! ## Modules -/

/-- What a box holds. -/
def boxOf (t : String) : String := s!"rt.Some[{t}]"

partial def pyType (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let calledAs ← TypeParams.calledAs
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"collections.abc.Callable[[{", ".intercalate (← xs.toList.mapM fun x => do pyType (← inferType x) mirrors)}], {← pyType b mirrors}]"
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "int"
  | some ``String => return "str"
  | some ``Bool => return "bool"
  | some ``List => return s!"rt.List[{← pyType args[0]! mirrors}]"
  | some ``Array => return s!"tuple[{← pyType args[0]! mirrors}, ...]"
  | some ``Option => if ← nullable args[0]! then return s!"rt.Some[{← pyType args[0]! mirrors}] | None" else return s!"{← TypeParams.content .blank (pyType · mirrors) boxOf args[0]!} | None"
  | some ``Prod => return s!"tuple[{← pyType args[0]! mirrors}, {← pyType args[1]! mirrors}]"
  | some ``Map => return s!"rt.Map[{← pyType args[0]! mirrors}, {← pyType args[1]! mirrors}]"
  | some ``Set => return s!"rt.Set[{← pyType args[0]! mirrors}]"
  | some c =>
    let args ← TypeParams.args .blank (pyType · mirrors) boxOf t
    let nm := typeName (calledAs c).getString! ++ (if mirrors.contains c then "Core" else "")
    if args.isEmpty then return nm
    return s!"{nm}[{", ".intercalate args}]"
  | none =>
    if let .fvar x := t then return ← TypeParams.name .blank x
    throwError "no Python type for{indentExpr t}"

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let calledAs ← TypeParams.calledAs
  let e ← whnfR (noId t.lean)
  let targs ← if e.isAppOf ``Map || e.isAppOf ``Set then (e.getAppArgs.toList.take (if e.isAppOf ``Map then 2 else 1)).mapM (pyType · mirrors)
    else TypeParams.args .blank (pyType · mirrors) boxOf e
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("", .list) | some ``Map => ("rt.Node", .map) | some ``Set => ("rt.Set", .set)
    | some ``Option => ("rt.Some", .opt) | some ``Prod => ("", .pair)
    | some c => (typeName (calledAs c).getString! ++ (if mirrors.contains c then "Core" else ""), .user) | none => ("?", .user)
  return { kind, shape := s, base, args := if targs.isEmpty then "" else s!"[{", ".intercalate targs}]", ctors := t.ctors }

/-- A tuple written out. -/
def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({", ".intercalate xs})"

/-- A condition that is true if `x` is not a `t`, how tightly it binds, and what a `t` is, in words. `deep`:
what is in a list or a tuple is checked too, and those fields of an object that no constructor has checked (Dyn/Inside.lean).
`un`: `x` is in a tuple's element, of which a type checker knows no more than what is asked here. -/
partial def check (types : List (String × Data)) (deep : Bool) (x : String) (t : Ty) (un : Bool := false) : Option (Text × String) := do
  let fn (t : Ty) (un : Bool) : Option (String × String) := (check (Dyn.Tree.inArray types) deep "v" t un).map fun (b, w) => (s!"lambda v: {b.1}", w)
  match t with
  | .fn .. => some ((s!"not callable({x})", 3), "a function")
  | .nat => some ((s!"type({x}) is not int or {x} < 0", 1), "an int, not negative")
  | .int => some ((s!"type({x}) is not int", 4), "an int")
  | .str => some ((s!"rt.bad_str({x})", 12), "a str without half surrogate pairs")
  | .char => some ((s!"rt.bad_char({x})", 12), "a character's number")
  | .u w => some ((s!"type({x}) is not int or not 0 <= {x} <= {Ruby.mask w}", 1), s!"an int of {w} bits, not negative")
  | .arr t =>
    if !deep then some ((s!"type({x}) is not tuple", 4), "a tuple") else
    let simple : Option String := match t with
      | .data l => (types.lookup l).bind fun (d : Data) => if d.kind == Kind.user && d.shape == Shape.struct && d.made.isEmpty then some d.base else none
      | _ => none
    if t == .nat then some ((s!"rt.bad_nats({x})", 12), "a tuple of ints, not negative")
    else if let some b := simple then some ((s!"rt.bad_types({x}, {b})", 12), s!"a tuple of {b}")
    else let (f, w) ← fn t true; some ((s!"rt.bad_array({x}, {f})", 12), s!"a tuple of: {w}")
  | .data l =>
    if l == "Bool" then some ((s!"type({x}) is not bool", 4), "a bool") else
    let d ← types.lookup l
    match d.kind, d.shape, d.ctors with
    | .list, _, [_, (_, (_, t) :: _)] =>
      if deep then let (f, w) ← fn t un; some ((s!"rt.bad_list({x}, {f})", 12), s!"a list of: {w}")
      else some ((s!"{x} is not None and type({x}) is not tuple", 2), "a list")
    | _, .opt, [_, (_, [(_, t)])] => let (b, w) ← check types deep x t un; some ((s!"{x} is not None and {paren 3 b}", 2), s!"{w}, or None")
    | .map, _, [_, (_, fs)] =>
      if !deep then some ((s!"{x} is not None and type({x}) is not {d.base}", 2), s!"{d.base}, or None") else
      let of (f : String) := (fs.lookup f).bind fun t => check (Dyn.Tree.inArray types) deep s!"v.{safe f}" t true
      let (k, wk) ← of "key"; let (v, wv) ← of "val"
      some ((s!"rt.bad_map({x}, lambda v: {" or ".intercalate ((← of "size").1.1 :: [paren 2 k, paren 2 v])}, {quote d.mark})", 12), s!"a map, each key {wk}; each value {wv}")
    | _, .nul, [_, (_, [(f, t)])] =>
      let (b, w) ← check types deep s!"{if un && !d.args.isEmpty then s!"rt.untyped({x})" else x}.{safe f}" t un
      some ((s!"{x} is not None and (type({x}) is not {d.base} or {paren 2 b})", 2), s!"{d.base}, or None; {safe f}: {w}")
    | _, .pair, [(_, fs)] =>
      let parts := fs.zipIdx.filterMap fun ((_, t), i) => check types deep s!"{x}[{i}]" t un
      some ((" or ".intercalate (s!"type({x}) is not tuple or len({x}) != {fs.length}" :: parts.map fun p => paren 2 p.1), 1),
        s!"a tuple of: {"; ".intercalate (parts.map (·.2))}")
    | _, .enum, cs => some ((s!"{x} not in {tupled (cs.map (quote ·.1))}", 4), s!"one of {", ".intercalate (cs.map (·.1))}")
    | _, shape, cs =>
      let (b, w) : Text × String := if shape == .union then ((s!"not isinstance({x}, {tupled (cs.map (classOf d ·.1))})", 3), Leanto.withArticle d.base) else ((s!"type({x}) is not {d.base}", 4), d.base)
      -- (a type checker would take it for a `Box` of who knows what, and complain of its fields)
      let y := if un && !d.args.isEmpty then s!"rt.untyped({x})" else x
      let fields (fs : List (String × Ty)) : List (String × (Text × String)) := if !deep then [] else
        (fs.filter (d.inside.contains ·.1)).filterMap fun (f, t) => (check types deep s!"{y}.{safe f}" t un).map (f, ·)
      let parts := cs.map fun (k, fs) => (k, fields fs)
      let qs := parts.flatMap fun (k, ps) => if shape != .union then ps.map (paren 2 ·.2.1) else
        if ps.isEmpty then [] else
          let all := " or ".intercalate (ps.map (paren 2 ·.2.1))
          [s!"type({y}) is {classOf d k} and {if ps.length > 1 then s!"({all})" else paren 3 ((ps.map (·.2.1)).headD ("", 0))}"]
      if qs.isEmpty then some (b, w) else
        some ((" or ".intercalate (paren 2 b :: qs), 1), s!"{w}; {"; ".intercalate ((parts.flatMap (·.2)).map fun (f, _, w) => s!"{safe f}: {w}")}")

def refuse (place x : String) (c : Text × String) : List String :=
  [s!"if {c.1.1}:", s!"    raise rt.refused({quote place}, {quote c.2}, {x})"]

/-- The Python declaration of a user's type, and the names it declares. -/
def declType (st : St) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List String × List String) := do
  let calledAs ← TypeParams.calledAs
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let params ← TypeParams.params .blank c iv
  let n := typeName (calledAs c).getString! ++ (if mirrors.contains c then "Core" else "")
  let ps := if params.isEmpty then "" else s!"[{", ".intercalate params}]"
  -- a type with parameters is written once: a field is checked if every use of the type asks the same, here and in the files that import it
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let usesSay ← Dyn.Tree.usesSay c
  let checked (k i : Nat) (f ty : String) : Option (Text × String) :=
    if usesSay k i then none else
    let cs := all.map fun t => do
      let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?
      -- a field of one of the type's parameters is what the uses say it is
      let one : Ty := match t with
        | .data l => match data.lookup l with | some { shape := .opt, ctors := [_, (_, [(_, u)])], .. } => u | _ => t
        | t => t
      -- a check that looks into a value whose type has a parameter in it is not one that a type checker can follow
      let mentions := (ty.splitToList fun c => !(c.isAlphanum || c == '_')).any params.contains
      let looks := mentions && (check data deep f t).any fun q => [f ++ "[", f ++ ".", s!"len({f})", s!"in {f})"].any fun p => (q.1.1.splitOn p).length > 1
      check data deep (if looks || params.any (fun p => ty == p || ty == p ++ " | None") && (one matches .nat | .u _ | .char) then s!"rt.untyped({f})" else f) t
    match cs with | a :: r => if r.all (· == a) then a else none | [] => none
  let body (k : Nat) (n : String) (cn : Name) : MetaM (List String) := do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do pyType (← inferType y) mirrors
      let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map safe
      distinct n fs
      let cs := (fs.zip ts).zipIdx.flatMap fun ((f, ty), i) => match checked k i s!"self.{f}" ty with | some c => refuse s!"{n}.{f}" s!"self.{f}" c | none => []
      let fields := (fs.zip ts).map fun (f, t) => s!"{f}: {t}"
      return ["@rt.record", s!"class {n}{ps}:"] ++ inner (fields ++ (if cs.isEmpty then [] else ["", "def __post_init__(self) -> None:"] ++ inner cs))
  match shapeOf ti with
  | .enum => return ([s!"type {n} = Literal[{", ".intercalate (ti.ctors.map (quote ·.1))}]"], [n])
  | .struct => return (← body 0 n iv.ctors.head!, [n])
  | _ =>
    let cs := ti.ctors.map fun (k, _) => n ++ constant k
    let ds ← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body i k cn
    return (["", ""].intercalate ds ++ ["", "", s!"type {n}{ps} = {" | ".intercalate (cs.map (· ++ ps))}"], n :: cs)

/-! ## Host-shaped boundaries (see Backend/Boundary.lean) -/

partial def pyHostType (t : Expr) (mirrors : List Name) : MetaM String := do
  let calledAs ← TypeParams.calledAs
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"collections.abc.Callable[[{", ".intercalate (← xs.toList.mapM fun x => do pyHostType (← inferType x) mirrors)}], {← pyHostType b mirrors}]"
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "int"
  | some ``String => return "str"
  | some ``Bool => return "bool"
  | some ``List => return s!"tuple[{← pyHostType args[0]! mirrors}, ...]"
  | some ``Array => return s!"tuple[{← pyHostType args[0]! mirrors}, ...]"
  | some ``Option => return s!"{← TypeParams.content .blank (pyHostType · mirrors) (fun t => t) args[0]!} | None"
  | some ``Prod => return s!"tuple[{← pyHostType args[0]! mirrors}, {← pyHostType args[1]! mirrors}]"
  | some ``Map | some ``Set => pyType t mirrors
  | some c =>
    let targs ← TypeParams.args .blank (pyHostType · mirrors) boxOf t TypeParams.hostNull
    if targs.isEmpty || (mirrors.contains c && c != ``Except) then return typeName (calledAs c).getString!
    return s!"{typeName (calledAs c).getString!}[{", ".intercalate targs}]"
  | none =>
    if let .fvar x := t then return ← TypeParams.name .blank x
    return ← pyType t mirrors

/-- The module's text, and each exported function's public name with how each parameter is passed. `look` sees each function's
text, without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (rt : String := ".") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  -- Except is not mirrored: its generic classes hold host values as well as core ones
  let plan ← plan st roots "Python" (cfgOf st) (generic := (· != ``Except))
  let allTysB := plan.tys; let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  for c in plan.bases do
    let uses := (allTysB.filterMap fun t => match t with
      | .data l => if (l.splitOn "<").headD l == c.toString then some l else none
      | _ => none).eraseDups
    if uses.length > 1 then
      throwError "{c}: exported functions use it at {uses.length} types ({", ".intercalate uses}); Python's host records are written for one"
  let types ← usedTypes st
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let (made, data, deep) ← Dyn.Tree.lookInside st data
  let ds ← types.toList.mapM fun c => do
    let (d, ns) ← declType st made (deep c) c mirrorNamesB
    if d.isEmpty then return (d, ns)
    return ((← docOf c).map (fun l => if l.isEmpty then "#" else s!"# {l}") ++ d, ns)
  let typeNames := ds.flatMap (·.2)
  -- (those of a type that the host has as its twin: none of the public functions takes or gives one)
  let coreNames := (types.toList.zip ds).flatMap fun (c, _, ns) => if mirrorNamesB.contains c then ns else []
  distinctTypes (types.toList.zip (ds.map (·.2)))
  let isRoot := isRoot st roots
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then "_" ++ snake f.name ++ "_core" else if isRoot f then safe f.name else "_" ++ snake f.name
    fns := fns ++ [(f.name, freeName (reserved ++ typeNames ++ fns.map (·.2)) base)]
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let pubPlain := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (reserved ++ typeNames ++ fns.map (·.2) ++ acc.map (·.2) ++ pubPlain.map (·.2)) (safe f.name))]) []
  let pub := pubPlain ++ pubB
  let shared := pubPlain.filter fun (f, _) => calls.contains f
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome then (f, freeName (reserved ++ fns.map (·.2)) ("_" ++ n ++ "_unchecked")) else (f, n)
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors } : Data)) :: data
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe }
  let typesT := Dyn.Tree.optional types'
  let cx : Dyn.Tree.Cx := { types := .of typesT, sigs := .of cfg.S, fns := .of fns, field := safe, variant := constant, word := fun x => x, free := fun _ x => x }
  let used := reserved ++ (fns ++ pub).map (·.2)
  let mut out : List (List String) := []
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    -- the public signature: with a host twin, the twin's (its types print under the public names)
    let sigOf (lean : Expr) (ty : Expr → MetaM String) : MetaM (List String × String) :=
      lambdaTelescope lean fun xs b => do
        return (← xs.toList.mapM fun x => do ty (← inferType x), ← ty (← inferType b))
    let sigH ← match (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw) with
      | some tf => sigOf tf.lean (pyType · mirrorNamesB)
      | none => sigOf f.lean (pyHostType · mirrorNamesB)
    let doc := match (← fnDoc st roots f).map fun l => (l.replace "\\" "\\\\").replace "\"\"\"" "\\\"\\\"\\\"" with
      | [] => []
      | [l] => [s!"\"\"\"{l}{if l.endsWith "\"" then " " else ""}\"\"\""]
      | l :: ls => s!"\"\"\"{l}" :: ls ++ ["\"\"\""]
    let text' : Except String (List (List String) × List String) := do
      let some n := fns.lookup f.name | throw f.name
      -- (the tree that the proofs are about, and what the text says of types)
      let some tree := Dyn.Tree.fn wrText (howText types') 1000 { cx with free := Dyn.Tree.naming .empty (localsOf typesT cx used fn ts) } n fn ts r | throw "leanto has no Python for a part of it"
      let locals := localsOf typesT cx used fn ts
      let all := (Dyn.Tree.scan Tree.how typesT { cx with vars := (fn.params.zip ts).map fun (x, t) => (x, x, t) } fn.body).map fun (x, t) => ((match locals.lookup x with | some (y, _) => y | none => x), text data t)
      let all := (all.map (·.1)).eraseDups.map fun x => (x, ((all.filter (·.1 == x)).map (·.2)).eraseDups)
      let body := stmts ((annotated all tree.body).run' (tree.params.map (·.1)))
      let ps := tree.params.map (·.1)
      let head (n : String) : List String := lines (call s!"def {n}" ((ps.zip ts).map fun (p, t) => s!"{p}: {text data t}") ++ s!" -> {text data r}:")
      let checks := (ps.zip ts).flatMap fun (p, t) => match check types' true p t with | some q => refuse s!"{(pub.lookup f.name).getD ""}: {p}" p q | none => []
      match shared.lookup f.name with
      | some shownAs => return ([head n ++ inner body, head shownAs ++ inner (doc ++ checks ++ lines s!"return {call n ps}")], head n ++ inner body)
      | none =>
        if wrappedB.contains f.name then
          let place (p : String) : String := s!"{(pub.lookup f.name).getD ""}: {p}"
          let pubN := (pub.lookup f.name).getD n
          -- the wrapper checks the arguments as those of the host twin (proved, over tuples), and calls it
          let some (twN, twTs) := (st.twins.lookup f.name).bind fun tw => return (← fns.lookup tw, (← st.fns.toList.find? (·.name == tw)).sig.1) | throw f.name
          let checksC := (ps.zip twTs).flatMap fun (p, t) => match check types' true p t with | some q => refuse (place p) p q | none => []
          let wrapper := [s!"def {pubN}({", ".intercalate ((ps.zip sigH.1).map fun (p, t) => s!"{p}: {t}")}) -> {sigH.2}:"] ++
            inner (doc ++ checksC ++ [s!"return {twN}({", ".intercalate ps})"])
          return ([head n ++ inner body, wrapper], head n ++ inner body)
        else return ([head n ++ inner ((if isRoot f then doc ++ checks else []) ++ body)], head n ++ inner body)
    match text' with
    | .ok (t, core) =>
      look world f.name fn ("\n".intercalate core)
      out := out ++ t
    | .error e => throwError "{f.name}: {e}"
  let sep (ls : List (List String)) : List String := ["", ""].intercalate ls
  let lits := out.flatten ++ ds.flatMap (·.1)
  let names := lines (call "__all__ = " (((typeNames.filter (!coreNames.contains ·)) ++ pub.map (·.2)).map quote))
  let names := names.map fun l => ((l.replace "__all__ = (" "__all__ = [")).replace "\")" "\"]"
  let names := if names.length > 1 then names.dropLast ++ ["]"] else names
  let imports := ["from __future__ import annotations", ""] ++ (if lits.any fun l => (l.splitOn "collections.abc.").length > 1 then ["import collections.abc", ""] else []) ++ (if lits.any fun l => (l.splitOn "Literal[").length > 1 then ["from typing import Literal", ""] else []) ++ [s!"from {rt} import rt", ""]
  return ("\n".intercalate (["# Generated by leanto. Do not edit.", "# The checks of what other code passes in do not trust its types.",
    "# pyright: reportUnnecessaryIsInstance=false, reportUnnecessaryComparison=false, reportUnknownArgumentType=false, reportUnknownMemberType=false, reportUnknownVariableType=false",
    "# This is the text that was proved, which a linter's changes would not be.", "# ruff: noqa"] ++ imports ++ names ++ ["", ""] ++
    sep ((ds.map (·.1)).filter (!·.isEmpty) ++ out) ++ [""]), pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

open Elab Command in
/-- `#small_py "file.py" f g`: prove `f`, `g` and what they call, Lean to Python, and write the Python. -/
elab "#small_py " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `pyModule
  let (st, all) ← HostTwin.translateWith base roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots
  proveAll base st false
  let thms ← proveLang ``pyLang ``pyOK `python (cfgOf st) base st all
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Python, {st.fns.size} functions: {thms}"

end Leanto.Backend.Python
