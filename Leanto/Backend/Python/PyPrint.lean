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
open Leanto.Backend.Ruby (snake constant called distinct)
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
def howText (types : List (String × Data)) : Dyn.Tree.How := { Tree.how with typed := some (text types) }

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

/-- A type checker would not see that a variable with this value is to be a `t`. -/
partial def vague (t : String) : X → Bool
  | .id "None" | .tup (_ :: _) => true
  | .new c _ => !(t == c || (t.startsWith (c ++ "[") && t.endsWith "]"))
  | .str _ => t != "str"
  | .cond _ a b => vague t a || vague t b
  | _ => false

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
  | .decl x t (some e) :: rest => lines (if vague t e then s!"{x}: {t} = {(expr e).1}" else s!"{x} = {(expr e).1}") ++ stmts rest
  | .set x e :: rest => lines s!"{x} = {(expr e).1}" ++ stmts rest
  | .ret e :: _ => lines s!"return {(expr e).1}"
  | .cont :: _ => ["continue"]
  | .block b :: rest => stmts b ++ stmts rest
  | .loop b :: rest => "while True:" :: inner (stmts b) ++ stmts rest
  | .ifS q a b :: rest => s!"if {(expr q).1}:" :: inner (stmts a) ++ elseLines (stmts b) ++ stmts rest
  | _ => []

/-! ## Modules -/

partial def pyType (t : Expr) (mirrors : List Name := []) : MetaM String := do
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
  | some ``Option => if ← nullable args[0]! then return s!"rt.Some[{← pyType args[0]! mirrors}] | None" else return s!"{← pyType args[0]! mirrors} | None"
  | some ``Prod => return s!"tuple[{← pyType args[0]! mirrors}, {← pyType args[1]! mirrors}]"
  | some ``Map => return s!"rt.Map[{← pyType args[0]! mirrors}, {← pyType args[1]! mirrors}]"
  | some ``Set => return s!"rt.Set[{← pyType args[0]! mirrors}]"
  | some c =>
    let args ← typeArgs t
    let nm := typeName c.getString! ++ (if mirrors.contains c then "Core" else "")
    if args.isEmpty then return nm
    return s!"{nm}[{", ".intercalate (← args.mapM fun a => pyType a mirrors)}]"
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    throwError "no Python type for{indentExpr t}"

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let args ← typeArgs e
  let args ← if e.isAppOf ``Map || e.isAppOf ``Set then pure e.getAppArgs.toList else pure args
  let targs ← if e.isAppOf ``Map then args.take 2 |>.mapM fun a => pyType a mirrors else if e.isAppOf ``Set then args.take 1 |>.mapM fun a => pyType a mirrors else args.mapM fun a => pyType a mirrors
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("", .list) | some ``Map => ("rt.Node", .map) | some ``Set => ("rt.Set", .set)
    | some ``Option => ("rt.Some", .opt) | some ``Prod => ("", .pair)
    | some c => (typeName c.getString! ++ (if mirrors.contains c then "Core" else ""), .user) | none => ("?", .user)
  return { kind, shape := s, base, args := if targs.isEmpty then "" else s!"[{", ".intercalate targs}]", ctors := t.ctors }

/-- A tuple written out. -/
def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({", ".intercalate xs})"

/-- A condition that is true if `x` is not a `t`, how tightly it binds, and what a `t` is, in words. `deep`:
what is in a list or a tuple is checked too, and those fields of an object that no constructor has checked (Dyn/Inside.lean). -/
partial def check (types : List (String × Data)) (deep : Bool) (x : String) (t : Ty) : Option (Text × String) := do
  let fn (t : Ty) : Option (String × String) := (check types deep "v" t).map fun (b, w) => (s!"lambda v: {b.1}", w)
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
      | .data l => (types.lookup l).bind fun (d : Data) => if d.kind == Kind.user && d.shape == Shape.struct && d.inside.isEmpty then some d.base else none
      | _ => none
    if t == .nat then some ((s!"rt.bad_nats({x})", 12), "a tuple of ints, not negative")
    else if let some b := simple then some ((s!"rt.bad_types({x}, {b})", 12), s!"a tuple of {b}")
    else let (f, w) ← fn t; some ((s!"rt.bad_array({x}, {f})", 12), s!"a tuple of: {w}")
  | .data l =>
    if l == "Bool" then some ((s!"type({x}) is not bool", 4), "a bool") else
    let d ← types.lookup l
    match d.kind, d.shape, d.ctors with
    | .list, _, [_, (_, (_, t) :: _)] =>
      if deep then let (f, w) ← fn t; some ((s!"rt.bad_list({x}, {f})", 12), s!"a list of: {w}")
      else some ((s!"{x} is not None and type({x}) is not tuple", 2), "a list")
    | _, .opt, [_, (_, [(_, t)])] => let (b, w) ← check types deep x t; some ((s!"{x} is not None and {paren 3 b}", 2), s!"{w}, or None")
    | _, .nul, _ => some ((s!"{x} is not None and type({x}) is not {d.base}", 2), s!"{d.base}, or None")
    | _, .pair, [(_, fs)] =>
      let parts := fs.zipIdx.filterMap fun ((_, t), i) => check types deep s!"{x}[{i}]" t
      some ((" or ".intercalate (s!"type({x}) is not tuple or len({x}) != {fs.length}" :: parts.map fun p => paren 2 p.1), 1),
        s!"a tuple of: {"; ".intercalate (parts.map (·.2))}")
    | _, .enum, cs => some ((s!"{x} not in {tupled (cs.map (quote ·.1))}", 4), s!"one of {", ".intercalate (cs.map (·.1))}")
    | _, shape, cs =>
      let (b, w) : Text × String := if shape == .union then ((s!"not isinstance({x}, {tupled (cs.map (classOf d ·.1))})", 3), Leanto.withArticle d.base) else ((s!"type({x}) is not {d.base}", 4), d.base)
      let fields (fs : List (String × Ty)) : List (String × (Text × String)) := if !deep then [] else
        (fs.filter (d.inside.contains ·.1)).filterMap fun (f, t) => (check types deep s!"{x}.{safe f}" t).map (f, ·)
      let parts := cs.map fun (k, fs) => (k, fields fs)
      let qs := parts.flatMap fun (k, ps) => if shape != .union then ps.map (paren 2 ·.2.1) else
        if ps.isEmpty then [] else
          let all := " or ".intercalate (ps.map (paren 2 ·.2.1))
          [s!"type({x}) is {classOf d k} and {if ps.length > 1 then s!"({all})" else paren 3 ((ps.map (·.2.1)).headD ("", 0))}"]
      if qs.isEmpty then some (b, w) else
        some ((" or ".intercalate (paren 2 b :: qs), 1), s!"{w}; {"; ".intercalate ((parts.flatMap (·.2)).map fun (f, _, w) => s!"{safe f}: {w}")}")

def refuse (place x : String) (c : Text × String) : List String :=
  [s!"if {c.1.1}:", s!"    raise rt.refused({quote place}, {quote c.2}, {x})"]

/-- The Python declaration of a user's type, and the names it declares. -/
def declType (st : St) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List String × List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return TypeScript.tyVar (← x.fvarId!.getUserName)
  let n := typeName c.getString! ++ (if mirrors.contains c then "Core" else "")
  let ps := if params.isEmpty then "" else s!"[{", ".intercalate params}]"
  -- a type with parameters is written once: a field is checked if every use of the type asks the same
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let checked (k i : Nat) (f ty : String) : Option (Text × String) :=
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
  match TypeScript.shapeOf ti with
  | .enum => return ([s!"type {n} = Literal[{", ".intercalate (ti.ctors.map (quote ·.1))}]"], [n])
  | .struct => return (← body 0 n iv.ctors.head!, [n])
  | _ =>
    let cs := ti.ctors.map fun (k, _) => n ++ constant k
    let ds ← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body i k cn
    return (["", ""].intercalate ds ++ ["", "", s!"type {n}{ps} = {" | ".intercalate (cs.map (· ++ ps))}"], n :: cs)


/-! ## Host-shaped boundaries (see TSPrint's boundary section) -/

partial def pyHostType (t : Expr) (mirrors : List Name) : MetaM String := do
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
  | some ``Option => return s!"{← pyHostType args[0]! mirrors} | None"
  | some ``Prod => return s!"tuple[{← pyHostType args[0]! mirrors}, {← pyHostType args[1]! mirrors}]"
  | some ``Map | some ``Set => pyType t mirrors
  | some c =>
    let targs ← typeArgs t
    if targs.isEmpty || (mirrors.contains c && c != ``Except) then return typeName c.getString!
    return s!"{typeName c.getString!}[{", ".intercalate (← targs.mapM fun a => pyHostType a mirrors)}]"
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    return ← pyType t mirrors

def shortPyB (l : String) : String := typeName (TypeScript.headOfB l)

partial def coreTyStrPy (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .fn .. => let (as, r) := t.uncurry; s!"collections.abc.Callable[[{", ".intercalate (as.map (coreTyStrPy st all mirrors))}], {coreTyStrPy st all mirrors r}]"
  | .nat | .int | .u _ | .char => "int"
  | .str => "str"
  | .arr α => s!"tuple[{coreTyStrPy st all mirrors α}, ...]"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"rt.List[{coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}]"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"rt.Some[{coreTyStrPy st all mirrors α}] | None" else s!"{coreTyStrPy st all mirrors α} | None"
    else if TypeScript.headOfB l == "Pair" then
      s!"tuple[{coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Map" then
      s!"rt.Map[{coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Set" then s!"rt.Set[{coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}]"
    else if TypeScript.headOfB l == "Except" then
      s!"Except[{coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrPy st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Bool" then "bool"
    else
      let nm := shortPyB l ++ (if mirrors.contains l || mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      match TypeScript.labelArgsB l with
      | [] => nm
      | args => s!"{nm}[{", ".intercalate (args.map fun k => ((all.find? (·.key == k)).map (coreTyStrPy st all mirrors)).getD "Any")}]"

partial def hostTyStrPy (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .arr α => s!"tuple[{hostTyStrPy st all mirrors α}, ...]"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"tuple[{hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, ...]"
    else if TypeScript.headOfB l == "Option" then s!"{hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)} | None"
    else if TypeScript.headOfB l == "Pair" then
      s!"tuple[{hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Map" || TypeScript.headOfB l == "Set" then coreTyStrPy st all mirrors t
    else if TypeScript.headOfB l == "Except" then
      s!"Except[{hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrPy st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else
      match TypeScript.labelArgsB l with
      | [] => if mirrors.contains l then shortPyB l else coreTyStrPy st all mirrors t
      -- a generic type's host record is written for its one use (`moduleText` refuses two)
      | _ :: _ => if mirrors.contains ((l.splitOn "<").headD l) then shortPyB l else
        s!"{shortPyB l}[{", ".intercalate ((TypeScript.labelArgsB l).zipIdx.map fun (_, i) => hostTyStrPy st all mirrors (TypeScript.elemTyB st all l i))}]"
  | _ => coreTyStrPy st all mirrors t

partial def toCoreEPy (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"tuple({toCoreEPy st all mirrors α "a"} for a in {v})" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"rt.list_of_map({v}, lambda a: {toCoreEPy st all mirrors α "a"})" else s!"rt.list_of({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"(None if {v} is None else rt.Some({toCoreEPy st all mirrors α v}))"
      else s!"(None if {v} is None else {toCoreEPy st all mirrors α v})"
    else if TypeScript.headOfB l == "Pair" then
      s!"({toCoreEPy st all mirrors (TypeScript.elemTyB st all l 0) (v ++ "[0]")}, {toCoreEPy st all mirrors (TypeScript.elemTyB st all l 1) (v ++ "[1]")})"
    else if TypeScript.headOfB l == "Except" then
      s!"({v} if type({v}) is not ExceptOk else ExceptOk({toCoreEPy st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".a")}))"
    else if mirrors.contains l then s!"__{shortPyB l}FromHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toCore{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostEPy (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"tuple({toHostEPy st all mirrors α "a"} for a in {v})" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"rt.tuple_of_list_map({v}, lambda a: {toHostEPy st all mirrors α "a"})" else s!"rt.array({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"(None if {v} is None else {toHostEPy st all mirrors α (v ++ ".val")})"
      else s!"(None if {v} is None else {toHostEPy st all mirrors α v})"
    else if TypeScript.headOfB l == "Pair" then
      s!"({toHostEPy st all mirrors (TypeScript.elemTyB st all l 0) (v ++ "[0]")}, {toHostEPy st all mirrors (TypeScript.elemTyB st all l 1) (v ++ "[1]")})"
    else if TypeScript.headOfB l == "Except" then
      s!"({v} if type({v}) is not ExceptOk else ExceptOk({toHostEPy st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".a")}))"
    else if mirrors.contains l then s!"__{shortPyB l}ToHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toHost{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOnePy (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List String :=
  let k := TypeScript.convKeyB t
  match t with
  | .data l =>
    if TypeScript.headOfB l == "Except" then
      let eCore := "Except" ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
        "    if isinstance(v, ExceptOk):",
        s!"        return {eCore}Ok({toCoreEPy st all mirrors (TypeScript.elemTyB st all l 1) "v.a"})",
        s!"    return {eCore}Error(v.a)", "",
        s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
        s!"    if isinstance(v, {eCore}Ok):",
        s!"        return ExceptOk({toHostEPy st all mirrors (TypeScript.elemTyB st all l 1) "v.a"})",
        "    return ExceptError(v.a)", ""]
    else
      match TypeScript.tyInfoOfB st l with
      | some ti =>
        if !(mirrors.contains l) && (TypeScript.shapeOf ti matches .struct | .union) then
          match TypeScript.shapeOf ti with
          | .struct =>
            let fs := ti.ctors.head!.2
            let coreNm := shortPyB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toCoreEPy st all mirrors ft (s!"v.{safe f}")}")
            let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toHostEPy st all mirrors ft (s!"v.{safe f}")}")
            [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
              s!"    return {coreNm}({fh})", "",
              s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
              s!"    return {shortPyB l}({fc})", ""]
          | .union =>
            let coreNm := shortPyB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ti.ctors.flatMap fun (cn, fs) =>
              [s!"    if isinstance(v, {shortPyB l}{constant cn}):",
                s!"        return {coreNm}{constant cn}({", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toCoreEPy st all mirrors ft (s!"v.{safe f}")}")})"]
            let fc := ti.ctors.flatMap fun (cn, fs) =>
              [s!"    if isinstance(v, {coreNm}{constant cn}):",
                s!"        return {shortPyB l}{constant cn}({", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toHostEPy st all mirrors ft (s!"v.{safe f}")}")})"]
            [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:"] ++ fh ++
              ["    raise AssertionError(\"tag\")", "",
               s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:"] ++ fc ++
              ["    raise AssertionError(\"tag\")", ""]
          | _ =>
            [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
              s!"    return {toCoreEPy st all mirrors t "v"}", "",
              s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
              s!"    return {toHostEPy st all mirrors t "v"}", ""]
        else
          [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
            s!"    return {toCoreEPy st all mirrors t "v"}", "",
            s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
            s!"    return {toHostEPy st all mirrors t "v"}", ""]
      | none =>
        [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
          s!"    return {toCoreEPy st all mirrors t "v"}", "",
          s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
          s!"    return {toHostEPy st all mirrors t "v"}", ""]
  | _ =>
      [s!"def __toCore{k}(v: {hostTyStrPy st all mirrors t}) -> {coreTyStrPy st all mirrors t}:",
        s!"    return {toCoreEPy st all mirrors t "v"}", "",
        s!"def __toHost{k}(v: {coreTyStrPy st all mirrors t}) -> {hostTyStrPy st all mirrors t}:",
        s!"    return {toHostEPy st all mirrors t "v"}", ""]

def convDeclsPy (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List String :=
  let needs := (TypeScript.walkTysB st boundary).filter fun t =>
    TypeScript.needsConvB st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let k := TypeScript.convKeyB t
    if seen.contains k then (seen, out)
    else (k :: seen, out ++ convOnePy st all mirrors t)) ([], [])).2

def mirrorConvDeclPy (st : St) (all : List Ty) (mirrors : List String) (l : String) : List String :=
  match TypeScript.tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortPyB l
    match TypeScript.shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toCoreEPy st all mirrors ft (s!"v.{safe f}")}")
      let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toHostEPy st all mirrors ft (s!"v.{safe f}")}")
      [s!"def __{nm}FromHost(v: {nm}) -> {nm}Core:",
        s!"    return {nm}Core({fh})", "",
        s!"def __{nm}ToHost(v: {nm}Core) -> {nm}:",
        s!"    return {nm}({fc})", ""]
    | .union =>
      let fh := ti.ctors.flatMap fun (cn, fs) =>
        [s!"    if isinstance(v, {nm}{constant cn}):",
          s!"        return {nm}Core{constant cn}({", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toCoreEPy st all mirrors ft (s!"v.{safe f}")}")})"]
      let fc := ti.ctors.flatMap fun (cn, fs) =>
        [s!"    if isinstance(v, {nm}Core{constant cn}):",
          s!"        return {nm}{constant cn}({", ".intercalate (fs.map fun (f, ft) => s!"{safe f}={toHostEPy st all mirrors ft (s!"v.{safe f}")}")})"]
      [s!"def __{nm}FromHost(v: {nm}) -> {nm}Core:"] ++ fh ++
        ["    raise AssertionError(\"tag\")", "",
         s!"def __{nm}ToHost(v: {nm}Core) -> {nm}:"] ++ fc ++
        ["    raise AssertionError(\"tag\")", ""]
    | _ => []

def mirrorConvDeclsPy (st : St) (all : List Ty) (mirrors : List String) : List String :=
  mirrors.flatMap (mirrorConvDeclPy st all mirrors)

def mirrorDeclPy (st : St) (all : List Ty) (mirrors : List String) (ti : TyInfo) : List String :=
  let nm := shortPyB ti.label
  match TypeScript.shapeOf ti with
  | .struct =>
    ["@rt.record", s!"class {nm}:"] ++ inner ((ti.ctors.head!.2).map fun (f, ft) => s!"{safe f}: {hostTyStrPy st all mirrors ft}")
  | .union =>
    let cs := ti.ctors.map fun (cn, _) => nm ++ constant cn
    (ti.ctors.flatMap fun (cn, fs) => ["@rt.record", s!"class {nm}{constant cn}:"] ++ inner (fs.map fun (f, ft) => s!"{safe f}: {hostTyStrPy st all mirrors ft}")) ++
      ["", "", s!"type {nm} = {" | ".intercalate cs}"]
  | _ => []

/-- The module's text, and each exported function's public name with how each parameter is passed. `look` sees each function's
text, without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (rt : String := ".") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  -- Except is not mirrored: its generic classes hold host values as well as core ones
  let plan ← plan st roots "Python" (TypeScript.cfgOf st) (generic := (· != ``Except))
  let allTysB := plan.tys; let mirrorsB := plan.mirrors; let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  for c in plan.bases do
    let uses := (allTysB.filterMap fun t => match t with
      | .data l => if (l.splitOn "<").headD l == c.toString then some l else none
      | _ => none).eraseDups
    if uses.length > 1 then
      throwError "{c}: exported functions use it at {uses.length} types ({", ".intercalate uses}); Python's host records are written for one"
  let types ← usedTypes st
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let (data, deep) ← Dyn.Tree.lookInside st data
  let ds ← types.toList.mapM fun c => do
    let (d, ns) ← declType st data (deep c) c mirrorNamesB
    if d.isEmpty then return (d, ns)
    let md := if mirrorNamesB.contains c && !st.twinTypes.contains c then
      ((st.types.find? (·.lean.isAppOf c)).map fun ti => (mirrorDeclPy st allTysB mirrorsB ti, [shortPyB ti.label])).getD ([], [])
      else ([], [])
    return ((← TypeScript.docOf c).map (fun l => if l.isEmpty then "#" else s!"# {l}") ++ d ++
      (md.1.map (fun l => if l.isEmpty then "" else l)), ns ++ md.2)
  let typeNames := ds.flatMap (·.2)
  distinct "types" typeNames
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
  let convLinesB := convDeclsPy st allTysB mirrorsB (TypeScript.untwinnedSigTys st isRoot) ++ mirrorConvDeclsPy st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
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
    let doc := match (← TypeScript.fnDoc st roots f).map fun l => (l.replace "\\" "\\\\").replace "\"\"\"" "\\\"\\\"\\\"" with
      | [] => []
      | [l] => [s!"\"\"\"{l}{if l.endsWith "\"" then " " else ""}\"\"\""]
      | l :: ls => s!"\"\"\"{l}" :: ls ++ ["\"\"\""]
    let text' : Except String (List (List String) × List String) := do
      let some n := fns.lookup f.name | throw f.name
      -- (the tree that the proofs are about, and what the text says of types)
      let some tree := Dyn.Tree.fn wrText (howText types') 1000 { cx with vars := localsOf typesT cx used fn ts } n fn ts r | throw "leanto has no Python for a part of it"
      let body := stmts tree.body
      let ps := tree.params.map (·.1)
      let head (n : String) : List String := lines (call s!"def {n}" ((ps.zip ts).map fun (p, t) => s!"{p}: {text data t}") ++ s!" -> {text data r}:")
      let checks := (ps.zip ts).flatMap fun (p, t) => match check types' true p t with | some q => refuse s!"{(pub.lookup f.name).getD ""}: {p}" p q | none => []
      match shared.lookup f.name with
      | some shownAs => return ([head n ++ inner body, head shownAs ++ inner (doc ++ checks ++ lines s!"return {call n ps}")], head n ++ inner body)
      | none =>
        if wrappedB.contains f.name then
          let toCoreName (ty : Ty) : String := match ty with
            | .data l => if mirrorsB.contains l then s!"__{shortPyB l}FromHost" else s!"__toCore{TypeScript.convKeyB ty}"
            | _ => s!"__toCore{TypeScript.convKeyB ty}"
          let toHostName (ty : Ty) : String := match ty with
            | .data l => if mirrorsB.contains l then s!"__{shortPyB l}ToHost" else s!"__toHost{TypeScript.convKeyB ty}"
            | _ => s!"__toHost{TypeScript.convKeyB ty}"
          -- the host's arguments converted (or refused where they have another form), then
          -- checked like any other function's; the core's names for them, which the checks use
          let place (p : String) : String := s!"{(pub.lookup f.name).getD ""}: {p}"
          let conv := (ps.zip f.sig.1).filterMap fun (p, ty) =>
            if TypeScript.needsConvB st allTysB mirrorsB ty then
              some s!"{p}_ = rt.from_host({quote (place p)}, {p}, lambda: {toCoreName ty}({p}))" else none
          let cps := (ps.zip f.sig.1).map fun (p, ty) => if TypeScript.needsConvB st allTysB mirrorsB ty then p ++ "_" else p
          let checksC := (cps.zip (ps.zip ts)).flatMap fun (cp, p, t) => match check types' true cp t with
            | some q => refuse (place p) cp q | none => []
          let call := s!"{n}({", ".intercalate cps})"
          let ret := if TypeScript.needsConvB st allTysB mirrorsB f.sig.2 then s!"{toHostName f.sig.2}({call})" else call
          let pubN := (pub.lookup f.name).getD n
          -- with a host twin (proved, over tuples), the wrapper checks the arguments as the
          -- twin's and calls it
          let twin := (st.twins.lookup f.name).bind fun tw =>
            match fns.lookup tw, st.fns.toList.find? (·.name == tw) with
            | some twN, some twF => some (twN, twF.sig.1)
            | _, _ => none
          let (conv, checksC, ret) := match twin with
            | some (twN, twTs) =>
              ([], (ps.zip twTs).flatMap fun (p, t) => match check types' true p t with
                | some q => refuse (place p) p q | none => [], s!"{twN}({", ".intercalate ps})")
            | none => (conv, checksC, ret)
          let wrapper := [s!"def {pubN}({", ".intercalate ((ps.zip sigH.1).map fun (p, t) => s!"{p}: {t}")}) -> {sigH.2}:"] ++
            inner (doc ++ conv ++ checksC ++ [s!"return {ret}"])
          return ([head n ++ inner body, wrapper], head n ++ inner body)
        else return ([head n ++ inner ((if isRoot f then doc ++ checks else []) ++ body)], head n ++ inner body)
    match text' with
    | .ok (t, core) =>
      look world f.name fn ("\n".intercalate core)
      out := out ++ t
    | .error e => throwError "{f.name}: {e}"
  -- the converters something calls (pyright reports the others): each is a `def` and its body
  let convFns : List (String × List String) := convLinesB.foldl (fun acc l =>
    if l.startsWith "def " then acc ++ [((((l.drop 4).toString.splitOn "(").headD ""), [l])]
    else match acc.getLast? with
      | some (n, ls) => acc.dropLast ++ [(n, ls ++ [l])]
      | none => acc) []
  let mentions (text n : String) : Bool := (text.splitOn (n ++ "(")).length > 1
  let corpus := "\n".intercalate out.flatten
  let used := (List.range (convFns.length + 1)).foldl (fun used _ =>
    let kept := "\n".intercalate ((convFns.filter (used.contains ·.1)).flatMap (·.2))
    used ++ (convFns.map (·.1)).filter fun n => !used.contains n && mentions kept n)
    ((convFns.map (·.1)).filter (mentions corpus))
  let convKept := (convFns.filter (used.contains ·.1)).flatMap (·.2)
  out := (if convKept.isEmpty then [] else [convKept]) ++ out
  let sep (ls : List (List String)) : List String := ["", ""].intercalate ls
  let lits := out.flatten ++ ds.flatMap (·.1)
  let names := lines (call "__all__ = " ((typeNames ++ pub.map (·.2)).map quote))
  let names := names.map fun l => ((l.replace "__all__ = (" "__all__ = [")).replace "\")" "\"]"
  let names := if names.length > 1 then names.dropLast ++ ["]"] else names
  let imports := ["from __future__ import annotations", ""] ++ (if lits.any fun l => (l.splitOn "collections.abc.").length > 1 then ["import collections.abc", ""] else []) ++ (if lits.any fun l => (l.splitOn "Literal[").length > 1 then ["from typing import Literal", ""] else []) ++ [s!"from {rt} import rt", ""]
  return ("\n".intercalate (["# Generated by leanto. Do not edit.", "# The checks of what other code passes in do not trust its types.",
    "# pyright: reportUnnecessaryIsInstance=false, reportUnnecessaryComparison=false, reportUnknownArgumentType=false"] ++ imports ++ names ++ ["", ""] ++
    sep ((ds.map (·.1)).filter (!·.isEmpty) ++ out) ++ [""]), pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

open Elab Command in
/-- `#small_py "file.py" f g`: prove `f`, `g` and what they call, Lean to Python, and write the Python. -/
elab "#small_py " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← translateAll roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots
  let base := roots.head! ++ `pyModule
  proveAll base st false
  let thms ← TypeScript.proveLang ``pyLang ``pyOK `python (TypeScript.cfgOf st) base st roots
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Python, {st.fns.size} functions: {thms}"

end Leanto.Backend.Python
