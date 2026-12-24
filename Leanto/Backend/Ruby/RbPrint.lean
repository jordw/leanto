import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Ruby.RbTree
import Leanto.Backend.Dyn.Inside
import Leanto.ContractText
/-!
# The proved tree as Ruby text, and modules

A function's text is written from the tree that the proofs are about (RbTree.lean), which decides everything but the layout: how a
long line is broken, `unless`, `elsif`, and guards on one line. That the text reads as that tree, gen checks of every file
(RbText.lean). In it:

* `null` is `nil`; an object of fields is an instance of a class with a reader for each field;
* an object with a `tag` (`Shape.union`) is an instance of its constructor's class, and a test of the
  tag is a test of the class; a constructor's name (`Shape.enum`) is a symbol;
* what other code passes in is checked: an object's fields when it is made, and a public method's
  arguments; a value that holds one of Lean's passes as it is;
* `{ ...e, f: v }` is `e.with(f: v)`, a method that each such class has.

A Ruby method has one scope, so no two of its variables have one name.
-/
namespace Leanto.Backend.Ruby
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind P tyOf try? freeName cap uncap camel labelOf arrOf paren)
open Check.Read (X S)

/-! ## Names -/

/-- `aBc` as `a_bc`. -/
def snake (s : String) : String :=
  let cs := s.toList
  let go := cs.foldl (init := (([] : List Char), false)) fun (out, low) c =>
    if c.isUpper then (c.toLower :: (if low then '_' :: out else out), false) else (c :: out, c.isLower || c.isDigit)
  let parts := ((String.ofList go.1.reverse).splitOn "_").filter (· ≠ "")
  let s := "_".intercalate parts
  if s.isEmpty then "x" else if s.front.isDigit then "x" ++ s else s
def constant (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s

/-- A type's name: `Rt` is the runtime's. -/
def reservedTypeNames : List String :=
  ["Array", "Class", "Comparable", "Date", "Encoding", "Enumerable", "FalseClass", "Float", "Hash", "Integer",
   "MatchData", "Module", "NilClass", "Numeric", "Object", "Range", "Regexp", "String", "Struct", "Symbol", "Time", "TrueClass"]
/-- A type's name: `Rt` is the runtime's, and a built-in class name gets
`_` (`Date` would shadow Ruby's own inside the module). -/
def typeName (s : String) : String := let s := constant s; if s == "Rt" || reservedTypeNames.contains s then s ++ "_" else s

def keywords : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "defined", "do", "else", "elsif", "end", "ensure", "false", "for",
   "if", "in", "module", "next", "nil", "not", "or", "redo", "rescue", "retry", "return", "self", "super", "then", "true",
   "undef", "unless", "until", "when", "while", "yield", "it"]
/-- Methods that every object has, and needs. -/
def reserved : List String := keywords ++
  ["allocate", "binding", "clone", "deconstruct_keys", "display", "dup", "extend", "freeze", "hash", "initialize", "inspect",
   "instance_eval", "instance_exec", "itself", "lambda", "loop", "method", "method_missing", "methods", "name", "new", "object_id", "private",
   "proc", "public", "public_send", "raise", "require", "require_relative", "respond_to_missing", "send", "singleton_class", "tap", "to_a",
   "to_h", "to_s", "with"]
def fieldName (s : String) : String := let s := snake s; if reserved.contains s then s ++ "_" else s

def quote (s : String) : String :=
  let plain := !(["#{", "#$", "#@"].any fun p => (s.splitOn p).length > 1)
  "\"" ++ String.join (s.toList.map fun c => if c == '#' && plain then "#" else
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '#' then "\\#" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if 32 ≤ c.toNat && c.toNat < 127 then c.toString else "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}") ++ "\""

/-! ## Expressions -/

def mask (w : Nat) : String := match w with
  | 8 => "0xff" | 16 => "0xffff" | 32 => "0xffff_ffff" | _ => "0xffff_ffff_ffff_ffff"

/-- `head(a, b)`, on one line if that is not long. -/
def call (head : String) (args : List String) : String :=
  let one := s!"{head}({", ".intercalate args})"
  if args.isEmpty then head
  else if one.length ≤ 110 && !one.contains '\n' then one
  else head ++ "(\n" ++ ",\n".intercalate (args.map fun a => "  " ++ a.replace "\n" "\n  ") ++ "\n)"

/-- The type of what is held where a `t` is: an option that is `nil` or the value itself holds the value. -/
partial def held (c : Go.Ctx) (t : Ty) : Ty :=
  match t with
  | .data l => match c.types.lookup l with
    | some { shape := .opt, ctors := [_, (_, [(_, t)])], .. } => held c t
    | _ => t
  | t => t

/-- A type that has nothing, so that what needs to know the type fails. -/
def unknown : Ty := .data "?"

/-- The type of `e`, if it is known. -/
partial def typeOf (c : Go.Ctx) (e : JE) : P Ty := do
  let t ← match e with
    | .cond q a b => do
      let t ← typeOf (c.learn true q) a
      if t == unknown then typeOf (c.learn false q) b else pure t
    | .spread e _ _ => typeOf c e
    | .str _ | .obj .. | .arr _ | .null => pure unknown
    | .mem e f => do
      let .data l ← typeOf c e | pure unknown
      let some d := c.types.lookup l | pure unknown
      let ts : List (String × Ty) := d.ctors.filterMap fun (k, fs) => (fs.lookup f).map (k, ·)
      let ts : List (String × Ty) := match c.known d e with | some k => ts.filter (·.1 == k.ctor) | none => ts
      match ts with
      | (_, t) :: r => pure (if r.all (·.2 == t) then t else unknown)
      | [] => pure unknown
    | .idx e i => do
      let .data l ← typeOf c e | pure unknown
      match (c.types.lookup l).map (·.ctors) with
      | some [(_, fs)] => pure ((fs[i]?.map (·.2)).getD unknown)
      | _ => pure unknown
    | .prim .arrGet (a :: _) => do match ← typeOf c a with | .arr t => pure t | _ => pure unknown
    | .prim .arrSet (a :: _) | .prim .arrPush (a :: _) | .prim .arrAppend (a :: _) | .prim .arrSlice (a :: _) | .prim .listRevAppend (a :: _) => typeOf c a
    | .prim .arrOfList (a :: _) => do
      let .data l ← typeOf c a | pure unknown
      pure (.arr (← c.elem l))
    | .prim .arrToList (a :: _) => do match ← typeOf c a with | .arr t => Go.listL c t | _ => pure unknown
    | e => pure ((← try? c e).getD unknown)
  return held c t

/-- The class of constructor `k` of a type that has several. -/
def classOf (d : Data) (k : String) : String := s!"{d.base}::{constant k}"

/-- How tightly an operator binds: 0 `?:`, 1 `||`, 2 `&&`, 3 `==`, 4 `<`, 5 `^`, 6 `&`, 7 `>>`, 8 `+`, 9 `*`, 10 a sign, 11 `!`,
12 anything closed. -/
def level : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3 | "<" | "<=" | ">" | ">=" => 4 | "^" => 5 | "&" => 6 | ">>" => 7 | "+" | "-" => 8 | _ => 9

/-- An expression of the tree as text, and how tightly it binds. A form that Ruby.Tree doesn't write has no text that can be read,
so that a file with it is refused. -/
partial def expr : X → String × Nat
  | .id x | .cls x => (x, 12)
  | .int n _ => (toString n, 12)
  | .str s => (quote s, 12)
  | .sym s => (":" ++ s, 12)
  | .un "-" e => (s!"-{paren 12 (expr e)}", 10)
  | .un o e => (s!"{o}{paren 11 (expr e)}", 11)
  | .bin "||" a b =>
    -- `&&` binds tighter, but not for every reader
    let side (e : X) : String × Nat := let s := expr e; if s.2 == 2 then (s!"({s.1})", 12) else s
    (s!"{paren 1 (side a)} || {paren 2 (side b)}", 1)
  | .bin "&" a (.int n _) => match [8, 16, 32, 64].find? (2 ^ · == n + 1) with
    | some w => (s!"{paren 12 (expr a)} & {mask w}", 6)
    | none => (s!"{paren 7 (expr a)} & {n}", 6)
  | .bin "^" a b => (s!"{paren 7 (expr a)} ^ {paren 7 (expr b)}", 5)
  | .bin o a b =>
    -- (comparisons do not chain)
    let p := level o
    (s!"{paren (if p == 3 || p == 4 then p + 1 else p) (expr a)} {o} {paren (p + 1) (expr b)}", p)
  | .cond q a b => (s!"{paren 1 (expr q)} ? {paren 1 (expr a)} : {paren 1 (expr b)}", 0)
  | .mem e f => (s!"{paren 12 (expr e)}.{f}", 12)
  | .idx e i => (s!"{paren 12 (expr e)}[{(expr i).1}]", 12)
  | .arr es => (s!"[{", ".intercalate (es.map (expr · |>.1))}]", 12)
  | .dots e => (s!"*{(expr e).1}", 0)
  | .kw f e => let v := (expr e).1; (if v == f then s!"{f}:" else s!"{f}: {v}", 0)
  | .isNull e => (s!"{paren 12 (expr e)}.nil?", 12)
  | .isA e cs _ => (s!"{paren 12 (expr e)}.is_a?({", ".intercalate cs})", 12)
  | .new c es => (call (c ++ ".new") (es.map (expr · |>.1)), 12)
  | .call (.id f) [] => (f ++ "()", 12)
  -- the check of what a callback returned stays beside the call
  | .call (.id f) (x@(.call (.mem _ "call") _) :: es) => (s!"{f}({", ".intercalate ((x :: es).map (expr · |>.1))})", 12)
  | .call f es => (call (paren 12 (expr f)) (es.map (expr · |>.1)), 12)
  | _ => ("?", 12)

/-! ## Statements -/

def lines (s : String) : List String := s.splitOn "\n"
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l

/-- Names that no variable has: those of Ruby, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ ["p"] ++ fns
/-- `else` and the lines `b`; when `b` is one `if`, `elsif …`. -/
def elseLines (b : List String) : List String :=
  match b with
  | h :: r =>
    if h.startsWith "if " && r.getLast? == some "end" && (b.filter (!·.startsWith " ")).count "end" == 1 &&
        b.all (fun l => l.startsWith " " || l == "end" || l.startsWith "if " || l.startsWith "els") then ("els" ++ h) :: r
    else ["else"] ++ inner b ++ ["end"]
  | [] => ["end"]

/-- The lines of some statements. `tail`: what they end with is what the function returns. -/
partial def stmts (tail : Bool) : List S → List String
  | .set x e :: rest => lines s!"{x} = {(expr e).1}" ++ stmts tail rest
  | .ret e :: _ => lines (if tail then (expr e).1 else s!"return {(expr e).1}")
  | .cont :: _ => ["next"]
  | .loop b :: rest => ["while true"] ++ inner (stmts false b) ++ ["end"] ++ stmts tail rest
  | .ifS q a [] :: rest =>
    let s := (expr q).1
    let body := stmts false a
    let short : Bool := match a, body with | [.ret _], [l] | [.cont], [l] => l.length + s.length < 100 | _, _ => false
    if short then
      let cond := match q with | .un "!" q => s!"unless {(expr q).1}" | _ => s!"if {s}"
      -- a blank line after the last guard
      let next := match rest with | .ifS _ _ [] :: _ => [] | _ => if tail then [""] else []
      s!"{body.head!} {cond}" :: next ++ stmts tail rest
    else [s!"if {s}"] ++ inner body ++ ["end"] ++ stmts tail rest
  | .ifS q a b :: rest =>
    let tl := tail && rest.isEmpty
    [s!"if {(expr q).1}"] ++ inner (stmts tl a) ++ elseLines (stmts tl b) ++ stmts tail rest
  | .switch e cs d :: rest =>
    let tl := tail && rest.isEmpty
    let d := stmts tl (d.getD [])
    [s!"case {(expr e).1}"] ++ (cs.flatMap fun (ls, _, b) => [s!"when {", ".intercalate (ls.map (expr · |>.1))}"] ++ inner (stmts tl b)) ++
      (if d.isEmpty then ["end"] else ["else"] ++ inner d ++ ["end"]) ++ stmts tail rest
  | _ => []

/-- The variables of `f`, whose types are those of `ts`: in the tree, in Ruby, and their types. None is in `used`. -/
def localsOf (types : List (String × Data)) (c : Dyn.Tree.Cx) (used : List String) (f : JFn) (ts : List Ty) : List (String × String × Ty) :=
  let ps := f.params.zip ts
  (ps ++ Dyn.Tree.scan Tree.how types { c with vars := ps.map fun (x, t) => (x, x, t) } f.body).foldl (init := []) fun ls (x, t) =>
    if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (used ++ (ls.map (·.2.1)).reverse) (snake x), t)]

/-! ## Modules -/

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("Rt::Cons", .list) | some ``Map => ("Rt::Node", .map) | some ``Set => ("Rt::Set", .set)
    | some ``Option => ("Rt::Some", .opt) | some ``Prod => ("", .pair)
    | some c => (typeName c.getString! ++ (if mirrors.contains c then "Core" else ""), .user) | none => ("?", .user)
  return { kind, shape := s, base, args := "", ctors := t.ctors }

def distinct (what : String) (xs : List String) : MetaM Unit := do
  for x in xs do if xs.count x > 1 then throwError "{what}: two things are called {x} in the generated code"

/-- An expression that is the value of `x`, or raises if that is not a `t`; `place` is its name in the error.
`deep`: what is in a list or an array is checked too, and those fields of an object that no constructor has checked (Dyn/Inside.lean). -/
partial def check (types : List (String × Data)) (deep : Bool) (place x : String) (t : Ty) : String := Id.run do
  let w := quote place
  match t with
  | .nat => s!"Rt.nat({x}, {w})" | .int => s!"Rt.int({x}, {w})" | .str => s!"Rt.string({x}, {w})" | .char => s!"Rt.char({x}, {w})"
  | .u n => s!"Rt.unsigned({x}, {n}, {w})"
  | .fn .. => s!"Rt.is({x}, ::Proc, {w})"
  | .arr t =>
    -- one call for a whole array, where there is one
    if deep && t == .nat then s!"Rt.nats({x}, {w})" else
    if deep then if let some d := (match t with | .data l => types.lookup l | _ => none) then
      if d.kind == .user && (d.shape == .struct || d.shape == .union) && d.inside.isEmpty then return s!"Rt.all({x}, {d.base}, {w})"
    if deep then s!"Rt.array_of({x}, {w}) \{ |v| {check types deep place "v" t} }" else s!"Rt.is({x}, ::Array, {w})"
  | .data l =>
    if l == "Bool" then s!"Rt.bool({x}, {w})" else
    match types.lookup l with
    | none => x
    | some d => match d.kind, d.shape, d.ctors with
      | .list, _, [_, (_, (_, t) :: _)] =>
        if deep then s!"Rt.list_of({x}, {w}) \{ |v| {check types deep place "v" t} }" else s!"Rt.optional({x}, Rt::Cons, {w})"
      | _, .opt, [_, (_, [(_, t)])] => s!"({check types deep place x t} unless {x}.nil?)"
      | _, .nul, _ => s!"Rt.optional({x}, {d.base}, {w})"
      | _, .pair, [(_, fs)] =>
        s!"Rt.pair({x}, {w}) \{ |v| [{", ".intercalate (fs.zipIdx.map fun ((_, t), i) => check types deep place s!"v[{i}]" t)}] }"
      | _, .enum, _ => s!"Rt.one_of({x}, {d.base}::VALUES, {w})"
      | _, _, _ =>
        let is := s!"Rt.is({x}, {d.base}, {w})"
        let several (qs : List String) : String := match qs with | [q] => q | qs => s!"[{", ".intercalate qs}]"
        let fields (fs : List (String × Ty)) : List String := (fs.filter (d.inside.contains ·.1)).map fun (f, t) => check types deep place s!"v.{fieldName f}" t
        let qs := if !deep then [] else if d.shape == .union then
            (d.ctors.filter (·.2.any (d.inside.contains ·.1))).map fun (k, fs) => s!"({several (fields fs)} if v.is_a?({classOf d k}))"
          else d.ctors.flatMap (fields ·.2)
        if qs.isEmpty then is else s!"{is}.tap \{ |v| {several qs} }"

/-- The Ruby declaration of a user's type, and its name. -/
def declType (st : St) (modName : String) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List String × List String) := do
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let n := typeName c.getString! ++ (if mirrors.contains c then "Core" else "")
  -- inside the module of a type, a constructor hides a type of the same name
  let hidden := if TypeScript.shapeOf ti == .union then ti.ctors.map (constant ·.1) else []
  let data := data.map fun (l, d) => (l, if hidden.contains d.base then { d with base := s!"::{modName}::{d.base}" } else d)
  -- a type with parameters is written once: a field is checked if every use of the type asks the same
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let checked (k : Nat) (i : Nat) (place f : String) : String :=
    let cs := all.map fun t => match t.ctors[k]? with
      | some (_, fs) => match fs[i]? with | some (_, t) => check data deep place f t | none => f
      | none => f
    match cs with | a :: r => if r.all (· == a) then a else f | [] => f
  let body (k : Nat) (n : String) (fs : List String) (more : List String) : MetaM (List String) := do
    distinct n fs
    let ps := ", ".intercalate fs
    if fs.isEmpty then return more
    return more ++ [s!"attr_reader {", ".intercalate (fs.map (":" ++ ·))}", ""] ++
      [s!"def initialize({ps})"] ++ inner (fs.zipIdx.map fun (f, i) => s!"@{f} = {checked k i s!"{n}#{f}" f}") ++ ["end"]
  match TypeScript.shapeOf ti with
  | .enum =>
    let cs := ti.ctors.map (snake ·.1)
    distinct n cs
    return ([s!"# One of {", ".intercalate (cs.map (":" ++ ·))}.", s!"module {n}", s!"  VALUES = %i[{" ".intercalate cs}].freeze", "end"], [n])
  | .struct =>
    let fs := ti.ctors.head!.2.map (fieldName ·.1)
    let b ← body 0 n fs []
    let ps := fs.map fun f => s!"{f}: @{f}"
    let copy := if fs.isEmpty then [] else ["", "# A copy with other values for some fields."] ++ lines (call "def with" ps) ++
      inner (lines (call s!"{n}.new" fs)) ++ ["end"]
    return ([s!"class {n} < Rt::Record"] ++ inner (b ++ copy) ++ ["end"], [n])
  | _ =>
    let cs := ti.ctors.map (constant ·.1)
    distinct n (n :: cs)
    let ds ← ti.ctors.zipIdx.mapM fun ((k, fs), i) => do
      let b ← body i (constant k) (fs.map (fieldName ·.1)) [s!"include {n}"]
      return [s!"class {constant k} < Rt::Record"] ++ inner (match b with | i :: r@(_ :: _) => i :: "" :: r | b => b) ++ ["end"]
    return ([s!"# {n} is one of {", ".intercalate cs}.", s!"module {n}"] ++ inner (["", ""].tail.intercalate ds) ++ ["end"], [n])

mutual
/-- The functions that an expression, or a statement, calls. -/
partial def calledE : JE → List String
  | .call f es => f :: es.flatMap calledE
  | .host f _ es => calledE f ++ es.flatMap calledE
  | .obj _ es | .arr es | .prim _ es => es.flatMap calledE
  | .spread e _ es => calledE e ++ es.flatMap calledE
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => calledE e
  | .and a b | .or a b | .ncmp _ a b => calledE a ++ calledE b
  | .cond c a b => calledE c ++ calledE a ++ calledE b
  | _ => []
partial def called : JS → List String
  | .const _ _ e | .set _ e | .ret e => calledE e
  | .block b => b.flatMap called
  | .ifS c a b => calledE c ++ (a ++ b).flatMap called
  | .switch k cs d => calledE k ++ (cs.flatMap (·.2) ++ d).flatMap called
  | _ => []
end

/-- The user's types that the functions' types and the translated types mention, each after those it mentions. -/
def usedTypes (st : St) : MetaM (Array Name) := do
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  return types


/-! ## Host-shaped boundaries (see TSPrint's boundary section) -/

def shortRbB (l : String) : String := typeName (TypeScript.headOfB l)

partial def toCoreERb (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"{v}.map \{ |a| {toCoreERb st all mirrors α "a"} }" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"Rt.list_map({v}) \{ |a| {toCoreERb st all mirrors α "a"} }" else s!"Rt.list({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"{v}.nil? ? nil : Rt::Some.new({toCoreERb st all mirrors α v})"
      else s!"{v}.nil? ? nil : {toCoreERb st all mirrors α v}"
    else if TypeScript.headOfB l == "Pair" then
      s!"[{toCoreERb st all mirrors (TypeScript.elemTyB st all l 0) (v ++ "[0]")}, {toCoreERb st all mirrors (TypeScript.elemTyB st all l 1) (v ++ "[1]")}]"
    else if mirrors.contains l then s!"__{shortRbB l}FromHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toCore{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostERb (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"{v}.map \{ |a| {toHostERb st all mirrors α "a"} }" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"Rt.array_map({v}) \{ |a| {toHostERb st all mirrors α "a"} }" else s!"Rt.array({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"{v}.nil? ? nil : {toHostERb st all mirrors α (v ++ ".val")}"
      else s!"{v}.nil? ? nil : {toHostERb st all mirrors α v}"
    else if TypeScript.headOfB l == "Pair" then
      s!"[{toHostERb st all mirrors (TypeScript.elemTyB st all l 0) (v ++ "[0]")}, {toHostERb st all mirrors (TypeScript.elemTyB st all l 1) (v ++ "[1]")}]"
    else if mirrors.contains l then s!"__{shortRbB l}ToHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toHost{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOneRb (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List String :=
  let k := TypeScript.convKeyB t
  match t with
  | .data l =>
    if TypeScript.headOfB l == "Except" then
      let eCore := "Except" ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      [s!"def __toCore{k}(v)",
        s!"  v.is_a?(Except::Ok) ? {eCore}::Ok.new({toCoreERb st all mirrors (TypeScript.elemTyB st all l 1) "v.a"}) : {eCore}::Error.new(v.a)",
        "end", "",
        s!"def __toHost{k}(v)",
        s!"  v.is_a?({eCore}::Ok) ? Except::Ok.new({toHostERb st all mirrors (TypeScript.elemTyB st all l 1) "v.a"}) : Except::Error.new(v.a)",
        "end", ""]
    else
      match TypeScript.tyInfoOfB st l with
      | some ti =>
        if !(mirrors.contains l) && (TypeScript.shapeOf ti matches .struct | .union) then
          match TypeScript.shapeOf ti with
          | .struct =>
            let fs := ti.ctors.head!.2
            let coreNm := shortRbB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ", ".intercalate (fs.map fun (f, ft) => toCoreERb st all mirrors ft (s!"v.{fieldName f}"))
            let fc := ", ".intercalate (fs.map fun (f, ft) => toHostERb st all mirrors ft (s!"v.{fieldName f}"))
            [s!"def __toCore{k}(v)",
              s!"  {coreNm}.new({fh})",
              "end", "",
              s!"def __toHost{k}(v)",
              s!"  {shortRbB l}.new({fc})",
              "end", ""]
          | .union =>
            let coreNm := shortRbB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ti.ctors.map fun (cn, fs) =>
              s!"v.is_a?({shortRbB l}::{constant cn}) ? {coreNm}::{constant cn}.new({", ".intercalate (fs.map fun (f, ft) => toCoreERb st all mirrors ft (s!"v.{fieldName f}"))})"
            let fc := ti.ctors.map fun (cn, fs) =>
              s!"v.is_a?({coreNm}::{constant cn}) ? {shortRbB l}::{constant cn}.new({", ".intercalate (fs.map fun (f, ft) => toHostERb st all mirrors ft (s!"v.{fieldName f}"))})"
            [s!"def __toCore{k}(v)",
              s!"  {" : ".intercalate (fh ++ ["raise(\"tag\")"])}",
              "end", "",
              s!"def __toHost{k}(v)",
              s!"  {" : ".intercalate (fc ++ ["raise(\"tag\")"])}",
              "end", ""]
          | _ =>
            [s!"def __toCore{k}(v)",
              s!"  {toCoreERb st all mirrors t "v"}",
              "end", "",
              s!"def __toHost{k}(v)",
              s!"  {toHostERb st all mirrors t "v"}",
              "end", ""]
        else
          [s!"def __toCore{k}(v)",
            s!"  {toCoreERb st all mirrors t "v"}",
            "end", "",
            s!"def __toHost{k}(v)",
            s!"  {toHostERb st all mirrors t "v"}",
            "end", ""]
      | none =>
        [s!"def __toCore{k}(v)",
          s!"  {toCoreERb st all mirrors t "v"}",
          "end", "",
          s!"def __toHost{k}(v)",
          s!"  {toHostERb st all mirrors t "v"}",
          "end", ""]
  | _ =>
      [s!"def __toCore{k}(v)",
        s!"  {toCoreERb st all mirrors t "v"}",
        "end", "",
        s!"def __toHost{k}(v)",
        s!"  {toHostERb st all mirrors t "v"}",
        "end", ""]

def convDeclsRb (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List String :=
  let needs := (TypeScript.walkTysB st boundary).filter fun t =>
    TypeScript.needsConvB st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let k := TypeScript.convKeyB t
    if seen.contains k then (seen, out)
    else (k :: seen, out ++ convOneRb st all mirrors t)) ([], [])).2

def mirrorConvDeclRb (st : St) (all : List Ty) (mirrors : List String) (l : String) : List String :=
  match TypeScript.tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortRbB l
    match TypeScript.shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{toCoreERb st all mirrors ft (s!"v.{fieldName f}")}")
      let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{toHostERb st all mirrors ft (s!"v.{fieldName f}")}")
      [s!"def __{nm}FromHost(v)",
        s!"  {nm}Core.new({fh})",
        "end", "",
        s!"def __{nm}ToHost(v)",
        s!"  {nm}.new({fc})",
        "end", ""]
    | .union =>
      let fh := ti.ctors.map fun (cn, fs) =>
        s!"v.is_a?({nm}::{constant cn}) ? {nm}Core::{constant cn}.new({", ".intercalate (fs.map fun (f, ft) => toCoreERb st all mirrors ft (s!"v.{fieldName f}"))})"
      let fc := ti.ctors.map fun (cn, fs) =>
        s!"v.is_a?({nm}Core::{constant cn}) ? {nm}::{constant cn}.new({", ".intercalate (fs.map fun (f, ft) => toHostERb st all mirrors ft (s!"v.{fieldName f}"))})"
      [s!"def __{nm}FromHost(v)",
        s!"  {" : ".intercalate (fh ++ ["raise(\"tag\")"])}",
        "end", "",
        s!"def __{nm}ToHost(v)",
        s!"  {" : ".intercalate (fc ++ ["raise(\"tag\")"])}",
        "end", ""]
    | _ => []

def mirrorConvDeclsRb (st : St) (all : List Ty) (mirrors : List String) : List String :=
  mirrors.flatMap (mirrorConvDeclRb st all mirrors)

def mirrorDeclRb (_st : St) (ti : TyInfo) : List String :=
  let nm := shortRbB ti.label
  let plainBody (_nm : String) (fs : List String) (more : List String) : List String :=
    if fs.isEmpty then more
    else more ++ [s!"attr_reader {", ".intercalate (fs.map (":" ++ ·))}"] ++
      [s!"def initialize({", ".intercalate fs})"] ++ inner (fs.map fun f => s!"@{f} = {f}") ++ ["end"]
  match TypeScript.shapeOf ti with
  | .struct =>
    let fs := ti.ctors.head!.2.map (fieldName ·.1)
    let b := plainBody nm fs []
    let ps := fs.map fun f => s!"{f}: @{f}"
    let copy := if fs.isEmpty then [] else ["", "# A copy with other values for some fields."] ++ lines (call "def with" ps) ++
      inner (lines (call s!"{nm}.new" fs)) ++ ["end"]
    [s!"class {nm} < Rt::Record"] ++ inner (b ++ copy) ++ ["end"]
  | .union =>
    let ds := ti.ctors.map fun (cn, fs) =>
      let b := plainBody (constant cn) (fs.map (fieldName ·.1)) [s!"include {nm}"]
      [s!"class {constant cn} < Rt::Record"] ++ inner (match b with | i :: r@(_ :: _) => i :: "" :: r | b => b) ++ ["end"]
    [s!"# {nm} is one of {", ".intercalate (ti.ctors.map (constant ·.1))}.", s!"module {nm}"] ++ inner (["", ""].tail.intercalate ds) ++ ["end"]
  | _ => []

/-- The Ruby of a translated program, and the public methods in it: each function that others can call, with the
name that it has there. `look` sees each method's text, without the checks of what other code passes in. -/
def moduleTexts (st : St) (roots : List Name) (modName : String) (rt : String := "rt") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (Fn × String)) := do
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  let mirrorsB0 := TypeScript.mirrorLabelsB st allTysB expSigTysB
  let mirrorsB := mirrorsB0 ++ (TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).map (·.toString)
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ (st.twinTypes ++ st.coreTypes).eraseDups.filter (!mirrorNamesB.contains ·)
  let wrappedB : List String := (st.fns.toList.filter fun f =>
    isExpB f && (f.sig.1 ++ [f.sig.2]).any (TypeScript.needsConvB st allTysB mirrorsB)).map (·.name)
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := TypeScript.cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no Ruby for {bad.map (·.1)}; types {repr badT}"
  let types ← usedTypes st
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let (data, deep) ← Dyn.Tree.lookInside st data
  let comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
  let ds ← (types.toList.filter (!st.omitTypes.contains ·)).mapM fun c => do
    let (d, ns) ← declType st modName data (deep c) c mirrorNamesB
    if d.isEmpty then return (d, ns)
    let md := if mirrorNamesB.contains c && !st.twinTypes.contains c then
      ((st.types.find? (·.lean.isAppOf c)).map fun ti => (mirrorDeclRb st ti, [shortRbB ti.label])).getD ([], [])
      else ([], [])
    return (comment (← TypeScript.docOf c) ++ d ++ md.1, ns ++ md.2)
  distinct "types" ("Rt" :: ds.flatMap (·.2))
  let isRoot (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let mut fns : List (String × String) := []
  -- the names that others use are chosen first
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then "unchecked_" ++ fieldName f.name else fieldName f.name
    fns := fns ++ [(f.name, freeName (reserved ++ fns.map (·.2)) base)]
  -- a method that others use too: what they call does not check
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let shared := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name && calls.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (reserved ++ fns.map (·.2) ++ acc.map (·.2)) (fieldName f.name))]) []
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome then (f, freeName (reserved ++ fns.map (·.2)) ("unchecked_" ++ n)) else (f, n)
  let mut shown : List (List String) := []
  let convLinesB := convDeclsRb st allTysB mirrorsB (TypeScript.untwinnedSigTys st isExpB) ++ mirrorConvDeclsRb st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
  let mut hidden : List (List String) := if convLinesB.isEmpty then [] else [convLinesB]
  let world : Check.World := { types := ("Bool", { kind := .bool, shape := .bool, base := "", args := "", ctors := boolDef.ctors }) :: data, sigs := cfg.S, fns, field := fieldName, variant := fun k => "::" ++ constant k }
  let types' := Dyn.Tree.optional world.types
  let cx : Dyn.Tree.Cx := { types := .of types', sigs := .of cfg.S, fns := .of fns, field := fieldName, variant := world.variant, word := snake, free := fun _ x => x }
  let used := notVars ((fns ++ shared ++ pubB).map (·.2))
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let text : Except String (List (List String) × List String) := do
      let some n := fns.lookup f.name | throw f.name
      -- (the tree that the proofs are about)
      let some tree := Dyn.Tree.fn Tree.wr Tree.how 1000 { cx with vars := localsOf types' cx used fn ts } n fn ts r | throw "leanto has no Ruby for a part of it"
      let ps := tree.params.map (·.1)
      let body := stmts (!fn.loop) tree.body
      let head (n : String) : String := s!"def {n}" ++ (if ps.isEmpty then "" else s!"({", ".intercalate ps})")
      let checks := if isRoot f then (ps.zip ts).map fun (p, t) => check data true p p t else []
      let whole (n : String) (checks body : List String) : List String :=
        match checks, body with
        | [], [l] => if (head n).length + l.length ≤ 110 && !fn.loop then [s!"{head n} = {l}"] else [head n] ++ inner body ++ ["end"]
        | [], _ => [head n] ++ inner body ++ ["end"]
        | _, _ => [head n] ++ inner (checks ++ body) ++ ["end"]
      match shared.lookup f.name with
      | none =>
        if wrappedB.contains f.name then
          let toCoreName (ty : Ty) : String := match ty with
            | .data l => if mirrorsB.contains l then s!"__{shortRbB l}FromHost" else s!"__toCore{TypeScript.convKeyB ty}"
            | _ => s!"__toCore{TypeScript.convKeyB ty}"
          let toHostName (ty : Ty) : String := match ty with
            | .data l => if mirrorsB.contains l then s!"__{shortRbB l}ToHost" else s!"__toHost{TypeScript.convKeyB ty}"
            | _ => s!"__toHost{TypeScript.convKeyB ty}"
          -- the host's arguments converted (or refused where they have another form), then
          -- checked like any other function's
          let conv := (ps.zip f.sig.1).filterMap fun (p, ty) =>
            if TypeScript.needsConvB st allTysB mirrorsB ty then some s!"{p} = Rt.from_host({p}, {quote p}) \{ {toCoreName ty}({p}) }" else none
          let call := s!"{n}({", ".intercalate ps})"
          let ret := if TypeScript.needsConvB st allTysB mirrorsB f.sig.2 then s!"{toHostName f.sig.2}({call})" else call
          let pubN := (pubB.lookup f.name).getD n
          -- with a host twin (proved, over arrays), the wrapper checks the arguments as the
          -- twin's and calls it
          let twin := (st.twins.lookup f.name).bind fun tw =>
            match fns.lookup tw, st.fns.toList.find? (·.name == tw) with
            | some twN, some twF => some (twN, twF.sig.1)
            | _, _ => none
          match twin with
          | some (twN, twTs) =>
            return ([whole n [] body, whole pubN ((ps.zip twTs).map fun (p, t) => check data true p p t) [s!"{twN}({", ".intercalate ps})"]], whole n [] body)
          | none => return ([whole n [] body, whole pubN (conv ++ checks) [ret]], whole n [] body)
        else return ([whole n checks body], whole n [] body)
      | some shownAs => return ([whole n [] body, whole shownAs checks [if ps.isEmpty then n ++ "()" else call n ps]], whole n [] body)
    let says ← TypeScript.fnDoc st roots f
    let doc := comment says
    let pubN := ((pubB.lookup f.name) <|> (shared.lookup f.name)).getD ""
    let docUnchecked := comment (says.map fun l => if l == "  " ++ Contract.checksLine then "  " ++ Contract.uncheckedLine pubN else l)
    if let .ok (_, core) := text then look world f.name fn ("\n".intercalate core)
    match text with
    | .ok ([t], _) => if isRoot f then shown := shown ++ [doc ++ t] else hidden := hidden ++ [t]
    | .ok (ts, _) => do shown := shown ++ (ts.take 1).map (docUnchecked ++ ·) ++ (ts.drop 1).map (doc ++ ·)
    | .error e => throwError "{f.name}: {e}"
  let sep (ls : List (List String)) : List String := [""].intercalate ls
  let fnsText := ["class << self"] ++ inner (sep shown ++ (if hidden.isEmpty then [] else ["", "private", ""] ++ sep hidden)) ++ ["end"]
  let body := sep ([["Rt = Leanto::Rt"]] ++ (ds.map (·.1)).filter (!·.isEmpty) ++ [fnsText])
  let text := "\n".intercalate (["# frozen_string_literal: true", "", "# Generated by leanto. Do not edit.", "", s!"require_relative \"{rt}\"", ""] ++
    (modName.splitOn "::").foldr (fun m b => s!"module {m}" :: inner b ++ ["end"]) body ++ [""])
  let pub := st.fns.toList.filter isRoot |>.map fun f => (f, ((pubB.lookup f.name) <|> (shared.lookup f.name) <|> (fns.lookup f.name)).get!)
  return (text, pub)

end Leanto.Backend.Ruby
