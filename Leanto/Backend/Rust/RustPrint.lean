import Leanto.Backend.Check.World
import Leanto.Backend.Rust.RustRead
import Leanto.Backend.Rust.RustSyntax
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Rust.RustOps
import Leanto.Backend.Rust.RustFree
/-!
# The same trees to Rust text, and modules

The trees of Leanto/Verification/JS.lean, with Rust's operations (Leanto/Backend/Rust/RustOps.lean). The text is the Rust that
does what the tree means, which gen proves of every file that it writes (RustText.lean):

* `null` is `None`, or an empty list or map; an object of fields is a struct;
* an object with a `tag` (`Shape.union`) is a variant of an enum, whose fields a pattern names; a
  constructor's name (`Shape.enum`) is a variant without fields;
* `{ ...e, f: v }` is `T { f: v, ..e }`.

Values never change, so a reference, a copy (`clone`) and the value itself mean the same, and which one
is written is only a matter of what the Rust compiler accepts and of speed:

* a function borrows what it only reads, and owns what it keeps (`eats`);
* a variable that owns its value gives it away where it is used last (`busy`), and a copy before that;
* what is inside another value is borrowed, and copied where it has to be owned.
-/
namespace Leanto.Backend.Rust
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind Fact freeName cap uncap camel labelOf arrOf paren pathKey says)
open Leanto.Backend.Ruby (snake held unknown typeOf called distinct)
open Read (RE B Pat inner lines)

/-! ## Names -/

def keywords : List String :=
  ["as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "gen", "if", "impl",
   "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true",
   "type", "union", "unsafe", "use", "where", "while", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof",
   "unsized", "virtual", "yield", "rt", "_"]
def reservedTypes : List String := ["Nat", "Int", "String", "Option", "Some", "None", "Self", "Vec", "Box", "Result", "Ok", "Err", "Clone", "Debug",
  "PartialEq", "Eq", "Copy", "Drop", "Default", "Iterator", "From", "Into", "Fn", "Send", "Sync", "Sized"]
/-- A variant's name: it is only written after its type's, so it can be `Copy` or `None`. -/
def variantName (s : String) : String := let s := cap (camel s); if s == "Self" then "Self_" else if s.front.isUpper then s else "X" ++ s
def typeName (s : String) : String := let s := variantName s; if reservedTypes.contains s then s ++ "_" else s
def safe (s : String) : String := let s := snake s; if keywords.contains s then s ++ "_" else s
/-- The core type of a mirrored one named `nm` (`typeName`): `Core` after the name itself, not after
the `_` that keeps it apart from Rust's own types (`Clone_` is `CloneCore`), as `declType` names it. -/
def withCore (nm : String) : String :=
  (if nm.endsWith "_" && reservedTypes.contains (nm.dropEnd 1).toString then (nm.dropEnd 1).toString else nm) ++ "Core"

/-! ## What the printer knows -/

structure Env where
  go : Go.Ctx
  /-- for each function, whether it owns each argument -/
  owns : List (String × List Bool)
  /-- variables (names in the tree) that are references, or fields that a pattern has named -/
  refs : List String := []
  /-- what the value of a reference is inside of -/
  roots : List (String × List String) := []
  /-- variables whose values are used later -/
  busy : List String := []
  /-- the names under which functions are called from outside, where they aren't the function's own -/
  pubs : List String := []
  /-- variables that get a new value -/
  set : List String := []

structure Out where
  used : List String := []
  temps : List String := []
abbrev P := StateT Out (Except String)
def use (x : String) : P Unit := modify fun s => { s with used := x :: s.used }
def look {α} (p : Go.P α) : P α := fun s => match p.run {} with | .ok (a, _) => .ok (a, s) | .error e => .error e
/-- What `p` writes, and the names it uses. -/
def tracked {α} (p : P α) : P (α × List String) := do
  let before := (← get).used
  modify ({ · with used := [] })
  let a ← p
  let used := (← get).used
  modify ({ · with used := before ++ used })
  return (a, used)
def Env.type (c : Env) (e : JE) : P Ty := look (typeOf c.go e)
def Env.data (c : Env) (t : Ty) : P Data := look do c.go.data (← labelOf t)
/-- `e` with the test for an empty option as the test for its constructor, and without tests of literals. -/
partial def norm (c : Env) : JE → JE
  | .isNull e => match pathKey e, (tyOf c e).bind (c.go.types.lookup ·) with
    | some _, some d => match d.kind, d.ctors with | .opt, (n, _) :: _ => .eqs (.mem e "tag") n | _, _ => .isNull e
    | _, _ => .isNull e
  | .ncmp o (.num a _) (.num b _) => .bool (match o with | .eq => a == b | .lt => decide (a < b) | .le => decide (a ≤ b))
  | .not e => match norm c e with | .bool b => .bool (!b) | .not e => e | e => .not e
  | .and a b => match norm c a, norm c b with
    | .bool true, b | b, .bool true => b | .bool false, _ => .bool false | a, b => .and a b
  | .or a b => match norm c a, norm c b with
    | .bool false, b | b, .bool false => b | .bool true, _ => .bool true | a, b => .or a b
  | e => e
where tyOf (c : Env) (e : JE) : Option String := match (Leanto.Backend.Ruby.typeOf c.go e).run {} with | .ok (.data l, _) => some l | _ => none

def Env.learn (c : Env) (b : Bool) (e : JE) : Env := { c with go := c.go.learn b (norm c e) }

/-- How a parameter is passed at the boundary, as `--emit-schema` records it: `owned`,
`ref` (`&T`), `str` (`&str`, for a `String` that is only read) or `slice` (`&[T]`, for a
list that is only read). Decided where the wrapper below decides it. -/
def passKind (owned : Bool) (t : Ty) : String :=
  if owned then "owned" else if t == .str then "str" else "ref"
def passConv (owned : Bool) (host : String) : String :=
  if owned then "owned" else if host.startsWith "Vec<" then "slice" else "ref"

/-- A value that Rust copies without being asked. -/
def copy (c : Env) (t : Ty) : Bool :=
  match t with
  | .fn .. => true
  | .char | .u _ => true
  | .data l => l == "Bool" || ((c.go.types.lookup l).map (·.shape == .enum)).getD false
  | _ => false

/-- An option or a pair of values that are copied: Rust copies it too. A parameter of such a type is passed as before. -/
partial def copyInside (c : Env) (t : Ty) : Bool :=
  match t with
  | .data l => match c.go.types.lookup l with
    | some d => (d.kind == .opt || d.kind == .pair) && d.ctors.all fun k => k.2.all fun f => copy c f.2 || copyInside c f.2
    | none => false
  | _ => false

/-- The variables that `e` reads. -/
partial def vars : JE → List String
  | .var x => [x]
  | .num .. | .big .. | .str _ | .bool _ | .null => []
  | .ncmp _ a b | .and a b | .or a b => vars a ++ vars b
  | .obj _ es | .arr es | .call _ es | .prim _ es => es.flatMap vars
  | .host f _ es => vars f ++ es.flatMap vars
  | .spread e _ es => vars e ++ es.flatMap vars
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => vars e
  | .cond q a b => vars q ++ vars a ++ vars b
/-- The variables whose values the code reads before it gives them new ones; `after`: those that what follows reads. -/
partial def live (loop after : List String) : List JS → List String
  | [] => after
  | .const x _ e :: r => vars e ++ (live loop after r).filter (· != x)
  | .decl x _ :: r => (live loop after r).filter (· != x)
  | .set x e :: r => vars e ++ (live loop after r).filter (· != x)
  | .ret e :: _ => vars e
  | .cont :: _ => loop
  | .block b :: r => live loop (live loop after r) b
  | .ifS q a b :: r => let l := live loop after r; vars q ++ live loop l a ++ live loop l b
  | .switch k cs d :: r => let l := live loop after r; vars k ++ cs.flatMap (fun c => live loop l c.2) ++ live loop l d
partial def sets : List JS → List (String × JE)
  | [] => []
  | .set x e :: r => (x, e) :: sets r
  | .block b :: r => sets b ++ sets r
  | .ifS _ a b :: r => sets a ++ sets b ++ sets r
  | .switch _ cs d :: r => cs.flatMap (sets ·.2) ++ sets d ++ sets r
  | _ :: r => sets r

/-- Which arguments an operation keeps. -/
def opOwns : Op → List Bool
  | .arrPush => [true, true] | .arrSet => [true, false, true] | .arrAppend | .strAppend => [true] | .listRevAppend => [true, true] | .intOfNat => [true]
  | _ => []
/-- The variables whose values `e` keeps; `own`: the value of `e` itself is kept. -/
partial def eats (owns : List (String × List Bool)) (own : Bool) : JE → List String
  | .var x => if own then [x] else []
  | .obj _ es | .arr es => es.flatMap (eats owns true)
  | .spread e _ es => eats owns true e ++ es.flatMap (eats owns true)
  | .cond q a b => eats owns false q ++ eats owns own a ++ eats owns own b
  | .call f es => (es.zipIdx).flatMap fun (e, i) => eats owns (((owns.lookup f).getD [])[i]?.getD false) e
  | .prim o es => (es.zipIdx).flatMap fun (e, i) => eats owns ((opOwns o)[i]?.getD false) e
  | .host _ _ es => es.flatMap (eats owns true)
  | .ncmp _ a b | .and a b | .or a b => eats owns false a ++ eats owns false b
  -- a list is given away for what follows its first element
  | .mem e "tail" => eats owns true e
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => eats owns false e
  | _ => []
partial def eatsS (owns : List (String × List Bool)) : List JS → List String
  | [] => []
  | .const _ _ e :: r | .set _ e :: r => eats owns true e ++ eatsS owns r
  | .ret e :: _ => eats owns true e
  | .block b :: r => eatsS owns b ++ eatsS owns r
  | .ifS q a b :: r => eats owns false q ++ eatsS owns a ++ eatsS owns b ++ eatsS owns r
  | .switch _ cs d :: r => cs.flatMap (eatsS owns ·.2) ++ eatsS owns d ++ eatsS owns r
  | _ :: r => eatsS owns r

/-- What `e` is a tail of, and after how many elements. -/
def tails : JE → JE × Nat
  | .mem e "tail" => let (e, n) := tails e; (e, n + 1)
  | e => (e, 0)

/-- The variable that `e` is a part of, if it is one. -/
partial def root : JE → Option String
  | .var x => some x
  | .mem e "head" => root (tails e).1
  | .mem _ "tail" => none
  | .mem e _ | .idx e _ => root e
  | .prim .arrGet [e, _] => root e
  | _ => none

/-- The variables that a later use of `xs` needs. -/
def Env.pins (c : Env) (xs : List String) : List String := xs ++ xs.flatMap fun x => (c.roots.lookup x).getD []

/-! ## Types -/

/-- The Rust of a type; `by`: as an argument that is borrowed. -/
partial def text (types : List (String × Data)) (t : Ty) : String :=
  match t with
  | .nat => "Nat" | .int => "Int" | .str => "String" | .char => "char" | .u w => s!"u{w}"
  | .arr t => s!"rt::Array<{text types t}>"
  | t@(.fn ..) => let (as, r) := t.uncurry; s!"&dyn Fn({", ".intercalate (as.map (text types))}) -> {text types r}"
  | .data l => if l == "Bool" then "bool" else
    match types.lookup l with
    | none => "?"
    | some d => match d.kind, d.ctors with
      | .opt, [_, (_, [(_, t)])] => s!"Option<{text types t}>"
      | .pair, [(_, fs)] => s!"({", ".intercalate (fs.map fun (_, t) => text types t)})"
      | _, _ => d.base ++ d.args
def borrowed (types : List (String × Data)) (t : Ty) : String := if t == .str then "&str" else "&" ++ text types t

/-! ## Expressions -/

/-- `place`: a value that is somewhere; `ref`: a reference to one; `temp`: a new one. -/
inductive K where | place | ref | temp deriving BEq
structure R where
  e : RE
  k : K := .temp

/-- As a reference. -/
def R.ref (r : R) : RE := if r.k == .ref then r.e else .un "&" r.e
/-- As something to compare, or to read a field of. -/
def R.read (r : R) : RE := if r.k == .ref then .un "*" r.e else r.e

/-- `a::b`. -/
def path (s : String) : RE := .path (s.splitOn "::")
def call (f : String) (es : List RE) : RE := .call (path f) es
def method (e : RE) (m : String) (es : List RE := []) : RE := .method e m es
def num (n : Nat) : RE := .int n none
def bool (b : Bool) : RE := path (if b then "true" else "false")
def not (e : RE) : RE := .un "!" e
def ifE (q a b : RE) : RE := .ifE q (.mk [] (some a)) (some (.mk [] (some b)))

def fresh (c : Env) (x : String) : P String := do
  let y := freeName (keywords ++ c.go.fns.map (·.2) ++ c.pubs ++ (← get).temps) (safe x)
  modify fun s => { s with temps := y :: s.temps }
  return y

/-- A literal of the operators' own small numbers. -/
def small : JE → Option RE
  | .big i nat => if nat && i < 2 ^ 64 || !nat && -2 ^ 63 ≤ i && i < 2 ^ 63 then some (if i < 0 then .un "-" (num i.natAbs) else num i.natAbs) else none
  | .prim .intOfNat [.big i _] => if i < 2 ^ 63 then some (num i.natAbs) else none
  | _ => none

/-- Whether the field `f` of the constructor `k` is behind a pointer (`heldIn`). Parts of a value are shared by it, as a list's are. -/
def boxed (d : Data) (k f : String) : Bool := d.boxed.contains (k, f)
def arc : List String := ["std", "sync", "Arc"]

def variant (d : Data) (k : String) : String := s!"{d.base}::{variantName k}"
/-- A pattern of constructor `k` that names the fields `fs`. -/
def pattern (d : Data) (k : String) (fs : List (String × String)) : Pat :=
  if d.kind == .opt then (if d.ctors.head?.map (·.1) == some k then .path ["None"] else .tuple ["Some"] (fs.head?.map (·.2))) else
  let p := (variant d k).splitOn "::"
  match d.ctors.lookup k with
  | some [] | none => .path p
  | some all => .struct p (all.filterMap fun (f, _) => (fs.lookup f).map fun y => (safe f, y)) (fs.length < all.length)

/-- `q` as a test of which constructor a value has, and whether it is the opposite. -/
def tagTest : JE → Option (JE × String × Bool)
  | .eqs (.mem e "tag") k => if (pathKey e).isSome then some (e, k, true) else none
  | .not (.eqs (.mem e "tag") k) => if (pathKey e).isSome then some (e, k, false) else none
  | _ => none

/-- The same, of two constructors as the one that has fields. -/
def ctorTest (c : Env) (q : JE) : P (Option (JE × String × Bool)) := do
  let some (e, k, yes) := tagTest q | return none
  let d ← c.data (← c.type e)
  match d.ctors with
  | [a, b] => return if (d.ctors.lookup k).getD [] matches [] then some (e, if a.1 == k then b.1 else a.1, !yes) else some (e, k, yes)
  | _ => return some (e, k, yes)

/-- `e` was made by constructor `k`: what `body` writes with names for its fields, and the pattern that gives them. -/
def named {α} (c : Env) (e : JE) (k : String) (body : Env → P α) : P (α × Pat × Bool) := do
  let t ← c.type e
  let d ← c.data t
  let some p := pathKey e | throw "a path"
  let id := s!"{p}:{k}:{(← get).temps.length}"
  let before := (← get).temps
  let hint (f : String) : String := if d.kind != .opt then f else match e with | .mem _ g => if g == "val" then "value" else g | _ => "value"
  let fs ← (((d.ctors.lookup k).getD []).map (·.1)).mapM fun f => return (f, ← fresh c (hint f))
  let c := { c with go := { c.go with facts := ⟨p, k, some id⟩ :: c.go.facts, locals := fs.map (fun (f, y) => (s!"{id}.{f}", y)) ++ c.go.locals } }
  let (a, used) ← tracked (body c)
  let fs := fs.filter fun (_, y) => used.contains y
  modify ({ · with temps := before })
  return (a, pattern d k fs, !fs.isEmpty)

/-- For the first of two operands: what the second reads isn't used up by it. -/
def Env.first (c : Env) (b : JE) : Env := { c with busy := c.busy ++ c.pins (vars b) }
/-- For the second: what the first is still borrowed from isn't either. -/
def Env.second (c : Env) (a : JE) : Env := if (root a).isSome then { c with busy := c.busy ++ c.pins (vars a) } else c

def sign (o : Cmp) (no : Bool) : String :=
  match o, no with | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"

mutual
/-- `e`, a value of type `t`. -/
partial def expr (c : Env) (t : Ty) (e : JE) : P R := do
  match norm c e with
  | .var x => do let y ← look (c.go.name x); use y; return ⟨path y, if c.refs.contains x then .ref else .place⟩
  | .big i nat =>
    let ty := if nat then "Nat" else "Int"
    return { e := if i == 0 then path s!"{ty}::ZERO" else match small (.big i nat) with
      | some n => call s!"{ty}::from" [n]
      | none => call s!"{ty}::lit" [.str (toString i)] }
  | .num n char => return { e := if char then .chr (Char.ofNat n).toNat else num n }
  | .str s => match t with
    | .str => return ⟨.str s, .ref⟩
    | t => do let d ← c.data t; if d.shape == .enum then return { e := path (variant d s) } else throw "a name of another type"
  | .bool b => return { e := bool b }
  | .null => do
    match (← c.data t).kind with
    | .list => return { e := call "rt::List::new" [] } | .map => return { e := call "rt::Map::new" [] } | _ => return { e := path "None" }
  | .obj fs es => do
    let d ← c.data t
    let make (ctor : String) (es : List JE) (k : List (String × RE) → RE) : P R := do
      let some ts := d.ctors.lookup ctor | throw s!"no constructor {ctor}"
      if ts.length ≠ es.length then throw s!"{d.base}.{ctor}: fields"
      let as ← args c ((ts.zip es).map fun ((_, t), e) => (t, e, true))
      let as ← (ts.zip (es.zip as)).mapM fun ((f, _), e, a) => do
        if !boxed d ctor f then return a
        match ← pointer c e with | some y => return method y "clone" | none => return .un Read.arcNew a
      return { e := k ((ts.map (·.1)).zip as) }
    let struct (n : String) (fs : List (String × RE)) : RE :=
      if fs.isEmpty then path n else .struct (n.splitOn "::") (fs.map fun (f, a) => (safe f, a)) none
    match d.shape, d.kind, d.ctors, es with
    | .union, _, _, .str k :: es => if fs.head? == some "tag" then make k es (struct (variant d k)) else throw d.base
    | .struct, _, [(k, _)], _ => make k es (struct d.base)
    | .nul, .opt, [_, (k, _)], _ => make k es fun fs => call "Some" (fs.map (·.2))
    | .nul, .list, [_, (k, _)], _ => make k es fun fs => call "rt::cons" (fs.map (·.2))
    | .nul, .map, [_, (k, _)], _ => make k es fun fs => call "rt::node" (fs.map (·.2))
    | _, _, _, _ => throw s!"an object of type {d.base}"
  | .arr es => do
    let [(_, ts)] := (← c.data t).ctors | throw "a pair"
    if ts.length ≠ es.length then throw "a pair"
    return { e := .tuple (← args c ((ts.zip es).map fun ((_, t), e) => (t, e, true))) }
  | .spread e fs es => do
    let d ← c.data t
    let (.struct, [(_, ts)]) := (d.shape, d.ctors) | throw "a copy of no structure"
    let new := ts.filterMap fun (f, t) => ((fs.zip es).lookup f).map fun e => (f, t, e)
    let as ← args c (new.map (fun (_, t, e) => (t, e, true)) ++ [(t, e, true)])
    let parts := (new.zip as).map fun ((f, _), a) => (safe f, if d.ctors.any fun (k, _) => boxed d k f then .un Read.arcNew a else a)
    return { e := .struct (d.base.splitOn "::") parts (if new.length == ts.length then none else as.getLast?) }
  | .mem e f => do
    let t ← c.type e
    let d ← c.data t
    if d.kind == .opt then
      if let some ⟨_, _, some y⟩ := c.go.known d e then
        let y ← look (c.go.name s!"{y}.{f}"); use y; return ⟨path y, .ref⟩
    if d.shape == .union then
      let some k := c.go.known d e | throw s!"{f} of {d.base}, whose constructor is not known"
      let part (x : RE) : RE := if boxed d k.ctor f then method x "as_ref" else x
      match k.name with
      | some y => let y ← look (c.go.name s!"{y}.{f}"); use y; return ⟨part (path y), .ref⟩
      | none => return ⟨.matchE (← expr c t e).ref [([pattern d k.ctor [(f, "x")]], part (path "x")), ([.wild], .unreachable)], .ref⟩
    if d.kind == .list then
      if f == "tail" then return { e := method (← value c t e) "tail" }
      let (e, n) := tails e
      let x := (← expr c t e).e
      return ⟨if n == 0 then method x "head" else method x "nth" [num n], .ref⟩
    let x := (← expr c t e).e
    match d.kind with
    | .map => return ⟨.field (method x "node") f, .place⟩
    | .opt => return ⟨method (method x "as_ref") "unwrap", .ref⟩
    | _ =>
      if d.ctors.any fun (k, _) => boxed d k f then return ⟨method (.field x (safe f)) "as_ref", .ref⟩
      return ⟨.field x (safe f), .place⟩
  | .idx e i => return ⟨.field (← expr c (← c.type e) e).e (toString i), .place⟩
  | .isNull e => isNull c e false
  | .not (.isNull e) => isNull c e true
  | .eqs (.mem e "tag") s => do
    let t ← c.type e
    let d ← c.data t
    if d.kind == .opt then return { e := method (← expr c t e).e (if d.ctors.head?.map (·.1) == some s then "is_none" else "is_some") }
    return { e := .isMatch (← expr c t e).ref [pattern d s []] }
  | .eqs e s => do let t ← c.type e; return { e := .bin "==" (← expr c t e).read (path (variant (← c.data t) s)) }
  | .not (.eqs (.mem e "tag") s) =>
    let d ← c.data (← c.type e)
    if d.kind == .opt then
      if let some (k, _) := d.ctors.find? (·.1 != s) then return ← expr c boolTy (.eqs (.mem e "tag") k)
    return { e := not (← expr c boolTy (.eqs (.mem e "tag") s)).e }
  | .not (.eqs e s) => do let t ← c.type e; return { e := .bin "!=" (← expr c t e).read (path (variant (← c.data t) s)) }
  | .ncmp o a b => plain c o false a b
  | .not (.ncmp o a b) => plain c o true a b
  | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) => compare c .eq true a b
  | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => compare c .lt true a b
  | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => compare c .le true a b
  | .not (.prim .strEq [a, b]) => strEq c true a b
  | .not e => return { e := not (← value c boolTy e) }
  | .and a b => return { e := .bin "&&" (← value { c with busy := c.busy ++ c.pins (vars b) } boolTy a) (← value (c.learn true a) boolTy b) }
  | .or a b => return { e := .bin "||" (← value { c with busy := c.busy ++ c.pins (vars b) } boolTy a) (← value (c.learn false a) boolTy b) }
  | .cond q a b => do
    if let some (x, k, yes) ← ctorTest c (norm c q) then
      let (a, b) := if yes then (a, b) else (b, a)
      let yes' := !yes
      let (a', p, names) ← named c x k fun c => value c t a
      if names then
        let x ← expr { c with busy := c.busy ++ c.pins (vars a ++ vars b) } (← c.type x) x
        return { e := .ifLet p x.ref (.mk [] (some a')) (some (.mk [] (some (← value (c.learn yes' q) t b)))) }
    let q' ← value { c with busy := c.busy ++ c.pins (vars a ++ vars b) } boolTy q
    return { e := ifE q' (← value (c.learn true q) t a) (← value (c.learn false q) t b) }
  | .call f es => do
    let some (ts, _) := c.go.sigs.lookup f | throw s!"no function {f}"
    let some g := c.go.fns.lookup f | throw s!"no function {f}"
    let own := (c.owns.lookup f).getD []
    return { e := call g (← args c ((ts.zip es).zipIdx.map fun ((t, e), i) => (t, e, own[i]?.getD false || copy c t))) }
  | .host f _ es => do
    let ft ← c.type f
    let (ts, _) := ft.uncurry
    let fx ← expr c ft f
    return { e := .call fx.e (← args c (ts.zip es |>.map fun (t, e) => (t, e, true))) }
  | .prim o es => op c t o es

/-- The pointer to `e`, where a pattern gave it a name. -/
partial def pointer (c : Env) (e : JE) : P (Option RE) := do
  let .mem e f := e | return none
  let t ← c.type e
  let d ← c.data t
  if d.shape == .struct && d.ctors.any fun (k, _) => boxed d k f then return some (.field (← expr c t e).e (safe f))
  let some k := c.go.known d e | return none
  let some y := k.name | return none
  unless d.shape == .union && boxed d k.ctor f do return none
  return some (path (← look (c.go.name s!"{y}.{f}")))

/-- `e` as a value that is owned. -/
partial def value (c : Env) (t : Ty) (e : JE) : P RE := do
  let r ← expr c t e
  if r.k == .temp then return r.e
  if copy c t || copyInside c t then return r.read
  if let .var x := e then
    if r.k == .place && !c.busy.contains x then return r.e
  return method r.e (if t == .str && r.k == .ref then "to_owned" else "clone")

/-- Arguments, each to be owned or borrowed. One that is owned may use a variable for the last time if no other is
going to read it, or has borrowed it. -/
partial def args (c : Env) (as : List (Ty × JE × Bool)) : P (List RE) :=
  (as.zipIdx).mapM fun ((t, e, own), i) => do
    let others := (as.zipIdx).flatMap fun ((_, e', own'), j) => if j > i || (j < i && !own' && (root e').isSome) then vars e' else []
    let c := { c with busy := c.busy ++ c.pins others }
    if own then value c t e else return (← expr c t e).ref

partial def isNull (c : Env) (e : JE) (no : Bool) : P R := do
  let t ← c.type e
  let d ← c.data t
  let (e, n) := if d.kind == .list then tails e else (e, 0)
  let x := (← expr c t e).e
  let un (q : RE) : R := { e := if no then not q else q }
  if n > 0 then return un (method x "ends_at" [num n])
  match d.kind with
  | .opt => return { e := method x (if no then "is_some" else "is_none") }
  | _ => return un (method x "is_empty")

/-- Two characters, or numbers of fixed width. -/
partial def plain (c : Env) (o : Cmp) (no : Bool) (a b : JE) : P R := do
  let ty (e : JE) : P (Option Ty) := match e with | .num _ false => pure none | .num _ true => pure (some .char) | e => return some (← c.type e)
  let ta ← ty a; let tb ← ty b
  let t := ta <|> tb
  let same := match ta, tb with | some a, some b => a == b | _, _ => true
  let side (c : Env) (e : JE) (t' : Option Ty) : P RE := do
    match e, t with
    | .num n _, some .char => return if same && n.isValidChar then .chr n else num n
    | .num n _, _ => return num n
    | e, _ => do
      let x ← value c (t'.getD .char) e
      let cast := if same then (match a, b with | .num n _, _ | _, .num n _ => t == some .char && !n.isValidChar | _, _ => false) else true
      return if cast then .cast x "u64" else x
  return { e := .bin (sign o no) (← side (c.first b) a ta) (← side (c.second a) b tb) }

/-- Two `Nat`s, or two `Int`s. -/
partial def compare (c : Env) (o : Cmp) (no : Bool) (a b : JE) : P R := do
  let side (c : Env) (e : JE) (lit : Bool) : P RE := do
    match (if lit then small e else none) with | some x => return x | none => return (← expr c (← c.type e) e).read
  return { e := .bin (sign o no) (← side (c.first b) a ((small b).isNone)) (← side (c.second a) b true) }

partial def strEq (c : Env) (no : Bool) (a b : JE) : P R := do
  if b matches .str "" then
    let x := method (← expr c .str a).e "is_empty"
    return { e := if no then not x else x }
  let x ← expr (c.first b) .str a; let y ← expr (c.second a) .str b
  -- a name of the same kind on both sides
  let (x, y) := if x.k == y.k then (x.e, y.e) else match a, b with
    | _, .str _ => (if x.k == .ref then x.ref else x.read, y.e)
    | .str _, _ => (x.e, if y.k == .ref then y.ref else y.read)
    | _, _ => (x.read, y.read)
  return { e := .bin (if no then "!=" else "==") x y }

partial def op (c : Env) (t : Ty) (o : Op) (es : List JE) : P R := do
  let fn (f : String) (as : List (Ty × JE × Bool)) : P R := return { e := call s!"rt::{f}" (← args c as) }
  let arith (s : String) (t : Ty) (a b : JE) : P R := do
    let side (c : Env) (e : JE) (lit : Bool) : P RE := do
      match (if lit then small e else none) with
      | some x => return x
      | none => let r ← expr c t e; return if r.k == .temp then r.e else r.ref
    return { e := .bin s (← side (c.first b) a ((small b).isNone)) (← side (c.second a) b true) }
  let on (t : Ty) (e : JE) : P RE := return (← expr c t e).e
  -- a number whose width its text says
  let wide (c : Env) (w : Nat) (e : JE) : P RE := do match e with
    | .prim (.uOfNat _) [.big n _] => return .int (n.toNat % 2 ^ w) (some w)
    | e => value c (.u w) e
  let wrapping (m : String) (w : Nat) (a b : JE) : P R := return { e := method (← wide (c.first b) w a) s!"wrapping_{m}" [← value c (.u w) b] }
  match o, es with
  | .natAdd, [a, b] => arith "+" .nat a b | .intAdd, [a, b] => arith "+" .int a b
  | .natMul, [a, b] => arith "*" .nat a b | .intMul, [a, b] => arith "*" .int a b
  -- `-` of two `Nat`s stops at zero; `/` and `%` by zero are Lean's
  | .natSub, [a, b] => arith "-" .nat a b | .intSub, [a, b] => arith "-" .int a b
  | .natDiv, [a, b] => arith "/" .nat a b | .intDiv, [a, b] => arith "/" .int a b
  | .natMod, [a, b] => arith "%" .nat a b | .intMod, [a, b] => arith "%" .int a b
  | .natLt, [a, b] | .intLt, [a, b] => compare c .lt false a b
  | .natLe, [a, b] | .intLe, [a, b] => compare c .le false a b
  | .natEq, [a, b] | .intEq, [a, b] => compare c .eq false a b
  | .strEq, [a, b] => strEq c false a b
  | .strLt, [a, b] => fn "str_lt" [(.str, a, false), (.str, b, false)]
  | .strAppend, [a, b] => do
    let x ← value (c.first b) .str a
    return { e := .bin "+" x (← expr c .str b).ref }
  | .intOfNat, [.big i _] => expr c .int (.big i false)
  | .intOfNat, [a] => return { e := call "Int::from" [← value c .nat a] }
  | .charToNat, [a] => return { e := call "Nat::from" [.cast (← value c .char a) "u64"] }
  | .uToNat 64, [a] => return { e := call "Nat::from" [← value c (.u 64) a] }
  | .uToNat w, [a] => return { e := call "Nat::from" [.cast (← value c (.u w) a) "u64"] }
  | .intToNat, [a] => return { e := method (← on .int a) "to_nat" }
  | .uOfNat w, [.big n _] => return { e := .int (n.toNat % 2 ^ w) (some w) }
  | .uOfNat w, [.prim (.uToNat v) [x]] => do
    let x ← value c (.u v) x
    return { e := if v == w then x else .cast x s!"u{w}" }
  | .uOfNat w, [.prim .charToNat [x]] =>
    let x := .cast (← value c .char x) "u32"
    return { e := if w == 32 then x else .cast x s!"u{w}" }
  | .uOfNat w, [a] => return { e := method (← on .nat a) s!"to_u{w}_wrapping" }
  | .uAdd w, [a, b] => wrapping "add" w a b
  | .uSub w, [a, b] => wrapping "sub" w a b
  | .uMul w, [a, b] => wrapping "mul" w a b
  | .uXor w, [a, b] => return { e := .bin "^" (← value (c.first b) (.u w) a) (← value c (.u w) b) }
  | .uShr w, [a, b] => do
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (num (n.toNat % 2 ^ w % w))
      | _ => pure (.bin "&" (← value c (.u w) b) (num (w - 1)))
    return { e := .bin ">>" (← wide (c.first b) w a) y }
  | .strChars, [a] => fn "chars" [(.str, a, false)]
  | .strOfChars, [a] => do fn "string" [(← look (Go.listL c.go .char), a, false)]
  | .natRepr, [a] => return { e := method (← on .nat a) "to_string" }
  | .charOfNat, [a] => fn "char_of_nat" [(.nat, a, false)]
  | .arrEmpty _, [] => return { e := call "rt::Array::new" [] }
  | .arrSize, [a] => return { e := method (← on (← c.type a) a) "size" }
  | .arrGet, [a, i] => do
    let x := (← expr (c.first i) (← c.type a) a).e
    let c := c.second a
    match i with
    | .big i _ => return ⟨.index x (num i.toNat), .place⟩
    | i => return ⟨.index x (call "rt::index" [(← expr c .nat i).ref]), .place⟩
  | .arrSet, [a, i, x] => do fn "set" [(.nat, i, false), (← look (arrOf t), x, true), (t, a, true)]
  | .arrPush, [a, x] => do fn "push" [(← look (arrOf t), x, true), (t, a, true)]
  | .arrAppend, [a, b] => fn "append" [(t, a, true), (t, b, false)]
  | .arrSlice, [a, i, j] => fn "slice" [(t, a, false), (.nat, i, false), (.nat, j, false)]
  | .arrOfList, [a] => do fn "array" [(← look do Go.listL c.go (← arrOf t), a, false)]
  | .arrToList, [a] => do fn "list_of" [(.arr (← look do c.go.elem (← labelOf t)), a, false)]
  | .listRevAppend, [a, b] => if b matches .null then fn "reverse" [(t, a, true)] else fn "reverse_onto" [(t, a, true), (t, b, true)]
  | _, _ => throw s!"operation {opName o}"
end

/-! ## Statements -/

def declare (c : Env) (x : String) (t : Ty) (ref : Bool) (roots : List String := []) : P (Env × String) := do
  let y ← fresh c x
  return ({ c with
    go := { c.go.forget x with tys := (x, t) :: c.go.tys, locals := (x, y) :: c.go.locals }
    refs := if ref then x :: c.refs else c.refs.filter (· != x)
    roots := (x, roots) :: c.roots }, y)

/-- After `s`, where nothing is known any more of what it gave new values. -/
def past (c : Env) (s : JS) : Env := { c with go := (sets [s]).foldl (fun g p => g.forget p.1) c.go }

/-- `ss`, and the value `last`. An `if` or a `match` at the end is the value, as RustRead.lean reads it. -/
def block (ss : List Read.St) (last : Option RE := none) : B :=
  match last, ss.getLast? with
  | none, some (.run e) => if Read.blockLike e then .mk ss.dropLast (some e) else .mk ss none
  | _, _ => .mk ss last
def isEmpty : B → Bool | .mk [] none => true | _ => false
/-- `a`, and then `b`. -/
def andThen (a b : B) : B :=
  if isEmpty b then a else
  let .mk ss e := a; let .mk ss' e' := b
  block (ss ++ (e.map Read.St.run).toList ++ ss') e'
def after (s : Read.St) (b : B) : B := andThen (block [s]) b
def gives (e : RE) : B := .mk [] (some e)
/-- What `if` has for `else`. -/
def orElse (b : B) : Option B := if isEmpty b then none else some b
def same (a b : B) : Bool := a.lines == b.lines
/-- `b` where one value is written. -/
def asValue : B → RE | .mk [] (some e) => e | b => .block b
def typeWords (s : String) : P (List String) := return (← Read.words #[] s.toList).toList.map Read.Tok.show

/-- What comes after some statements: something else, the next round of the loop, the function's end (the last value is
the result), or the end of what gives a variable its value. -/
inductive Tail where | more | round | result | gives (x : String) deriving BEq
def Tail.no (t : Tail) (b : Bool) : Tail := if b then .more else t

/-- Whether every way through `b` ends by giving `x` its value, or leaves. -/
partial def giving (x : String) (b : List JS) : Bool :=
  (sets b.dropLast).all (·.1 != x) && match b.getLast? with
  | some (.set y _) => x == y
  | some (.ret _) | some .cont => true
  | some (.block b) => giving x b
  | some (.ifS _ a b) => giving x a && giving x b
  | some (.switch _ cs d) => cs.all (giving x ·.2) && giving x d
  | _ => false
def declares : JS → List String | .const x .. | .decl x _ => [x] | _ => []

structure Fn' where
  ret : Ty
  /-- the variables that a loop starts with; none if the body is no loop -/
  loop : List String

/-- The names that `p` declares are free again after it. -/
def locally {α} (p : P α) : P α := do
  let saved := (← get).temps
  let a ← p
  modify ({ · with temps := saved })
  return a

mutual
/-- Some statements. `last`: what comes after them; `later`: the variables that it reads. -/
partial def stmts (f : Fn') (c : Env) (last : Tail) (later : List String) (b : List JS) : P B := locally (stmts' f c last later b)
partial def stmts' (f : Fn') (c : Env) (last : Tail) (later : List String) : List JS → P B
  | [] => return block []
  | .const x t e :: rest => do
    let reads := live f.loop later rest
    let c' := { c with busy := c.pins (reads.filter (· != x)) }
    -- a part of another value that keeps its place is borrowed
    let r := root e
    let stays := match r with | some r => c.refs.contains r || !c.set.contains r | none => false
    if stays && !copy c t && !(e matches .var _) then
      let s := (← expr c' t e).ref
      let pins := match r with | some r => if c.refs.contains r then (c.roots.lookup r).getD [] else [r] | none => []
      let (c, y) ← declare c x t true pins
      return after (.letS y [] (some s)) (← stmts f c last later rest)
    let s ← value c' t e
    let (c, y) ← declare c x t false
    let ty ← if e matches .null then typeWords (text c.go.types t) else pure []
    return after (.letS y ty (some s)) (← stmts f c last later rest)
  | .decl x t :: .block b :: rest => do
    let (pre, fin) := (b.dropLast, b.getLast?.toList)
    let ys := pre.flatMap declares
    if giving x b && !ys.contains x && ys.all (fun y => !(live f.loop later rest).contains y) then
      stmts f c last later (pre ++ .decl x t :: fin ++ rest)
    else declared f c last later x t (.block b :: rest)
  | .decl x t :: .set y e :: rest =>
    if x == y then stmts f c last later (.const x t e :: rest) else declared f c last later x t (.set y e :: rest)
  | .decl x t :: st :: rest => do
    if giving x [st] then
      let reads := live f.loop later rest
      let saved := (← get).temps
      -- its other variables are gone when it has its value
      let (c', _) ← declare c x t false
      let b ← stmts f c' (.gives x) reads [st]
      modify ({ · with temps := saved })
      let (c, y) ← declare (past c st) x t false
      return after (.letS y [] (some (asValue b))) (← stmts f c last later rest)
    else declared f c last later x t (st :: rest)
  | .decl x t :: rest => declared f c last later x t rest
  | .set x e :: rest => do
    let some t := c.go.tys.lookup x | throw x
    let c' := { c with busy := c.pins ((live f.loop later rest).filter (· != x)) }
    if rest.isEmpty && last == .gives x then return gives (← value c' t e)
    let s ← if c.refs.contains x then (do return (← expr c' t e).ref) else value c' t e
    return after (.assign (← look (c.go.name x)) s) (← stmts f { c with go := c.go.forget x } last later rest)
  | .ret e :: _ => do
    let s ← value { c with busy := [] } f.ret e
    return if last == .result then gives s else block [.run (.ret s)]
  | .cont :: _ => return block (if last == .round then [] else [.run .cont])
  | .block b :: rest => return andThen (← stmts f c (last.no !rest.isEmpty) (live f.loop later rest) b) (← stmts f (past c (.block b)) last later rest)
  | .ifS q a b :: rest => do
    let on := TypeScript.leaves a && b.isEmpty
    let la := last.no !rest.isEmpty
    let reads := live f.loop later rest
    let more (c : Env) : P B := stmts f (if on then c else past c (.ifS q a b)) last later rest
    let c' := { c with busy := c.pins (live f.loop reads a ++ live f.loop reads b) }
    let q := norm c q
    match ← ctorTest c q with
    | some (e, k, yes) => do
      let test := (← expr c' boolTy q).e
      let test' := (← expr c' boolTy (norm c (.not q))).e
      let x := (← expr c' (← c.type e) e).ref
      if yes then
        let (a, p, names) ← named c e k fun c => stmts f c (la.no on) reads a
        let t (b : Option B) : Read.St := .run (if names then .ifLet p x a b else .ifE test a b)
        if on then return after (t none) (← assuming f c last later [(false, q)] rest)
        return after (t (orElse (← assuming f c la reads [(false, q)] b))) (← more c)
      let a ← assuming f c (la.no on) reads [(true, q)] a
      let (b', p, names) ← named c e k fun c => if on then more c else stmts f c la reads b
      if on then return after (if names then .letElse p x a else .run (.ifE test a none)) b'
      return after (.run (if names then .ifLet p x b' (orElse a) else .ifE test' b' (orElse a))) (← more c)
    | none => do
      let test ← value c' boolTy q
      let a ← assuming f c (la.no on) reads [(true, q)] a
      if on then return after (.run (.ifE test a none)) (← assuming f c last later [(false, q)] rest)
      return after (.run (.ifE test a (orElse (← assuming f c la reads [(false, q)] b)))) (← more c)
  | .switch k cs d :: rest => do
    let la := last.no !rest.isEmpty
    let reads := live f.loop later rest
    let c' := { c with busy := c.pins (cs.flatMap (live f.loop reads ·.2) ++ live f.loop reads d) }
    let other ← assuming f c la reads (cs.map fun (n, _) => (false, .eqs k n)) d
    -- on one line if that is not long
    let arm (ps : List Pat) (b : B) : RE :=
      let short := match b.lines with | [l] => l.length + (Read.patsText ps).length ≤ 100 | _ => false
      match b with
      | .mk [.run (.ret e)] none => if short then .ret e else .block b
      | .mk [] (some e) => if short && la matches .result | .gives _ then e else .block b
      | b => .block b
    let (x, arms, others, data, t) ← match k with
      | .mem e "tag" => do
        let t ← c.type e
        let data ← c.data t
        let arms ← cs.mapM fun (n, b) => return (n, ← named c e n fun c => stmts f c la reads b)
        let arms := arms.filter fun (_, b, _, names) => names || !same b other
        let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
        pure ((← expr c' t e).ref, arms.map (fun (_, b, p, names) => (p, b, names)), others, data, some e)
      | k => do
        let t ← c.type k
        let data ← c.data t
        let arms ← cs.mapM fun (n, b) => return (n, ← stmts f c la reads b)
        let arms := arms.filter fun a => !same a.2 other
        let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
        pure ((← expr c' t k).read, arms.map (fun (n, b) => (name data n, b, false)), others, data, none)
    -- cases that do the same are written together
    let arms := arms.foldl (init := ([] : List (List Pat × B × Bool))) fun gs (p, b, names) =>
      if !names && gs.any (fun g => !g.2.2 && same g.2.1 b) then gs.map fun g => if !g.2.2 && same g.2.1 b then (g.1 ++ [p], b, false) else g
      else gs ++ [([p], b, names)]
    let final ← match others, t with
      | [], _ => pure []
      | [n], some e => do
        let (b, p, _) ← named c e n fun c => stmts f c la reads ((cs.lookup n).getD d)
        pure [([p], b, true)]
      | [n], none => pure [([name data n], other, false)]
      | _, _ => pure [([.wild], other, false)]
    let alone := arms.isEmpty
    let arms := arms ++ final
    let more ← stmts f (past c (.switch k cs d)) last later rest
    if alone then return andThen other more
    -- which of two
    if let [(ps, .mk [] (some (.path [a])), false), (_, .mk [] (some (.path [b])), false)] := arms then
      if la != .round && (a, b) == ("true", "false") then return andThen (gives (.isMatch x ps)) more
      if la != .round && (a, b) == ("false", "true") then return andThen (gives (not (.isMatch x ps))) more
    return after (.run (.matchE x (arms.map fun (ps, b, _) => (ps, arm ps b)))) more
where name (d : Data) (n : String) : Pat := .path ((variant d n).splitOn "::")

partial def declared (f : Fn') (c : Env) (last : Tail) (later : List String) (x : String) (t : Ty) (rest : List JS) : P B := do
  let (c, y) ← declare c x t false
  return after (.letS y (← typeWords (text c.go.types t)) none) (← stmts f c last later rest)

/-- `b` where each of `qs` is what it says: values whose constructors that settles get names for their fields. -/
partial def assuming (f : Fn') (c : Env) (last : Tail) (later : List String) (qs : List (Bool × JE)) (b : List JS) : P B := do
  let c' := qs.foldl (fun c (v, q) => c.learn v q) c
  let paths := (qs.flatMap fun (v, q) => let s := says v (norm c q); s.1 ++ s.2).map (·.1)
  let rec go (c' : Env) (seen : List String) : List JE → P B
    | [] => stmts f c' last later b
    | e :: es => do
      let some p := pathKey e | go c' seen es
      if seen.contains p then return ← go c' seen es
      let t ← c'.type e
      let .data l := t | go c' seen es
      let some d := c.go.types.lookup l | go c' seen es
      if (c.go.known d e).isSome then return ← go c' (p :: seen) es
      let some k := c'.go.known d e | go c' (p :: seen) es
      let (b, pat, names) ← named c' e k.ctor fun c => go c (p :: seen) es
      if !names then return b
      return after (.letElse pat (← expr { c' with busy := [] } t e).ref (gives .unreachable)) b
  go c' [] paths
end

/-! ## Modules -/

partial def rustType (t : Expr) (mirrors : List Name := []) : MetaM String := do
  if (← whnfR (noId t)).isForall then
    return ← forallTelescope (← whnfR (noId t)) fun xs b => do
      return s!"&dyn Fn({", ".intercalate (← xs.toList.mapM fun x => do rustType (← inferType x) mirrors)}) -> {← rustType b mirrors}"
  let t ← whnfR (noId t)
  let args := t.getAppArgs
  let of (n : String) (as : List Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.mapM fun a => rustType a mirrors)}>"
  match t.getAppFn.constName? with
  | some ``Nat => return "Nat" | some ``Int => return "Int"
  | some ``UInt64 => return "u64" | some ``UInt8 => return "u8" | some ``UInt16 => return "u16" | some ``UInt32 => return "u32"
  | some ``Char => return "char" | some ``String => return "String" | some ``Bool => return "bool"
  | some ``List => of "rt::List" [args[0]!]
  | some ``Array => of "rt::Array" [args[0]!]
  | some ``Option => of "Option" [args[0]!]
  | some ``Prod => return s!"({← rustType args[0]! mirrors}, {← rustType args[1]! mirrors})"
  | some ``Map => of "rt::Map" [args[0]!, args[1]!]
  | some ``Set => of "rt::Set" [args[0]!]
  | some c =>
    let args ← typeArgs t
    let nm := if mirrors.contains c then withCore (typeName c.getString!) else typeName c.getString!
    if args.isEmpty then return nm else of nm args
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    throwError "no Rust type for{indentExpr t}"

/-- The types that a value of type `t` has values of without a pointer between: a type of Rust's has a size, so one that is found in a
field of its own has the field behind a pointer. -/
partial def heldIn (t : Expr) (seen : List Name := []) : MetaM (List Name) := do
  let t ← whnf t
  let some c := t.getAppFn.constName? | return seen
  let some (.inductInfo iv) := (← getEnv).find? c | return seen
  if [``List, ``Array, ``Map, ``Set].contains c then return seen
  let mut seen := seen
  for a in ← typeArgs t do seen ← heldIn a seen
  if seen.contains c then return seen
  seen := c :: seen
  for k in iv.ctors do
    seen ← forallTelescope (← getConstInfo k).type fun ys _ => do
      (← Leanto.Frontend.dataOf k (ys.toList.drop iv.numParams)).foldlM (fun seen y => do heldIn (← inferType y) seen) seen
  return seen

/-- For each constructor of `c`, whether each field is behind a pointer. -/
def pointers (c : Name) : MetaM (List (List Bool)) := do
  let some (.inductInfo iv) := (← getEnv).find? c | return []
  iv.ctors.mapM fun k => do forallTelescope (← getConstInfo k).type fun ys _ => do
    (← Leanto.Frontend.dataOf k (ys.toList.drop iv.numParams)).mapM fun y => do return (← heldIn (← inferType y)).contains c

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let full ← rustType e mirrors
  let (base, args) := match full.splitOn "<" with
    | [a] => (a, "")
    | a :: r => (a, "<" ++ "<".intercalate r)
    | [] => ("?", "")
  let kind : Kind := match e.getAppFn.constName? with
    | some ``List => .list | some ``Map => .map | some ``Set => .set | some ``Option => .opt | some ``Prod => .pair | _ => .user
  let boxed ← match e.getAppFn.constName? with
    | some c => if kind == .user then pure ((t.ctors.zip (← pointers c)).flatMap fun ((k, fs), bs) => (fs.zip bs).filterMap fun ((f, _), b) => if b then some (k, f) else none) else pure []
    | none => pure []
  return { kind, shape := s, base, args, ctors := t.ctors, boxed }

/-! ## Host-shaped boundaries (see TSPrint's boundary section) -/

partial def exprNeedsConvRs (mirrors : List Name) (t : Expr) : Bool :=
  match t.getAppFn.constName? with
  | some ``List => true
  | some c => mirrors.contains c || t.getAppArgs.any (exprNeedsConvRs mirrors)
  | none => t.getAppArgs.any (exprNeedsConvRs mirrors)

partial def rustHostType (t : Expr) (mirrors : List Name) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"&dyn Fn({", ".intercalate (← xs.toList.mapM fun x => do rustHostType (← inferType x) mirrors)}) -> {← rustHostType b mirrors}"
  let args := t.getAppArgs
  let of (n : String) (as : List Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.mapM fun a => rustHostType a mirrors)}>"
  match t.getAppFn.constName? with
  | some ``Nat => return "Nat" | some ``Int => return "Int"
  | some ``UInt64 => return "u64" | some ``UInt8 => return "u8" | some ``UInt16 => return "u16" | some ``UInt32 => return "u32"
  | some ``Char => return "char" | some ``String => return "String" | some ``Bool => return "bool"
  | some ``List => of "Vec" [args[0]!]
  | some ``Array => if exprNeedsConvRs mirrors args[0]! then of "Vec" [args[0]!] else of "rt::Array" [args[0]!]
  | some ``Option => of "Option" [args[0]!]
  | some ``Prod => return s!"({← rustHostType args[0]! mirrors}, {← rustHostType args[1]! mirrors})"
  | some ``Map | some ``Set => rustType t mirrors
  | some c =>
    let targs ← typeArgs t
    let nm := typeName c.getString!
    if targs.isEmpty then return nm
    return s!"{nm}<{", ".intercalate (← targs.mapM fun a => rustHostType a mirrors)}>"
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    return ← rustType t mirrors

/-! ## What freeing has to know of the types -/

structure Typed where
  nodes : List Free.Node := []
  /-- the Lean types of the nodes, by their keys -/
  lean : List (String × Name) := []

mutual
/-- What a field of type `t` holds, as `rustType` writes it, and as `rustHostType` does if `host`. -/
partial def slotOf (st : St) (mirrors : List Name) (host : Bool) (t : Expr) : StateT Typed MetaM Free.Slot := do
  let t ← whnfR (noId t)
  let args := t.getAppArgs
  let at_ (i : Nat) := slotOf st mirrors host args[i]!
  -- (the host's maps and sets are the runtime's)
  let core (i : Nat) := slotOf st mirrors false args[i]!
  if t.isForall then return .leaf "fn" none
  let text : StateT Typed MetaM String := do if host then rustHostType t mirrors else rustType t mirrors
  match t.getAppFn.constName? with
  | some ``Nat => return .leaf "Nat" (some "Nat::ZERO")
  | some ``Int => return .leaf "Int" (some "Int::ZERO")
  | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 => return .leaf (← text) (some "0")
  | some ``Char => return .leaf "char" (some "'\\0'")
  | some ``String => return .leaf "String" (some "String::new()")
  | some ``Bool => return .leaf "bool" (some "false")
  | some ``List => do
    let a ← at_ 0
    return if host then .vec a else .list a
  | some ``Array => do
    let a ← at_ 0
    return if host && exprNeedsConvRs mirrors args[0]! then .vec a else .array a
  | some ``Option => return .option (← at_ 0)
  | some ``Prod => return .pair (← at_ 0) (← at_ 1)
  | some ``Map => return .map (← core 0) (← core 1)
  | some ``Set => return .set (← core 0)
  | some c => nodeOf st mirrors host c t (← text) false
  | none => return .leaf (← text) none
/-- The node of the type `t`, which is `c` at some arguments, written `key`; `decl`: at its own parameters. -/
partial def nodeOf (st : St) (mirrors : List Name) (host : Bool) (c : Name) (t : Expr) (key : String) (decl : Bool) : StateT Typed MetaM Free.Slot := do
  let some (.inductInfo iv) := (← getEnv).find? c | return .leaf key none
  let some ti := st.types.find? (·.lean.isAppOf c) | return .leaf key none
  if let some n := Free.node? (← get).nodes key then
    if decl && !n.decl then modify fun d => { d with nodes := d.nodes.map fun m => if m.key == key then { m with decl := true } else m }
    return .data key
  let path := (key.splitOn "<").headD key
  let struct := TypeScript.shapeOf ti matches .struct
  let n : Free.Node := { key, path, generics := (key.drop path.length).toString, struct, ctors := [], decl, here := !st.omitTypes.contains c }
  modify fun d => { nodes := d.nodes ++ [n], lean := d.lean ++ [(key, c)] }
  let params := t.getAppArgs.extract 0 iv.numParams
  let ctors ← (iv.ctors.zip (ti.ctors.zip (← pointers c))).mapM fun (cn, (k, fs), bs) => do
    let ci ← getConstInfo cn
    let type ← instantiateForall (ci.instantiateTypeLevelParams t.getAppFn.constLevels!) params
    let types ← (forallTelescope type fun ys _ => do (← Leanto.Frontend.dataOf cn ys.toList).mapM fun y => inferType y : MetaM (List Expr))
    -- (the fields' types name no other field)
    let fields ← (fs.zip (types.zip bs)).mapM fun ((f, _), y, b) => do
      let s ← slotOf st mirrors host y
      return (safe f, if b then Free.Slot.boxed s else s)
    return ({ name := if struct then "" else variantName k, fields } : Free.Ctor)
  modify fun d => { d with nodes := d.nodes.map fun m => if m.key == key then { m with ctors } else m }
  return .data key
end

/-- The types that the file declares, those that it takes from another, and all that they name. -/
def typed (st : St) (mirrors : List Name) : MetaM Typed := do
  let one (c : Name) (host : Bool) : StateT Typed MetaM Unit := do
    let some (.inductInfo iv) := (← getEnv).find? c | return
    let some _ := st.types.find? (·.lean.isAppOf c) | return
    forallBoundedTelescope iv.type iv.numParams fun xs _ => do
      let t := mkAppN (mkConst c (iv.levelParams.map mkLevelParam)) xs
      let key ← if host then rustHostType t mirrors else rustType t mirrors
      discard <| nodeOf st mirrors host c t key true
  let here ← usedTypes st
  let omitted := st.omitTypes.filter fun c => st.types.any (·.lean.isAppOf c)
  let all : StateT Typed MetaM Unit := do
    for c in here.toList ++ omitted do
      one c false
      if mirrors.contains c && !st.twinTypes.contains c then one c true
  return (← all.run {}).2

/-- The items that free the file's values without nesting, and the Lean types whose freeing nests all the same. -/
def freeing (st : St) (mirrors : List Name) : MetaM (List (List String) × List Name) := do
  let d ← typed st mirrors
  return (Free.blocks d.nodes, (Free.nesting d.nodes).filterMap fun k => d.lean.lookup k)

/-- The Rust declaration of a user's type. -/
def declType (st : St) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM (List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return TypeScript.tyVar (← x.fvarId!.getUserName)
  let n0 := variantName c.getString! ++ (if host then "" else if mirrors.contains c then "Core" else "")
  let n := if reservedTypes.contains n0 then n0 ++ "_" else n0
  let ps := if params.isEmpty then "" else s!"<{", ".intercalate params}>"
  let ctors ← (iv.ctors.zip (ti.ctors.zip (← pointers c))).mapM fun (cn, (k, fs), bs) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← ((← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).zip bs).mapM fun (y, b) => do
        let t ← if host then rustHostType (← inferType y) mirrors else rustType (← inferType y) mirrors
        return if b then s!"{"::".intercalate arc}<{t}>" else t
      let fs := fs.map fun (f, _) => safe f
      distinct s!"{n}.{k}" fs
      return (variantName k, (fs.zip ts).map fun (f, t) => s!"{f}: {t}")
  distinct n (ctors.map (·.1))
  let derive (copy : Bool) := s!"#[derive(Clone, {if copy then "Copy, " else ""}Debug, PartialEq, Eq)]"
  match TypeScript.shapeOf ti with
  | .enum => return [derive true, s!"pub enum {n} \{"] ++ ctors.map (fun (k, _) => s!"    {k},") ++ ["}"]
  | .struct => return [derive false, s!"pub struct {n}{ps} \{"] ++ ((ctors.map (·.2)).headD []).map (fun f => s!"    pub {f},") ++ ["}"]
  | _ => return [derive false, s!"pub enum {n}{ps} \{"] ++ ctors.flatMap (fun (k, fs) => if fs.isEmpty then [s!"    {k},"] else inner (lines ((fun h as => Read.list (h ++ " ") "{" "}" as " ") k fs ++ ","))) ++ ["}"]

/-- The types that a type's fields name. -/
partial def labelsIn : Ty → List String
  | .data l => [l]
  | .arr t => labelsIn t
  | _ => []

/-- The types of `D` that are made of themselves. -/
def cyclic (D : Types) : List String :=
  let next (l : String) : List String := ((D.lookup l).map fun d => d.ctors.flatMap fun c => c.2.flatMap fun f => labelsIn f.2).getD []
  -- (each step adds what is one further; there are no more steps than types)
  let reach (l : String) : List String :=
    (List.range D.length).foldl (fun seen _ => (seen ++ seen.flatMap next).eraseDups) (next l).eraseDups
  (D.map (·.1)).filter fun l => (reach l).contains l

/-- Every option is `None` or `Some`, and Rust has both `if` as an expression and a copy with changes, but not of a value
that has an `impl Drop`. -/
def cfgOf (st : St) (wrapped : List String := []) : Cfg :=
  let C := Go.cfgOf st wrapped
  { C with forms := true, whole := cyclic C.D }

/-- The Lean types whose freeing nests, in the file of `roots`. -/
def nests (st : St) (roots : List Name) : MetaM (List Name) := do
  return (← freeing st (← plan st roots "Rust" (cfgOf st)).mirrorNames).2

def shortRsB (l : String) : String := typeName (TypeScript.headOfB l)

partial def coreTyStrRs (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .fn .. => let (as, r) := t.uncurry; s!"&dyn Fn({", ".intercalate (as.map (coreTyStrRs st all mirrors))}) -> {coreTyStrRs st all mirrors r}"
  | .nat => "Nat"
  | .int => "Int"
  | .u 64 => "u64"
  | .u 32 => "u32"
  | .u 16 => "u16"
  | .u 8 => "u8"
  | .u w => s!"u{w}"
  | .char => "char"
  | .str => "String"
  | .arr α => s!"rt::Array<{coreTyStrRs st all mirrors α}>"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"rt::List<{coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Option" then s!"Option<{coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Pair" then
      s!"({coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)})"
    else if TypeScript.headOfB l == "Map" then
      s!"rt::Map<{coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else if TypeScript.headOfB l == "Set" then s!"rt::Set<{coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Bool" then "bool"
    else
      let nm := if mirrors.contains l || mirrors.contains ((l.splitOn "<").headD l) then withCore (shortRsB l) else shortRsB l
      match TypeScript.labelArgsB l with
      | [] => nm
      | args => s!"{nm}<{", ".intercalate (args.zipIdx.map fun (_, i) => coreTyStrRs st all mirrors (TypeScript.elemTyB st all l i))}>"

partial def hostTyStrRs (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"Vec<{hostTyStrRs st all mirrors α}>" else coreTyStrRs st all mirrors t
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"Vec<{hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Option" then s!"Option<{hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Pair" then
      s!"({hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)})"
    else if TypeScript.headOfB l == "Except" then
      s!"Except<{hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else
      match TypeScript.labelArgsB l with
      | [] => if mirrors.contains l then shortRsB l else coreTyStrRs st all mirrors t
      | args => s!"{shortRsB l}<{", ".intercalate (args.zipIdx.map fun (_, i) => hostTyStrRs st all mirrors (TypeScript.elemTyB st all l i))}>"
  | _ => coreTyStrRs st all mirrors t

/-- A field in a struct expression: `f` alone when its value is the variable `f` (clippy). -/
def rsField (f e : String) : String := if e == f then f else s!"{f}: {e}"
/-- A closure of `x` whose body is `e`: the function itself when `e` only calls one on `x` (clippy). -/
def rsFn (x e : String) : String :=
  let f := (e.dropEnd (x.length + 2)).toString
  if e.endsWith s!"({x})" && !f.isEmpty && f.all (fun c => c.isAlphanum || c == '_' || c == ':') then f
  else s!"|{x}| {e}"

partial def toCoreERs (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"rt::Array::from({v}.into_iter().map({rsFn "a" (toCoreERs st all mirrors α "a")}).collect::<Vec<_>>())" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"rt::list_of(&rt::Array::from({v}.into_iter().map({rsFn "a" (toCoreERs st all mirrors α "a")}).collect::<Vec<_>>()))" else s!"rt::list_of(&rt::Array::from({v}))"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"{v}.map({rsFn "x" (toCoreERs st all mirrors α "x")})" else v
    else if TypeScript.headOfB l == "Pair" then
      s!"({toCoreERs st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".0")}, {toCoreERs st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".1")})"
    else if mirrors.contains l then s!"{uncap (shortRsB l)}FromHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"to_core{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostERs (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"{v}.iter().map(|a| {toHostERs st all mirrors α "a.clone()"}).collect::<Vec<_>>()" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"rt::array(&{v}).iter().map(|a| {toHostERs st all mirrors α "a.clone()"}).collect::<Vec<_>>()" else s!"rt::array(&{v}).to_vec()"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.needsConvB st all mirrors α then s!"{v}.map({rsFn "x" (toHostERs st all mirrors α "x")})" else v
    else if TypeScript.headOfB l == "Pair" then
      s!"({toHostERs st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".0")}, {toHostERs st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".1")})"
    else if mirrors.contains l then s!"{uncap (shortRsB l)}ToHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"to_host{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOneRsText (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List String :=
  let k := TypeScript.convKeyB t
  match t with
  | .data l =>
    if TypeScript.headOfB l == "Except" then
      let eh := hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)
      let ec := coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 0)
      let ah := hostTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)
      let ac := coreTyStrRs st all mirrors (TypeScript.elemTyB st all l 1)
      let eCore := "Except" ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      [s!"fn to_core{k}(v: Except<{eh}, {ah}>) -> {eCore}<{ec}, {ac}> \{",
        "    match v {",
        s!"        Except::Ok \{ a } => {eCore}::Ok \{ a: {toCoreERs st all mirrors (TypeScript.elemTyB st all l 1) "a"} },",
        s!"        Except::Error \{ a } => {eCore}::Error \{ a },",
        "    }",
        "}", "",
        s!"fn to_host{k}(v: {eCore}<{ec}, {ac}>) -> Except<{eh}, {ah}> \{",
        "    match v {",
        s!"        {eCore}::Ok \{ a } => Except::Ok \{ a: {toHostERs st all mirrors (TypeScript.elemTyB st all l 1) "a"} },",
        s!"        {eCore}::Error \{ a } => Except::Error \{ a },",
        "    }",
        "}", ""]
    else
      match TypeScript.tyInfoOfB st l with
      | some ti =>
        if !(mirrors.contains l) && (TypeScript.shapeOf ti matches .struct | .union) then
          match TypeScript.shapeOf ti with
          | .struct =>
            let fs := ti.ctors.head!.2
            let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}: {toCoreERs st all mirrors ft (s!"v.{safe f}")}")
            let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}: {toHostERs st all mirrors ft (s!"v.{safe f}")}")
            let ctLit := match (coreTyStrRs st all mirrors t).splitOn "<" with
              | [] => coreTyStrRs st all mirrors t
              | b :: r => b ++ "::<" ++ "<".intercalate r
            let htLit := match (hostTyStrRs st all mirrors t).splitOn "<" with
              | [] => hostTyStrRs st all mirrors t
              | b :: r => b ++ "::<" ++ "<".intercalate r
            [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
              s!"    {ctLit} \{{fh}}",
              "}", "",
              s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
              s!"    {htLit} \{{fc}}",
              "}", ""]
          | .union =>
            let coreShort := if mirrors.contains ((l.splitOn "<").headD l) then withCore (shortRsB l) else shortRsB l
            let fh := ti.ctors.map fun (cn, fs) =>
              if fs.isEmpty then s!"        {shortRsB l}::{variantName cn} => {coreShort}::{variantName cn},"
              else s!"        {shortRsB l}::{variantName cn} \{{", ".intercalate (fs.map (safe ·.1))} } => {coreShort}::{variantName cn} \{{", ".intercalate (fs.map fun (f, ft) => rsField (safe f) (toCoreERs st all mirrors ft (safe f))) } },"
            let fc := ti.ctors.map fun (cn, fs) =>
              if fs.isEmpty then s!"        {coreShort}::{variantName cn} => {shortRsB l}::{variantName cn},"
              else s!"        {coreShort}::{variantName cn} \{{", ".intercalate (fs.map (safe ·.1))} } => {shortRsB l}::{variantName cn} \{{", ".intercalate (fs.map fun (f, ft) => rsField (safe f) (toHostERs st all mirrors ft (safe f))) } },"
            [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
              "    match v {"] ++ fh ++
              ["    }", "}", "",
               s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
               "    match v {"] ++ fc ++
              ["    }", "}", ""]
          | _ =>
            [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
              s!"    {toCoreERs st all mirrors t "v"}",
              "}", "",
              s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
              s!"    {toHostERs st all mirrors t "v"}",
              "}", ""]
        else
          [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
            s!"    {toCoreERs st all mirrors t "v"}",
            "}", "",
            s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
            s!"    {toHostERs st all mirrors t "v"}",
            "}", ""]
      | none =>
        [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
          s!"    {toCoreERs st all mirrors t "v"}",
          "}", "",
          s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
          s!"    {toHostERs st all mirrors t "v"}",
          "}", ""]
  | _ =>
      [s!"fn to_core{k}(v: {hostTyStrRs st all mirrors t}) -> {coreTyStrRs st all mirrors t} \{",
        s!"    {toCoreERs st all mirrors t "v"}",
        "}", "",
        s!"fn to_host{k}(v: {coreTyStrRs st all mirrors t}) -> {hostTyStrRs st all mirrors t} \{",
        s!"    {toHostERs st all mirrors t "v"}",
        "}", ""]

def splitConvRs (n1 n2 : String) (lines : List String) : List (String × List String) :=
  let (a, b) := lines.span (· != "")
  [(n1, a), (n2, b.drop 1)]

def convOneRs (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List (String × List String) :=
  splitConvRs s!"to_core{TypeScript.convKeyB t}" s!"to_host{TypeScript.convKeyB t}" (convOneRsText st all mirrors t)

def convDeclsRs (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List (String × List String) :=
  let needs := (TypeScript.walkTysB st boundary).filter fun t =>
    TypeScript.needsConvB st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let es := convOneRs st all mirrors t
    let fresh := es.filter (fun e => !seen.contains e.1)
    (fresh.map (·.1) ++ seen, out ++ fresh)) ([], [])).2

def mirrorConvDeclRsText (st : St) (all : List Ty) (mirrors : List String) (l : String) : List String :=
  match TypeScript.tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortRsB l
    let un := uncap nm
    match TypeScript.shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}: {toCoreERs st all mirrors ft (s!"v.{safe f}")}")
      let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{safe f}: {toHostERs st all mirrors ft (s!"v.{safe f}")}")
      [s!"fn {un}FromHost(v: {nm}) -> {withCore nm} \{",
        s!"    {withCore nm} \{{fh}}",
        "}", "",
        s!"fn {un}ToHost(v: {withCore nm}) -> {nm} \{",
        s!"    {nm} \{{fc}}",
        "}", ""]
    | .union =>
      let fh := ti.ctors.map fun (cn, fs) =>
        if fs.isEmpty then s!"        {nm}::{variantName cn} => {withCore nm}::{variantName cn},"
        else s!"        {nm}::{variantName cn} \{{", ".intercalate (fs.map (safe ·.1) )} } => {withCore nm}::{variantName cn} \{{", ".intercalate (fs.map fun (f, ft) => rsField (safe f) (toCoreERs st all mirrors ft (safe f))) } },"
      let fc := ti.ctors.map fun (cn, fs) =>
        if fs.isEmpty then s!"        {withCore nm}::{variantName cn} => {nm}::{variantName cn},"
        else s!"        {withCore nm}::{variantName cn} \{{", ".intercalate (fs.map (safe ·.1) )} } => {nm}::{variantName cn} \{{", ".intercalate (fs.map fun (f, ft) => rsField (safe f) (toHostERs st all mirrors ft (safe f))) } },"
      [s!"fn {un}FromHost(v: {nm}) -> {withCore nm} \{",
        "    match v {"] ++ fh ++
        ["    }", "}", "",
         s!"fn {un}ToHost(v: {withCore nm}) -> {nm} \{",
         "    match v {"] ++ fc ++
        ["    }", "}", ""]
    | _ => []

def mirrorConvDeclRs (st : St) (all : List Ty) (mirrors : List String) (l : String) : List (String × List String) :=
  splitConvRs s!"{uncap (shortRsB l)}FromHost" s!"{uncap (shortRsB l)}ToHost" (mirrorConvDeclRsText st all mirrors l)

def mirrorConvDeclsRs (st : St) (all : List Ty) (mirrors : List String) : List (String × List String) :=
  mirrors.flatMap (mirrorConvDeclRs st all mirrors)

/-- A parameter of `c` that no field has a value of, but as a parameter of `c` itself: Rust refuses such a type. -/
def phantom? (c : Name) : MetaM (Option Name) := do
  let some (.inductInfo iv) := (← getEnv).find? c | return none
  forallBoundedTelescope iv.type iv.numParams fun ps _ => do
    let mut used : List Expr := []
    for cn in iv.ctors do
      let ct ← instantiateForall (← inferType (← mkConstWithLevelParams cn)) ps
      used := used ++ (← forallTelescope ct fun ys _ => ys.toList.mapM fun y => do
        return (← inferType y).replace fun e => if e.getAppFn.constName?.any iv.all.contains then some (mkConst ``Unit) else none)
    let some p := ps.find? fun p => !used.any (·.containsFVar p.fvarId!) | return none
    return some (← p.fvarId!.getUserName)

/-- The module's text, and each exported function's public name with how each parameter
is passed. `Gen`'s schema uses the same list. `look` sees each function's text: the tests look at more. -/
def moduleText (st : St) (roots : List Name) (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  let plan ← plan st roots "Rust" (cfgOf st)
  let allTysB := plan.tys; let mirrorsB := plan.mirrors; let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  let types ← usedTypes st
  -- (a type with a host twin prints as `<Name>Core`, its twin as `<Name>`)
  distinct "types" ((types.toList.filter (!st.twinTypes.contains ·)).map fun c => typeName c.getString!)
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "///" else s!"/// {l}"
  for c in types.filter (!st.twinTypes.contains ·) do
    if let some p ← phantom? c then
      throwError "{c}: no field has a value of its parameter `{p}`, and Rust doesn't take such a type: leave the parameter out"
  let ds ← types.toList.mapM fun c => do
    let d ← declType st c mirrorNamesB
    if d.isEmpty then return d
    let md ← if mirrorNamesB.contains c && !st.twinTypes.contains c then declType st c mirrorNamesB true else pure []
    return comment (← TypeScript.docOf c) ++ d ++ md
  let isRoot := isRoot st roots
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then safe f.name ++ "_core" else safe f.name
    fns := fns ++ [(f.name, freeName (keywords ++ fns.map (·.2)) base)]
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (keywords ++ fns.map (·.2) ++ acc.map (·.2)) (safe f.name))]) []
  let env : Env := { go := { types := ("Bool", { kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors }) :: data, sigs := cfg.S, fns }, owns := [], pubs := pubB.map (·.2) }
  -- what a function keeps depends on what the functions that it calls keep
  let owning (owns : List (String × List Bool)) : List (String × List Bool) := js.map fun (f, fn) =>
    let ss := sets fn.body
    let ate := eatsS owns fn.body
    (f, fn.params.map fun x =>
      match ss.filter (·.1 == x) with
      -- a place in a value that the loop walks along
      | [] => !fn.loop && ate.contains x
      | es => !es.all fun (_, e) => root e == some x)
  let owns := (List.range 20).foldl (fun o _ => owning o) []
  let env := { env with owns }
  let convEntriesB := convDeclsRs st allTysB mirrorsB (TypeScript.untwinnedSigTys st isRoot) ++ mirrorConvDeclsRs st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
  let mut out : List (List String) := []
  let mut passes : List (String × List String) := []
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let sigH ← lambdaTelescope f.lean fun xs b => do
      let ps ← xs.toList.mapM fun x => do rustHostType (← inferType x) mirrorNamesB
      return (ps, ← rustHostType (← inferType b) mirrorNamesB)
    let own := (owns.lookup f.name).getD []
    -- a host twin (proved, over arrays), its name, its parameters' ownership, its types
    let twin : Option (String × List Bool × List Ty × Ty) := (st.twins.lookup f.name).bind fun tw =>
      match fns.lookup tw, st.fns.toList.find? (·.name == tw) with
      | some twN, some twF => some (twN, (owns.lookup tw).getD [], twF.sig.1, twF.sig.2)
      | _, _ => none
    -- with a twin: how each argument is passed (a top-level array as a vector, owned when the
    -- core consumes it, else a slice; anything else as the twin takes it)
    let twinPass : Option (List String) := twin.map fun (_, _twOwn, twTs, _) =>
      (List.range twTs.length).map fun i =>
        let tw := twTs[i]!
        match tw with
        | .arr _ => if own.getD i false then "owned" else "slice"
        -- owned when the core consumes it, as without a twin (the wrapper lends it, or
        -- copies it, as the twin takes it)
        | _ => passKind (own.getD i false || copy env tw) tw
    let set := (sets fn.body).map (·.1)
    let go : P (List String) := do
      let (c, ps) ← ((fn.params.zip ts).zip own).foldlM (init := ({ env with set }, [])) fun (c, ps) ((x, t), own) => do
        let own := own || copy c t
        let (c, y) ← declare c x t (!own)
        return (c, ps ++ [s!"{if set.contains x then "mut " else ""}{y}: {if own then text data t else borrowed data t}"])
      let start := if fn.loop then live [] [] fn.body ++ fn.params else []
      let body ← stmts ⟨r, start⟩ c (if fn.loop then .round else .result) [] fn.body
      let name := (fns.lookup f.name).get!
      let head := Read.list s!"{if isRoot f then "pub " else ""}fn {name}" "(" ")" ps
      return Read.lines s!"{head} -> {text data r} \{" ++ inner (Read.Fn.lines ⟨name, [], fn.loop, body⟩) ++ ["}"]
    if isRoot f then
      passes := passes ++ [(f.name,
        if let some ks := twinPass then ks
        else if wrappedB.contains f.name then
          (((fn.params.zip sigH.1).zip (f.sig.1.zip ts)).zip own).map fun (((_, h), ty, t), ow) =>
            if TypeScript.needsConvB st allTysB mirrorsB ty then passConv (ow || copy env ty) h
            else passKind (ow || copy env t) t
        else (fn.params.zip ts).zip own |>.map fun ((_, t), ow) => passKind (ow || copy env t) t)]
    match go.run {} with
    | .ok (t, _) =>
      look { types := env.go.types, sigs := cfg.S, fns, field := safe, variant := variantName, used := env.pubs } f.name fn ("\n".intercalate t)
      out := out ++ [comment (← TypeScript.fnDoc st roots f) ++ t]
      if wrappedB.contains f.name then
        let toCoreName (ty : Ty) : String := match ty with
          | .data l => if mirrorsB.contains l then s!"{uncap (shortRsB l)}FromHost" else s!"to_core{TypeScript.convKeyB ty}"
          | _ => s!"to_core{TypeScript.convKeyB ty}"
        let toHostName (ty : Ty) : String := match ty with
          | .data l => if mirrorsB.contains l then s!"{uncap (shortRsB l)}ToHost" else s!"to_host{TypeScript.convKeyB ty}"
          | _ => s!"to_host{TypeScript.convKeyB ty}"
        let coreN := (fns.lookup f.name).get!
        let hostOf (ty : Ty) : String := ((f.sig.1.zip sigH.1).lookup ty).getD ""
        -- an argument that is not converted is taken as the core function takes it (borrowed
        -- where it only reads it) and passed on; a converted one is the host's, owned
        let wargs := ((fn.params.zip f.sig.1).zip own).map fun ((p, ty), ow) =>
          if TypeScript.needsConvB st allTysB mirrorsB ty then
            if ow || copy env ty then s!"{toCoreName ty}({safe p})"
            else s!"&{toCoreName ty}({safe p}.{if (hostOf ty).startsWith "Vec<" then "to_vec" else "clone"}())"
          else safe p
        let call := s!"{coreN}({", ".intercalate wargs})"
        let ret := if TypeScript.needsConvB st allTysB mirrorsB f.sig.2 then s!"{toHostName f.sig.2}({call})" else call
        let pubN := (pubB.lookup f.name).getD coreN
        let psH := (((fn.params.zip sigH.1).zip (f.sig.1.zip ts)).zip own).map fun (((p, h), ty, t), ow) =>
          if TypeScript.needsConvB st allTysB mirrorsB ty then
            if passConv (ow || copy env ty) h == "owned" then s!"{safe p}: {h}"
            else if passConv (ow || copy env ty) h == "slice" then s!"{safe p}: &[{(h.drop 4).dropEnd 1}]" else s!"{safe p}: &{h}"
          else s!"{safe p}: {if passKind (ow || copy env t) t == "owned" then text data t else borrowed data t}"
        -- with a host twin: a vector argument moves into an array (a slice is copied), each
        -- other argument goes as the twin takes it, and the twin's array result becomes the
        -- vector (no copy: nothing else holds it)
        let (psH, ret, retH) : List String × String × String := match twin, twinPass with
          | some (twN, twOwn, twTs, twR), some ks =>
            let parts : List (String × String) := (List.range twTs.length).map fun i =>
              let p := safe fn.params[i]!
              let tw := twTs[i]!
              match tw, ks[i]! with
              | .arr e, "owned" =>
                (s!"{p}: Vec<{text data e}>", (if twOwn.getD i false then "" else "&") ++ s!"rt::Array::from({p})")
              | .arr e, _ =>
                (s!"{p}: &[{text data e}]", (if twOwn.getD i false then "" else "&") ++ s!"rt::Array::from({p}.to_vec())")
              | _, k =>
                let tOwned := twOwn.getD i false || copy env tw
                let arg := if (k == "owned") == tOwned then p else if k == "owned" then "&" ++ p else p ++ ".to_owned()"
                (s!"{p}: {if k == "owned" then text data tw else borrowed data tw}", arg)
            let call := s!"{twN}({", ".intercalate (parts.map (·.2))})"
            match twR with
            | .arr e => (parts.map (·.1), s!"rt::into_vec({call})", s!"Vec<{text data e}>")
            | _ => (parts.map (·.1), call, text data twR)
          | _, _ => (psH, ret, sigH.2)
        out := out ++ [[s!"pub fn {pubN}({", ".intercalate psH}) -> {retH} \{", s!"    {ret}", "}"]]
    | .error e => throwError "{f.name}: {e}"
  -- prune converters nothing references (warnings are errors here)
  let corpusB := "\n".intercalate (((ds.filter (!·.isEmpty)).flatten) ++ out.flatten)
  -- a converter is used where it is called, or passed (`map(f)`)
  let mentions (text n : String) : Bool := (text.splitOn (n ++ "(")).length > 1 || (text.splitOn (n ++ ")")).length > 1
  let used0B := (convEntriesB.map (·.1)).filter fun n => mentions corpusB n
  let usedB := (List.range (convEntriesB.length + 1)).foldl (fun used _ =>
    let keptText := "\n".intercalate ((convEntriesB.filter (fun e => used.contains e.1)).flatMap (·.2))
    used ++ (convEntriesB.map (·.1)).filter fun n => !used.contains n && mentions keptText n) used0B
  let convLinesB := (convEntriesB.filter (fun e => usedB.contains e.1)).flatMap (·.2)
  out := (if convLinesB.isEmpty then [] else [convLinesB]) ++ out
  let (free, _) ← freeing st mirrorNamesB
  let body := [""].intercalate (ds.filter (!·.isEmpty) ++ free ++ out)
  let code := body.filter fun l => !l.trimAsciiStart.startsWith "//"
  let has (s : String) : Bool := code.any fun l => (l.splitOn s).length > 1
  let word (s : String) : Bool := code.any fun l => (l.split fun c => !(c.isAlphanum || c == '_')).toList.any (·.toString == s)
  let names := (if has "rt::" then ["self"] else []) ++ (if word "Int" then ["Int"] else []) ++ (if word "Nat" then ["Nat"] else [])
  let imports := if names.isEmpty then [] else if names == ["self"] then ["use crate::rt;", ""] else [s!"use crate::rt::\{{", ".intercalate names}};", ""]
  -- clippy would rather have `map` for `if let Some`, `?` for `let … else`, ranges for two
  -- comparisons and names for long types, and takes a Nat's `a - 1`, which stops at 0, for a
  -- machine number's (int_plus_one): the code says what the proof is about, so these stay
  let pub := (st.fns.toList.filter isRoot).map fun f =>
    (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!, (passes.lookup f.name).getD [])
  return ("\n".intercalate (["// Generated by leanto. Do not edit.",
    "#![allow(clippy::manual_map, clippy::question_mark, clippy::manual_range_contains, clippy::type_complexity, clippy::int_plus_one, clippy::if_same_then_else, clippy::let_and_return, non_snake_case)]"]
    ++ imports ++ body ++ [""]), pub)

open Elab Command in
/-- `#small_rust "file.rs" f g`: prove `f`, `g` and what they call, Lean to Rust, and write the Rust. -/
elab "#small_rust " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← translateAll roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots
  let base := roots.head! ++ `rustModule
  proveAll base st false
  let thms ← TypeScript.proveLang ``rustLang ``rustOK `rust (cfgOf st) base st roots
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Rust, {st.fns.size} functions: {thms}"

end Leanto.Backend.Rust
