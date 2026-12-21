import Leanto.Backend.Rust.RustCheck
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Rust.RustOps
/-!
# The same trees to Rust text, and modules

The trees of Leanto/Verification/JS.lean, with Rust's operations (Leanto/Backend/Rust/RustOps.lean). The text is the Rust that
does what the tree means, which RustCheck.lean checks of every function that a gen writes (the check is trusted, not proved):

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

def charText (quote c : Char) : String :=
  let n := c.toNat
  if c == quote then "\\" ++ c.toString else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if 32 ≤ n && n < 127 then c.toString else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
def quote (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""

def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "    " ++ l
def lines (s : String) : List String := s.splitOn "\n"
def indent (s : String) : String := s.replace "\n" "\n    "

/-- `a, b` between `l` and `r`, on one line if that is not long. -/
def list (head l r : String) (args : List String) (pad : String := "") : String :=
  let one := s!"{head}{l}{pad}{", ".intercalate args}{pad}{r}"
  if args.isEmpty then s!"{head}{l}{r}"
  else if one.length ≤ 100 && !one.contains '\n' then one
  else s!"{head}{l}\n" ++ String.join (args.map fun a => "    " ++ indent a ++ (if a.startsWith ".." then "\n" else ",\n")) ++ r
def call (head : String) (args : List String) : String := list head "(" ")" args
def fields (head : String) (args : List String) : String := list (head ++ " ") "{" "}" args " "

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

/-- The variables that `e` reads. -/
partial def vars : JE → List String
  | .var x => [x]
  | .num .. | .big .. | .str _ | .bool _ | .null => []
  | .ncmp _ a b | .and a b | .or a b => vars a ++ vars b
  | .obj _ es | .arr es | .call _ es | .prim _ es => es.flatMap vars
  | .host f es => vars f ++ es.flatMap vars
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
  | .host _ es => es.flatMap (eats owns true)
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

/-- 0 `if`, 1 `||`, 2 `&&`, 3 comparisons, 5 `^`, 6 `&`, 7 `>>`, 8 `+`, 9 `*`, 10 `as`, 11 `&` `*` `!` `-`, 12 anything closed. -/
abbrev Text := String × Nat
/-- `place`: a value that is somewhere; `ref`: a reference to one; `temp`: a new one. -/
inductive K where | place | ref | temp deriving BEq
structure R where
  s : String
  p : Nat := 12
  k : K := .temp

def R.text (r : R) : Text := (r.s, r.p)
/-- As a reference. -/
def R.ref (r : R) : Text := if r.k == .ref then r.text else (s!"&{paren 11 r.text}", 11)
/-- As something to compare, or to read a field of. -/
def R.read (r : R) : Text := if r.k == .ref then (s!"*{paren 11 r.text}", 11) else r.text
def R.on (r : R) : String := paren 12 r.text

def fresh (c : Env) (x : String) : P String := do
  let y := freeName (keywords ++ c.go.fns.map (·.2) ++ (← get).temps) (safe x)
  modify fun s => { s with temps := y :: s.temps }
  return y

/-- A literal of the operators' own small numbers. -/
def small : JE → Option Text
  | .big i nat => if nat && i < 2 ^ 64 || !nat && -2 ^ 63 ≤ i && i < 2 ^ 63 then some (toString i, if i < 0 then 11 else 12) else none
  | .prim .intOfNat [.big i _] => if i < 2 ^ 63 then some (toString i, 12) else none
  | _ => none

def variant (d : Data) (k : String) : String := s!"{d.base}::{variantName k}"
/-- A pattern of constructor `k` that names the fields `fs`. -/
def pattern (d : Data) (k : String) (fs : List (String × String)) : String :=
  if d.kind == .opt then (if d.ctors.head?.map (·.1) == some k then "None" else s!"Some({(fs.head?.map (·.2)).getD "_"})") else
  match d.ctors.lookup k with
  | some [] | none => variant d k
  | some all =>
    if fs.isEmpty then s!"{variant d k} \{ .. }" else
    let parts := all.filterMap fun (f, _) => (fs.lookup f).map fun y => if y == safe f then y else s!"{safe f}: {y}"
    s!"{variant d k} \{ {", ".intercalate (parts ++ if fs.length < all.length then [".."] else [])} }"

def ifText (q a b : String) : Text :=
  let one := s!"if {q} \{ {a} } else \{ {b} }"
  if one.length ≤ 100 && !one.contains '\n' then (one, 0)
  else (s!"if {q} \{\n    {indent a}\n} else \{\n    {indent b}\n}", 0)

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
def named {α} (c : Env) (e : JE) (k : String) (body : Env → P α) : P (α × String × Bool) := do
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

mutual
/-- `e`, a value of type `t`. -/
partial def expr (c : Env) (t : Ty) (e : JE) : P R := do
  let temp (x : Text) : R := ⟨x.1, x.2, .temp⟩
  match norm c e with
  | .var x => do let y ← look (c.go.name x); use y; return ⟨y, 12, if c.refs.contains x then .ref else .place⟩
  | .big i nat => return if i == 0 then { s := if nat then "Nat::ZERO" else "Int::ZERO" }
    else if (small e).isSome then { s := s!"{if nat then "Nat" else "Int"}::from({i})" } else { s := s!"{if nat then "Nat" else "Int"}::lit(\"{i}\")" }
  | .num n char =>
    if char then return { s := s!"'{charText '\'' (Char.ofNat n)}'" } else return { s := toString n }
  | .str s => match t with
    | .str => return { s := quote s, k := .ref }
    | t => do let d ← c.data t; if d.shape == .enum then return { s := variant d s } else throw "a name of another type"
  | .bool b => return { s := if b then "true" else "false" }
  | .null => do
    match (← c.data t).kind with
    | .list => return { s := "rt::List::new()" } | .map => return { s := "rt::Map::new()" } | _ => return { s := "None" }
  | .obj fs es => do
    let d ← c.data t
    let make (ctor : String) (es : List JE) (k : List (String × String) → String) : P R := do
      let some ts := d.ctors.lookup ctor | throw s!"no constructor {ctor}"
      if ts.length ≠ es.length then throw s!"{d.base}.{ctor}: fields"
      let as ← args c ((ts.zip es).map fun ((_, t), e) => (t, e, true))
      return { s := k ((ts.map (·.1)).zip as) }
    let struct (n : String) (fs : List (String × String)) : String :=
      if fs.isEmpty then n else fields n (fs.map fun (f, a) => if safe f == a then a else s!"{safe f}: {a}")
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
    return { s := call "" (← args c ((ts.zip es).map fun ((_, t), e) => (t, e, true))) }
  | .spread e fs es => do
    let d ← c.data t
    let (.struct, [(_, ts)]) := (d.shape, d.ctors) | throw "a copy of no structure"
    let new := ts.filterMap fun (f, t) => ((fs.zip es).lookup f).map fun e => (f, t, e)
    let as ← args c (new.map (fun (_, t, e) => (t, e, true)) ++ [(t, e, true)])
    let parts := (new.zip as).map fun ((f, _), a) => if safe f == a then a else s!"{safe f}: {a}"
    return { s := fields d.base (if new.length == ts.length then parts else parts ++ [s!"..{as.getLast!}"]) }
  | .mem e f => do
    let t ← c.type e
    let d ← c.data t
    if d.kind == .opt then
      if let some ⟨_, _, some y⟩ := c.go.known d e then
        let y ← look (c.go.name s!"{y}.{f}"); use y; return ⟨y, 12, .ref⟩
    if d.shape == .union then
      let some k := c.go.known d e | throw s!"{f} of {d.base}, whose constructor is not known"
      match k.name with
      | some y => let y ← look (c.go.name s!"{y}.{f}"); use y; return ⟨y, 12, .ref⟩
      | none => return ⟨s!"match {(← expr c t e).ref.1} \{ {pattern d k.ctor [(f, "x")]} => x, _ => unreachable!() }", 0, .ref⟩
    if d.kind == .list then
      if f == "tail" then return { s := s!"{paren 12 (← value c t e)}.tail()" }
      let (e, n) := tails e
      let x := (← expr c t e).on
      return ⟨if n == 0 then s!"{x}.head()" else s!"{x}.nth({n})", 12, .ref⟩
    let x := (← expr c t e).on
    match d.kind with
    | .map => return ⟨s!"{x}.node().{f}", 12, .place⟩
    | .opt => return ⟨s!"{x}.as_ref().unwrap()", 12, .ref⟩
    | _ => return ⟨s!"{x}.{safe f}", 12, .place⟩
  | .idx e i => return ⟨s!"{(← expr c (← c.type e) e).on}.{i}", 12, .place⟩
  | .isNull e => isNull c e false
  | .not (.isNull e) => isNull c e true
  | .eqs (.mem e "tag") s => do
    let t ← c.type e
    let d ← c.data t
    if d.kind == .opt then return { s := s!"{(← expr c t e).on}.{if d.ctors.head?.map (·.1) == some s then "is_none" else "is_some"}()" }
    return { s := s!"matches!({(← expr c t e).ref.1}, {pattern d s []})" }
  | .eqs e s => do let t ← c.type e; return temp (s!"{paren 4 (← expr c t e).read} == {variant (← c.data t) s}", 3)
  | .not (.eqs (.mem e "tag") s) =>
    let d ← c.data (← c.type e)
    if d.kind == .opt then
      if let some (k, _) := d.ctors.find? (·.1 != s) then return ← expr c boolTy (.eqs (.mem e "tag") k)
    return temp (s!"!{(← expr c boolTy (.eqs (.mem e "tag") s)).s}", 11)
  | .not (.eqs e s) => do let t ← c.type e; return temp (s!"{paren 4 (← expr c t e).read} != {variant (← c.data t) s}", 3)
  | .ncmp o a b => plain c o false a b
  | .not (.ncmp o a b) => plain c o true a b
  | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) => compare c .eq true a b
  | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => compare c .lt true a b
  | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => compare c .le true a b
  | .not (.prim .strEq [a, b]) => strEq c true a b
  | .not e => return temp (s!"!{paren 11 (← value c boolTy e)}", 11)
  | .and a b => return temp (s!"{paren 2 (← value { c with busy := c.busy ++ c.pins (vars b) } boolTy a)} && {paren 3 (← value (c.learn true a) boolTy b)}", 2)
  | .or a b => return temp (s!"{paren 1 (← value { c with busy := c.busy ++ c.pins (vars b) } boolTy a)} || {paren 2 (← value (c.learn false a) boolTy b)}", 1)
  | .cond q a b => do
    if let some (x, k, yes) ← ctorTest c (norm c q) then
      let (a, b) := if yes then (a, b) else (b, a)
      let yes' := !yes
      let (a', p, names) ← named c x k fun c => value c t a
      if names then
        let x ← expr { c with busy := c.busy ++ c.pins (vars a ++ vars b) } (← c.type x) x
        return temp (ifText s!"let {p} = {x.ref.1}" a'.1 (← value (c.learn yes' q) t b).1)
    let q' ← value { c with busy := c.busy ++ c.pins (vars a ++ vars b) } boolTy q
    return temp (ifText q'.1 (← value (c.learn true q) t a).1 (← value (c.learn false q) t b).1)
  | .call f es => do
    let some (ts, _) := c.go.sigs.lookup f | throw s!"no function {f}"
    let some g := c.go.fns.lookup f | throw s!"no function {f}"
    let own := (c.owns.lookup f).getD []
    return { s := call g (← args c ((ts.zip es).zipIdx.map fun ((t, e), i) => (t, e, own[i]?.getD false || copy c t))) }
  | .host f es => do
    let ft ← c.type f
    let (ts, _) := ft.uncurry
    let fx ← expr c ft f
    return { s := call fx.on (← args c (ts.zip es |>.map fun (t, e) => (t, e, true))) }
  | .prim o es => op c t o es

/-- `e` as a value that is owned. -/
partial def value (c : Env) (t : Ty) (e : JE) : P Text := do
  let r ← expr c t e
  if r.k == .temp then return r.text
  if copy c t then return r.read
  if let .var x := e then
    if r.k == .place && !c.busy.contains x then return r.text
  return (s!"{r.on}.{if t == .str && r.k == .ref then "to_string" else "clone"}()", 12)

/-- Arguments, each to be owned or borrowed. One that is owned may use a variable for the last time if no other is
going to read it, or has borrowed it. -/
partial def args (c : Env) (as : List (Ty × JE × Bool)) : P (List String) :=
  (as.zipIdx).mapM fun ((t, e, own), i) => do
    let others := (as.zipIdx).flatMap fun ((_, e', own'), j) => if j > i || (j < i && !own' && (root e').isSome) then vars e' else []
    let c := { c with busy := c.busy ++ c.pins others }
    if own then return (← value c t e).1 else return (← expr c t e).ref.1

partial def isNull (c : Env) (e : JE) (no : Bool) : P R := do
  let t ← c.type e
  let d ← c.data t
  let (e, n) := if d.kind == .list then tails e else (e, 0)
  let x := (← expr c t e).on
  if n > 0 then
    let x := s!"{x}.ends_at({n})"
    return if no then ⟨"!" ++ x, 11, .temp⟩ else { s := x }
  match d.kind with
  | .opt => return { s := s!"{x}.{if no then "is_some" else "is_none"}()" }
  | _ => return if no then ⟨s!"!{x}.is_empty()", 11, .temp⟩ else { s := s!"{x}.is_empty()" }

/-- Two characters, or numbers of fixed width. -/
partial def plain (c : Env) (o : Cmp) (no : Bool) (a b : JE) : P R := do
  let ty (e : JE) : P (Option Ty) := match e with | .num _ false => pure none | .num _ true => pure (some .char) | e => return some (← c.type e)
  let ta ← ty a; let tb ← ty b
  let t := ta <|> tb
  let same := match ta, tb with | some a, some b => a == b | _, _ => true
  let side (c : Env) (e : JE) (t' : Option Ty) : P Text := do
    match e, t with
    | .num n _, some .char => if same && n.isValidChar then return (s!"'{charText '\'' (Char.ofNat n)}'", 12) else return (toString n, 12)
    | .num n _, _ => return (toString n, 12)
    | e, _ => do
      let x ← value c (t'.getD .char) e
      let cast := if same then (match a, b with | .num n _, _ | _, .num n _ => t == some .char && !n.isValidChar | _, _ => false) else true
      return if cast then (s!"({paren 10 x} as u64)", 12) else x
  let s := match o, no with
    | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"
  return ⟨s!"{paren 4 (← side (c.first b) a ta)} {s} {paren 4 (← side (c.second a) b tb)}", 3, .temp⟩

/-- Two `Nat`s, or two `Int`s. -/
partial def compare (c : Env) (o : Cmp) (no : Bool) (a b : JE) : P R := do
  let s := match o, no with
    | .eq, false => "==" | .eq, true => "!=" | .lt, false => "<" | .lt, true => ">=" | .le, false => "<=" | .le, true => ">"
  let side (c : Env) (e : JE) (lit : Bool) : P Text := do
    match (if lit then small e else none) with | some x => return x | none => return (← expr c (← c.type e) e).read
  return ⟨s!"{paren 4 (← side (c.first b) a ((small b).isNone))} {s} {paren 4 (← side (c.second a) b true)}", 3, .temp⟩

partial def strEq (c : Env) (no : Bool) (a b : JE) : P R := do
  if b matches .str "" then
    let x := s!"{(← expr c .str a).on}.is_empty()"
    return if no then ⟨"!" ++ x, 11, .temp⟩ else { s := x }
  let s := if no then "!=" else "=="
  let x ← expr (c.first b) .str a; let y ← expr (c.second a) .str b
  -- a name of the same kind on both sides
  let (x, y) := if x.k == y.k then (x.text, y.text) else match a, b with
    | _, .str _ => (if x.k == .ref then x.ref else x.read, y.text)
    | .str _, _ => (x.text, if y.k == .ref then y.ref else y.read)
    | _, _ => (x.read, y.read)
  return ⟨s!"{paren 4 x} {s} {paren 4 y}", 3, .temp⟩

partial def op (c : Env) (t : Ty) (o : Op) (es : List JE) : P R := do
  let fn (f : String) (as : List (Ty × JE × Bool)) : P R := return { s := call s!"rt::{f}" (← args c as) }
  let arith (s : String) (p : Nat) (t : Ty) (a b : JE) : P R := do
    let side (c : Env) (e : JE) (lit : Bool) : P Text := do
      match (if lit then small e else none) with
      | some x => return x
      | none => let r ← expr c t e; return if r.k == .temp then r.text else r.ref
    return ⟨s!"{paren p (← side (c.first b) a ((small b).isNone))} {s} {paren (p + 1) (← side (c.second a) b true)}", p, .temp⟩
  let on (t : Ty) (e : JE) : P String := return (← expr c t e).on
  -- a number whose width its text says
  let wide (c : Env) (w : Nat) (e : JE) : P String := do match e with
    | .prim (.uOfNat _) [.big n _] => return s!"{n.toNat % 2 ^ w}u{w}"
    | e => return paren 12 (← value c (.u w) e)
  match o, es with
  | .natAdd, [a, b] => arith "+" 8 .nat a b | .intAdd, [a, b] => arith "+" 8 .int a b
  | .natMul, [a, b] => arith "*" 9 .nat a b | .intMul, [a, b] => arith "*" 9 .int a b
  -- `-` of two `Nat`s stops at zero; `/` and `%` by zero are Lean's
  | .natSub, [a, b] => arith "-" 8 .nat a b | .intSub, [a, b] => arith "-" 8 .int a b
  | .natDiv, [a, b] => arith "/" 9 .nat a b | .intDiv, [a, b] => arith "/" 9 .int a b
  | .natMod, [a, b] => arith "%" 9 .nat a b | .intMod, [a, b] => arith "%" 9 .int a b
  | .natLt, [a, b] | .intLt, [a, b] => compare c .lt false a b
  | .natLe, [a, b] | .intLe, [a, b] => compare c .le false a b
  | .natEq, [a, b] | .intEq, [a, b] => compare c .eq false a b
  | .strEq, [a, b] => strEq c false a b
  | .strLt, [a, b] => fn "str_lt" [(.str, a, false), (.str, b, false)]
  | .strAppend, [a, b] => do
    let x ← value (c.first b) .str a
    return ⟨s!"{paren 8 x} + {paren 9 (← expr c .str b).ref}", 8, .temp⟩
  | .intOfNat, [.big i _] => expr c .int (.big i false)
  | .intOfNat, [a] => return { s := s!"Int::from({(← value c .nat a).1})" }
  | .charToNat, [a] => return { s := s!"Nat::from({paren 10 (← value c .char a)} as u64)" }
  | .uToNat 64, [a] => return { s := s!"Nat::from({(← value c (.u 64) a).1})" }
  | .uToNat w, [a] => return { s := s!"Nat::from({paren 10 (← value c (.u w) a)} as u64)" }
  | .intToNat, [a] => return { s := s!"{← on .int a}.to_nat()" }
  | .uOfNat w, [.big n _] => return { s := toString (n.toNat % 2 ^ w) }
  | .uOfNat w, [.prim (.uToNat v) [x]] => do
    let x ← value c (.u v) x
    return if v == w then ⟨x.1, x.2, .temp⟩ else ⟨s!"{paren 10 x} as u{w}", 10, .temp⟩
  | .uOfNat w, [.prim .charToNat [x]] => return ⟨s!"{paren 10 (← value c .char x)} as u32{if w == 32 then "" else s!" as u{w}"}", 10, .temp⟩
  | .uOfNat w, [a] => return { s := s!"{← on .nat a}.to_u{w}_wrapping()" }
  | .uAdd w, [a, b] => return { s := s!"{← wide (c.first b) w a}.wrapping_add({(← value c (.u w) b).1})" }
  | .uSub w, [a, b] => return { s := s!"{← wide (c.first b) w a}.wrapping_sub({(← value c (.u w) b).1})" }
  | .uMul w, [a, b] => return { s := s!"{← wide (c.first b) w a}.wrapping_mul({(← value c (.u w) b).1})" }
  | .uXor w, [a, b] => return ⟨s!"{paren 6 (← value (c.first b) (.u w) a)} ^ {paren 6 (← value c (.u w) b)}", 5, .temp⟩
  | .uShr w, [a, b] => do
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (toString (n.toNat % 2 ^ w % w))
      | _ => pure s!"({paren 6 (← value c (.u w) b)} & {w - 1})"
    return ⟨s!"{← wide (c.first b) w a} >> {y}", 7, .temp⟩
  | .strChars, [a] => fn "chars" [(.str, a, false)]
  | .strOfChars, [a] => do fn "string" [(← look (Go.listL c.go .char), a, false)]
  | .jsonTokens, [a] => fn "json_tokens" [(.str, a, false)]
  | .jsonQuote, [a] => fn "json_quote" [(.str, a, false)]
  | .natRepr, [a] => return { s := s!"{← on .nat a}.to_string()" }
  | .charOfNat, [a] => fn "char_of_nat" [(.nat, a, false)]
  | .arrEmpty _, [] => return { s := "rt::Array::new()" }
  | .arrSize, [a] => return { s := s!"{← on (← c.type a) a}.size()" }
  | .arrGet, [a, i] => do
    let x := (← expr (c.first i) (← c.type a) a).on
    let c := c.second a
    match i with
    | .big i _ => return ⟨s!"{x}[{i}]", 12, .place⟩
    | i => return ⟨s!"{x}[rt::index({(← expr c .nat i).ref.1})]", 12, .place⟩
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

def elseLines (b : List String) : List String :=
  match b with
  | [] => ["}"]
  | h :: r =>
    if h.startsWith "if " && r.getLast? == some "}" && r.dropLast.all (fun l => l.startsWith " " || l.startsWith "} else") then ("} else " ++ h) :: r
    else "} else {" :: inner b ++ ["}"]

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

mutual
/-- The lines of some statements. `last`: what comes after them; `after`: the variables that it reads. -/
partial def stmts (f : Fn') (c : Env) (last : Tail) (after : List String) : List JS → P (List String)
  | [] => return []
  | .const x t e :: rest => do
    let later := live f.loop after rest
    let c' := { c with busy := c.pins (later.filter (· != x)) }
    -- a part of another value that keeps its place is borrowed
    let r := root e
    let stays := match r with | some r => c.refs.contains r || !c.set.contains r | none => false
    if stays && !copy c t && !(e matches .var _) then
      let s := (← expr c' t e).ref.1
      let pins := match r with | some r => if c.refs.contains r then (c.roots.lookup r).getD [] else [r] | none => []
      let (c, y) ← declare c x t true pins
      return lines s!"let {y} = {s};" ++ (← stmts f c last after rest)
    let s := (← value c' t e).1
    let (c, y) ← declare c x t false
    let ty := if e matches .num .. | .prim (.uOfNat _) _ | .null then s!": {text c.go.types t}" else ""
    return lines s!"let {y}{ty} = {s};" ++ (← stmts f c last after rest)
  | .decl x t :: .block b :: rest => do
    let (pre, fin) := (b.dropLast, b.getLast?.toList)
    let ys := pre.flatMap declares
    if giving x b && !ys.contains x && ys.all (fun y => !(live f.loop after rest).contains y) then
      stmts f c last after (pre ++ .decl x t :: fin ++ rest)
    else declared f c last after x t (.block b :: rest)
  | .decl x t :: .set y e :: rest =>
    if x == y then stmts f c last after (.const x t e :: rest) else declared f c last after x t (.set y e :: rest)
  | .decl x t :: st :: rest => do
    if giving x [st] then
      let later := live f.loop after rest
      let saved := (← get).temps
      -- its other variables are gone when it has its value
      let (c', _) ← declare c x t false
      let ls ← stmts f c' (.gives x) later [st]
      modify ({ · with temps := saved })
      let (c, y) ← declare c x t false
      match ls.reverse with
      | z :: r => return (match r.reverse with | [] => [s!"let {y} = {z};"] | h :: m => s!"let {y} = {h}" :: m ++ [s!"{z};"]) ++ (← stmts f c last after rest)
      | [] => throw "no value"
    else declared f c last after x t (st :: rest)
  | .decl x t :: rest => declared f c last after x t rest
  | .set x e :: rest => do
    let some t := c.go.tys.lookup x | throw x
    let c' := { c with busy := c.pins ((live f.loop after rest).filter (· != x)) }
    if rest.isEmpty && last == .gives x then return lines (← value c' t e).1
    let s ← if c.refs.contains x then (do return (← expr c' t e).ref.1) else (do return (← value c' t e).1)
    return lines s!"{← look (c.go.name x)} = {s};" ++ (← stmts f { c with go := c.go.forget x } last after rest)
  | .ret e :: _ => do
    let s := (← value { c with busy := [] } f.ret e).1
    return lines (if last == .result then s else s!"return {s};")
  | .cont :: _ => return if last == .round then [] else ["continue;"]
  | .block b :: rest => return (← stmts f c (last.no !rest.isEmpty) (live f.loop after rest) b) ++ (← stmts f c last after rest)
  | .ifS q a b :: rest => do
    let on := TypeScript.leaves a && b.isEmpty
    let la := last.no !rest.isEmpty
    let after' := live f.loop after rest
    let more (c : Env) : P (List String) := stmts f c last after rest
    let c' := { c with busy := c.pins (live f.loop after' a ++ live f.loop after' b) }
    let q := norm c q
    match ← ctorTest c q with
    | some (e, k, yes) => do
      let test := (← expr c' boolTy q).s
      let test' := (← expr c' boolTy (norm c (.not q))).s
      let x := (← expr c' (← c.type e) e).ref.1
      if yes then
        let (a, p, names) ← named c e k fun c => stmts f c (la.no on) after' a
        let t := if names then s!"if let {p} = {x} \{" else s!"if {test} \{"
        if on then return t :: inner a ++ ["}"] ++ (← assuming f c last after [(false, q)] rest)
        return t :: inner a ++ elseLines (← assuming f c la after' [(false, q)] b) ++ (← more c)
      let a ← assuming f c (la.no on) after' [(true, q)] a
      let (b', p, names) ← named c e k fun c => if on then more c else stmts f c la after' b
      if on then return (if names then s!"let {p} = {x} else \{" :: inner a ++ ["};"] else s!"if {test} \{" :: inner a ++ ["}"]) ++ b'
      let t := if names then s!"if let {p} = {x} \{" else s!"if {test'} \{"
      return t :: inner b' ++ elseLines a ++ (← more c)
    | none => do
      let t := lines s!"if {(← value c' boolTy q).1} \{"
      let a ← assuming f c (la.no on) after' [(true, q)] a
      if on then return t ++ inner a ++ ["}"] ++ (← assuming f c last after [(false, q)] rest)
      return t ++ inner a ++ elseLines (← assuming f c la after' [(false, q)] b) ++ (← more c)
  | .switch k cs d :: rest => do
    let la := last.no !rest.isEmpty
    let after' := live f.loop after rest
    let c' := { c with busy := c.pins (cs.flatMap (live f.loop after' ·.2) ++ live f.loop after' d) }
    let dl ← assuming f c la after' (cs.map fun (n, _) => (false, .eqs k n)) d
    let arm (h : String) (b : List String) : List String := match b with
      | [l] => if l.startsWith "return " && l.length + h.length ≤ 100 then [s!"{h} => {l.dropEnd 1},"]
        else if (la matches .result | .gives _) && l.length + h.length ≤ 100 then [s!"{h} => {l},"] else s!"{h} => \{" :: inner b ++ ["}"]
      | b => s!"{h} => \{" :: inner b ++ ["}"]
    let (x, arms, others, data, t) ← match k with
      | .mem e "tag" => do
        let t ← c.type e
        let data ← c.data t
        let arms ← cs.mapM fun (n, b) => return (n, ← named c e n fun c => stmts f c la after' b)
        let arms := arms.filter fun (_, ls, _, names) => names || ls != dl
        let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
        pure ((← expr c' t e).ref.1, arms.map (fun (_, ls, p, names) => (p, ls, names)), others, data, some e)
      | k => do
        let t ← c.type k
        let data ← c.data t
        let arms ← cs.mapM fun (n, b) => return (n, ← stmts f c la after' b)
        let arms := arms.filter (·.2 != dl)
        let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
        pure ((← expr c' t k).read.1, arms.map (fun (n, ls) => (variant data n, ls, false)), others, data, none)
    -- cases that do the same are written together
    let arms := arms.foldl (init := ([] : List (List String × List String × Bool))) fun gs (p, ls, names) =>
      if !names && gs.any (fun g => !g.2.2 && g.2.1 == ls) then gs.map fun g => if !g.2.2 && g.2.1 == ls then (g.1 ++ [p], ls, false) else g
      else gs ++ [([p], ls, names)]
    let final ← match others, t with
      | [], _ => pure []
      | [n], some e => do
        let (ls, p, _) ← named c e n fun c => stmts f c la after' ((cs.lookup n).getD d)
        pure [([p], ls, true)]
      | [n], none => pure [([variant data n], dl, false)]
      | _, _ => pure [(["_"], dl, false)]
    let arms := arms ++ final
    let more ← stmts f c last after rest
    if arms.length == 1 then return dl ++ more
    -- which of two
    if let [(ps, [a], false), (_, [b], false)] := arms then
      if la != .round && (a, b) == ("true", "false") then return s!"matches!({x}, {" | ".intercalate ps})" :: more
      if la != .round && (a, b) == ("false", "true") then return s!"!matches!({x}, {" | ".intercalate ps})" :: more
    return s!"match {x} \{" :: inner (arms.flatMap fun (ps, ls, _) => arm (" | ".intercalate ps) ls) ++ ["}"] ++ more

partial def declared (f : Fn') (c : Env) (last : Tail) (after : List String) (x : String) (t : Ty) (rest : List JS) : P (List String) := do
  let (c, y) ← declare c x t false
  return s!"let {y}: {text c.go.types t};" :: (← stmts f c last after rest)

/-- The lines of `b` where each of `qs` is what it says: values whose constructors that settles get names for their fields. -/
partial def assuming (f : Fn') (c : Env) (last : Tail) (after : List String) (qs : List (Bool × JE)) (b : List JS) : P (List String) := do
  let c' := qs.foldl (fun c (v, q) => c.learn v q) c
  let paths := (qs.flatMap fun (v, q) => let s := says v (norm c q); s.1 ++ s.2).map (·.1)
  let rec go (c' : Env) (seen : List String) : List JE → P (List String)
    | [] => stmts f c' last after b
    | e :: es => do
      let some p := pathKey e | go c' seen es
      if seen.contains p then return ← go c' seen es
      let t ← c'.type e
      let .data l := t | go c' seen es
      let some d := c.go.types.lookup l | go c' seen es
      if (c.go.known d e).isSome then return ← go c' (p :: seen) es
      let some k := c'.go.known d e | go c' (p :: seen) es
      let (ls, pat, names) ← named c' e k.ctor fun c => go c (p :: seen) es
      if !names then return ls
      return s!"let {pat} = {(← expr { c' with busy := [] } t e).ref.1} else \{ unreachable!() };" :: ls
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

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let full ← rustType e mirrors
  let (base, args) := match full.splitOn "<" with
    | [a] => (a, "")
    | a :: r => (a, "<" ++ "<".intercalate r)
    | [] => ("?", "")
  let kind : Kind := match e.getAppFn.constName? with
    | some ``List => .list | some ``Map => .map | some ``Set => .set | some ``Option => .opt | some ``Prod => .pair | _ => .user
  return ⟨kind, s, base, args, t.ctors⟩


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

/-- The Rust declaration of a user's type. -/
def declType (st : St) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM (List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return TypeScript.tyVar (← x.fvarId!.getUserName)
  let n0 := variantName c.getString! ++ (if host then "" else if mirrors.contains c then "Core" else "")
  let n := if reservedTypes.contains n0 then n0 ++ "_" else n0
  let ps := if params.isEmpty then "" else s!"<{", ".intercalate params}>"
  let ctors ← (iv.ctors.zip ti.ctors).mapM fun (cn, (k, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do if host then rustHostType (← inferType y) mirrors else rustType (← inferType y) mirrors
      let fs := fs.map fun (f, _) => safe f
      distinct s!"{n}.{k}" fs
      return (variantName k, (fs.zip ts).map fun (f, t) => s!"{f}: {t}")
  distinct n (ctors.map (·.1))
  let derive (copy : Bool) := s!"#[derive(Clone, {if copy then "Copy, " else ""}Debug, PartialEq, Eq)]"
  match TypeScript.shapeOf ti with
  | .enum => return [derive true, s!"pub enum {n} \{"] ++ ctors.map (fun (k, _) => s!"    {k},") ++ ["}"]
  | .struct => return [derive false, s!"pub struct {n}{ps} \{"] ++ ((ctors.map (·.2)).headD []).map (fun f => s!"    pub {f},") ++ ["}"]
  | _ => return [derive false, s!"pub enum {n}{ps} \{"] ++ ctors.flatMap (fun (k, fs) => if fs.isEmpty then [s!"    {k},"] else inner (lines (fields k fs ++ ","))) ++ ["}"]

/-- Every option is `None` or `Some`, and Rust has both `if` as an expression and a copy with changes. -/
def cfgOf (st : St) (wrapped : List String := []) : Cfg := { Go.cfgOf st wrapped with forms := true }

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

/-- It is an error if `text` might not do what `f`, the proved code, does (RustCheck.lean). -/
def checked (w : Check.World) (name : String) (f : JFn) (text : String) : MetaM Unit := do
  if let .error e := Check.check w name f text then
    throwError "leanto wrote {name} as Rust that it can't show to be the proved code, which is a bug in leanto:\n{e}\n{text}"

/-- The module's text, and each exported function's public name with how each parameter
is passed. `Gen`'s schema uses the same list. `look` sees each function's text: the tests look at more. -/
def moduleText (st : St) (roots : List Name) (look : Check.World → String → JFn → String → MetaM Unit := checked) : MetaM (String × List (String × String × List String)) := do
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  let mirrorsB0 := TypeScript.mirrorLabelsB st allTysB expSigTysB
  let mirrorsB := mirrorsB0 ++ (TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).map (·.toString)
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ st.twinTypes.filter (!mirrorNamesB.contains ·)
  let wrappedB : List String := (st.fns.toList.filter fun f =>
    isExpB f && (f.sig.1 ++ [f.sig.2]).any (TypeScript.needsConvB st allTysB mirrorsB)).map (·.name)
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 (prog.map (·.1)) f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no Rust for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  types := types.filter (!st.omitTypes.contains ·)
  -- (a type with a host twin prints as `<Name>Core`, its twin as `<Name>`)
  distinct "types" ((types.toList.filter (!st.twinTypes.contains ·)).map fun c => typeName c.getString!)
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "///" else s!"/// {l}"
  let ds ← types.toList.mapM fun c => do
    let d ← declType st c mirrorNamesB
    if d.isEmpty then return d
    let md ← if mirrorNamesB.contains c && !st.twinTypes.contains c then declType st c mirrorNamesB true else pure []
    return comment (← TypeScript.docOf c) ++ d ++ md
  let isRoot (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then safe f.name ++ "_core" else safe f.name
    fns := fns ++ [(f.name, freeName (keywords ++ fns.map (·.2)) base)]
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (keywords ++ fns.map (·.2) ++ acc.map (·.2)) (safe f.name))]) []
  let env : Env := { go := { types := ("Bool", ⟨.bool, .bool, "bool", "", boolDef.ctors⟩) :: data, sigs := cfg.S, fns }, owns := [] }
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
  let convEntriesB := convDeclsRs st allTysB mirrorsB (TypeScript.untwinnedSigTys st isExpB) ++ mirrorConvDeclsRs st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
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
      let body := if fn.loop then "loop {" :: inner body ++ ["}"] else body
      return lines (call s!"{if isRoot f then "pub " else ""}fn {(fns.lookup f.name).get!}" ps ++ s!" -> {text data r} \{") ++ inner body ++ ["}"]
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
      look { types := env.go.types, sigs := cfg.S, fns, field := safe, variant := variantName } f.name fn ("\n".intercalate t)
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
  let body := [""].intercalate (ds.filter (!·.isEmpty) ++ out)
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
    "#![allow(clippy::manual_map, clippy::question_mark, clippy::manual_range_contains, clippy::type_complexity, clippy::int_plus_one, clippy::if_same_then_else, non_snake_case)]"]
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
