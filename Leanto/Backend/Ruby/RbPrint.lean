import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Ruby.RbOps
import Leanto.ContractText
/-!
# The same trees to Ruby text, and modules

The trees of Leanto/Verification/JS.lean, with Ruby's operations (Leanto/Backend/Ruby/RbOps.lean). The text is trusted to be the
Ruby that does what the tree means:

* `null` is `nil`; an object of fields is an instance of a class with a reader for each field;
* an object with a `tag` (`Shape.union`) is an instance of its constructor's class, and a test of the
  tag is a test of the class; a constructor's name (`Shape.enum`) is a symbol;
* what other code passes in is checked: an object's fields when it is made, and a public method's
  arguments; a value that holds one of Lean's passes as it is;
* `{ ...e, f: v }` is `e.with(f: v)`, a method that each such class has.

A Ruby method has one scope, so no two of its variables have one name. Types are tracked as for Go, to know which class an object is of.
-/
namespace Leanto.Backend.Ruby
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind P tyOf try? freeName cap uncap camel labelOf arrOf paren)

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
    | some ⟨_, .opt, _, _, [_, (_, [(_, t)])]⟩ => held c t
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

mutual
/-- The text of `e`, a value of type `t`, and how tightly it binds: 0 `?:`, 1 `||`, 2 `&&`, 3 `==`, 4 `<`, 5 `^`,
6 `&`, 7 `>>`, 8 `+`, 9 `*`, 10 a sign, 11 `!`, 12 anything closed. -/
partial def expr (c : Go.Ctx) (t : Ty) (e : JE) : P (String × Nat) := do
  let bool (c : Go.Ctx) (e : JE) : P (String × Nat) := expr c boolTy e
  let any (e : JE) : P (String × Nat) := do expr c (← typeOf c e) e
  let neg (s : String × Nat) : String × Nat := (s!"!{paren 11 s}", 11)
  let t := if e matches .obj .. | .arr _ | .str _ | .spread .. then held c t else t
  match e with
  | .var x => return (← c.name x, 12)
  | .big i _ => return (toString i, if i < 0 then 10 else 12)
  | .num n char => return (if char && 33 ≤ n && n < 127 && n != 39 && n != 92 then s!"{n}" else toString n, 12)
  | .str s => match t with
    | .str => return (quote s, 12)
    | .data l => do if (← c.data l).shape == .enum then return (":" ++ snake s, 12) else throw s!"a name of type {l}"
    | _ => throw "a string of another type"
  | .bool b => return (toString b, 12)
  | .null => return ("nil", 12)
  | .obj fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let build (head ctor : String) (es : List JE) : P (String × Nat) := do
      let some ts := d.ctors.lookup ctor | throw s!"{l} has no constructor {ctor}"
      if ts.length ≠ es.length then throw s!"{l}.{ctor}: fields"
      return (call (head ++ ".new") (← (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1), 12)
    match d.shape, d.ctors, es with
    | .union, _, .str k :: es => if fs.head? == some "tag" then build (classOf d k) k es else throw l
    | .struct, [(k, _)], _ => build d.base k es
    | .nul, [_, (k, _)], _ => build d.base k es
    | _, _, _ => throw s!"an object of type {l}"
  | .arr es => do
    let .data l := t | throw "a pair of no type"
    match (← c.data l).ctors with
    | [(_, ts)] =>
      if ts.length ≠ es.length then throw s!"a pair of type {l}"
      return (s!"[{", ".intercalate (← (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1)}]", 12)
    | _ => throw s!"a pair of type {l}"
  | .spread e fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let (.struct, [(_, ts)]) := (d.shape, d.ctors) | throw s!"a copy of a value of type {l}"
    let as ← (fs.zip es).mapM fun (f, e) => do
      let some t := ts.lookup f | throw s!"{l} has no field {f}"
      let v := (← expr c t e).1
      let f := fieldName f
      return if v == f then s!"{f}:" else s!"{f}: {v}"
    return (call s!"{paren 12 (← expr c t e)}.with" as, 12)
  | .mem e f => return (s!"{paren 12 (← any e)}.{fieldName f}", 12)
  | .idx e i => return (s!"{paren 12 (← any e)}[{i}]", 12)
  | .isNull e => return (s!"{paren 12 (← any e)}.nil?", 12)
  | .eqs (.mem e "tag") s => do
    let t ← typeOf c e
    let d ← c.data (← labelOf t)
    return (s!"{paren 12 (← expr c t e)}.is_a?({classOf d s})", 12)
  | .eqs e s => infix' c "==" 3 (← typeOf c e) e (.str s)
  | .not (.eqs (.mem e "tag") s) => return neg (← bool c (.eqs (.mem e "tag") s))
  | .not (.eqs e s) => infix' c "!=" 3 (← typeOf c e) e (.str s)
  | .not (.ncmp .eq a b) | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) | .not (.prim .strEq [a, b]) => infix' c "!=" 3 .str a b
  -- of whole numbers, `<` and `>=` are each other's opposite
  | .not (.ncmp .lt a b) | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => infix' c ">=" 4 .nat a b
  | .not (.ncmp .le a b) | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => infix' c ">" 4 .nat a b
  | .not e => return neg (← bool c e)
  | .and a b => return (s!"{paren 2 (← bool c a)} && {paren 3 (← bool (c.learn true a) b)}", 2)
  | .or a b => do
    let x ← bool c a; let y ← bool (c.learn false a) b
    -- `&&` binds tighter, but not for every reader
    let side (s : String × Nat) : String := if s.2 == 2 then s!"({s.1})" else s.1
    return (s!"{paren 1 (side x, x.2)} || {paren 2 (side y, y.2)}", 1)
  | .cond q a b => do
    let a ← expr (c.learn true q) t a
    let b ← expr (c.learn false q) t b
    let q ← bool c q
    return (s!"{paren 1 q} ? {paren 1 a} : {paren 1 b}", 0)
  | .ncmp .eq a b => infix' c "==" 3 .nat a b
  | .ncmp .lt a b => infix' c "<" 4 .nat a b
  | .ncmp .le a b => infix' c "<=" 4 .nat a b
  | .call f es => do
    let some (ts, _) := c.sigs.lookup f | throw s!"no function {f}"
    let some g := c.fns.lookup f | throw s!"no function {f}"
    let as ← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1
    return (if as.isEmpty then g ++ "()" else call g as, 12)
  | .host f _ es => do
    let ft ← Go.tyOf c f
    let (ts, _) := ft.uncurry
    let fs ← expr c ft f
    let as ← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1
    let r := call (paren 12 fs ++ ".call") as
    -- what the host returned is checked here, as what it is given is checked where it comes in
    let w := quote "a callback's result"
    match ft.uncurry.2 with
    | .nat => return (s!"Rt.nat({r}, {w})", 12) | .int => return (s!"Rt.int({r}, {w})", 12)
    | .str => return (s!"Rt.string({r}, {w})", 12) | .char => return (s!"Rt.char({r}, {w})", 12)
    | .u n => return (s!"Rt.unsigned({r}, {n}, {w})", 12) | .data "Bool" => return (s!"Rt.bool({r}, {w})", 12)
    | _ => return (r, 12)
  | .prim o es => op c t o es

/-- `a o b`; comparisons do not chain. -/
partial def infix' (c : Go.Ctx) (o : String) (p : Nat) (t : Ty) (a b : JE) : P (String × Nat) :=
  return (s!"{paren (if p == 3 || p == 4 then p + 1 else p) (← expr c t a)} {o} {paren (p + 1) (← expr c t b)}", p)

partial def op (c : Go.Ctx) (t : Ty) (o : Op) (es : List JE) : P (String × Nat) := do
  let rt (f : String) (as : List (Ty × JE)) : P (String × Nat) :=
    return (call s!"Rt.{f}" (← as.mapM fun (t, e) => return (← expr c t e).1), 12)
  let low (w : Nat) (s : String × Nat) : String × Nat := (s!"{paren 12 s} & {mask w}", 6)
  let positive (e : JE) : Bool := match e with | .big i _ => i > 0 | _ => false
  match o, es with
  | .natAdd, [a, b] | .intAdd, [a, b] => infix' c "+" 8 .nat a b
  | .natMul, [a, b] | .intMul, [a, b] => infix' c "*" 9 .nat a b
  | .intSub, [a, b] => infix' c "-" 8 .nat a b
  | .natSub, [a, b] => rt "nat_sub" [(.nat, a), (.nat, b)]
  -- Ruby rounds down, as Lean does when the divisor is positive
  | .natDiv, [a, b] => if positive b then infix' c "/" 9 .nat a b else rt "nat_div" [(.nat, a), (.nat, b)]
  | .natMod, [a, b] => if positive b then infix' c "%" 9 .nat a b else rt "nat_mod" [(.nat, a), (.nat, b)]
  | .intDiv, [a, b] => if positive b then infix' c "/" 9 .int a b else rt "int_div" [(.int, a), (.int, b)]
  | .intMod, [a, b] => if positive b then infix' c "%" 9 .int a b else rt "int_mod" [(.int, a), (.int, b)]
  | .natLt, [a, b] | .intLt, [a, b] => infix' c "<" 4 .nat a b
  | .natLe, [a, b] | .intLe, [a, b] => infix' c "<=" 4 .nat a b
  | .natEq, [a, b] | .intEq, [a, b] => infix' c "==" 3 .nat a b
  | .strEq, [a, b] => infix' c "==" 3 .str a b
  | .strLt, [a, b] => infix' c "<" 4 .str a b
  | .strAppend, [a, b] => infix' c "+" 8 .str a b
  | .intOfNat, [a] => expr c .nat a
  | .charToNat, [a] => expr c .char a
  | .uToNat w, [a] => expr c (.u w) a
  | .intToNat, [a] => rt "int_to_nat" [(.int, a)]
  | .uOfNat w, [.big n _] => return (toString (n.toNat % 2 ^ w), 12)
  | .uOfNat w, [a] => do
    let x ← expr c .nat a
    let fits : Bool := match a with | .prim (.uToNat v) _ => v ≤ w | .prim .charToNat _ => 32 ≤ w | _ => false
    return if fits then x else low w x
  | .uAdd w, [a, b] => return low w (← infix' c "+" 8 (.u w) a b)
  | .uSub w, [a, b] => return low w (← infix' c "-" 8 (.u w) a b)
  | .uMul w, [a, b] => return low w (← infix' c "*" 9 (.u w) a b)
  | .uXor w, [a, b] => return (s!"{paren 7 (← expr c (.u w) a)} ^ {paren 7 (← expr c (.u w) b)}", 5)
  | .uShr w, [a, b] => do
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (toString (n.toNat % 2 ^ w % w))
      | _ => pure s!"({paren 7 (← expr c (.u w) b)} & {w - 1})"
    return (s!"{paren 7 (← expr c (.u w) a)} >> {y}", 7)
  | .strChars, [a] => rt "chars" [(.str, a)]
  | .strOfChars, [a] => do rt "str" [(← Go.listL c .char, a)]
  | .natRepr, [a] => return (s!"{paren 12 (← expr c .nat a)}.to_s", 12)
  | .charOfNat, [a] => rt "char_of_nat" [(.nat, a)]
  | .arrEmpty _, [] => return ("[]", 12)
  | .arrSize, [a] => return (s!"{paren 12 (← expr c (← typeOf c a) a)}.length", 12)
  | .arrGet, [a, i] => return (s!"{paren 12 (← expr c (← typeOf c a) a)}[{(← expr c .nat i).1}]", 12)
  | .arrSet, [a, i, x] => do rt "arr_set" [(t, a), (.nat, i), (← arrOf t, x)]
  | .arrPush, [a, x] => do return (s!"[*{(← expr c t a).1}, {(← expr c (← arrOf t) x).1}]", 12)
  | .arrAppend, [a, b] => infix' c "+" 8 t a b
  | .arrSlice, [a, i, j] => rt "arr_slice" [(t, a), (.nat, i), (.nat, j)]
  | .arrOfList, [a] => do rt "array" [(← Go.listL c (← arrOf t), a)]
  | .arrToList, [a] => do rt "list" [(.arr (← c.elem (← labelOf t)), a)]
  | .listRevAppend, [a, b] => if b matches .null then rt "reverse" [(t, a)] else rt "reverse_onto" [(t, a), (t, b)]
  | _, _ => throw s!"operation {opName o}"
end

/-! ## Statements -/

def lines (s : String) : List String := s.splitOn "\n"
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l

/-- Names that no variable has: those of Ruby, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ ["p"] ++ fns
def declare (c : Go.Ctx) (x : String) (t : Ty) : P (Go.Ctx × String) := do
  -- (one that is declared in two places has one name)
  let y := ((← get).named.lookup x).getD (freeName (notVars (c.fns.map (·.2)) ++ (← get).temps) (snake x))
  modify fun s => { s with temps := y :: s.temps, named := (x, y) :: s.named }
  return ({ c.forget x with tys := (x, t) :: c.tys, locals := (x, y) :: c.locals }, y)

/-- `else` and the lines `b`; when `b` is one `if`, `elsif …`. -/
def elseLines (b : List String) : List String :=
  match b with
  | h :: r =>
    if h.startsWith "if " && r.getLast? == some "end" && (b.filter (!·.startsWith " ")).count "end" == 1 &&
        b.all (fun l => l.startsWith " " || l == "end" || l.startsWith "if " || l.startsWith "els") then ("els" ++ h) :: r
    else ["else"] ++ inner b ++ ["end"]
  | [] => ["end"]

/-- `if s` that gives `true`, and `false` otherwise, gives `s`. -/
def asOne (tail : Bool) (s : String) (a b : List String) : Option (List String) :=
  let ret (s : String) : String := if tail then s else s!"return {s}"
  if a == [ret "true"] && b == [ret "false"] then some (lines (ret s)) else none

mutual
/-- The lines of some statements, of a function that returns `r`. `tail`: what they end with is what the
function returns. `last`: they end the loop's body, where `next` says nothing. -/
partial def stmts (c : Go.Ctx) (r : Ty) (tail last : Bool) : List JS → P (List String)
  | [] => return []
  | .const x t e :: rest => do
    let s := (← expr c t e).1
    let (c, y) ← declare c x t
    return lines s!"{y} = {s}" ++ (← stmts c r tail last rest)
  | .decl x t :: rest => do stmts (← declare c x t).1 r tail last rest
  | .set x e :: rest => do
    let some t := c.tys.lookup x | throw x
    let s := (← expr c t e).1
    return lines s!"{← c.name x} = {s}" ++ (← stmts (c.forget x) r tail last rest)
  | .ret e :: _ => do
    let s := (← expr c r e).1
    return lines (if tail then s else s!"return {s}")
  | .cont :: _ => return if last then [] else ["next"]
  | .block b :: rest => return (← stmts c r (tail && rest.isEmpty) (last && rest.isEmpty) b) ++ (← stmts c r tail last rest)
  | .ifS q a [] :: rest => do
    let s := (← expr c boolTy q).1
    let a' ← stmts (c.learn true q) r false false a
    let leaves := TypeScript.leaves a
    let more ← stmts (if leaves then c.learn false q else c) r tail last rest
    let guard := match a' with | [l] => leaves && l.length + s.length < 100 | _ => false
    let cond ← match q with
      | .not q' => do if s.startsWith "!" then pure s!"unless {(← expr c boolTy q').1}" else pure s!"if {s}"
      | _ => pure s!"if {s}"
    if guard then
      -- a blank line after the last guard
      let next := match rest with | .ifS _ _ [] :: _ => [] | _ => if tail then [""] else []
      return s!"{a'.head!} {cond}" :: next ++ more
    return [s!"if {s}"] ++ inner a' ++ ["end"] ++ more
  | .ifS q a b :: rest => do
    let s := (← expr c boolTy q).1
    let tl := tail && rest.isEmpty; let la := last && rest.isEmpty
    let a ← stmts (c.learn true q) r tl la a
    let b ← stmts (c.learn false q) r tl la b
    if let some l := asOne tl s a b then return l ++ (← stmts c r tail last rest)
    return [s!"if {s}"] ++ inner a ++ elseLines b ++ (← stmts c r tail last rest)
  | .switch k cs d :: rest => do
    let (subject, label) ← match k with
      | .mem e "tag" => do
        let t ← typeOf c e
        let d ← c.data (← labelOf t)
        pure (← expr c t e, classOf d)
      | k => do pure (← expr c (← typeOf c k) k, (":" ++ snake ·))
    let tl := tail && rest.isEmpty; let la := last && rest.isEmpty
    let dl ← stmts (cs.foldl (fun c (n, _) => c.learn false (.eqs k n)) c) r tl la d
    let arms ← cs.mapM fun (n, b) => return (n, ← stmts (c.learn true (.eqs k n)) r tl la b)
    -- cases that do what the default does are the default; cases that do the same are written together
    let arms := arms.filter (·.2 != dl)
    let more ← stmts c r tail last rest
    match arms with
    | [] => return dl ++ more
    | [(n, b)] =>
      let test := (← expr c boolTy (.eqs k n)).1
      if let some l := asOne tl test b dl then return l ++ more
      return [s!"if {test}"] ++ inner b ++ elseLines dl ++ more
    | _ =>
      let groups := arms.foldl (init := ([] : List (List String × List String))) fun gs (n, b) =>
        if gs.any (·.2 == b) then gs.map fun g => if g.2 == b then (g.1 ++ [n], b) else g else gs ++ [([n], b)]
      return [s!"case {subject.1}"] ++ (groups.flatMap fun (ns, b) => [s!"when {", ".intercalate (ns.map label)}"] ++ inner b) ++
        (if dl.isEmpty then ["end"] else ["else"] ++ inner dl ++ ["end"]) ++ more
end

/-! ## Modules -/

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("Rt::Cons", .list) | some ``Map => ("Rt::Node", .map) | some ``Set => ("Rt::Set", .set)
    | some ``Option => ("Rt::Some", .opt) | some ``Prod => ("", .pair)
    | some c => (typeName c.getString! ++ (if mirrors.contains c then "Core" else ""), .user) | none => ("?", .user)
  return ⟨kind, s, base, "", t.ctors⟩

def distinct (what : String) (xs : List String) : MetaM Unit := do
  for x in xs do if xs.count x > 1 then throwError "{what}: two things are called {x} in the generated code"

/-- An expression that is the value of `x`, or raises if that is not a `t`; `place` is its name in the error.
`deep`: what is in a list or an array is checked too. What an object holds was checked when it was made. -/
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
      if d.kind == .user && (d.shape == .struct || d.shape == .union) then return s!"Rt.all({x}, {d.base}, {w})"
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
      | _, _, _ => s!"Rt.is({x}, {d.base}, {w})"

/-- The Ruby declaration of a user's type, and its name. -/
def declType (st : St) (modName : String) (data : List (String × Data)) (c : Name) (mirrors : List Name := []) : MetaM (List String × List String) := do
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let n := typeName c.getString! ++ (if mirrors.contains c then "Core" else "")
  -- inside the module of a type, a constructor hides a type of the same name
  let hidden := if TypeScript.shapeOf ti == .union then ti.ctors.map (constant ·.1) else []
  let data := data.map fun (l, d) => (l, if hidden.contains d.base then { d with base := s!"::{modName}::{d.base}" } else d)
  -- a type with parameters is written once: a field is checked if every use of the type asks the same
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let checked (k : Nat) (i : Nat) (place f : String) : String :=
    let cs := all.map fun t => match t.ctors[k]? with
      | some (_, fs) => match fs[i]? with | some (_, t) => check data false place f t | none => f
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
  let comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
  let ds ← (types.toList.filter (!st.omitTypes.contains ·)).mapM fun c => do
    let (d, ns) ← declType st modName data c mirrorNamesB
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
  let world : Check.World := { types := ("Bool", ⟨.bool, .bool, "", "", boolDef.ctors⟩) :: data, sigs := cfg.S, fns, field := fieldName }
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let c : Go.Ctx := { types := ("Bool", ⟨.bool, .bool, "", "", boolDef.ctors⟩) :: data, sigs := cfg.S, fns := fns ++ shared ++ pubB }
    let text : P (List (List String) × List String) := do
      let c ← (fn.params.zip ts).foldlM (fun c (x, t) => return (← declare c x t).1) c
      let body ← stmts c r (!fn.loop) fn.loop fn.body
      let ps ← fn.params.mapM c.name
      let head (n : String) : String := s!"def {n}" ++ (if ps.isEmpty then "" else s!"({", ".intercalate ps})")
      let checks := if isRoot f then (ps.zip ts).map fun (p, t) => check data true p p t else []
      let whole (n : String) (checks body : List String) : List String :=
        match checks, body with
        | [], [l] => if (head n).length + l.length ≤ 110 && !fn.loop then [s!"{head n} = {l}"] else [head n] ++ inner body ++ ["end"]
        | [], _ => [head n] ++ inner body ++ ["end"]
        | _, _ => [head n] ++ inner (checks ++ body) ++ ["end"]
      let body := if fn.loop then ["while true"] ++ inner body ++ ["end"] else body
      let some n := fns.lookup f.name | throw f.name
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
    let docUnchecked := comment (says.map fun l => if l == "  " ++ Contract.checksLine "rb" then "  " ++ Contract.uncheckedLine pubN else l)
    let text := text.run {}
    if let .ok ((_, core), _) := text then look world f.name fn ("\n".intercalate core)
    match text with
    | .ok (([t], _), _) => if isRoot f then shown := shown ++ [doc ++ t] else hidden := hidden ++ [t]
    | .ok ((ts, _), _) => do shown := shown ++ (ts.take 1).map (docUnchecked ++ ·) ++ (ts.drop 1).map (doc ++ ·)
    | .error e => throwError "{f.name}: {e}"
  let sep (ls : List (List String)) : List String := [""].intercalate ls
  let fnsText := ["class << self"] ++ inner (sep shown ++ (if hidden.isEmpty then [] else ["", "private", ""] ++ sep hidden)) ++ ["end"]
  let body := sep ([["Rt = Leanto::Rt"]] ++ (ds.map (·.1)).filter (!·.isEmpty) ++ [fnsText])
  let text := "\n".intercalate (["# frozen_string_literal: true", "", "# Generated by leanto. Do not edit.", "", s!"require_relative \"{rt}\"", ""] ++
    (modName.splitOn "::").foldr (fun m b => s!"module {m}" :: inner b ++ ["end"]) body ++ [""])
  let pub := st.fns.toList.filter isRoot |>.map fun f => (f, ((pubB.lookup f.name) <|> (shared.lookup f.name) <|> (fns.lookup f.name)).get!)
  return (text, pub)

end Leanto.Backend.Ruby
