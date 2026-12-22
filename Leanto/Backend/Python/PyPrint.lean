import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Python.PyOps
import Leanto.Backend.Python.PyCheck
/-!
# The same trees to Python text, and modules

The trees of Leanto/Verification/JS.lean, with Python's operations (Leanto/Backend/Python/PyOps.lean). The text is trusted to be the
Python that does what the tree means:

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
open Leanto.Backend.Go (Data Kind P freeName cap uncap camel labelOf arrOf paren)
open Leanto.Backend.Ruby (snake constant held unknown typeOf called lines distinct)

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
def call (head : String) (args : List String) : String :=
  let one := s!"{head}({", ".intercalate args})"
  if one.length ≤ 110 && !one.contains '\n' then one
  else head ++ "(\n" ++ String.join (args.map fun a => "    " ++ a.replace "\n" "\n    " ++ ",\n") ++ ")"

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

/-- 0 `if else`, 1 `or`, 2 `and`, 3 `not`, 4 comparisons, 5 `^`, 6 `&`, 7 `>>`, 8 `+`, 9 `*`, 10 a sign, 12 anything closed. -/
abbrev Text := String × Nat

mutual
/-- The text of `e`, a value of type `t`, and how tightly it binds. -/
partial def expr (c : Go.Ctx) (t : Ty) (e : JE) : P Text := do
  let bool (c : Go.Ctx) (e : JE) : P Text := expr c boolTy e
  let any (e : JE) : P Text := do expr c (← typeOf c e) e
  let neg (s : Text) : Text := (s!"not {paren 3 s}", 3)
  let t := if e matches .obj .. | .arr _ | .str _ | .spread .. then held c t else t
  match e with
  | .var x => return (← c.name x, 12)
  | .big i _ => return (toString i, if i < 0 then 10 else 12)
  | .num n _ => return (toString n, 12)
  | .str s => match t with
    | .str => return (quote s, 12)
    | .data l => do if (← c.data l).shape == .enum then return (quote s, 12) else throw s!"a name of type {l}"
    | _ => throw "a string of another type"
  | .bool b => return (if b then "True" else "False", 12)
  | .null => return ("None", 12)
  | .obj fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let args (ctor : String) (es : List JE) : P (List String) := do
      let some ts := d.ctors.lookup ctor | throw s!"{l} has no constructor {ctor}"
      if ts.length ≠ es.length then throw s!"{l}.{ctor}: fields"
      (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1
    match d.shape, d.ctors, es with
    | .union, _, .str k :: es => if fs.head? == some "tag" then return (call (classOf d k) (← args k es), 12) else throw l
    | .struct, [(k, _)], _ => return (call d.base (← args k es), 12)
    | .nul, [_, (k, _)], _ => return (call (if d.kind == .list then "" else d.base) (← args k es), 12)
    | _, _, _ => throw s!"an object of type {l}"
  | .arr es => do
    let .data l := t | throw "a pair of no type"
    let [(_, ts)] := (← c.data l).ctors | throw s!"a pair of type {l}"
    if ts.length ≠ es.length || es.length < 2 then throw s!"a pair of type {l}"
    return (call "" (← (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1), 12)
  | .spread e fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let (.struct, [(_, ts)]) := (d.shape, d.ctors) | throw s!"a copy of a value of type {l}"
    if (Go.pathKey e).isNone then throw "a copy of a value that has no name"
    let x := paren 12 (← expr c t e)
    let as ← ts.mapM fun (f, t) => match (fs.zip es).lookup f with
      | some e => return (← expr c t e).1
      | none => pure s!"{x}.{safe f}"
    return (call d.base as, 12)
  | .mem e f => do
    if let .data l ← typeOf c e then
      if (← c.data l).kind == .list then return (s!"{paren 12 (← any e)}[{if f == "head" then 0 else 1}]", 12)
      return (s!"{paren 12 (← any e)}.{safe f}", 12)
    throw s!"field {f} of no structure"
  | .idx e i => return (s!"{paren 12 (← any e)}[{i}]", 12)
  | .isNull e => return (s!"{paren 5 (← any e)} is None", 4)
  | .not (.isNull e) => return (s!"{paren 5 (← any e)} is not None", 4)
  | .eqs (.mem e "tag") s => do
    let t ← typeOf c e
    let d ← c.data (← labelOf t)
    return (s!"isinstance({(← expr c t e).1}, {classOf d s})", 12)
  | .eqs e s => infix' c "==" 4 (← typeOf c e) e (.str s)
  | .not (.eqs (.mem e "tag") s) => return neg (← bool c (.eqs (.mem e "tag") s))
  | .not (.eqs e s) => infix' c "!=" 4 (← typeOf c e) e (.str s)
  | .not (.ncmp .eq a b) | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) | .not (.prim .strEq [a, b]) => infix' c "!=" 4 .str a b
  -- of whole numbers, `<` and `>=` are each other's opposite
  | .not (.ncmp .lt a b) | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => infix' c ">=" 4 .nat a b
  | .not (.ncmp .le a b) | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => infix' c ">" 4 .nat a b
  | .not e => return neg (← bool c e)
  | .and a b => return (s!"{paren 2 (← bool c a)} and {paren 3 (← bool (c.learn true a) b)}", 2)
  | .or a b => do
    let x ← bool c a; let y ← bool (c.learn false a) b
    -- `and` binds tighter, but not for every reader
    let side (s : Text) : String := if s.2 == 2 then s!"({s.1})" else s.1
    return (s!"{paren 1 (side x, x.2)} or {paren 2 (side y, y.2)}", 1)
  | .cond q a b => do
    let a ← expr (c.learn true q) t a
    let b ← expr (c.learn false q) t b
    let q ← bool c q
    return (s!"{paren 1 a} if {paren 1 q} else {paren 0 b}", 0)
  | .ncmp .eq a b => infix' c "==" 4 .nat a b
  | .ncmp .lt a b => infix' c "<" 4 .nat a b
  | .ncmp .le a b => infix' c "<=" 4 .nat a b
  | .call f es => do
    let some (ts, _) := c.sigs.lookup f | throw s!"no function {f}"
    let some g := c.fns.lookup f | throw s!"no function {f}"
    return (call g (← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1), 12)
  | .host f es => do
    let ft ← Go.tyOf c f
    let (ts, _) := ft.uncurry
    let fs ← expr c ft f
    let r := call (paren 12 fs) (← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1)
    -- what the host returned is checked here, as what it is given is checked where it comes in
    let bad : Option (String × String) := match ft.uncurry.2 with
      | .nat => some ("type(v) is not int or v < 0", "an int, not negative")
      | .int => some ("type(v) is not int", "an int")
      | .str => some ("rt.bad_str(v)", "a str without half surrogate pairs")
      | .char => some ("rt.bad_char(v)", "a character's number")
      | .u w => some (s!"type(v) is not int or not 0 <= v <= {2 ^ w - 1}", s!"an int of {w} bits, not negative")
      | .data "Bool" => some ("type(v) is not bool", "a bool")
      | _ => none
    match bad with
    | some (b, w) => return (call "rt.host_result" [r, s!"lambda v: {b}", quote w], 12)
    | none => return (r, 12)
  | .prim o es => op c t o es

/-- `a o b`; comparisons do not chain. -/
partial def infix' (c : Go.Ctx) (o : String) (p : Nat) (t : Ty) (a b : JE) : P Text :=
  return (s!"{paren (if p == 4 then 5 else p) (← expr c t a)} {o} {paren (p + 1) (← expr c t b)}", p)

partial def op (c : Go.Ctx) (t : Ty) (o : Op) (es : List JE) : P Text := do
  let fn (f : String) (as : List (Ty × JE)) : P Text := return (call f (← as.mapM fun (t, e) => return (← expr c t e).1), 12)
  let rt (f : String) := fn s!"rt.{f}"
  let low (w : Nat) (s : Text) : Text := (s!"{paren 12 s} & {Ruby.mask w}", 6)
  let positive (e : JE) : Bool := match e with | .big i _ => i > 0 | _ => false
  match o, es with
  | .natAdd, [a, b] | .intAdd, [a, b] => infix' c "+" 8 .nat a b
  | .natMul, [a, b] | .intMul, [a, b] => infix' c "*" 9 .nat a b
  | .intSub, [a, b] => infix' c "-" 8 .nat a b
  | .natSub, [a, b] => rt "nat_sub" [(.nat, a), (.nat, b)]
  -- Python rounds down, as Lean does when the divisor is positive
  | .natDiv, [a, b] => if positive b then infix' c "//" 9 .nat a b else rt "nat_div" [(.nat, a), (.nat, b)]
  | .natMod, [a, b] => if positive b then infix' c "%" 9 .nat a b else rt "nat_mod" [(.nat, a), (.nat, b)]
  | .intDiv, [a, b] => if positive b then infix' c "//" 9 .int a b else rt "int_div" [(.int, a), (.int, b)]
  | .intMod, [a, b] => if positive b then infix' c "%" 9 .int a b else rt "int_mod" [(.int, a), (.int, b)]
  | .natLt, [a, b] | .intLt, [a, b] => infix' c "<" 4 .nat a b
  | .natLe, [a, b] | .intLe, [a, b] => infix' c "<=" 4 .nat a b
  | .natEq, [a, b] | .intEq, [a, b] => infix' c "==" 4 .nat a b
  | .strEq, [a, b] => infix' c "==" 4 .str a b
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
  | .strOfChars, [a] => do rt "string" [(← Go.listL c .char, a)]
  | .jsonTokens, [a] => rt "json_tokens" [(.str, a)]
  | .jsonQuote, [a] => rt "json_quote" [(.str, a)]
  | .natRepr, [a] => rt "nat_repr" [(.nat, a)]
  | .charOfNat, [a] => rt "char_of_nat" [(.nat, a)]
  | .arrEmpty _, [] => return ("()", 12)
  | .arrSize, [a] => do fn "len" [(← typeOf c a, a)]
  | .arrGet, [a, i] => return (s!"{paren 12 (← expr c (← typeOf c a) a)}[{(← expr c .nat i).1}]", 12)
  | .arrSet, [a, i, x] => do rt "arr_set" [(t, a), (.nat, i), (← arrOf t, x)]
  | .arrPush, [a, x] => do rt "push" [(t, a), (← arrOf t, x)]
  | .arrAppend, [a, b] => infix' c "+" 8 t a b
  | .arrSlice, [a, i, j] => return (s!"{paren 12 (← expr c t a)}[{(← expr c .nat i).1} : {(← expr c .nat j).1}]", 12)
  | .arrOfList, [a] => do rt "array" [(← Go.listL c (← arrOf t), a)]
  | .arrToList, [a] => do rt "list_of" [(.arr (← c.elem (← labelOf t)), a)]
  | .listRevAppend, [a, b] => if b matches .null then rt "reverse" [(t, a)] else rt "reverse_onto" [(t, a), (t, b)]
  | _, _ => throw s!"operation {opName o}"
end

/-! ## Statements -/

def declare (c : Go.Ctx) (x : String) (t : Ty) : P (Go.Ctx × String) := do
  let y := freeName (reserved ++ c.fns.map (·.2) ++ (← get).temps) (snake x)
  modify fun s => { s with temps := y :: s.temps }
  return ({ c.forget x with tys := (x, t) :: c.tys, locals := (x, y) :: c.locals }, y)

/-- A type checker would not see the type that a variable with this value is to have. -/
partial def vague (c : Go.Ctx) (t : Ty) : JE → Bool
  | .null | .arr _ => true
  | .obj .. => match t with | .data l => ((c.types.lookup l).map (·.shape != .struct)).getD true | _ => true
  | .str _ => t != .str
  | .cond _ a b => vague c t a || vague c t b
  | _ => false

/-- `else:` and the lines `b`; when `b` is one `if`, `elif …`. -/
def elseLines (b : List String) : List String :=
  match b with
  | h :: _ =>
    if h.startsWith "if " && b.tail.all (fun l => l.startsWith " " || l.startsWith "elif " || l == "else:") then ("el" ++ h) :: b.tail
    else "else:" :: inner b
  | [] => []

/-! ### Naming a part that is tested

`x[1] is None` narrows `x[1]` for a type checker only until `x` is given a new value, and mypy loses the
narrowing across a loop's later tests and branches that give `x` one. A part of a variable that a test
looks at, that the code goes on to use, and whose variable the code changes, is read into a name first. -/

/-- The values that a condition tests before anything else. -/
partial def looked : JE → List JE
  | .isNull e | .eqs (.mem e "tag") _ => [e]
  | .not x | .and x _ | .or x _ => looked x
  | _ => []

partial def rootOf : JE → Option String
  | .var x => some x
  | .mem e _ | .idx e _ => rootOf e
  | _ => none

def kids : JE → List JE
  | .ncmp _ a b | .and a b | .or a b => [a, b]
  | .obj _ es | .arr es | .call _ es | .prim _ es => es
  | .host f es => f :: es
  | .spread e _ es => e :: es
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => [e]
  | .cond c a b => [c, a, b]
  | _ => []

/-- `e` reads the part at path `k`. -/
partial def mentions (k : String) (e : JE) : Bool := Go.pathKey e == some k || (kids e).any (mentions k)

/-- `e`, with `n` for the part at path `k`. -/
partial def renameE (k n : String) (e : JE) : JE :=
  if Go.pathKey e == some k then .var n else
  let r := renameE k n
  match e with
  | .ncmp o a b => .ncmp o (r a) (r b)
  | .obj fs es => .obj fs (es.map r)
  | .arr es => .arr (es.map r)
  | .spread e fs es => .spread (r e) fs (es.map r)
  | .mem e f => .mem (r e) f
  | .idx e i => .idx (r e) i
  | .isNull e => .isNull (r e)
  | .eqs e s => .eqs (r e) s
  | .not e => .not (r e)
  | .and a b => .and (r a) (r b)
  | .or a b => .or (r a) (r b)
  | .cond q a b => .cond (r q) (r a) (r b)
  | .call f es => .call f (es.map r)
  | .host f es => .host (r f) (es.map r)
  | .prim o es => .prim o (es.map r)
  | e => e

partial def mentionsS (k : String) : JS → Bool
  | .const _ _ e | .set _ e | .ret e => mentions k e
  | .block b => b.any (mentionsS k)
  | .ifS q a b => mentions k q || a.any (mentionsS k) || b.any (mentionsS k)
  | .switch e cs d => mentions k e || cs.any (·.2.any (mentionsS k)) || d.any (mentionsS k)
  | _ => false

partial def sets (v : String) : JS → Bool
  | .set x _ => x == v
  | .block b => b.any (sets v)
  | .ifS _ a b => a.any (sets v) || b.any (sets v)
  | .switch _ cs d => cs.any (·.2.any (sets v)) || d.any (sets v)
  | _ => false

partial def declared : JS → List String
  | .const x _ _ | .decl x _ => [x]
  | .block b => b.flatMap declared
  | .ifS _ a b => a.flatMap declared ++ b.flatMap declared
  | .switch _ cs d => cs.flatMap (·.2.flatMap declared) ++ d.flatMap declared
  | _ => []

/-- `ss`, with `n` for the part at path `k` of `v`, up to where `v` has a new value; and whether the
statements after them run with the old `v` still. -/
partial def renameSs (k n v : String) : List JS → List JS × Bool
  | [] => ([], true)
  | s :: rest =>
    let r := renameE k n
    let more (s : JS) : List JS × Bool := let (b, ok) := renameSs k n v rest; (s :: b, ok)
    match s with
    | .const x t e => more (.const x t (r e))
    | .set x e => if x == v then (.set x (r e) :: rest, false) else more (.set x (r e))
    | .ret e => (.ret (r e) :: rest, false)
    | .cont => (s :: rest, false)
    | .block b => let (b', ok) := renameSs k n v b; if ok then more (.block b') else (.block b' :: rest, false)
    | .ifS q a b =>
      let (a', ca) := renameSs k n v a
      let (b', cb) := renameSs k n v b
      if (ca || TypeScript.leaves a) && (cb || TypeScript.leaves b) then more (.ifS (r q) a' b') else (.ifS (r q) a' b' :: rest, false)
    | .switch key cs d =>
      let rs := cs.map fun (m, b) => (m, renameSs k n v b, TypeScript.leaves b)
      let (d', cd) := renameSs k n v d
      let s' := JS.switch (r key) (rs.map fun (m, (b, _), _) => (m, b)) d'
      if rs.all (fun (_, (_, ok), l) => ok || l) && (cd || TypeScript.leaves d) then more s' else (s' :: rest, false)
    | s => more s

/-- When the first statement tests a part that the code goes on to use and to change the variable of,
the statements with that part read into a name first. -/
def parted (c : Go.Ctx) : List JS → P (Option (List JS))
  | [] => return none
  | s :: rest => do
    let (seen, inside) : List JE × List JS := match s with
      | .ifS q a b => (looked q, a ++ b)
      | .switch (.mem e "tag") cs d => ([e], cs.flatMap (·.2) ++ d)
      | _ => ([], [])
    let pick (p : JE) : Bool := match p, rootOf p, Go.pathKey p with
      | .mem .., some v, some k | .idx .., some v, some k => inside.any (sets v) && (inside ++ rest).any (mentionsS k)
      | _, _, _ => false
    let some p := seen.find? pick | return none
    let some v := rootOf p | return none
    let some k := Go.pathKey p | return none
    let t ← typeOf c p
    if t == unknown then return none
    let base := match p with | .mem _ f => safe f | _ => "part"
    let taken := c.tys.map (·.1) ++ (s :: rest).flatMap declared
    let n := (base :: (List.range 100).map (s!"{base}{· + 2}")).find? (!taken.contains ·) |>.getD (base ++ "_")
    let (b, ok) := (match s with
      | .ifS q a b =>
        let (a', ca) := renameSs k n v a
        let (b', cb) := renameSs k n v b
        (JS.ifS (renameE k n q) a' b', (ca || TypeScript.leaves a) && (cb || TypeScript.leaves b))
      | .switch key cs d =>
        let rs := cs.map fun (m, b) => (m, renameSs k n v b, TypeScript.leaves b)
        let (d', cd) := renameSs k n v d
        (JS.switch (renameE k n key) (rs.map fun (m, (b, _), _) => (m, b)) d', rs.all (fun (_, (_, ok), l) => ok || l) && (cd || TypeScript.leaves d))
      | s => (s, false) : JS × Bool)
    return some (.const n t p :: b :: (if ok then (renameSs k n v rest).1 else rest))

mutual
/-- The lines of some statements, of a function that returns `r`. `last`: they end the loop's body,
where `continue` says nothing. -/
partial def stmts (c : Go.Ctx) (r : Ty) (last : Bool) (ss : List JS) : P (List String) := do
  stmts1 c r last ((← parted c ss).getD ss)

partial def stmts1 (c : Go.Ctx) (r : Ty) (last : Bool) : List JS → P (List String)
  | [] => return []
  | .const x t e :: rest => do
    let s := (← expr c t e).1
    let typed := vague c t e
    let (c, y) ← declare c x t
    return lines (if typed then s!"{y}: {text c.types t} = {s}" else s!"{y} = {s}") ++ (← stmts c r last rest)
  | .decl x t :: rest => do
    let (c, y) ← declare c x t
    return s!"{y}: {text c.types t}" :: (← stmts c r last rest)
  | .set x e :: rest => do
    let some t := c.tys.lookup x | throw x
    let s := (← expr c t e).1
    return lines s!"{← c.name x} = {s}" ++ (← stmts (c.forget x) r last rest)
  | .ret e :: _ => return lines s!"return {(← expr c r e).1}"
  | .cont :: _ => return if last then [] else ["continue"]
  | .block b :: rest => return (← stmts c r (last && rest.isEmpty) b) ++ (← stmts c r last rest)
  | .ifS q a [] :: rest => do
    let s := (← expr c boolTy q).1
    let a' ← stmts (c.learn true q) r false a
    return s!"if {s}:" :: inner a' ++ (← stmts (if TypeScript.leaves a then c.learn false q else c) r last rest)
  | .ifS q a b :: rest => do
    let s := (← expr c boolTy q).1
    let la := last && rest.isEmpty
    let a ← stmts (c.learn true q) r la a
    let b ← stmts (c.learn false q) r la b
    return s!"if {s}:" :: inner a ++ elseLines b ++ (← stmts c r last rest)
  | .switch k cs d :: rest => do
    let la := last && rest.isEmpty
    let dl ← stmts (cs.foldl (fun c (n, _) => c.learn false (.eqs k n)) c) r la d
    let arms ← cs.mapM fun (n, b) => return (n, ← stmts (c.learn true (.eqs k n)) r la b)
    -- cases that do what the default does are the default; cases that do the same are written together
    let arms := arms.filter (·.2 != dl)
    let more ← stmts c r last rest
    let groups := arms.foldl (init := ([] : List (List String × List String))) fun gs (n, b) =>
      if gs.any (·.2 == b) then gs.map fun g => if g.2 == b then (g.1 ++ [n], b) else g else gs ++ [([n], b)]
    let test (ns : List String) : P String := do
      match ns, k with
      | [n], _ => return (← expr c boolTy (.eqs k n)).1
      | ns, .mem e "tag" => do
        let t ← typeOf c e
        let d ← c.data (← labelOf t)
        return s!"isinstance({(← expr c t e).1}, ({", ".intercalate (ns.map (classOf d))}))"
      | ns, k => return s!"{paren 5 (← expr c (← typeOf c k) k)} in ({", ".intercalate (ns.map quote)})"
    if groups.isEmpty then return dl ++ more
    let ls ← groups.mapM fun (ns, b) => return s!"if {← test ns}:" :: inner b
    return ls.head! ++ (ls.tail.flatMap fun l => match l with | h :: r => ("el" ++ h) :: r | [] => []) ++ elseLines dl ++ more
end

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
  return ⟨kind, s, base, if targs.isEmpty then "" else s!"[{", ".intercalate targs}]", t.ctors⟩

/-- A tuple written out. -/
def tupled (xs : List String) : String := match xs with | [x] => s!"({x},)" | xs => s!"({", ".intercalate xs})"

/-- A condition that is true if `x` is not a `t`, how tightly it binds, and what a `t` is, in words. `deep`:
what is in a list or a tuple is checked too. What an object holds was checked when it was made. -/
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
      | .data l => (types.lookup l).bind fun (d : Data) => if d.kind == Kind.user && d.shape == Shape.struct then some d.base else none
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
    | _, .union, cs => some ((s!"not isinstance({x}, {tupled (cs.map (classOf d ·.1))})", 3), s!"a {d.base}")
    | _, _, _ => some ((s!"type({x}) is not {d.base}", 4), d.base)

def refuse (place x : String) (c : Text × String) : List String :=
  [s!"if {c.1.1}:", s!"    raise rt.refused({quote place}, {quote c.2}, {x})"]

/-- The Python declaration of a user's type, and the names it declares. -/
def declType (st : St) (data : List (String × Data)) (c : Name) (mirrors : List Name := []) : MetaM (List String × List String) := do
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
      check data false (if params.contains ty && (t matches .nat | .u _ | .char) then s!"rt.untyped({f})" else f) t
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
def moduleText (st : St) (roots : List Name) (rt : String := ".") (look : Check.Look := Check.insist "Python" Check.check) : MetaM (String × List (String × String × List String)) := do
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  let mirrorsB0 := TypeScript.mirrorLabelsB st allTysB expSigTysB
  -- Except is not mirrored: its generic classes hold host values as well as core ones
  let bases := (TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).filter (· != ``Except)
  let mirrorsB := mirrorsB0 ++ bases.map (·.toString)
  for c in bases do
    let uses := (allTysB.filterMap fun t => match t with
      | .data l => if (l.splitOn "<").headD l == c.toString then some l else none
      | _ => none).eraseDups
    if uses.length > 1 then
      throwError "{c}: exported functions use it at {uses.length} types ({", ".intercalate uses}); Python's host records are written for one"
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ st.twinTypes.filter (!mirrorNamesB.contains ·)
  let wrappedB : List String := (st.fns.toList.filter fun f =>
    isExpB f && (f.sig.1 ++ [f.sig.2]).any (TypeScript.needsConvB st allTysB mirrorsB)).map (·.name)
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := TypeScript.cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no Python for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  types := types.filter (!st.omitTypes.contains ·)
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let ds ← types.toList.mapM fun c => do
    let (d, ns) ← declType st data c mirrorNamesB
    if d.isEmpty then return (d, ns)
    let md := if mirrorNamesB.contains c && !st.twinTypes.contains c then
      ((st.types.find? (·.lean.isAppOf c)).map fun ti => (mirrorDeclPy st allTysB mirrorsB ti, [shortPyB ti.label])).getD ([], [])
      else ([], [])
    return ((← TypeScript.docOf c).map (fun l => if l.isEmpty then "#" else s!"# {l}") ++ d ++
      (md.1.map (fun l => if l.isEmpty then "" else l)), ns ++ md.2)
  let typeNames := ds.flatMap (·.2)
  distinct "types" typeNames
  let isRoot (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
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
  let convLinesB := convDeclsPy st allTysB mirrorsB (TypeScript.untwinnedSigTys st isExpB) ++ mirrorConvDeclsPy st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
  let types' := ("Bool", (⟨.bool, .bool, "bool", "", boolDef.ctors⟩ : Data)) :: data
  let table := Check.typeTable (text types') types' cfg.S
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe, cls := classOf, typed := (table[·]?) }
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
    let c : Go.Ctx := { types := ("Bool", ⟨.bool, .bool, "bool", "", boolDef.ctors⟩) :: data, sigs := cfg.S, fns := fns ++ pub }
    let doc := match (← TypeScript.fnDoc st roots f).map fun l => (l.replace "\\" "\\\\").replace "\"\"\"" "\\\"\\\"\\\"" with
      | [] => []
      | [l] => [s!"\"\"\"{l}{if l.endsWith "\"" then " " else ""}\"\"\""]
      | l :: ls => s!"\"\"\"{l}" :: ls ++ ["\"\"\""]
    let go : P (List (List String) × List String) := do
      let c ← (fn.params.zip ts).foldlM (fun c (x, t) => return (← declare c x t).1) c
      let body ← stmts c r fn.loop fn.body
      let body := if fn.loop then "while True:" :: inner body else body
      let ps ← fn.params.mapM c.name
      let head (n : String) : List String := lines (call s!"def {n}" ((ps.zip ts).map fun (p, t) => s!"{p}: {text data t}") ++ s!" -> {text data r}:")
      let checks := (ps.zip ts).flatMap fun (p, t) => match check c.types true p t with | some q => refuse s!"{(pub.lookup f.name).getD ""}: {p}" p q | none => []
      let some n := fns.lookup f.name | throw f.name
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
          let checksC := (cps.zip (ps.zip ts)).flatMap fun (cp, p, t) => match check c.types true cp t with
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
              ([], (ps.zip twTs).flatMap fun (p, t) => match check c.types true p t with
                | some q => refuse (place p) p q | none => [], s!"{twN}({", ".intercalate ps})")
            | none => (conv, checksC, ret)
          let wrapper := [s!"def {pubN}({", ".intercalate ((ps.zip sigH.1).map fun (p, t) => s!"{p}: {t}")}) -> {sigH.2}:"] ++
            inner (doc ++ conv ++ checksC ++ [s!"return {ret}"])
          return ([head n ++ inner body, wrapper], head n ++ inner body)
        else return ([head n ++ inner ((if isRoot f then doc ++ checks else []) ++ body)], head n ++ inner body)
    match go.run {} with
    | .ok ((t, core), _) =>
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
    "# pyright: reportUnnecessaryIsInstance=false, reportUnnecessaryComparison=false"] ++ imports ++ names ++ ["", ""] ++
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
