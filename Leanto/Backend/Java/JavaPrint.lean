import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Java.JavaOps
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# The same trees to Java text, and classes

The trees of Leanto/Verification/JS.lean, with Java's operations (Leanto/Backend/Java/JavaOps.lean). The text is trusted to be the
Java that does what the tree means:

* `null` is `null`; an object of fields is a record;
* an object with a `tag` (`Shape.union`) is one of the records of a sealed interface, and a test of the
  tag is a test of the record; a constructor's name (`Shape.enum`) is an enum's constant;
* `{ ...e, f: v }` makes the record with every field;
* what other code passes in is checked: a record's fields when it is made, and a public method's
  arguments; a value that holds one of Lean's passes as it is.

`==` of two boxed numbers would compare objects, so one side is unboxed first (`boxed`).
-/
namespace Leanto.Backend.Java
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind Fact P freeName cap uncap camel labelOf arrOf paren pathKey use tracked says)
open Leanto.Backend.Ruby (snake held unknown typeOf called distinct)

/-! ## Names -/

def keywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double",
   "else", "enum", "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface",
   "long", "native", "new", "package", "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch",
   "synchronized", "this", "throw", "throws", "transient", "try", "void", "volatile", "while", "true", "false", "null", "var", "yield", "record",
   "clone", "finalize", "getClass", "hashCode", "notify", "notifyAll", "toString", "wait", "_", "hv", "each", "each2", "each3", "each4", "each5", "each6"]
/-- Types that generated code uses. -/
def reservedTypes : List String := ["Rt", "BigInteger", "String", "Integer", "Long", "Boolean", "Object", "Record", "Enum", "Override"]
def upperName (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s
def typeName (s : String) : String := let s := upperName s; if reservedTypes.contains s then s ++ "_" else s
def safe (s : String) : String :=
  let s := uncap (camel s); let s := if s.front.isAlpha then s else "x" ++ s
  if keywords.contains s then s ++ "_" else s
def constant (s : String) : String := (snake s).toUpper

def quote (s : String) : String :=
  let unit (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "\\u" ++ "".pushn '0' (4 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    let n := c.toNat
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if 32 ≤ n && n < 127 then c.toString else if n < 0x10000 then unit n
    else unit (0xD800 + (n - 0x10000) / 0x400) ++ unit (0xDC00 + (n - 0x10000) % 0x400)) ++ "\""

def mask (w : Nat) : String := match w with | 8 => "0xffL" | 16 => "0xffffL" | _ => "0xffff_ffffL"
def long (n : Nat) : String := if n < 2 ^ 63 then s!"{n}L" else "0x" ++ String.ofList (Nat.toDigits 16 n) ++ "L"

/-- The name of a number, and its value. -/
def number (i : Int) : String :=
  if i == 0 then "BigInteger.ZERO" else if i == 1 then "BigInteger.ONE" else if i == 2 then "BigInteger.TWO" else if i == 10 then "BigInteger.TEN"
  else if i < 0 then s!"NEG_{i.natAbs}" else s!"N_{i}"
def numberDecl (i : Int) : String :=
  let v := if i.natAbs < 2 ^ 31 then s!"BigInteger.valueOf({i})" else if i.natAbs < 2 ^ 63 then s!"BigInteger.valueOf({i}L)" else s!"new BigInteger(\"{i}\")"
  s!"private static final BigInteger {number i} = {v};"

def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l
def lines (s : String) : List String := s.splitOn "\n"

/-- `head(a, b)`, on one line if that is not long. -/
def call (head : String) (args : List String) : String :=
  let one := s!"{head}({", ".intercalate args})"
  if one.length ≤ 110 && !one.contains '\n' then one
  else head ++ "(\n" ++ ",\n".intercalate (args.map fun a => "    " ++ a.replace "\n" "\n    ") ++ ")"

/-- The record of constructor `k` of a type that has several. -/
def ctorName (base k : String) : String := let n := upperName k; if base == n || base.endsWith ("." ++ n) || reservedTypes.contains n then n ++ "Value" else n
def classOf (d : Data) (k : String) : String := s!"{d.base}.{ctorName d.base k}"

/-- The Java of a type; `box`: as an object. -/
partial def text (types : List (String × Data)) (box : Bool) (t : Ty) : String :=
  match t with
  | .nat | .int => "BigInteger" | .str => "String"
  | .char => if box then "Integer" else "int" | .u _ => if box then "Long" else "long"
  | .arr t => s!"Rt.Array<{text types true t}>"
  | t@(.fn ..) =>
    match t.uncurry with
    | ([a], r) => s!"java.util.function.Function<{text types true a}, {text types true r}>"
    | ([a, b], r) => s!"java.util.function.BiFunction<{text types true a}, {text types true b}, {text types true r}>"
    | _ => "Object"
  | .data l => if l == "Bool" then (if box then "Boolean" else "boolean") else
    match types.lookup l with
    | none => "Object"
    | some d => match d.shape, d.ctors with
      | .opt, [_, (_, [(_, t)])] => text types true t
      | _, _ => d.base ++ d.args

/-- `t` is an option of what Java holds without an object. -/
def optional (c : Go.Ctx) (t : Ty) : Bool :=
  let h := held c t
  h != t && (match h with | .char | .u _ => true | h => h == boolTy)

/-- `e` may be a boxed number. -/
def boxed (c : Go.Ctx) : JE → Bool
  | .mem .. | .idx .. | .prim .arrGet _ => true
  | .var x => ((c.tys.lookup x).map (optional c)).getD true
  | _ => false

/-! ## Expressions -/

/-- 0 `?:`, 1 `||`, 2 `&&`, 3 `^`, 4 `&`, 5 `==`, 6 `<`, 7 `>>>`, 8 `+`, 9 `*`, 10 a sign, `!` or a cast, 12 anything closed. -/
abbrev Text := String × Nat

/-- Names that no variable has: those of Java, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ fns
/-- The variables that some statements declare, in order. -/
partial def declared : List JS → List String
  | [] | .ret _ :: _ | .cont :: _ => []
  | .const x _ _ :: b | .decl x _ :: b => x :: declared b
  | .set .. :: b => declared b
  | .block a :: b => declared a ++ declared b
  | .ifS _ a a' :: b => declared a ++ declared a' ++ declared b
  | .switch _ cs d :: b => declared d ++ cs.flatMap (declared ·.2) ++ declared b
/-- Each variable of a function gets its name: one that is declared in two places has one. -/
def nameAll (c : Go.Ctx) (xs : List String) : P Unit := xs.forM fun x => modify fun s =>
  if (s.named.lookup x).isSome then s else
  let y := freeName (notVars (c.fns.map (·.2)) ++ s.temps) (safe x)
  { s with temps := y :: s.temps, named := (x, y) :: s.named }
/-- A name for a value where it is an object of constructor `k`: no variable's. -/
def fresh (c : Go.Ctx) (k : String) : P String := do
  let y := freeName (notVars (c.fns.map (·.2)) ++ (← get).temps) (safe k)
  modify fun s => { s with temps := y :: s.temps }
  return y

mutual
/-- The text of `e`, a value of type `t`, and how tightly it binds. -/
partial def expr (c : Go.Ctx) (t : Ty) (e : JE) : P Text := do
  let bool (c : Go.Ctx) (e : JE) : P Text := expr c boolTy e
  let any (e : JE) : P Text := do expr c (← typeOf c e) e
  let neg (s : Text) : Text := (s!"!{paren 10 s}", 10)
  let whole := t
  let t := if e matches .obj .. | .arr _ | .str _ | .spread .. then held c t else t
  let make (d : Data) (n : String) (as : List String) : Text := (call s!"new {n}{if d.args.isEmpty then "" else "<>"}" as, 12)
  match e with
  | .var x => do let y ← c.name x; use y; return (y, 12)
  | .big i _ => do
    if ![0, 1, 2, 10].contains i then use s!"#{i}"
    return (number i, 12)
  | .num n _ => return (toString n, 12)
  | .str s => match t with
    | .str => return (quote s, 12)
    | .data l => do let d ← c.data l; if d.shape == .enum then return (s!"{d.base}.{constant s}", 12) else throw s!"a name of type {l}"
    | _ => throw "a string of another type"
  | .bool b => return (if b then "true" else "false", 12)
  | .null => return ("null", 12)
  | .obj fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let args (ctor : String) (es : List JE) : P (List String) := do
      let some ts := d.ctors.lookup ctor | throw s!"{l} has no constructor {ctor}"
      if ts.length ≠ es.length then throw s!"{l}.{ctor}: fields"
      (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1
    match d.shape, d.ctors, es with
    | .union, _, .str k :: es => if fs.head? == some "tag" then return make d (classOf d k) (← args k es) else throw l
    | .struct, [(k, _)], _ => return make d d.base (← args k es)
    | .nul, [_, (k, _)], _ => return make d d.base (← args k es)
    | _, _, _ => throw s!"an object of type {l}"
  | .arr es => do
    let .data l := t | throw "a pair of no type"
    let d ← c.data l
    let [(_, ts)] := d.ctors | throw s!"a pair of type {l}"
    if ts.length ≠ es.length || es.length ≠ 2 then throw s!"a pair of type {l}"
    return make d d.base (← (ts.zip es).mapM fun ((_, t), e) => return (← expr c t e).1)
  | .spread e fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let (.struct, [(_, ts)]) := (d.shape, d.ctors) | throw s!"a copy of a value of type {l}"
    if (pathKey e).isNone then throw "a copy of a value that has no name"
    let x := paren 12 (← expr c t e)
    return make d d.base (← ts.mapM fun (f, t) => match (fs.zip es).lookup f with
      | some e => return (← expr c t e).1
      | none => pure s!"{x}.{safe f}()")
  | .mem e f => do
    let .data l ← typeOf c e | throw s!"field {f} of no structure"
    let d ← c.data l
    if d.shape == .union then
      let some k := c.known d e | throw s!"{f} of {l}, whose constructor is not known"
      match k.name with
      | some y => use y; return (s!"{y}.{safe f}()", 12)
      | none => return (s!"(({classOf d k.ctor}{d.args}) {paren 10 (← any e)}).{safe f}()", 12)
    return (s!"{paren 12 (← any e)}.{safe f}()", 12)
  | .idx e i => return (s!"{paren 12 (← any e)}.{if i == 0 then "first" else "second"}()", 12)
  | .isNull e => return (s!"{paren 6 (← any e)} == null", 5)
  | .not (.isNull e) => return (s!"{paren 6 (← any e)} != null", 5)
  | .eqs (.mem e "tag") s => return (← isA c e s none, 6)
  | .eqs e s => same c false e s
  | .not (.eqs (.mem e "tag") s) => return neg (← bool c (.eqs (.mem e "tag") s))
  | .not (.eqs e s) => same c true e s
  | .ncmp o a b => plain c o false a b
  | .not (.ncmp o a b) => plain c o true a b
  | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) => compare c .eq true a b
  | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => compare c .lt true a b
  | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => compare c .le true a b
  | .not e => return neg (← bool c e)
  | .and a b => return (s!"{paren 2 (← bool c a)} && {paren 3 (← bool (c.learn true a) b)}", 2)
  | .or a b => do
    let x ← bool c a; let y ← bool (c.learn false a) b
    let side (s : Text) : String := if s.2 == 2 then s!"({s.1})" else s.1
    return (s!"{side x} || {paren 2 (side y, y.2)}", 1)
  | .cond q a b => do
    -- of a number and a boxed number Java would make a number, and fail on `null`
    let box := optional c whole && !(a matches .null) && !(b matches .null)
    let side (e : JE) (s : Text) : Text := if box && !(e matches .cond ..) then (s!"({text c.types true whole}) {paren 10 s}", 10) else s
    let x ← expr (c.learn true q) whole a
    let y ← expr (c.learn false q) whole b
    let q ← bool c q
    return (s!"{paren 1 q} ? {paren 1 (side a x)} : {paren 0 (side b y)}", 0)
  | .call f es => do
    let some (ts, _) := c.sigs.lookup f | throw s!"no function {f}"
    let some g := c.fns.lookup f | throw s!"no function {f}"
    return (call g (← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1), 12)
  | .host f _ es => do
    let ft ← Go.tyOf c f
    let (ts, _) := ft.uncurry
    let fs ← expr c ft f
    let r := call (paren 12 fs ++ ".apply") (← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1)
    -- what the host returned is checked here, as what it is given is checked where it comes in
    let bad : Option (String × String) := match ft.uncurry.2 with
      | .nat => some ("Rt.badNat(hv)", "a number, not negative")
      | .int => some ("hv == null", "a number")
      | .str => some ("Rt.badString(hv)", "a string without half surrogate pairs")
      | .char => some ("Rt.badChar(hv)", "a character")
      | .u 64 => some ("hv == null", "a long")
      | .u w => some (s!"hv == null || hv >>> {w} != 0", s!"a number of {w} bits, not negative")
      | .data "Bool" => some ("hv == null", "a boolean")
      | _ => none
    match bad with
    | some (b, w) => return (call "Rt.hostResult" [r, s!"hv -> {b}", quote w], 12)
    | none => return (r, 12)
  | .prim o es => op c whole o es

/-- Whether `e` is the string `s`, or the constant. -/
partial def same (c : Go.Ctx) (no : Bool) (e : JE) (s : String) : P Text := do
  let t ← typeOf c e
  if t != .str then return ← infix' c (if no then "!=" else "==") 5 t e (.str s)
  let x := s!"{paren 12 (← expr c t e)}.equals({quote s})"
  return if no then ("!" ++ x, 10) else (x, 12)

/-- Whether `e` was made by constructor `k`; `y`: a name for it as that record. -/
partial def isA (c : Go.Ctx) (e : JE) (k : String) (y : Option String) : P String := do
  let t ← typeOf c e
  let d ← c.data (← labelOf t)
  return s!"{paren 7 (← expr c t e)} instanceof {classOf d k}{d.args}{match y with | some y => s!" {y}" | none => ""}"

partial def infix' (c : Go.Ctx) (o : String) (p : Nat) (t : Ty) (a b : JE) : P Text :=
  return (s!"{paren p (← expr c t a)} {o} {paren (p + 1) (← expr c t b)}", p)

/-- Two characters, or numbers of fixed width. -/
partial def plain (c : Go.Ctx) (o : Cmp) (no : Bool) (a b : JE) : P Text := do
  let num : JE → Bool := fun | .num .. => true | _ => false
  -- a number is of the type of what it is compared with
  let long' (e : JE) : P Bool := do
    if num e then return true
    let t ← typeOf c e
    return match t with | .u _ => true | _ => false
  let side (e e' : JE) : P Text := do match e with
    | .num n _ =>
      if ← long' e' then pure (long n, 12) else if n == 39 then pure ("'\\''", 12) else if n == 92 then pure ("'\\\\'", 12)
      else if 32 ≤ n && n < 127 then pure (s!"'{Char.ofNat n}'", 12) else pure (toString n, 12)
    | e => do expr c (← typeOf c e) e
  let (s, p) := match o, no with
    | .eq, false => ("==", 5) | .eq, true => ("!=", 5) | .lt, false => ("<", 6) | .lt, true => (">=", 6) | .le, false => ("<=", 6) | .le, true => (">", 6)
  let x ← side a b
  let x ← if o == .eq && boxed c a && boxed c b then do pure (s!"({text c.types false (← typeOf c a)}) {paren 10 x}", 10) else pure x
  return (s!"{paren (if p == 5 then 6 else 7) x} {s} {paren (p + 1) (← side b a)}", p)

/-- Two `BigInteger`s. -/
partial def compare (c : Go.Ctx) (o : Cmp) (no : Bool) (a b : JE) : P Text := do
  let sign (x : JE) (swap : Bool) : P Text := do
    let s := match o, no, swap with
      | .eq, false, _ => "==" | .eq, true, _ => "!="
      | .lt, false, false | .le, true, true => "<" | .lt, true, false | .le, false, true => ">="
      | .le, false, false | .lt, true, true => "<=" | .le, true, false | .lt, false, true => ">"
    return (s!"{paren 12 (← expr c .nat x)}.signum() {s} 0", if o == .eq then 5 else 6)
  match a, b with
  | a, .big 0 _ => sign a false
  | .big 0 _, b => sign b true
  | a, b =>
    let x := paren 12 (← expr c .nat a); let y := (← expr c .nat b).1
    match o with
    | .eq => return if no then (s!"!{x}.equals({y})", 10) else (s!"{x}.equals({y})", 12)
    | .lt => return (s!"{x}.compareTo({y}) {if no then ">=" else "<"} 0", 6)
    | .le => return (s!"{x}.compareTo({y}) {if no then ">" else "<="} 0", 6)

partial def op (c : Go.Ctx) (t : Ty) (o : Op) (es : List JE) : P Text := do
  let rt (f : String) (as : List (Ty × JE)) : P Text := return (call s!"Rt.{f}" (← as.mapM fun (t, e) => return (← expr c t e).1), 12)
  let on (f : String) (a b : JE) : P Text := return (call s!"{paren 12 (← expr c .nat a)}.{f}" [(← expr c .nat b).1], 12)
  let low (w : Nat) (s : Text) : Text := if w == 64 then s else (s!"{paren 12 s} & {mask w}", 4)
  let positive (e : JE) : Bool := match e with | .big i _ => i > 0 | _ => false
  let int (e : JE) : P String := do match e with
    | .big i _ => if i < 2 ^ 31 then return toString i else throw "an index that no array has"
    | e => return s!"{paren 12 (← expr c .nat e)}.intValue()"
  match o, es with
  | .natAdd, [a, b] | .intAdd, [a, b] => on "add" a b
  | .natMul, [a, b] | .intMul, [a, b] => on "multiply" a b
  | .intSub, [a, b] => on "subtract" a b
  | .natSub, [a, b] => rt "natSub" [(.nat, a), (.nat, b)]
  | .natDiv, [a, b] => rt "natDiv" [(.nat, a), (.nat, b)]
  | .natMod, [a, b] => rt "natMod" [(.nat, a), (.nat, b)]
  | .intDiv, [a, b] => rt "intDiv" [(.int, a), (.int, b)]
  -- `mod` is never negative
  | .intMod, [a, b] => if positive b then on "mod" a b else rt "intMod" [(.int, a), (.int, b)]
  | .natLt, [a, b] | .intLt, [a, b] => compare c .lt false a b
  | .natLe, [a, b] | .intLe, [a, b] => compare c .le false a b
  | .natEq, [a, b] | .intEq, [a, b] => compare c .eq false a b
  | .strEq, [a, b] => return (s!"{paren 12 (← expr c .str a)}.equals({(← expr c .str b).1})", 12)
  | .strLt, [a, b] => rt "strLt" [(.str, a), (.str, b)]
  | .strAppend, [a, b] => infix' c "+" 8 .str a b
  | .intOfNat, [a] => expr c .nat a
  | .charToNat, [a] => return (s!"BigInteger.valueOf({(← expr c .char a).1})", 12)
  | .uToNat 64, [a] => rt "ofU64" [(.u 64, a)]
  | .uToNat w, [a] => return (s!"BigInteger.valueOf({(← expr c (.u w) a).1})", 12)
  | .intToNat, [a] => rt "intToNat" [(.int, a)]
  | .uOfNat w, [.big n _] => return (long (n.toNat % 2 ^ w), 12)
  | .uOfNat w, [a] => do
    match a with
    | .prim (.uToNat v) [x] => let x ← expr c (.u v) x; return if v ≤ w then x else low w x
    | .prim .charToNat [x] => let x ← expr c .char x; return if 32 ≤ w then (s!"(long) {paren 10 x}", 10) else low w x
    | a => return low w (s!"{paren 12 (← expr c .nat a)}.longValue()", 12)
  | .uAdd w, [a, b] => return low w (← infix' c "+" 8 (.u w) a b)
  | .uSub w, [a, b] => return low w (← infix' c "-" 8 (.u w) a b)
  | .uMul w, [a, b] => return low w (← infix' c "*" 9 (.u w) a b)
  | .uXor w, [a, b] => return (s!"{paren 5 (← expr c (.u w) a)} ^ {paren 5 (← expr c (.u w) b)}", 3)
  | .uShr w, [a, b] => do
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (toString (n.toNat % 2 ^ w % w))
      | _ => pure s!"({paren 5 (← expr c (.u w) b)} & {w - 1})"
    return (s!"{paren 8 (← expr c (.u w) a)} >>> {y}", 7)
  | .strChars, [a] => rt "chars" [(.str, a)]
  | .strOfChars, [a] => do rt "string" [(← Go.listL c .char, a)]
  | .natRepr, [a] => return (s!"{paren 12 (← expr c .nat a)}.toString()", 12)
  | .charOfNat, [a] => rt "charOfNat" [(.nat, a)]
  | .arrEmpty _, [] => return ("Rt.empty()", 12)
  | .arrSize, [a] => return (s!"BigInteger.valueOf({paren 12 (← expr c (← typeOf c a) a)}.size())", 12)
  | .arrGet, [a, i] => return (s!"{paren 12 (← expr c (← typeOf c a) a)}.get({← int i})", 12)
  | .arrSet, [a, i, x] => do rt "set" [(t, a), (.nat, i), (← arrOf t, x)]
  | .arrPush, [a, x] => do rt "push" [(t, a), (← arrOf t, x)]
  | .arrAppend, [a, b] => rt "append" [(t, a), (t, b)]
  | .arrSlice, [a, i, j] => rt "slice" [(t, a), (.nat, i), (.nat, j)]
  | .arrOfList, [a] => do rt "array" [(← Go.listL c (← arrOf t), a)]
  | .arrToList, [a] => do rt "listOf" [(.arr (← c.elem (← labelOf t)), a)]
  | .listRevAppend, [a, b] => if b matches .null then rt "reverse" [(t, a)] else rt "reverseOnto" [(t, a), (t, b)]
  | _, _ => throw s!"operation {opName o}"
end

/-! ## Statements -/

def declare (c : Go.Ctx) (x : String) (t : Ty) : P (Go.Ctx × String) := do
  let some y := (← get).named.lookup x | throw s!"the variable {x}"
  return ({ c.forget x with tys := (x, t) :: c.tys, locals := (x, y) :: c.locals }, y)

/-- `}`, or `else` and the lines `b`; when `b` is one `if`, `else if`. -/
def elseLines (b : List String) : List String :=
  match b with
  | [] => ["}"]
  | h :: r =>
    if h.startsWith "if (" && r.getLast? == some "}" && r.dropLast.all (fun l => l.startsWith " " || l.startsWith "} else") then ("} else " ++ h) :: r
    else "} else {" :: inner b ++ ["}"]

/-- `q` as a test of which constructor a value has, and whether it is the opposite. -/
def tagTest : JE → Option (JE × String × Bool)
  | .eqs (.mem e "tag") k => if (pathKey e).isSome then some (e, k, true) else none
  | .not (.eqs (.mem e "tag") k) => if (pathKey e).isSome then some (e, k, false) else none
  | _ => none

mutual
/-- The lines of some statements, of a function that returns `r`. `last`: they end the loop's body,
where `continue` says nothing. -/
partial def stmts (c : Go.Ctx) (r : Ty) (last : Bool) : List JS → P (List String)
  | [] => return []
  | .const x t e :: rest => do
    let s := (← expr c t e).1
    let (c, y) ← declare c x t
    return lines s!"{text c.types false t} {y} = {s};" ++ (← stmts c r last rest)
  | .decl x t :: rest => do
    let (c, y) ← declare c x t
    return s!"{text c.types false t} {y};" :: (← stmts c r last rest)
  | .set x e :: rest => do
    let some t := c.tys.lookup x | throw x
    let s := (← expr c t e).1
    return lines s!"{← c.name x} = {s};" ++ (← stmts (c.forget x) r last rest)
  | .ret e :: _ => return lines s!"return {(← expr c r e).1};"
  | .cont :: _ => return if last then [] else ["continue;"]
  | .block b :: rest => do
    let ls ← stmts c r (last && rest.isEmpty) b
    -- a name that is declared again after it
    let ls := if (declared b).any (declared rest).contains then "{" :: inner ls ++ ["}"] else ls
    return ls ++ (← stmts c r last rest)
  | .ifS q a b :: rest => do
    let on := TypeScript.leaves a && b.isEmpty
    let la := last && rest.isEmpty && !b.isEmpty
    let after (c : Go.Ctx) : P (List String) := stmts c r last rest
    let no := c.learn false q
    match tagTest q with
    | some (e, k, yes) => do
      let y ← fresh c k
      let some p := pathKey e | throw "a path"
      let named := { c with facts := ⟨p, k, some y⟩ :: c.facts }
      if yes then
        let (a, u) ← tracked y (stmts named r la a)
        let t := s!"if ({← isA c e k (if u then some y else none)}) \{"
        if on then return t :: inner a ++ ["}"] ++ (← after no)
        return t :: inner a ++ elseLines (← stmts no r la b) ++ (← after c)
      else
        let a ← stmts (c.learn true q) r la a
        let (b', u) ← tracked y (if on then after named else stmts named r la b)
        let t := s!"if (!({← isA c e k (if u then some y else none)})) \{"
        if on then return t :: inner a ++ ["}"] ++ b'
        return t :: inner a ++ elseLines b' ++ (← after c)
    | none => do
      let t := s!"if ({(← expr c boolTy q).1}) \{"
      let a ← stmts (c.learn true q) r la a
      if on then return t :: inner a ++ ["}"] ++ (← after no)
      return t :: inner a ++ elseLines (← stmts no r la b) ++ (← after c)
  | .switch k cs d :: rest => do
    let la := last && rest.isEmpty
    let dl ← stmts (cs.foldl (fun c (n, _) => c.learn false (.eqs k n)) c) r la d
    let more ← stmts c r last rest
    match k with
    | .mem e "tag" => do
      let t ← typeOf c e
      let data ← c.data (← labelOf t)
      let some p := pathKey e | throw "a switch on a value that has no name"
      -- another arm may use the same names
      let before := (← get).temps
      let arm (n : String) (b : List JS) : P (String × List String × Bool) := do
        let y ← fresh c n
        let (ls, u) ← tracked y (stmts { c with facts := ⟨p, n, some y⟩ :: c.facts } r la b)
        modify ({ · with temps := before })
        return (s!"case {classOf data n}{data.args} {y}", ls, u)
      let arms ← cs.mapM fun (n, b) => return (n, ← arm n b)
      let arms := together (arms.filter fun (_, _, ls, u) => u || ls != dl) fun a b => !a.2.2.2 && !b.2.2.2 && a.2.2.1 == b.2.2.1
      let others := (data.ctors.map (·.1)).filter fun n => !arms.any (·.1 == n)
      let arms := arms.map (·.2)
      let final ← match others with
        | [] => pure []
        | [n] => do let (h, ls, _) ← arm n ((cs.lookup n).getD d); pure [(h, ls)]
        | _ => pure [("default", dl)]
      return cases (← expr c t e).1 (arms.map (fun (h, ls, _) => (h, ls)) ++ final) ++ more
    | k => do
      let t ← typeOf c k
      let data ← c.data (← labelOf t)
      let arms ← cs.mapM fun (n, b) => return (n, ← stmts (c.learn true (.eqs k n)) r la b)
      let groups := (arms.filter (·.2 != dl)).foldl (init := ([] : List (List String × List String))) fun gs (n, b) =>
        if gs.any (·.2 == b) then gs.map fun g => if g.2 == b then (g.1 ++ [n], b) else g else gs ++ [([n], b)]
      match groups with
      | [] => return dl ++ more
      | [([n], b)] => return s!"if ({(← expr c boolTy (.eqs k n)).1}) \{" :: inner b ++ elseLines dl ++ more
      | gs => return cases (← expr c t k).1 (gs.map (fun (ns, b) => ("case " ++ ", ".intercalate (ns.map constant), b)) ++ [("default", dl)]) ++ more
where
  /-- Those that do the same, next to each other. -/
  together {α} (as : List α) (eq : α → α → Bool) : List α :=
    (as.foldl (init := ([] : List (List α))) fun gs a => if gs.any (fun g => g.head?.any (eq a)) then gs.map fun g => if g.head?.any (eq a) then g ++ [a] else g else gs ++ [[a]]).flatten
  cases (x : String) (arms : List (String × List String)) : List String :=
    s!"switch ({x}) \{" :: inner (arms.flatMap fun (h, b) =>
      match b with
      | [l] => if l.length + h.length ≤ 100 then [s!"{h} -> \{ {l} }"] else s!"{h} -> \{" :: inner b ++ ["}"]
      | b => s!"{h} -> \{" :: inner b ++ ["}"]) ++ ["}"]
end

/-! ## Classes -/

/-- The module's class, and the names that a record inside an interface hides. -/
structure Names where
  outer : String
  hidden : List String

partial def javaType (m : Names) (box : Bool) (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ts ← xs.toList.mapM fun x => do javaType m true (← inferType x) mirrors
      let r ← javaType m true b mirrors
      match ts with
      | [a] => return s!"java.util.function.Function<{a}, {r}>"
      | [a, c] => return s!"java.util.function.BiFunction<{a}, {c}, {r}>"
      | _ => throwError "a callback takes one or two arguments"
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.toList.mapM fun a => javaType m true a mirrors)}>" 
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int => return "BigInteger"
  | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 => return if box then "Long" else "long"
  | some ``Char => return if box then "Integer" else "int"
  | some ``String => return "String"
  | some ``Bool => return if box then "Boolean" else "boolean"
  | some ``List => of "Rt.List" #[args[0]!]
  | some ``Array => of "Rt.Array" #[args[0]!]
  | some ``Option => if ← nullable args[0]! then of "Rt.Some" #[args[0]!] else javaType m true args[0]! mirrors
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map => of "Rt.Map" #[args[0]!, args[1]!]
  | some ``Set => of "Rt.Set" #[args[0]!]
  | some c =>
    let nb := typeName c.getString!
    let n := (if m.hidden.contains nb then s!"{m.outer}.{nb}" else nb) ++ (if mirrors.contains c then "Core" else "")
    let args ← typeArgs t
    if args.isEmpty then return n else of n args.toArray
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    throwError "no Java type for{indentExpr t}"

def dataOf (m : Names) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let full ← javaType m true (if e.isAppOf ``Option then mkConst ``Nat else e) mirrors
  let (base, args) := match full.splitOn "<" with
    | [a] => (a, "")
    | a :: r => (a, "<" ++ "<".intercalate r)
    | [] => ("?", "")
  let kind : Kind := match e.getAppFn.constName? with
    | some ``List => .list | some ``Map => .map | some ``Set => .set | some ``Option => .opt | some ``Prod => .pair | _ => .user
  if kind == .opt then return { kind, shape := s, base := "Rt.Some", args := s!"<{← javaType m true e.appArg! mirrors}>", ctors := t.ctors }
  return { kind, shape := s, base, args, ctors := t.ctors }

/-- A condition that is true if `x` is not a `t`, how tightly it binds, and what a `t` is, in words; none if every
Java value is one. `deep`: what is in a list or an array is checked too, and those fields of an object that no constructor has checked
(Dyn/Inside.lean). `box`: `x` is an object. `k`: lambdas around. -/
partial def check (types : List (String × Data)) (deep box : Bool) (k : Nat) (x : String) (t : Ty) : Option (Text × String) := do
  let v := if k == 0 then "each" else s!"each{k + 1}"
  let fn (t : Ty) : Option (String × String) := (check types deep true (k + 1) v t).map fun (b, w) => (s!"{v} -> {b.1}", w)
  let missing : Text := (s!"{x} == null", 5)
  match t with
  | .fn .. => some (missing, "a function")
  | .nat => some ((s!"Rt.badNat({x})", 12), "a number, not negative")
  | .int => some (missing, "a number")
  | .str => some ((s!"Rt.badString({x})", 12), "a string without half surrogate pairs")
  | .char => some ((s!"Rt.badChar({x})", 12), "a character")
  | .u 64 => if box then some (missing, "a long") else none
  | .u w =>
    let t := s!"({x} & ~{mask w}) != 0"
    some (if box then (s!"{x} == null || {t}", 1) else (t, 5), s!"a number of {w} bits, not negative")
  | .arr t => match (if deep then fn t else none) with
    | some (f, w) => some ((s!"Rt.badArray({x}, {f})", 12), s!"an array of: {w}")
    | none => some (missing, "an array")
  | .data l =>
    if l == "Bool" then (if box then some (missing, "a boolean") else none) else
    let d ← types.lookup l
    match d.kind, d.shape, d.ctors with
    | .list, _, [_, (_, (_, t) :: _)] => if deep then let (f, w) ← fn t; some ((s!"Rt.badList({x}, {f})", 12), s!"a list of: {w}") else none
    | .map, _, _ => none
    | _, .opt, [_, (_, [(_, t)])] =>
      let (b, w) ← check types deep true k x t
      if b.1 == missing.1 then none else
      let b : Text := if b.1.startsWith (missing.1 ++ " || ") then ((b.1.drop (missing.1.length + 4)).toString, 1) else b
      some ((s!"{x} != null && {paren 3 b}", 2), s!"{w}, or null")
    | _, .nul, _ => none
    | _, .pair, [(_, [(_, a), (_, b)])] =>
      let parts := [(a, "first"), (b, "second")].filterMap fun (t, f) => check types deep true k s!"{x}.{f}()" t
      some ((" || ".intercalate (missing.1 :: parts.map fun p => paren 3 p.1), 1), s!"a pair of: {"; ".intercalate (parts.map (·.2))}")
    | _, _, _ =>
      let fields (x : String) (fs : List (String × Ty)) : List (String × (Text × String)) := if !deep || !(d.shape == Shape.struct || d.shape == Shape.union) then [] else
        (fs.filter (d.inside.contains ·.1)).filterMap fun (f, t) => (check types deep true k s!"{x}.{safe f}()" t).map (f, ·)
      let parts : List (String × List (String × (Text × String))) := d.ctors.map fun (c, fs) => (c, if d.shape == Shape.union then fields s!"(({classOf d c}{d.args}) {x})" fs else fields x fs)
      let qs := parts.flatMap fun (c, ps) => if d.shape != Shape.union then ps.map (paren 2 ·.2.1) else
        if ps.isEmpty then [] else
          let all := " || ".intercalate (ps.map (paren 2 ·.2.1))
          [s!"{x} instanceof {classOf d c}{d.args} && {if ps.length > 1 then s!"({all})" else paren 3 ((ps.map (·.2.1)).headD ("", 0))}"]
      if qs.isEmpty then some (missing, d.base) else
        some ((" || ".intercalate (missing.1 :: qs), 1), s!"{d.base}; {"; ".intercalate ((parts.flatMap (·.2)).map fun (f, _, w) => s!"{safe f}: {w}")}")

def refuse (place x : String) (c : Text × String) : List String :=
  lines (s!"if ({c.1.1}) " ++ call "throw Rt.refused" [quote place, quote c.2, x] ++ ";")

def userCtors (c : Name) : MetaM (List Name) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  return iv.ctors

/-! ## Host-shaped boundaries (see TSPrint's boundary section) -/

partial def javaHostType (m : Names) (box : Bool) (mirrors : List Name) (t : Expr) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ts ← xs.toList.mapM fun x => do javaHostType m true mirrors (← inferType x)
      let r ← javaHostType m true mirrors b
      match ts with
      | [a] => return s!"java.util.function.Function<{a}, {r}>"
      | [a, c] => return s!"java.util.function.BiFunction<{a}, {c}, {r}>"
      | _ => throwError "a callback takes one or two arguments"
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.toList.mapM (javaHostType m true mirrors))}>"
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int => return "BigInteger"
  | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 => return if box then "Long" else "long"
  | some ``Char => return if box then "Integer" else "int"
  | some ``String => return "String"
  | some ``Bool => return if box then "Boolean" else "boolean"
  | some ``List => of "List" #[args[0]!]
  | some ``Array => of "List" #[args[0]!]
  | some ``Option => javaHostType m true mirrors args[0]!
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map | some ``Set => javaType m box t mirrors
  | some c =>
    let n := typeName c.getString!
    let targs ← typeArgs t
    if targs.isEmpty then return n else of n targs.toArray
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    return ← javaType m box t mirrors

/-- The Java declaration of a user's type. -/
def declType (m : Names) (st : St) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM (List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return TypeScript.tyVar (← x.fvarId!.getUserName)
  let n := typeName c.getString! ++ (if host then "" else if mirrors.contains c then "Core" else "")
  let ps := if params.isEmpty then "" else s!"<{", ".intercalate params}>"
  -- a type with parameters is written once: a field is checked if every use of the type asks the same
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let open_ ← Dyn.Tree.ofParams c
  let checked (k i : Nat) (f ty : String) : Option (Text × String) :=
    let deep := deep && !open_ k i
    let cs := all.map fun t => do
      let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?
      -- a field of one of the type's parameters is what the uses say it is
      let q := check data deep false 0 f t
      if params.contains ty && q.any (·.1.1 != s!"{f} == null") then check data deep false 0 s!"(({text data true t}) (Object) {f})" t else q
    match cs with | a :: r => if r.all (· == a) then a else none | [] => none
  let body (k : Nat) (n shown impl vis : String) (cn : Name) : MetaM (List String) := do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do if host then javaHostType m false mirrors (← inferType y) else javaType m false (← inferType y) mirrors
      let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map safe
      distinct n fs
      let cs := if host then [] else (fs.zip ts).zipIdx.flatMap fun ((f, ty), i) => match checked k i f ty with | some c => refuse s!"{shown}.{f}" f c | none => []
      let head := call s!"{vis}record {n}{ps}" ((ts.zip fs).map fun (t, f) => s!"{t} {f}") ++ impl
      if cs.isEmpty then return lines (head ++ " {}")
      return lines (head ++ " {") ++ inner (s!"public {n} \{" :: inner cs ++ ["}"]) ++ ["}"]
  match TypeScript.shapeOf ti with
  | .enum => return [s!"public enum {n} \{ {", ".intercalate (ti.ctors.map (constant ·.1))} }"]
  | .struct => body 0 n n "" "public " iv.ctors.head!
  | _ =>
    let cs := ti.ctors.map fun (k, _) => ctorName n k
    distinct n cs
    let ds ← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body i k s!"{n}.{k}" s!" implements {n}{ps}" "" cn
    return s!"public sealed interface {n}{ps} \{" :: inner ([""].intercalate ds) ++ ["}"]

def shortJavaB (l : String) : String := typeName (TypeScript.headOfB l)

partial def coreTyStrJava (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .fn .. =>
    match t.uncurry with
    | ([a], r) => s!"java.util.function.Function<{coreTyStrJava st all mirrors a}, {coreTyStrJava st all mirrors r}>"
    | ([a, b], r) => s!"java.util.function.BiFunction<{coreTyStrJava st all mirrors a}, {coreTyStrJava st all mirrors b}, {coreTyStrJava st all mirrors r}>"
    | _ => "Object"
  | .nat | .int => "BigInteger"
  | .u 64 => "Long"
  | .u _ => "Long"
  | .char => "Integer"
  | .str => "String"
  | .arr α => s!"Rt.Array<{coreTyStrJava st all mirrors α}>"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"Rt.List<{coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"Rt.Some<{coreTyStrJava st all mirrors α}>" else coreTyStrJava st all mirrors α
    else if TypeScript.headOfB l == "Pair" then
      s!"Rt.Pair<{coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else if TypeScript.headOfB l == "Map" then
      s!"Rt.Map<{coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else if TypeScript.headOfB l == "Set" then s!"Rt.Set<{coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Bool" then "Boolean"
    else
      let nm := shortJavaB l ++ (if mirrors.contains l || mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      match TypeScript.labelArgsB l with
      | [] => nm
      | args => s!"{nm}<{", ".intercalate (args.zipIdx.map fun (_, i) => coreTyStrJava st all mirrors (TypeScript.elemTyB st all l i))}>"

partial def hostTyStrJava (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .arr α => s!"List<{hostTyStrJava st all mirrors α}>"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"List<{hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}>"
    else if TypeScript.headOfB l == "Option" then hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)
    else if TypeScript.headOfB l == "Pair" then
      s!"Rt.Pair<{hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else if TypeScript.headOfB l == "Except" then
      s!"Except<{hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)}>"
    else if TypeScript.headOfB l == "Map" || TypeScript.headOfB l == "Set" then coreTyStrJava st all mirrors t
    else
      match TypeScript.labelArgsB l with
      | [] => if mirrors.contains l then shortJavaB l else coreTyStrJava st all mirrors t
      | args => s!"{shortJavaB l}<{", ".intercalate (args.zipIdx.map fun (_, i) => hostTyStrJava st all mirrors (TypeScript.elemTyB st all l i))}>"
  | _ => coreTyStrJava st all mirrors t

partial def toCoreEJava (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"__toCore{TypeScript.convKeyB t}({v})" else s!"Rt.Array.copyOf({v})"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"__toCore{TypeScript.convKeyB t}({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"__toCore{TypeScript.convKeyB t}({v})"
      else s!"{v} == null ? null : {toCoreEJava st all mirrors α v}"
    else if TypeScript.headOfB l == "Pair" then
      s!"new Rt.Pair<>({toCoreEJava st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".first()")}, {toCoreEJava st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".second()")})"
    else if mirrors.contains l then s!"{safe (shortJavaB l)}FromHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toCore{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostEJava (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if TypeScript.needsConvB st all mirrors α then s!"__toHost{TypeScript.convKeyB t}({v})" else s!"new java.util.ArrayList<>({v})"
  | .data l =>
    if TypeScript.headOfB l == "List" then s!"__toHost{TypeScript.convKeyB t}({v})"
    else if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      if TypeScript.nullableTyB α then s!"__toHost{TypeScript.convKeyB t}({v})"
      else s!"{v} == null ? null : {toHostEJava st all mirrors α v}"
    else if TypeScript.headOfB l == "Pair" then
      s!"new Rt.Pair<>({toHostEJava st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".first()")}, {toHostEJava st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".second()")})"
    else if mirrors.contains l then s!"{safe (shortJavaB l)}ToHost({v})"
    else if TypeScript.needsConvB st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"__toHost{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOneJava (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List String :=
  let k := TypeScript.convKeyB t
  match t with
  | .arr α =>
      [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
        s!"    var r = new java.util.ArrayList<{coreTyStrJava st all mirrors α}>();",
        s!"    for (var a : v) r.add({if TypeScript.needsConvB st all mirrors α then toCoreEJava st all mirrors α "a" else "a"});",
        "    return Rt.Array.copyOf(r);",
        "  }", "",
        s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
        s!"    var r = new java.util.ArrayList<{hostTyStrJava st all mirrors α}>();",
        s!"    for (var a : v) r.add({if TypeScript.needsConvB st all mirrors α then toHostEJava st all mirrors α "a" else "a"});",
        "    return r;",
        "  }", ""]
  | .data l =>
    if TypeScript.headOfB l == "List" then
      let α := TypeScript.elemTyB st all l 0
      let hc := hostTyStrJava st all mirrors α
      let cc := coreTyStrJava st all mirrors α
      let convC := if TypeScript.needsConvB st all mirrors α then toCoreEJava st all mirrors α "v.get(i)" else "v.get(i)"
      let convH := if TypeScript.needsConvB st all mirrors α then toHostEJava st all mirrors α "l.head()" else "l.head()"
      [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}(List<{hc}> v) \{",
        s!"    Rt.List<{cc}> r = null;",
        "    for (int i = v.size() - 1; i >= 0; i--) r = new Rt.List<>(" ++ convC ++ ", r);",
        "    return r;",
        "  }", "",
        s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
        s!"    var r = new java.util.ArrayList<{hc}>();",
        "    for (var l = v; l != null; l = l.tail()) r.add(" ++ convH ++ ");",
        "    return r;",
        "  }", ""]
    else if TypeScript.headOfB l == "Option" && TypeScript.nullableTyB (TypeScript.elemTyB st all l 0) then
      let α := TypeScript.elemTyB st all l 0
      [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
        "    if (v == null) return null;",
        s!"    return new Rt.Some<>({toCoreEJava st all mirrors α "v"});",
        "  }", "",
        s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
        "    if (v == null) return null;",
        s!"    return {toHostEJava st all mirrors α "v.val()"};",
        "  }", ""]
    else if TypeScript.headOfB l == "Except" then
      let eh := hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)
      let ec := coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 0)
      let ah := hostTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)
      let ac := coreTyStrJava st all mirrors (TypeScript.elemTyB st all l 1)
      [s!"private static Except<{ec}, {ac}> __toCore{k}(Except<{eh}, {ah}> v) \{",
        s!"    if (v instanceof Except.Ok<{eh}, {ah}> ok) return new Except.Ok<{ec}, {ac}>({toCoreEJava st all mirrors (TypeScript.elemTyB st all l 1) "ok.a()"});",
        s!"    return new Except.Error<{ec}, {ac}>(((Except.Error<{eh}, {ah}>) v).a());",
        "  }", "",
        s!"private static Except<{eh}, {ah}> __toHost{k}(Except<{ec}, {ac}> v) \{",
        s!"    if (v instanceof Except.Ok<{ec}, {ac}> ok) return new Except.Ok<{eh}, {ah}>({toHostEJava st all mirrors (TypeScript.elemTyB st all l 1) "ok.a()"});",
        s!"    return new Except.Error<{eh}, {ah}>(((Except.Error<{ec}, {ac}>) v).a());",
        "  }", ""]
    else
      match TypeScript.tyInfoOfB st l with
      | some ti =>
        if !(mirrors.contains l) && (TypeScript.shapeOf ti matches .struct | .union) then
          match TypeScript.shapeOf ti with
          | .struct =>
            let fs := ti.ctors.head!.2
            let coreNm := shortJavaB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ", ".intercalate (fs.map fun (f, ft) => toCoreEJava st all mirrors ft (s!"v.{safe f}()"))
            let fc := ", ".intercalate (fs.map fun (f, ft) => toHostEJava st all mirrors ft (s!"v.{safe f}()"))
            let cInst := if (TypeScript.labelArgsB l).isEmpty then "" else s!"<{", ".intercalate ((TypeScript.labelArgsB l).zipIdx.map fun (_, i) => coreTyStrJava st all mirrors (TypeScript.elemTyB st all l i))}>"
            let hInst := if (TypeScript.labelArgsB l).isEmpty then "" else s!"<{", ".intercalate ((TypeScript.labelArgsB l).zipIdx.map fun (_, i) => hostTyStrJava st all mirrors (TypeScript.elemTyB st all l i))}>"
            [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
              s!"    return new {coreNm}{cInst}({fh});",
              "  }", "",
              s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
              s!"    return new {shortJavaB l}{hInst}({fc});",
              "  }", ""]
          | .union =>
            let hArgs := ", ".intercalate ((TypeScript.labelArgsB l).zipIdx.map fun (_, i) => hostTyStrJava st all mirrors (TypeScript.elemTyB st all l i))
            let cArgs := ", ".intercalate ((TypeScript.labelArgsB l).zipIdx.map fun (_, i) => coreTyStrJava st all mirrors (TypeScript.elemTyB st all l i))
            let hInst := if hArgs.isEmpty then "" else s!"<{hArgs}>"
            let cInst := if cArgs.isEmpty then "" else s!"<{cArgs}>"
            let coreNm := shortJavaB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ti.ctors.map fun (cn, fs) =>
              s!"        if (v instanceof {shortJavaB l}.{ctorName (shortJavaB l) cn}{hInst} x) return new {coreNm}.{ctorName coreNm cn}{cInst}({", ".intercalate (fs.map fun (f, ft) => toCoreEJava st all mirrors ft (s!"x.{safe f}()"))});"
            let fc := ti.ctors.map fun (cn, fs) =>
              s!"        if (v instanceof {coreNm}.{ctorName coreNm cn}{cInst} x) return new {shortJavaB l}.{ctorName (shortJavaB l) cn}{hInst}({", ".intercalate (fs.map fun (f, ft) => toHostEJava st all mirrors ft (s!"x.{safe f}()"))});"
            [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{"] ++ fh ++
              ["    throw new AssertionError(\"tag\");",
               "  }", "",
               s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{"] ++ fc ++
              ["    throw new AssertionError(\"tag\");",
               "  }", ""]
          | _ =>
            [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
              s!"    return {toCoreEJava st all mirrors t "v"};",
              "  }", "",
              s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
              s!"    return {toHostEJava st all mirrors t "v"};",
              "  }", ""]
        else
          [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
            s!"    return {toCoreEJava st all mirrors t "v"};",
            "  }", "",
            s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
            s!"    return {toHostEJava st all mirrors t "v"};",
            "  }", ""]
      | none =>
        [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
          s!"    return {toCoreEJava st all mirrors t "v"};",
          "  }", "",
          s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
          s!"    return {toHostEJava st all mirrors t "v"};",
          "  }", ""]
  | _ =>
      [s!"private static {coreTyStrJava st all mirrors t} __toCore{k}({hostTyStrJava st all mirrors t} v) \{",
        s!"    return {toCoreEJava st all mirrors t "v"};",
        "  }", "",
        s!"private static {hostTyStrJava st all mirrors t} __toHost{k}({coreTyStrJava st all mirrors t} v) \{",
        s!"    return {toHostEJava st all mirrors t "v"};",
        "  }", ""]

def convDeclsJava (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List String :=
  let needs := (TypeScript.walkTysB st boundary).filter fun t =>
    TypeScript.needsConvB st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let k := TypeScript.convKeyB t
    if seen.contains k then (seen, out)
    else (k :: seen, out ++ convOneJava st all mirrors t)) ([], [])).2

def mirrorConvDeclJava (st : St) (all : List Ty) (mirrors : List String) (l : String) : List String :=
  match TypeScript.tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortJavaB l
    let un := safe nm
    match TypeScript.shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => toCoreEJava st all mirrors ft (s!"v.{safe f}()"))
      let fc := ", ".intercalate (fs.map fun (f, ft) => toHostEJava st all mirrors ft (s!"v.{safe f}()"))
      [s!"private static {nm}Core {un}FromHost({nm} v) \{",
        s!"    return new {nm}Core({fh});",
        "  }", "",
        s!"private static {nm} {un}ToHost({nm}Core v) \{",
        s!"    return new {nm}({fc});",
        "  }", ""]
    | .union =>
      let fh := ti.ctors.flatMap fun (cn, fs) =>
        [s!"    if (v instanceof {nm}.{ctorName nm cn} x) return new {nm}Core.{ctorName nm cn}({", ".intercalate (fs.map fun (f, ft) => toCoreEJava st all mirrors ft (s!"x.{safe f}()"))});"]
      let fc := ti.ctors.flatMap fun (cn, fs) =>
        [s!"    if (v instanceof {nm}Core.{ctorName nm cn} x) return new {nm}.{ctorName nm cn}({", ".intercalate (fs.map fun (f, ft) => toHostEJava st all mirrors ft (s!"x.{safe f}()"))});"]
      [s!"private static {nm}Core {un}FromHost({nm} v) \{"] ++ fh ++
        ["    throw new AssertionError(\"tag\");", "  }", "",
         s!"private static {nm} {un}ToHost({nm}Core v) \{"] ++ fc ++
        ["    throw new AssertionError(\"tag\");", "  }", ""]
    | _ => []

def mirrorConvDeclsJava (st : St) (all : List Ty) (mirrors : List String) : List String :=
  mirrors.flatMap (mirrorConvDeclJava st all mirrors)

/-- The class's text, and each exported function's public name. `Gen`'s schema uses the same list. `look` sees each method's
text, without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (outer : String) (package : String := "gen") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  let mirrorsB0 := TypeScript.mirrorLabelsB st allTysB expSigTysB
  -- Except is not mirrored: its generic records hold host values as well as core ones
  let mirrorsB := mirrorsB0 ++ ((TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).filter (· != ``Except)).map (·.toString)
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
    throwError "no Java for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  types := types.filter (!st.omitTypes.contains ·)
  -- (a type with a host twin prints as `<Name>Core`, its twin as `<Name>`)
  let typeNames := (types.toList.filter (!st.twinTypes.contains ·)).map fun c => typeName c.getString!
  distinct "types" ([outer] ++ typeNames)
  let mut hidden := []
  for c in types do
    if let some ti := st.types.find? (·.lean.isAppOf c) then
      if TypeScript.shapeOf ti == .union then hidden := hidden ++ ti.ctors.map fun (k, _) => ctorName (typeName c.getString!) k
  if hidden.any reservedTypes.contains then throwError "a constructor is called as one of {reservedTypes}"
  let m : Names := ⟨outer, hidden⟩
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf m t d.shape mirrorNamesB)
  let (data, deep) ← Dyn.Tree.lookInside st data
  -- Java reads `\u` in a comment too
  let comment (ls : List String) : List String := TypeScript.starDoc (ls.map (·.replace "\\" "&#92;"))
  let ds ← types.toList.mapM fun c => do
    let d ← declType m st data (deep c) c mirrorNamesB
    if d.isEmpty then return d
    let md ← if mirrorNamesB.contains c && !st.twinTypes.contains c then declType m st data (deep c) c mirrorNamesB true else pure []
    return comment (← TypeScript.docOf c) ++ d ++ md
  let isRoot (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    fns := fns ++ [(f.name, freeName (keywords ++ fns.map (·.2)) (safe f.name))]
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    let want := (fns.lookup f.name).getD (safe f.name)
    acc ++ [(f.name, freeName (keywords ++ (fns.filter (·.1 != f.name)).map (·.2) ++ acc.map (·.2)) want)]) []
  let pubPlain := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pub := (st.fns.toList.filter isRoot).map fun f => (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!)
  let shared := pubPlain.filter fun (f, _) => calls.contains f
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome || wrappedB.contains f then (f, freeName (keywords ++ fns.map (·.2)) (n ++ "Unchecked")) else (f, n)
  let convLinesB := convDeclsJava st allTysB mirrorsB (TypeScript.untwinnedSigTys st isExpB) ++ mirrorConvDeclsJava st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
  let mut out : List (List String) := if convLinesB.isEmpty then [] else [convLinesB]
  let mut numbers : List String := []
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "boolean", args := "", ctors := boolDef.ctors } : Data)) :: data
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe }
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    -- the public signature: with a host twin, the twin's (a top-level array a `java.util.List`,
    -- an array inside another type the runtime's `Rt.Array`, which is one)
    let twinF := (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw)
    let sigH ← match twinF with
      | some tf => lambdaTelescope tf.lean fun xs b => do
        let top (t : Expr) : MetaM String := do
          let t ← whnfR t
          if t.isAppOfArity ``Array 1 then return s!"List<{← javaType m true t.appArg! mirrorNamesB}>"
          javaType m false t mirrorNamesB
        return (← xs.toList.mapM fun x => do top (← inferType x), ← top (← inferType b))
      | none => lambdaTelescope f.lean fun xs b => do
        let ps ← xs.toList.mapM fun x => do javaHostType m false mirrorNamesB (← inferType x)
        return (ps, ← javaHostType m false mirrorNamesB (← inferType b))
    let c : Go.Ctx := { types := ("Bool", { kind := .bool, shape := .bool, base := "boolean", args := "", ctors := boolDef.ctors }) :: data, sigs := cfg.S, fns := fns ++ pub }
    let go : P (List (List String) × List String) := do
      nameAll c (fn.params ++ declared fn.body)
      let c ← (fn.params.zip ts).foldlM (fun c (x, t) => return (← declare c x t).1) c
      let body ← stmts c r fn.loop fn.body
      let body := if fn.loop then "while (true) {" :: inner body ++ ["}"] else body
      let ps ← fn.params.mapM c.name
      let method (vis n : String) (body : List String) : List String :=
        lines (call s!"{vis} static {text data false r} {n}" ((ps.zip ts).map fun (p, t) => s!"{text data false t} {p}") ++ " {") ++ inner body ++ ["}"]
      let checks := (ps.zip ts).flatMap fun (p, t) => match check c.types true false 0 p t with
        | some q => refuse s!"{(pub.lookup f.name).getD ""}: {p}" p q | none => []
      let some n := fns.lookup f.name | throw f.name
      match shared.lookup f.name with
      | some shownAs => return ([method "public" shownAs (checks ++ lines s!"return {call n ps};"), method "public" n body], method "public" n body)
      | none =>
        if wrappedB.contains f.name then
          -- the host's arguments converted (null refused where the type has no null), then
          -- checked like any other function's, under the core's names for them
          let differs (ty : Ty) : Bool := hostTyStrJava st allTysB mirrorsB ty != coreTyStrJava st allTysB mirrorsB ty
          let place (p : String) : String := s!"{(pub.lookup f.name).getD ""}: {p}"
          let nullable (ty : Ty) : Bool := match ty with | .data l => TypeScript.headOfB l == "Option" | _ => false
          let conv := (ps.zip f.sig.1).flatMap fun (p, ty) =>
            if differs ty then
              (if nullable ty then [] else lines (s!"if ({p} == null) " ++ call "throw Rt.refused" [quote (place p), quote "a value, not null", p] ++ ";")) ++
              lines s!"{coreTyStrJava st allTysB mirrorsB ty} {p}_ = {toCoreEJava st allTysB mirrorsB ty p};"
            else []
          let cps := (ps.zip f.sig.1).map fun (p, ty) => if differs ty then p ++ "_" else p
          let checksC := (cps.zip (ps.zip ts)).flatMap fun (cp, p, t) => match check c.types true false 0 cp t with
            | some q => refuse (place p) cp q | none => []
          let callStr := s!"{n}({", ".intercalate cps})"
          let ret := if hostTyStrJava st allTysB mirrorsB f.sig.2 != coreTyStrJava st allTysB mirrorsB f.sig.2 then toHostEJava st allTysB mirrorsB f.sig.2 callStr else callStr
          let pubN := (pubB.lookup f.name).getD n
          let psH := (ps.zip sigH.1).map fun (p, t) => s!"{t} {p}"
          -- with a host twin (proved, over arrays): a list argument is copied into an array
          -- (`Rt.Array.copyOf`, none for one already), checked as the twin's, and the twin's
          -- array result is a `java.util.List` as it is
          let twin : Option (String × List Ty) := (st.twins.lookup f.name).bind fun tw =>
            match fns.lookup tw, st.fns.toList.find? (·.name == tw) with
            | some twN, some twF => some (twN, twF.sig.1)
            | _, _ => none
          let (conv, checksC, ret) : List String × List String × String := match twin with
            | some (twN, twTs) =>
              -- each argument, its twin's type, and whether it is copied into an array (only an array is)
              let arr : List (String × Ty × Bool) := (ps.zip twTs).map fun (x : String × Ty) =>
                (x.1, x.2, match x.2 with | .arr _ => true | _ => false)
              let nm (a : String × Ty × Bool) : String := bif a.2.2 then a.1 ++ "_" else a.1
              let convT : List String := arr.flatMap fun (a : String × Ty × Bool) =>
                bif a.2.2 then
                  lines (s!"if ({a.1} == null) " ++ call "throw Rt.refused" [quote (place a.1), quote "a value, not null", a.1] ++ ";") ++
                  lines s!"{text data false a.2.1} {nm a} = Rt.Array.copyOf({a.1});"
                else []
              let checksT : List String := arr.flatMap fun (a : String × Ty × Bool) => match check c.types true false 0 (nm a) a.2.1 with
                | some q => refuse (place a.1) (nm a) q
                | none => []
              (convT, checksT, s!"{twN}({", ".intercalate (arr.map nm)})")
            | none => (conv, checksC, ret)
          let wrapper := lines (call s!"public static {sigH.2} {pubN}" psH ++ " {") ++ inner (conv ++ checksC ++ [s!"return {ret};"]) ++ ["}"]
          return ([wrapper, method "public" n body], method "public" n body)
        else return ([if isRoot f then method "public" n (checks ++ body) else method "private" n body], method "private" n body)
    match go.run {} with
    | .ok ((t, core), s) => do
      look world f.name fn ("\n".intercalate core)
      let doc := comment (← TypeScript.fnDoc st roots f)
      out := out ++ match t with | t :: r => (doc ++ t) :: r | [] => []
      numbers := numbers ++ (s.used.filter (·.startsWith "#")).map (·.drop 1 |>.toString)
    | .error e => throwError "{f.name}: {e}"
  let ns := (numbers.eraseDups.filterMap String.toInt?).mergeSort (· ≤ ·)
  let blocks := (if ns.isEmpty then [] else [ns.map numberDecl]) ++ [[s!"private {outer}() \{}"]] ++ ds.filter (!·.isEmpty) ++ out
  let body := [""].intercalate blocks
  let imports := if body.any fun l => (l.splitOn "BigInteger").length > 1 then ["import java.math.BigInteger;"] else []
  let imports := imports ++ (if body.any fun l => (l.splitOn "Rt.").length > 1 then ["import leanto.Rt;"] else [])
  let imports := imports ++ (if body.any fun l => (l.splitOn "java.util.List").length > 1 || (l.splitOn "List<").length > 1 then ["import java.util.List;"] else [])
  return ("\n".intercalate (["// Generated by leanto. Do not edit.", s!"package {package};", ""] ++ imports ++ ["", s!"public final class {outer} \{"] ++ inner body ++ ["}", ""]), pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

open Elab Command in
/-- `#small_java "File.java" f g`: prove `f`, `g` and what they call, Lean to Java, and write the Java. -/
elab "#small_java " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← translateAll roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots (path.fileStem.getD "Generated")
  let base := roots.head! ++ `javaModule
  proveAll base st false
  let thms ← TypeScript.proveLang ``javaLang ``javaOK `java (TypeScript.cfgOf st) base st roots
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Java, {st.fns.size} functions: {thms}"

end Leanto.Backend.Java
