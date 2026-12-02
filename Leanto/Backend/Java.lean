import Lean
import Leanto.IR
import Leanto.Backend.TS
import Leanto.Backend.TSCodec

/-!
# Java backend

Prints Core IR as Java 25 over native values (docs/design.md §3.3), mirroring the
TypeScript printer. One Java class per Lean module (`Examples.Billing` →
`examples/Billing.java`, class `examples.Billing`) holding the functions as
static methods and the types as nested types: structures are records, enum-like
inductives are enums, other inductives are a sealed interface with one record
per constructor (matched with an exhaustive pattern `switch`). `Nat`/`Int` are
`BigInteger`, `UInt8`..`UInt64` are `long` (masked; `UInt64` is its bit
pattern), `Option` is `Optional`, `Except` is `leanto.rt.Result`, `Prod` is
`leanto.rt.Pair`, `List`/`Array` are immutable `java.util.List`s,
`Std.HashMap` is an immutable `java.util.Map`. The runtime is the package
`leanto.rt` at the output root. JSON codecs (§3.5) are static members of the
types: `LineItem.CODEC`, `Pair.codec(cA)` for a generic type, and `toJson()` /
`fromJson(text)` for a type without parameters.

Java specifics the printer has to respect:
- Expressions are typed: a literal prints differently as a `BigInteger`, a
  `long` or an `int`, so expressions are printed against an expected type.
- Lambdas may only capture effectively final locals. A statement whose
  lambdas capture a variable that is reassigned (loop variables, list
  cursors) first copies it into a fresh local.
- Generic values are boxed: a `long` read back from a `List<Long>` is a
  `Long`, so `==` on fixed-width integers unboxes an operand that may be boxed.
- A `switch` on an enum is not checked for exhaustiveness unless it is an
  expression, so a `switch` statement over an enum ends with
  `default -> throw Rt.unreachable()`.
-/

namespace Leanto.Backend.Java

open Lean (Name)
open Leanto.IR

/-- The runtime, as (root-relative path, source). -/
def runtimeFiles : List (String × String) := [
  ("leanto/rt/Rt.java", include_str "../../runtime/java/leanto/rt/Rt.java"),
  ("leanto/rt/Pair.java", include_str "../../runtime/java/leanto/rt/Pair.java"),
  ("leanto/rt/PMap.java", include_str "../../runtime/java/leanto/rt/PMap.java"),
  ("leanto/rt/Result.java", include_str "../../runtime/java/leanto/rt/Result.java"),
  ("leanto/rt/Unit.java", include_str "../../runtime/java/leanto/rt/Unit.java"),
  ("leanto/rt/Fn3.java", include_str "../../runtime/java/leanto/rt/Fn3.java"),
  ("leanto/rt/Fn4.java", include_str "../../runtime/java/leanto/rt/Fn4.java"),
  ("leanto/rt/Fn5.java", include_str "../../runtime/java/leanto/rt/Fn5.java"),
  ("leanto/rt/Fn6.java", include_str "../../runtime/java/leanto/rt/Fn6.java")]

/-- The runtime of the JSON codecs (docs/design.md §3.5). -/
def codecRuntimeFiles : List (String × String) := [
  ("leanto/rt/Codec.java", include_str "../../runtime/java/leanto/rt/Codec.java"),
  ("leanto/rt/Codecs.java", include_str "../../runtime/java/leanto/rt/Codecs.java"),
  ("leanto/rt/DecodeError.java", include_str "../../runtime/java/leanto/rt/DecodeError.java"),
  ("leanto/rt/JsonValue.java", include_str "../../runtime/java/leanto/rt/JsonValue.java")]

/-! ## Names -/

def keywords : List String := [
  "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const",
  "continue", "default", "do", "double", "else", "enum", "extends", "final", "finally", "float",
  "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native",
  "new", "package", "private", "protected", "public", "return", "short", "static", "strictfp",
  "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try", "void",
  "volatile", "while", "true", "false", "null", "_",
  -- contextual keywords
  "var", "yield", "record", "sealed", "permits", "when", "exports", "module", "open", "opens",
  "provides", "requires", "to", "transitive", "uses", "with"]

/-- Methods every object has: a record component must not be named like one. -/
def objectMethods : List String := [
  "hashCode", "toString", "getClass", "clone", "finalize", "notify", "notifyAll", "wait", "equals"]

def escape (s : String) : String := if keywords.contains s then s ++ "_" else s

def localId (n : String) : String := escape (TS.sanitize n)

def member (n : String) : String :=
  let s := TS.sanitize n
  if keywords.contains s || objectMethods.contains s then s ++ "_" else s

def pascal (s : String) : String :=
  let s := TS.sanitize s
  match s.toList with
  | c :: rest => if c.isAlpha then String.ofList (c.toUpper :: rest) else "C" ++ s
  | [] => "C"

def typeVar (n : String) : String := pascal n

/-- The class of a Lean module (`Examples.Billing` → `Billing`). -/
def className (m : Name) : String :=
  match m.components.getLast? with
  | some c => pascal c.toString
  | none => "Module"

/-- The package of a Lean module (`Init.Data.List.Basic` → `init.data.list`). -/
def packageOf (m : Name) : String :=
  let cs := m.components.map (·.toString)
  let cs := if cs.length > 1 then cs.dropLast else cs
  ".".intercalate (cs.map fun c => escape (TS.sanitize c).toLower)

def fqClass (m : Name) : String := s!"{packageOf m}.{className m}"

def modulePath (m : Name) : String :=
  (packageOf m).replace "." "/" ++ "/" ++ className m ++ ".java"

/-- The access modifier of a declaration of `m`: `public ` for what host
code sees; for the rest, `private ` when only its own class uses it, nothing
(package-private) when the other users are in the same package, else
`public `. -/
def access (m : Module) (n : Name) : String :=
  if !m.isHidden n then "public "
  else match m.usersOf n with
    | [] => "private "
    | us => if us.all (packageOf · == packageOf m.name) then "" else "public "

/-! ## Printer state -/

structure Symbol where
  module : Name
  ident : String
  isType : Bool

structure Ctx where
  module : Name
  ind : Nat := 0
  symbols : Std.HashMap Name Symbol
  types : Std.HashMap Name TypeDecl
  /-- Parameter and return types of every function. -/
  sigs : Std.HashMap Name (List Ty × Ty)
  /-- Return type of the function or lambda being printed. -/
  ret : Ty := .unit
  /-- Modules referred to by their fully qualified class name. -/
  qualified : Std.HashSet Name := {}
  /-- Simple names a nested type or the module class takes: JDK and runtime
  types with these names are written fully qualified. -/
  shadowed : Std.HashSet String := {}
  /-- Locals of the current function that are reassigned (not effectively final). -/
  mutable : Std.HashSet String := {}
  /-- Types that get a JSON codec (no function inside; codecs on). -/
  codable : Std.HashSet Name := {}
  /-- The module's visibility (`IR.Module.hidden`, `shared`). -/
  mod : Module := default

structure St where
  requires : Std.HashSet Name := {}
  imports : Std.HashSet String := {}
  jdkUsed : Std.HashSet String := {}
  /-- Locals of the function being printed: type, and whether boxed. -/
  locals : Std.HashMap String (Ty × Bool) := {}
  /-- Names taken in the function being printed (for fresh names). -/
  taken : Std.HashSet String := {}

abbrev PM := ReaderT Ctx (StateM St)

/-- A JDK or runtime type: imported, or qualified when a generated name shadows it. -/
def jdk (simple fqn : String) : PM String := do
  if (← read).shadowed.contains simple then return fqn
  modify fun st => { st with jdkUsed := st.jdkUsed.insert simple }
  if !fqn.startsWith "java.lang." then
    modify fun st => { st with imports := st.imports.insert fqn }
  return simple

def rt (f : String) : PM String := do return s!"{← jdk "Rt" "leanto.rt.Rt"}.{f}"
def bigInt : PM String := jdk "BigInteger" "java.math.BigInteger"
def listT : PM String := jdk "List" "java.util.List"
def optionalT : PM String := jdk "Optional" "java.util.Optional"

/-- How module `m`'s class is written in the current module. -/
def classRef (m : Name) : PM String := do
  let ctx ← read
  if m == ctx.module then return className m
  modify fun st => { st with requires := st.requires.insert m }
  if ctx.qualified.contains m then return fqClass m
  if packageOf m != packageOf ctx.module then
    modify fun st => { st with imports := st.imports.insert (fqClass m) }
  return className m

def useSymbol (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s => if s.module == ctx.module then return s.ident else return s!"{← classRef s.module}.{s.ident}"
  | none => return escape (TS.declIdent ctx.module n)

def addLocal (n : String) (t : Ty) (boxed : Bool := false) : PM Unit :=
  modify fun st => { st with locals := st.locals.insert n (t, boxed) }

/-- A fresh local name based on `base`. -/
def fresh (base : String) : PM String := do
  let taken := (← get).taken
  let mut n := base
  let mut k := 2
  while taken.contains n || keywords.contains n do
    n := s!"{base}{k}"
    k := k + 1
  modify fun st => { st with taken := st.taken.insert n }
  return n

/-! ## Types -/

partial def jty (t : Ty) (boxed : Bool := false) : PM String := do
  match t with
  | .nat | .int => bigInt
  | .uint _ => return if boxed then "Long" else "long"
  | .bounded _ => return if boxed then "Long" else "long"
  | .bool => return if boxed then "Boolean" else "boolean"
  | .index => return if boxed then "Integer" else "int"
  -- a code point: Java's `char` is a UTF-16 unit and cannot hold astral ones
  | .char => return if boxed then "Integer" else "int"
  | .string => jdk "String" "java.lang.String"
  | .strBuf => jdk "StringBuilder" "java.lang.StringBuilder"
  | .unit => jdk "Unit" "leanto.rt.Unit"
  | .list t | .array t => return s!"{← listT}<{← jty t true}>"
  | .option t => return s!"{← optionalT}<{← jty t true}>"
  | .except e a => return s!"{← jdk "Result" "leanto.rt.Result"}<{← jty e true}, {← jty a true}>"
  | .prod a b => return s!"{← jdk "Pair" "leanto.rt.Pair"}<{← jty a true}, {← jty b true}>"
  | .map k v => return s!"{← jdk "Map" "java.util.Map"}<{← jty k true}, {← jty v true}>"
  | .fn as r =>
    let ps ← (as ++ [r]).mapM (jty · true)
    let ifc ← match as.length with
      | 0 => jdk "Supplier" "java.util.function.Supplier"
      | 1 => jdk "Function" "java.util.function.Function"
      | 2 => jdk "BiFunction" "java.util.function.BiFunction"
      | n => jdk s!"Fn{n}" s!"leanto.rt.Fn{n}"
    return s!"{ifc}<{", ".intercalate ps}>"
  | .named n [] => useSymbol n
  | .named n as => return s!"{← useSymbol n}<{", ".intercalate (← as.mapM (jty · true))}>"
  | .var n => return typeVar n

/-- The method that calls a function value of `n` arguments. -/
def applyMethod (n : Nat) : String := if n == 0 then "get" else "apply"

/-- Substitute type arguments for type parameters. -/
partial def substTy (s : List (String × Ty)) : Ty → Ty
  | .var n => (s.lookup n).getD (.var n)
  | .list t => .list (substTy s t)
  | .array t => .array (substTy s t)
  | .option t => .option (substTy s t)
  | .except e a => .except (substTy s e) (substTy s a)
  | .prod a b => .prod (substTy s a) (substTy s b)
  | .map k v => .map (substTy s k) (substTy s v)
  | .fn as r => .fn (as.map (substTy s)) (substTy s r)
  | .named n as => .named n (as.map (substTy s))
  | t => t

/-! ## Expressions -/

def strLit (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 32 || c.toNat == 127 then
          let h := String.ofList (Nat.toDigits 16 c.toNat)
          "\\u" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h
        else c.toString
  return out ++ "\""

/-- A code point: `(int) 'a'` for printable ASCII (the cast makes it box to
`Integer`), else hexadecimal (`0x1D11E`). -/
def charLit (c : Char) : String :=
  if c.toNat ≥ 32 && c.toNat < 127 then
    "(int) '" ++ (match c with | '\'' => "\\'" | '\\' => "\\\\" | c => c.toString) ++ "'"
  else "0x" ++ (String.ofList (Nat.toDigits 16 c.toNat)).toUpper

def hexDigits (n : Nat) : String := (String.ofList (Nat.toDigits 16 n)).toUpper

/-- `0xFFL`, `0xFFFFL`, `0xFFFF_FFFFL`. -/
def mask (bits : Nat) : String :=
  let groups := List.replicate (bits / 16) "FFFF"
  let rest := if bits % 16 == 8 then ["FF"] else []
  "0x" ++ "_".intercalate (rest ++ groups) ++ "L"

/-- A `long` literal holding the `bits`-bit unsigned value `n`. -/
def longLit (n : Nat) (bits : Nat) : String :=
  let n := n % 2 ^ bits
  if n < 2 ^ 63 then s!"{n}L" else s!"0x{hexDigits n}L"

def bigLit (n : Nat) : PM String := do
  let b ← bigInt
  match n with
  | 0 => return s!"{b}.ZERO"
  | 1 => return s!"{b}.ONE"
  | 2 => return s!"{b}.TWO"
  | 10 => return s!"{b}.TEN"
  | n => if n < 2 ^ 63 then return s!"{b}.valueOf({n})" else return s!"new {b}(\"{n}\")"

/- Java precedence, tightest first: atom 20, postfix (call, `.`, `new`) 19,
unary (`!`, `-`, `~`, cast) 17, `* / %` 15, `+ -` 14, shifts 13,
relational 10, `== !=` 9, `&` 8, `^` 7, `|` 6, `&&` 5, `||` 4, `?:` 3,
lambda 2. Operands of bitwise operators are parenthesised unless unary. -/

def paren (p : Nat) (min : Nat) (s : String) : String := if p < min then s!"({s})" else s

def padOf (ind : Nat) : String := String.join (List.replicate ind "  ")

/-- The bits of a `uint<bits>_<op>` primitive, and `<op>`. -/
def uintOp? (op : String) : Option (Nat × String) := do
  guard (op.startsWith "uint")
  let rest := (op.drop 4).toString
  match rest.splitOn "_" with
  | b :: n => return (← b.toNat?, "_".intercalate n)
  | _ => none

def isBigCompare : String → Bool
  | "nat_lt" | "nat_le" | "int_lt" | "int_le" => true
  | _ => false

mutual
/-- Print `e` with expected type `ty` (for literals); the result binds at
least as tightly as `prec`. -/
partial def expr (e : IR.Expr) (prec : Nat := 0) (ty : Option Ty := none) : PM String := do
  let (s, p) ← exprP e ty
  return paren p prec s

partial def args (as : List IR.Expr) (tys : List Ty := []) : PM String := do
  return ", ".intercalate (← as.zipIdx.mapM fun (a, i) => expr a 1 tys[i]?)

/-- Is the static Java type of `e` (of a fixed-width or `Bool` type) primitive? -/
partial def primitive (e : IR.Expr) : PM Bool := do
  match e with
  | .var n => return match (← get).locals[n]? with | some (_, boxed) => !boxed | none => true
  | .lit _ => return true
  | .prim op _ => return (uintOp? op).isSome || op.startsWith "bool_" || op.endsWith "_eq"
      || op.endsWith "_lt" || op.endsWith "_le"
  | .call f _ => return match (← read).sigs[f]? with
      | some (_, .var _) => false
      | _ => true
  | .field (.var x) f =>
    match (← get).locals[x]? with
    | some (.named n _, _) =>
      match (← read).types[n]? with
      | some (.struct _ _ fs) => return match fs.find? (·.name == f) with
        | some fd => !(match fd.ty with | .var _ => true | _ => false)
        | none => false
      | _ => return false
    | _ => return false
  | _ => return false

/-- An operand of `==` on unboxed values. -/
partial def unboxed (e : IR.Expr) (t : String) (ty : Ty) : PM String := do
  if ← primitive e then expr e 10 ty else return s!"({t}) {← expr e 17 ty}"

partial def lambda (ps : List (String × Ty)) (r : Ty) (body : List Stmt) : PM (String × Nat) := do
  let ps ← ps.mapM fun (n, t) => do
    addLocal n t true
    return s!"{← jty t true} {localId n}"
  let head := s!"({", ".intercalate ps}) ->"
  withReader ({ · with ret := r }) do
    match body with
    | [.return_ e] => return (s!"{head} {← expr e 2 r}", 2)
    | _ =>
      let ind := (← read).ind
      return (s!"{head} \{\n{← block body (ind + 1)}{padOf ind}}", 2)

/-- Field types of a constructor of user type `t` applied to `targs`. -/
partial def ctorFields (t : Name) (c : String) : PM (List Field) := do
  match (← read).types[t]? with
  | some (.struct _ _ fs) => return fs
  | some (.union _ _ cs) => return ((cs.find? (·.name == c)).map (·.fields)).getD []
  | _ => return []

partial def typeParamsOf (t : Name) : PM (List String) := do
  match (← read).types[t]? with
  | some (.struct _ ps _) | some (.union _ ps _) => return ps
  | _ => return []

partial def exprP (e : IR.Expr) (ty : Option Ty) : PM (String × Nat) := do
  match e with
  | .var n => return (localId n, 20)
  | .lit (.nat n) =>
    match ty with
    | some (.uint b) => return (longLit n b, 20)
    | some .index => return (toString n, 20)
    | _ => return (← bigLit n, 19)
  | .lit (.str s) => return (strLit s, 20)
  | .lit (.char c) => return (charLit c, 17)
  | .lit (.bool b) => return (toString b, 20)
  | .lit .unit => return (s!"{← jdk "Unit" "leanto.rt.Unit"}.UNIT", 19)
  | .call f as =>
    let tys := match (← read).sigs[f]? with | some (ps, _) => ps | none => []
    return (s!"{← useSymbol f}({← args as tys})", 19)
  | .apply f as =>
    let tys ← match f with
      | .var x => do pure (match (← get).locals[x]? with | some (.fn ps _, _) => ps | _ => [])
      | _ => pure []
    return (s!"{← expr f 19}.{applyMethod as.length}({← args as tys})", 19)
  | .field e f => return (s!"{← expr e 19}.{member f}()", 19)
  | .construct t c fs =>
    match (← read).types[t]? with
    | some (.enum ..) => return (s!"{← useSymbol t}.{escape (TS.sanitize c)}", 19)
    | some decl =>
      let fields ← ctorFields t c
      let generic := !(← typeParamsOf t).isEmpty
      let cls ← match decl with
        | .union .. => do pure s!"{← useSymbol t}.{← ctorName t c}"
        | _ => useSymbol t
      let vals ← fields.mapM fun f => do
        match fs.lookup f.name with
        | some v => expr v 1 (some f.ty)
        | none => pure "null"
      return (s!"new {cls}{if generic then "<>" else ""}({", ".intercalate vals})", 19)
    | none => return (s!"{← rt "unreachable"}()", 19)
  | .lambda ps r body => lambda ps r body
  | .prim op as => prim op as ty

/-- The record of constructor `c` of union `t`. -/
partial def ctorName (t : Name) (c : String) : PM String := do
  let iface := ((← read).symbols[t]?.map (·.ident)).getD ""
  let n := pascal c
  return if n == iface || n == className (← read).module then n ++ "_" else n

/-- A function argument of a stream-like helper. -/
partial def fnArg (f : IR.Expr) : PM String := expr f 1

/-- `uint<bits>_<op>`: `long` arithmetic masked to the width. -/
partial def uintPrim (bits : Nat) (name : String) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let u := Ty.uint bits
  let wide := bits == 64
  let wrap (s : String) (p : Nat) : String × Nat := if wide then (s, p) else (s!"({s}) & {mask bits}", 8)
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p u} {o} {← expr b (p + 1) u}"
    | _ => return "?"
  let bit (o : String) : PM String := match as with
    | [a, b] => return s!"{← expr a 16 u} {o} {← expr b 16 u}"
    | _ => return "?"
  let shiftBy (b : IR.Expr) : PM String := do
    match b with
    | .lit (.nat k) => return toString (k % bits)
    | _ => if wide then expr b 16 u else return s!"({← expr b 15 u} % {bits})"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 14) 14)
  | "sub", _ => return some (wrap (← bin "-" 14) 14)
  | "mul", _ => return some (wrap (← bin "*" 15) 15)
  | "div", [a, b] => return some (s!"{← rt (if wide then "uint64Div" else "uintDiv")}({← args [a, b] [u, u]})", 19)
  | "mod", [a, b] => return some (s!"{← rt (if wide then "uint64Mod" else "uintMod")}({← args [a, b] [u, u]})", 19)
  | "and", _ => return some (← bit "&", 8)
  | "or", _ => return some (← bit "|", 6)
  | "xor", _ => return some (← bit "^", 7)
  -- Lean shifts by the amount modulo the width (Java's `long` shifts take
  -- the amount modulo 64)
  | "shl", [a, b] => return some (wrap s!"{← expr a 16 u} << {← shiftBy b}" 13)
  | "shr", [a, b] => return some (s!"{← expr a 16 u} >>> {← shiftBy b}", 13)
  | "not", [a] =>
    let s ← expr a 17 u
    return some (if wide then (s!"~{s}", 17) else (s!"~{s} & {mask bits}", 8))
  | "eq", [a, b] => return some (s!"{← unboxed a "long" u} == {← unboxed b "long" u}", 9)
  | "lt", [a, b] =>
    if wide then return some (s!"Long.compareUnsigned({← args [a, b] [u, u]}) < 0", 10)
    else return some (← bin "<" 11, 10)
  | "le", [a, b] =>
    if wide then return some (s!"Long.compareUnsigned({← args [a, b] [u, u]}) <= 0", 10)
    else return some (← bin "<=" 11, 10)
  | "to_nat", [a] =>
    if wide then return some (s!"{← rt "uint64ToNat"}({← expr a 1 u})", 19)
    else return some (s!"{← bigInt}.valueOf({← expr a 1 u})", 19)
  | "of_nat", [a] =>
    if wide then return some (s!"{← expr a 19 (some .nat)}.longValue()", 19)
    else return some (s!"{← expr a 19 (some .nat)}.longValue() & {mask bits}", 8)
  | _, _ => return none

/-- An operand of `==`/`<` on `Char`s: unboxed, literals bare (`'a'`). -/
partial def charOpnd (e : IR.Expr) (eq : Bool) : PM String := do
  match e with
  | .lit (.char c) =>
    let l := charLit c
    return if l.startsWith "(int) " then (l.drop 6).toString else l
  | _ => if eq then unboxed e "int" .char else expr e 11 (some .char)

/-- `xs`, `start`, `stop` cover the whole array. -/
partial def fullRange (xs a b : IR.Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim "array_size" [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

partial def prim (op : String) (as : List IR.Expr) (ty : Option Ty) : PM (String × Nat) := do
  let n := some Ty.nat
  let method (recv : IR.Expr) (m : String) (rest : List IR.Expr) (tys : List Ty := []) : PM (String × Nat) := do
    return (s!"{← expr recv 19 (tys.head?)}.{m}({← args rest (tys.drop 1)})", 19)
  let call (f : String) (as : List IR.Expr) (tys : List Ty := []) : PM (String × Nat) := do
    return (s!"{← rt f}({← args as tys})", 19)
  let bigCmp (a b : IR.Expr) (o : String) : PM (String × Nat) := do
    return (s!"{← expr a 19 n}.compareTo({← expr b 1 n}) {o} 0", 10)
  if let some (bits, name) := uintOp? op then
    if let some r ← uintPrim bits name as then return r
  let elemTy : Option Ty := match ty with
    | some (.list t) | some (.array t) => some t
    | _ => none
  match op, as with
  | "nat_add", [a, b] | "int_add", [a, b] => method a "add" [b] [.nat, .nat]
  | "nat_mul", [a, b] | "int_mul", [a, b] => method a "multiply" [b] [.nat, .nat]
  | "int_sub", [a, b] => method a "subtract" [b] [.nat, .nat]
  | "int_neg", [a] => method a "negate" []  [.nat]
  | "nat_eq", [a, b] | "int_eq", [a, b] => method a "equals" [b] [.nat, .nat]
  | "string_eq", [a, b] => method a "equals" [b]
  | "enum_eq", [a, b] => return (s!"{← expr a 10} == {← expr b 10}", 9)
  | "bool_eq", [a, b] => return (s!"{← unboxed a "boolean" .bool} == {← unboxed b "boolean" .bool}", 9)
  | "nat_lt", [a, b] | "int_lt", [a, b] => bigCmp a b "<"
  | "nat_le", [a, b] | "int_le", [a, b] => bigCmp a b "<="
  | "bool_not", [.prim "enum_eq" [a, b]] => return (s!"{← expr a 10} != {← expr b 10}", 9)
  | "bool_not", [.prim cmp [a, b]] =>
    if isBigCompare cmp then bigCmp a b (if cmp.endsWith "_lt" then ">=" else ">")
    else return (s!"!{← expr (.prim cmp [a, b]) 17}", 17)
  | "bool_not", [a] => return (s!"!{← expr a 17}", 17)
  | "bool_and", [a, b] => return (s!"{← expr a 5} && {← expr b 6}", 5)
  | "bool_or", [a, b] => return (s!"{← expr a 4} || {← expr b 5}", 4)
  | "string_append", [a, b] => return (s!"{← expr a 14} + {← expr b 15}", 14)
  | "string_length", [s] => call "stringLength" [s]
  -- an operand of a comparison promotes to `int`: a literal needs no cast
  | "char_eq", [a, b] => return (s!"{← charOpnd a true} == {← charOpnd b true}", 9)
  | "string_lt", [a, b] => return (s!"{← rt "stringLt"}({← args [a, b]})", 19)
  | "char_lt", [a, b] => return (s!"{← charOpnd a false} < {← charOpnd b false}", 10)
  | "char_le", [a, b] => return (s!"{← charOpnd a false} <= {← charOpnd b false}", 10)
  | "char_of_nat", [a] => call "charOfNat" [a] [.nat]
  | "char_to_nat", [c] => return (s!"{← bigInt}.valueOf({← expr c 1 (some .char)})", 19)
  | "char_val", [c] => return (s!"Integer.toUnsignedLong({← expr c 1 (some .char)})", 19)
  | "string_to_list", [s] => call "stringToList" [s]
  | "string_to_utf8", [s] => call "stringToUtf8" [s]
  | "string_of_list", [cs] => call "stringOfList" [cs]
  | "string_push", [s, c] => return (s!"{← expr s 14} + Character.toString({← expr c 1 (some .char)})", 14)
  | "string_singleton", [c] => return (s!"Character.toString({← expr c 1 (some .char)})", 19)
  | "string_split_on", [s, sep] => call "splitOn" [s, sep]
  | "string_contains", [s, p] => call "stringContains" [s, p]
  | "string_replace", [s, p, r] => call "stringReplace" [s, p, r]
  | "panic", [m, d] => return (s!"{← rt "panic"}({← expr m 1}, {← expr d 1 ty})", 19)
  | "nat_sub", [a, b] => call "natSub" [a, b] [.nat, .nat]
  | "nat_div", [a, b] => call "natDiv" [a, b] [.nat, .nat]
  | "nat_mod", [a, b] => call "natMod" [a, b] [.nat, .nat]
  | "int_div", [a, b] => call "intDiv" [a, b] [.nat, .nat]
  | "int_mod", [a, b] => call "intMod" [a, b] [.nat, .nat]
  | "int_of_nat", [a] => exprP a n
  | "int_to_nat", [a] => return (s!"{← expr a 19 n}.max({← bigInt}.ZERO)", 19)
  | "int_nat_abs", [a] => method a "abs" [] [.nat]
  | "nat_max", [a, b] => method a "max" [b] [.nat, .nat]
  | "nat_min", [a, b] => method a "min" [b] [.nat, .nat]
  | "nat_shr", [a, .lit (.nat k)] => return (s!"{← expr a 19 n}.shiftRight({k})", 19)
  | "nat_shl", [a, .lit (.nat k)] => return (s!"{← expr a 19 n}.shiftLeft({k})", 19)
  | "nat_shr", [a, b] => call "shiftRight" [a, b] [.nat, .nat]
  | "nat_pow", [a, .lit (.nat k)] => return (s!"{← expr a 19 n}.pow({k})", 19)
  | "nat_pow", [a, b] => return (s!"{← expr a 19 n}.pow({← expr b 19 n}.intValueExact())", 19)
  | "nat_land", [a, b] => method a "and" [b] [.nat, .nat]
  | "nat_lor", [a, b] => method a "or" [b] [.nat, .nat]
  | "nat_xor", [a, b] => method a "xor" [b] [.nat, .nat]
  | "nat_shl", [a, b] => call "shiftLeft" [a, b] [.nat, .nat]
  | "nat_repr", [a] => method a "toString" [] [.nat]
  | "int_repr", [a] => method a "toString" [] [.int]
  | "string_intercalate", [sep, xs] =>
    return (s!"String.join({← expr sep 1 (some .string)}, {← expr xs 1 (some (.list .string))})", 19)
  -- lists
  | "list_foldl", [f, init, xs] => return (s!"{← rt "foldl"}({← expr xs 1}, {← expr init 1 ty}, {← fnArg f})", 19)
  | "list_map", [f, xs] => return (s!"{← rt "map"}({← expr xs 1}, {← fnArg f})", 19)
  | "list_filter", [p, xs] => return (s!"{← rt "filter"}({← expr xs 1}, {← fnArg p})", 19)
  | "list_any", [xs, p] => return (s!"{← rt "any"}({← expr xs 1}, {← fnArg p})", 19)
  | "list_all", [xs, p] => return (s!"{← rt "all"}({← expr xs 1}, {← fnArg p})", 19)
  | "list_find", [p, xs] => return (s!"{← rt "find"}({← expr xs 1}, {← fnArg p})", 19)
  | "list_filter_map", [f, xs] => return (s!"{← rt "filterMap"}({← expr xs 1}, {← fnArg f})", 19)
  | "list_partition", [p, xs] => return (s!"{← rt "partition"}({← expr xs 1}, {← fnArg p})", 19)
  | "list_zip_with", [f, xs, ys] => return (s!"{← rt "zipWith"}({← args [xs, ys]}, {← fnArg f})", 19)
  | "list_foldr", [f, init, xs] => return (s!"{← rt "foldr"}({← expr xs 1}, {← expr init 1 ty}, {← fnArg f})", 19)
  | "list_map_idx", [f, xs] => return (s!"{← rt "mapIdx"}({← expr xs 1}, {← fnArg f})", 19)
  | "list_zip_idx", [xs, k] => return (s!"{← rt "zipIdx"}({← expr xs 1}, {← expr k 1 n})", 19)
  | "list_zip", [xs, ys] => call "zip" [xs, ys]
  | "list_length", [xs] | "array_size", [xs] => return (s!"{← bigInt}.valueOf({← expr xs 19}.size())", 19)
  | "list_reverse", [xs] => method xs "reversed" []
  | "list_append", [a, b] => call "append" [a, b] [ty.getD .unit, ty.getD .unit]
  | "list_nil", [] | "array_empty", _ => return (s!"{← listT}.of()", 19)
  | "list_cons", [h, t] => call "cons" [h, t] [elemTy.getD .nat, ty.getD .unit]
  | "array_push", [a, x] => call "push" [a, x] [ty.getD .unit, elemTy.getD .nat]
  | "n53_add", [x, y] => return (s!"{← rt "addN53"}({← expr x 1}, {← expr y 1})", 19)
  | "n53_sub", [x, y] => return (s!"{← rt "subN53"}({← expr x 1}, {← expr y 1})", 19)
  | "n53_mul", [x, y] => return (s!"{← rt "mulN53"}({← expr x 1}, {← expr y 1})", 19)
  | "n53_div", [x, y] => return (s!"{← rt "divN53"}({← expr x 1}, {← expr y 1})", 19)
  | "n53_mod", [x, y] => return (s!"{← rt "modN53"}({← expr x 1}, {← expr y 1})", 19)
  | "i53_add", [x, y] => return (s!"{← rt "addI53"}({← expr x 1}, {← expr y 1})", 19)
  | "i53_sub", [x, y] => return (s!"{← rt "subI53"}({← expr x 1}, {← expr y 1})", 19)
  | "i53_mul", [x, y] => return (s!"{← rt "mulI53"}({← expr x 1}, {← expr y 1})", 19)
  | "i53_div", [x, y] => return (s!"{← rt "divI53"}({← expr x 1}, {← expr y 1})", 19)
  | "i53_mod", [x, y] => return (s!"{← rt "modI53"}({← expr x 1}, {← expr y 1})", 19)
  | "n53_lit", [.lit (.nat k)] | "i53_lit", [.lit (.nat k)] => return (s!"{k}L", 20)
  | "n53_of_nat", [x] => return (s!"{← rt "n53"}({← expr x 1})", 19)
  | "i53_of_int", [x] | "i53_of_nat", [x] => return (s!"{← rt "i53"}({← expr x 1})", 19)
  | "n53_to_nat", [x] | "i53_to_int", [x] => return (s!"{← bigInt}.valueOf({← expr x 1})", 19)
  | "n53_to_i53", [x] => return (← expr x 19, 19)
  | "i53_to_n53", [x] => return (s!"Math.max({← expr x 1}, 0L)", 19)
  | "n53_min", [x, y] | "i53_min", [x, y] => return (s!"Math.min({← expr x 1}, {← expr y 1})", 19)
  | "n53_max", [x, y] | "i53_max", [x, y] => return (s!"Math.max({← expr x 1}, {← expr y 1})", 19)
  | "i53_neg", [x] => return (s!"-{← expr x 17}", 16)
  | "n53_eq", [x, y] | "i53_eq", [x, y] =>
    return (s!"{← unboxed x "long" (.bounded false)} == {← unboxed y "long" (.bounded false)}", 9)
  | "n53_lt", [x, y] | "i53_lt", [x, y] => return (s!"{← expr x 11} < {← expr y 11}", 10)
  | "n53_le", [x, y] | "i53_le", [x, y] => return (s!"{← expr x 11} <= {← expr y 11}", 10)
  | "stack_new", [] => call "stackNew" []
  | "stack_push", [st, x] => call "stackPush" [st, x] [ty.getD .unit, elemTy.getD .nat]
  | "stack_top", [st] => call "stackTop" [st]
  | "stack_pop", [st] => call "stackPop" [st] [ty.getD .unit]
  | "index_zero", [] => return ("0", 20)
  | "index_add", [i, k] => return (s!"{← expr i 14 (some .index)} + {← expr k 15 (some .index)}", 14)
  | "list_done", [xs, i] => return (s!"{← expr i 11 (some .index)} >= {← expr xs 19}.size()", 10)
  | "list_at", [xs, i] => return (s!"{← expr xs 19}.get({← expr i 1 (some .index)})", 19)
  | "list_drop", [xs@(.var _), i] =>
    return (s!"{← expr xs 19}.subList({← expr i 1 (some .index)}, {← expr xs 19}.size())", 19)
  | "list_drop", [xs, i] => return (s!"{← rt "drop"}({← bigInt}.valueOf({← expr i 1 (some .index)}), {← expr xs 1})", 19)
  | "list_erase_idx", [xs, i] => call "eraseIdx" [xs, i] [.unit, .nat]
  | "list_range", [k] => call "range" [k] [.nat]
  | "list_head_d", [xs, d] => call "headD" [xs, d] [.unit, ty.getD .nat]
  | "list_get_bang", [inst, xs, i] =>
    return (s!"{← rt "getBang"}({← expr xs 1}, {← expr i 1 n}, {← expr (.field inst "default") 1})", 19)
  | "array_set", [xs, i, v] => call "set" [xs, i, v] [.unit, .nat, elemTy.getD .nat]
  -- in-place updates of a list nothing else holds (Leanto/InPlace.lean)
  | "array_own", [xs] => call "own" [xs] [ty.getD .unit]
  | "array_push_owned", [a, x] => call "pushOwned" [a, x] [ty.getD .unit, elemTy.getD .nat]
  | "list_append_owned", [a, b] => call "appendOwned" [a, b] [ty.getD .unit, ty.getD .unit]
  | "array_set_owned", [xs, i, v] => call "setOwned" [xs, i, v] [.unit, .nat, elemTy.getD .nat]
  -- a list built by `::` in reverse, a string built in place (Leanto/InPlace.lean)
  | "list_rev_own", [xs] => call "revOwn" [xs] [ty.getD .unit]
  | "list_unrev", [xs] => call "unrev" [xs] [ty.getD .unit]
  | "array_freeze", [xs] => exprP xs ty
  | "strbuf_of", [s] => return (s!"new StringBuilder({← expr s 1 (some .string)})", 19)
  | "strbuf_push", [b, c] => method b "appendCodePoint" [c] [.strBuf, .char]
  | "strbuf_append", [b, t] => method b "append" [t] [.strBuf, .string]
  | "strbuf_str", [b] => method b "toString" [] [.strBuf]
  | "list_sum", [xs] => call "sum" [xs]
  | "list_contains", [xs, x] => method xs "contains" [x]
  | "list_elem", [x, xs] => method xs "contains" [x]
  | "list_is_empty", [xs] => method xs "isEmpty" []
  | "list_head", [xs] => call "head" [xs]
  | "list_last", [xs] => call "last" [xs]
  | "list_take", [k, xs] => call "take" [k, xs] [.nat]
  | "list_dropn", [k, xs] => call "drop" [k, xs] [.nat]
  | "list_replicate", [k, a] => call "replicate" [k, a] [.nat, elemTy.getD .nat]
  | "list_merge_sort", [xs, le] => return (s!"{← rt "mergeSort"}({← expr xs 1}, {← fnArg le})", 19)
  | "array_to_list", [xs] => exprP xs ty
  | "array_to_list_aux", [xs, acc] => call "append" [acc, xs]
  | "array_get", [xs, i] => return (s!"{← expr xs 19}.get({← expr i 19 n}.intValueExact())", 19)
  | "array_get_d", [xs, i, d] => call "arrayGetD" [xs, i, d] [.unit, .nat, ty.getD .nat]
  | "array_erase_idx_bang", [xs, i] => call "eraseIdxBang" [xs, i] [.unit, .nat]
  | "array_modify", [xs, i, f] => return (s!"{← rt "arrayModify"}({← expr xs 1}, {← expr i 1 n}, {← fnArg f})", 19)
  | "array_foldl", [f, init, xs, a, b] =>
    if fullRange xs a b then return (s!"{← rt "foldl"}({← expr xs 1}, {← expr init 1 ty}, {← fnArg f})", 19)
    else return (s!"{← rt "arrayFoldl"}({← fnArg f}, {← expr init 1 ty}, {← args [xs, a, b] [.unit, .nat, .nat]})", 19)
  | "array_any", [xs, f, a, b] =>
    if fullRange xs a b then return (s!"{← rt "any"}({← expr xs 1}, {← fnArg f})", 19)
    else return (s!"{← rt "arrayAny"}({← expr xs 1}, {← fnArg f}, {← args [a, b] [.nat, .nat]})", 19)
  | "array_all", [xs, f, a, b] =>
    if fullRange xs a b then return (s!"{← rt "all"}({← expr xs 1}, {← fnArg f})", 19)
    else return (s!"{← rt "arrayAll"}({← expr xs 1}, {← fnArg f}, {← args [a, b] [.nat, .nat]})", 19)
  | "array_filter", [f, xs, a, b] =>
    if fullRange xs a b then return (s!"{← rt "filter"}({← expr xs 1}, {← fnArg f})", 19)
    else return (s!"{← rt "arrayFilter"}({← fnArg f}, {← args [xs, a, b] [.unit, .nat, .nat]})", 19)
  | "array_extract", [xs, a, b] =>
    if fullRange xs a b then exprP xs ty
    else call "extract" [xs, a, b] [.unit, .nat, .nat]
  -- maps
  | "map_empty", [] => call "mapEmpty" []
  | "map_insert", [m, k, v] => call "mapInsert" [m, k, v] (mapTys ty)
  | "map_insert_if_new", [m, k, v] => call "mapInsertIfNew" [m, k, v] (mapTys ty)
  | "map_get", [m, k] => call "mapGet" [m, k]
  | "map_get_present", [m, k] => method m "get" [k]
  | "map_get_d", [m, k, d] => call "mapGetD" [m, k, d] [.unit, .unit, ty.getD .nat]
  | "map_contains", [m, k] => method m "containsKey" [k]
  | "map_erase", [m, k] => call "mapErase" [m, k]
  | "map_size", [m] => return (s!"{← bigInt}.valueOf({← expr m 19}.size())", 19)
  | "map_is_empty", [m] => method m "isEmpty" []
  | "map_alter", [m, k, f] => return (s!"{← rt "mapAlter"}({← args [m, k]}, {← fnArg f})", 19)
  | "map_modify", [m, k, f] => return (s!"{← rt "mapModify"}({← args [m, k]}, {← fnArg f})", 19)
  | "map_union", [a, b] => call "mapUnion" [a, b]
  | "map_inter", [a, b] => call "mapInter" [a, b]
  | "map_diff", [a, b] => call "mapDiff" [a, b]
  | "map_filter", [f, m] => return (s!"{← rt "mapFilter"}({← fnArg f}, {← expr m 1})", 19)
  | "map_all", [m, f] => return (s!"{← rt "mapAll"}({← expr m 1}, {← fnArg f})", 19)
  | "map_any", [m, f] => return (s!"{← rt "mapAny"}({← expr m 1}, {← fnArg f})", 19)
  | "map_of_list", [xs] => call "mapOfList" [xs]
  | "map_insert_many", [m, xs] => call "mapInsertMany" [m, xs]
  | "set_filter", [f, m] => return (s!"{← rt "setFilter"}({← fnArg f}, {← expr m 1})", 19)
  | "set_all", [m, f] => return (s!"{← rt "setAll"}({← expr m 1}, {← fnArg f})", 19)
  | "set_any", [m, f] => return (s!"{← rt "setAny"}({← expr m 1}, {← fnArg f})", 19)
  | "set_of_list", [xs] => call "setOfList" [xs]
  | "set_insert_many", [m, xs] => call "setInsertMany" [m, xs]
  | "set_eq", [a, b] => call "setEq" [a, b]
  | "map_keys", [m] => call "mapKeys" [m]
  | "map_to_list", [m] => call "mapToList" [m]
  | "map_values", [m] => call "mapValues" [m]
  -- Option, Prod, Except
  | "option_map", [f, o] => method o "map" [f]
  | "option_get_d", [o, d] => method o "orElse" [d] [.unit, ty.getD .nat]
  | "option_is_some", [o] => method o "isPresent" []
  | "option_is_none", [o] => method o "isEmpty" []
  | "option_none", [] => return (s!"{← optionalT}.empty()", 19)
  | "option_some", [x] =>
    let inner := match ty with | some (.option t) => some t | _ => none
    return (s!"{← optionalT}.of({← expr x 1 inner})", 19)
  | "prod_mk", [a, b] =>
    let (ta, tb) := match ty with | some (.prod a b) => (some a, some b) | _ => (none, none)
    return (s!"new {← jdk "Pair" "leanto.rt.Pair"}<>({← expr a 1 ta}, {← expr b 1 tb})", 19)
  | "prod_fst", [p] => method p "fst" []
  | "prod_snd", [p] => method p "snd" []
  | "except_ok", [x] =>
    let t := match ty with | some (.except _ a) => some a | _ => none
    return (s!"new {← jdk "Result" "leanto.rt.Result"}.Ok<>({← expr x 1 t})", 19)
  | "except_error", [x] =>
    let t := match ty with | some (.except e _) => some e | _ => none
    return (s!"new {← jdk "Result" "leanto.rt.Result"}.Err<>({← expr x 1 t})", 19)
  | op, as =>
    -- not mapped: a runtime call javac will reject, as in the other backends
    let camel := match op.splitOn "_" with
      | c :: rest => c ++ String.join (rest.map String.capitalize)
      | [] => op
    call camel as

partial def mapTys (ty : Option Ty) : List Ty :=
  match ty with
  | some (.map k v) => [.map k v, k, v]
  | _ => []

-- Statements

partial def block (b : List Stmt) (ind : Nat) : PM String := do
  let mut out := ""
  for s in b do
    out := out ++ (← stmt s ind)
  return out

/-- The expressions a statement evaluates itself (not those of nested blocks). -/
partial def ownExprs : Stmt → List IR.Expr
  | .let_ _ _ e | .var_ _ _ e | .return_ e => [e]
  | .assign ts => ts.map (·.2)
  | .if_ c _ _ => [c]
  | .match_ sc .. => [sc]
  | _ => []

partial def mapOwn (f : IR.Expr → IR.Expr) : Stmt → Stmt
  | .let_ n t e => .let_ n t (f e)
  | .var_ n t e => .var_ n t (f e)
  | .return_ e => .return_ (f e)
  | .assign ts => .assign (ts.map fun (n, e) => (n, f e))
  | .if_ c t e => .if_ (f c) t e
  | .match_ sc t arms d => .match_ (f sc) t arms d
  | s => s

/-- Copy the reassigned locals that this statement's lambdas capture into
fresh, effectively final locals. -/
partial def captureCopies (s : Stmt) (ind : Nat) : PM (String × Stmt) := do
  let refs := (ownExprs s).foldl (lambdaRefsExpr false) {}
  let mutable := (← read).mutable
  let caps := refs.toList.filter mutable.contains |>.toArray.qsort (· < ·) |>.toList
  if caps.isEmpty then return ("", s)
  let mut out := ""
  let mut sub : Std.HashMap String IR.Expr := {}
  for x in caps do
    let (t, boxed) := ((← get).locals[x]?).getD (.unit, false)
    let c ← fresh s!"{x}Now"
    addLocal c t boxed
    out := out ++ s!"{padOf ind}{← jty t boxed} {localId c} = {localId x};\n"
    sub := sub.insert x (.var c)
  return (out, mapOwn (substExpr {} sub) s)

partial def stmt (s : Stmt) (ind : Nat) : PM String := withReader ({ · with ind }) do
  let pad := padOf ind
  let (pre, s) ← captureCopies s ind
  let body ← match s with
    | .let_ n t e =>
      let v ← expr e 1 t
      addLocal n t
      pure s!"{pad}{← jty t} {localId n} = {v};\n"
    | .declare n t => do addLocal n t; pure s!"{pad}{← jty t} {localId n};\n"
    | .var_ n t e =>
      let v ← expr e 1 t
      addLocal n t
      pure s!"{pad}{← jty t} {localId n} = {v};\n"
    | .assign ts => assign ts ind
    | .continue_ => pure s!"{pad}continue;\n"
    | .return_ e => do pure s!"{pad}return {← expr e 0 (← read).ret};\n"
    | .unreachable_ => do pure s!"{pad}throw {← rt "unreachable"}();\n"
    | .loop b => do pure s!"{pad}while (true) \{\n{← block b (ind + 1)}{pad}}\n"
    | .if_ c t e => do pure s!"{pad}{← ifChain c t e ind}\n"
    | .match_ d t arms dflt => matchStmt d t arms dflt ind
  return pre ++ body

/-- Simultaneous assignment. A value that reads a target assigned before it
is computed into a temporary first; the rest are assigned in order. -/
partial def assign (ts : List (String × IR.Expr)) (ind : Nat) : PM String := do
  let pad := padOf ind
  let tyOf (n : String) : PM Ty := do return (((← get).locals[n]?).map (·.1)).getD .unit
  let mut temps := ""
  let mut sets := ""
  for ((n, e), j) in ts.zipIdx do
    let t ← tyOf n
    let r := countExpr none {} e
    if (ts.take j).any fun (m, _) => r.contains m then
      let tmp ← fresh s!"{n}Next"
      temps := temps ++ s!"{pad}{← jty t} {localId tmp} = {← expr e 1 t};\n"
      sets := sets ++ s!"{pad}{localId n} = {localId tmp};\n"
    else
      sets := sets ++ s!"{pad}{localId n} = {← expr e 1 t};\n"
  return temps ++ sets

partial def ifChain (c : IR.Expr) (t e : List Stmt) (ind : Nat) : PM String := do
  let pad := padOf ind
  if t.isEmpty && !e.isEmpty then
    return s!"if ({← expr (.prim "bool_not" [c]) 0 (some .bool)}) \{\n{← block e (ind + 1)}{pad}}"
  let head := s!"if ({← expr c 0 (some .bool)}) \{\n{← block t (ind + 1)}{pad}}"
  match e with
  | [] => return head
  | [.if_ c2 t2 e2] => return s!"{head} else {← ifChain c2 t2 e2 ind}"
  | _ => return s!"{head} else \{\n{← block e (ind + 1)}{pad}}"

/-- `T l = access;` for each bound field the body uses. -/
partial def binds (bs : List (String × String)) (body : List Stmt) (access : String → PM String)
    (fieldTy : String → Ty) (ind : Nat) : PM String := do
  let pad := padOf ind
  let counts := countBlock none {} body
  let mut out := ""
  for (f, l) in bs do
    if counts.contains l then
      let t := fieldTy f
      addLocal l t
      out := out ++ s!"{pad}{← jty t} {localId l} = {← access f};\n"
  return out

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

/-- A record pattern `R(var a, _, var c)` binding the fields the body uses.
Pattern variables are boxed exactly when the component's type is generic. -/
partial def recordPattern (cls : String) (fields : List Field) (generic : Field → Bool)
    (bs : List (String × String)) (body : List Stmt) (fieldTy : Field → Ty) : PM String := do
  let counts := countBlock none {} body
  let comps ← fields.mapM fun f => do
    match bs.lookup f.name with
    | some l =>
      if counts.contains l then
        addLocal l (fieldTy f) (generic f)
        pure s!"var {localId l}"
      else pure "_"
    | none => pure "_"
  return s!"{cls}({", ".intercalate comps})"

partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt))
    (ind : Nat) : PM String := do
  let pad := padOf ind
  let pad1 := pad ++ "  "
  let x ← expr d 19
  let twoWay (cond : String) (a b : String) (accessA accessB : String → PM String)
      (tyA tyB : String → Ty) : PM String := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let partA := s!"{← binds bsA bodyA accessA tyA (ind + 1)}{← block bodyA (ind + 1)}"
    let partB := s!"{← binds bsB bodyB accessB tyB (ind + 1)}{← block bodyB (ind + 1)}"
    return s!"{pad}if ({cond}) \{\n{partA}{pad}} else \{\n{partB}{pad}}\n"
  let none' : String → Ty := fun _ => .unit
  let arm (pat : String) (b : List Stmt) : PM String := do
    return s!"{pad1}case {pat} -> \{\n{← block b (ind + 2)}{pad1}}\n"
  let dfltArm : PM String := do
    match dflt with
    | some b => return s!"{pad1}default -> \{\n{← block b (ind + 2)}{pad1}}\n"
    | none => return ""
  match t with
  | .list et =>
    twoWay s!"{x}.isEmpty()" "nil" "cons" (fun _ => pure "")
      (fun f => pure (if f == "head" then s!"{x}.getFirst()" else s!"{x}.subList(1, {x}.size())")) none'
      (fun f => if f == "head" then et else .list et)
  | .option et => twoWay s!"{x}.isEmpty()" "none" "some" (fun _ => pure "") (fun _ => pure s!"{x}.get()") none' (fun _ => et)
  | .except e a =>
    let res ← jdk "Result" "leanto.rt.Result"
    let mut out := s!"{pad}switch ({x}) \{\n"
    for .mk c bs b in arms do
      let (cls, f, fty) := if c == "ok" then (s!"{res}.Ok", "value", a) else (s!"{res}.Err", "error", e)
      let pat ← recordPattern cls [⟨f, fty⟩] (fun _ => true) (bs.map fun (_, l) => (f, l)) b (·.ty)
      out := out ++ (← arm pat b)
    return out ++ (← dfltArm) ++ s!"{pad}}\n"
  | .named n targs =>
    let decl := (← read).types[n]?
    if arms.isEmpty then
      return ← block (dflt.getD [.unreachable_]) ind
    let tyRef ← useSymbol n
    match decl with
    | some (.enum _ cs) =>
      -- every arm a `return e`: a `switch` expression, checked for exhaustiveness
      let simple := arms.filterMap fun | .mk c _ [.return_ e] => some (c, e) | _ => none
      if simple.length == arms.length && (dflt.isNone || match dflt with | some [.return_ _] => true | _ => false) then
        let ret := (← read).ret
        let mut out := s!"{pad}return switch ({x}) \{\n"
        for (c, e) in simple do
          out := out ++ s!"{pad1}case {escape (TS.sanitize c)} -> {← expr e 1 ret};\n"
        if let some [.return_ e] := dflt then
          out := out ++ s!"{pad1}default -> {← expr e 1 ret};\n"
        return out ++ s!"{pad}};\n"
      let mut out := s!"{pad}switch ({x}) \{\n"
      for .mk c _ b in arms do
        out := out ++ (← arm (escape (TS.sanitize c)) b)
      match dflt with
      | some _ => out := out ++ (← dfltArm)
      | none =>
        let _ := cs
        out := out ++ s!"{pad1}default -> throw {← rt "unreachable"}();\n"
      return out ++ s!"{pad}}\n"
    | some (.union _ ps cs) =>
      let sub := ps.zip targs
      let mut out := s!"{pad}switch ({x}) \{\n"
      for .mk c bs b in arms do
        let fields := ((cs.find? (·.name == c)).map (·.fields)).getD []
        let generic (f : Field) : Bool := match f.ty with | .var _ => true | _ => false
        let pat ← recordPattern s!"{tyRef}.{← ctorName n c}" fields generic bs b (substTy sub ·.ty)
        out := out ++ (← arm pat b)
      return out ++ (← dfltArm) ++ s!"{pad}}\n"
    | _ => return s!"{pad}throw {← rt "unreachable"}(); // unsupported match\n"
  | _ => return s!"{pad}throw {← rt "unreachable"}(); // unsupported match\n"
end

/-! ## Reassigned locals -/

abbrev MutSt := Std.HashMap String Nat × Std.HashSet String

mutual
partial def mutE (depth : Nat) (st : MutSt) : IR.Expr → MutSt
  | .lambda _ _ b => mutB depth st b
  | .call _ as | .prim _ as => as.foldl (mutE depth) st
  | .apply f as => as.foldl (mutE depth) (mutE depth st f)
  | .field e _ => mutE depth st e
  | .construct _ _ as => as.foldl (fun st (_, e) => mutE depth st e) st
  | _ => st

partial def mutB (depth : Nat) (st : MutSt) (b : List Stmt) : MutSt :=
  b.foldl (init := st) fun (decl, mv) s => match s with
    | .declare n _ => (decl.insert n depth, mv)
    | .var_ n _ e => mutE depth (decl, mv.insert n) e
    | .let_ _ _ e | .return_ e => mutE depth (decl, mv) e
    | .assign ts =>
      let mv := ts.foldl (init := mv) fun m (n, _) =>
        if decl[n]? == some depth then m else m.insert n
      ts.foldl (fun st (_, e) => mutE depth st e) (decl, mv)
    | .if_ c t e => mutB depth (mutB depth (mutE depth (decl, mv) c) t) e
    | .match_ sc _ arms d =>
      let st := arms.foldl (fun st arm => match arm with | .mk _ _ b => mutB depth st b)
        (mutE depth (decl, mv) sc)
      match d with | some b => mutB depth st b | none => st
    | .loop b => mutB (depth + 1) (decl, mv) b
    | _ => (decl, mv)
end

/-- Locals that are not effectively final: assigned list cursors and loop
variables. A join point variable (`declare`) assigned only at the loop depth
it was declared at is assigned once on every path, so it stays final. -/
def mutableVars (body : List Stmt) : Std.HashSet String := (mutB 0 ({}, {}) body).2

mutual
partial def namesE (acc : Std.HashSet String) : IR.Expr → Std.HashSet String
  | .lambda ps _ b => namesB (acc.insertMany (ps.map (·.1))) b
  | .call _ as | .prim _ as => as.foldl namesE acc
  | .apply f as => as.foldl namesE (namesE acc f)
  | .field e _ => namesE acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => namesE a e) acc
  | _ => acc

partial def namesB (acc : Std.HashSet String) (b : List Stmt) : Std.HashSet String :=
  b.foldl (init := acc) fun acc s => match s with
    | .let_ n _ e | .var_ n _ e => namesE (acc.insert n) e
    | .declare n _ => acc.insert n
    | .return_ e => namesE acc e
    | .assign ts => ts.foldl (fun a (_, e) => namesE a e) acc
    | .if_ c t e => namesB (namesB (namesE acc c) t) e
    | .match_ sc _ arms d =>
      let acc := arms.foldl (fun a arm => match arm with
        | .mk _ bs b => namesB (bs.foldl (fun a (_, l) => a.insert l) a) b) (namesE acc sc)
      match d with | some b => namesB acc b | none => acc
    | .loop b => namesB acc b
    | _ => acc
end

/-- Every name bound in a function, lambdas included. -/
def allNames (b : List Stmt) : Std.HashSet String := namesB {} b

/-! ## JSON codecs (docs/design.md §3.5)

A codable type gets static members in its own body: `CODEC`, or for a generic
type `codec(cA, …)` taking its parameters' codecs, built from the runtime's
`leanto.rt.Codecs`; a type without parameters also gets `toJson()` and
`fromJson(text)`. The text is the TypeScript codecs' and Lean's
`Leanto.EncodeJson`'s. -/

def codecsRef : PM String := jdk "Codecs" "leanto.rt.Codecs"

/-- A generated type, qualified by its module's class in its own module too: a
constructor record nested where the codec is printed could shadow its simple name. -/
def typeRef (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s => if s.module == ctx.module then return s!"{className s.module}.{s.ident}" else useSymbol n
  | none => useSymbol n

/-- The codec of `t`; `vars` gives the codec parameter of each type variable. -/
partial def codecOf (vars : List (String × String)) : Ty → PM String
  | .nat => return s!"{← codecsRef}.NAT"
  | .int => return s!"{← codecsRef}.INT"
  | .uint b => return s!"{← codecsRef}.uint({b})"
  | .bounded false => return s!"{← codecsRef}.NAT53"
  | .bounded true => return s!"{← codecsRef}.INT53"
  | .bool => return s!"{← codecsRef}.BOOL"
  | .string => return s!"{← codecsRef}.STRING"
  | .char => return s!"{← codecsRef}.CHAR"
  | .unit | .fn .. | .index | .strBuf => return s!"{← codecsRef}.UNIT"
  | .list t | .array t => return s!"{← codecsRef}.list({← codecOf vars t})"
  | .option t => return s!"{← codecsRef}.option({← codecOf vars t})"
  | .except e a => return s!"{← codecsRef}.except({← codecOf vars e}, {← codecOf vars a})"
  | .prod a b => return s!"{← codecsRef}.prod({← codecOf vars a}, {← codecOf vars b})"
  | .map k .unit => return s!"{← codecsRef}.set({← codecOf vars k})"
  | .map k v => return s!"{← codecsRef}.map({← codecOf vars k}, {← codecOf vars v})"
  | .named n [] => return s!"{← typeRef n}.CODEC"
  | .named n as => return s!"{← typeRef n}.codec({", ".intercalate (← as.mapM (codecOf vars))})"
  | .var v => match vars.lookup v with
    | some c => return c
    | none => return s!"{← codecsRef}.UNIT"

/-- The codec members of codable type `d`, each line indented by `pad`. -/
def codecMembers (d : TypeDecl) (pad : String) : PM String := do
  let ctx ← read
  let some sym := ctx.symbols[d.name]? | return ""
  let self ← typeRef d.name
  -- errors name the type as the TypeScript codecs do
  let tsName := TS.declIdent sym.module d.name
  let cs ← codecsRef
  let codecT ← jdk "Codec" "leanto.rt.Codec"
  let ps := TSCodec.params d
  let vars := ps.map fun p => (p, "c" ++ typeVar p)
  let tp := if ps.isEmpty then "" else s!"<{", ".intercalate (ps.map typeVar)}>"
  let selfTy := self ++ tp
  -- `ls` as lines indented by `pad` and `n` more levels
  let ind (n : Nat) (ls : List String) : String :=
    String.join (ls.map fun l => s!"{pad}{padOf n}{l}\n")
  -- `"key":<value>` for each field, comma-separated (after the tag: `first` false)
  let encFields (fs : List Field) (val : Field → String) (first : Bool) : PM (List String) := do
    let parts ← fs.zipIdx.mapM fun (f, i) => do
      return (if i == 0 && first then [] else ["out.append(',');"]) ++
        [s!"{cs}.key(out, {strLit (TS.fieldId f.name)});",
         s!"{← codecOf vars f.ty}.encodeInto({val f}, out);"]
    return parts.flatten
  let decArgs (fs : List Field) : PM String := do
    let as ← fs.mapM fun f => do
      return s!"{cs}.decodeField(o, path, {strLit (TS.fieldId f.name)}, {← codecOf vars f.ty})"
    return ", ".intercalate as
  let (enc, dec) ← match d with
    | .struct _ _ fs =>
      let what := strLit s!"a {tsName} (an object)"
      if fs.isEmpty then
        pure (["out.append(\"{}\");"], [s!"{cs}.decodeObject(j, path, {what});", s!"return new {selfTy}();"])
      else
        let enc := ["out.append('{');"] ++ (← encFields fs (fun f => s!"v.{member f.name}()") true) ++ ["out.append('}');"]
        pure (enc, [s!"var o = {cs}.decodeObject(j, path, {what});", s!"return new {selfTy}({← decArgs fs});"])
    | .enum _ ctors =>
      let arms := ctors.map fun c => s!"  case {escape (TS.sanitize c)} -> {strLit c};"
      let tags := ", ".intercalate (ctors.map strLit)
      pure ([s!"{cs}.str(out, switch (v) \{"] ++ arms ++ ["});"],
        [s!"return {self}.values()[{cs}.decodeEnum(j, path, {strLit tsName}, {tags})];"])
    | .union _ _ ctors =>
      let arms ← ctors.mapM fun c => do
        let r := s!"{self}.{← ctorName d.name c.name}"
        let body := ["out.append('{');", s!"{cs}.key(out, \"tag\");", s!"{cs}.str(out, {strLit c.name});"] ++
          (← encFields c.fields (fun f => s!"c.{member f.name}()") false) ++ ["out.append('}');"]
        return [s!"  case {r}{tp} c -> \{"] ++ body.map ("    " ++ ·) ++ ["  }"]
      let what := strLit s!"a {tsName} (an object with a \"tag\")"
      let tags := ", ".intercalate (ctors.map (strLit ·.name))
      let build (c : Ctor) : PM String := do
        return s!"new {self}.{← ctorName d.name c.name}{tp}({← decArgs c.fields})"
      let call := s!"{cs}.decodeTag(o, path, {strLit tsName}, {tags})"
      let dec ← match ctors with
        | [c] => pure [s!"{call};", s!"return {← build c};"]
        | _ => do
          let darms ← ctors.zipIdx.mapM fun (c, i) => do
            return s!"  {if i + 1 == ctors.length then "default" else s!"case {i}"} -> {← build c};"
          pure ([s!"return switch ({call}) \{"] ++ darms ++ ["};"])
      pure (["switch (v) {"] ++ arms.flatten ++ ["}"], s!"var o = {cs}.decodeObject(j, path, {what});" :: dec)
  -- `Codec.of(encoder, decoder)`, its first line unindented
  let build := s!"{codecT}.of(\n" ++ ind 2 ["(v, out) -> {"] ++ ind 3 enc ++ ind 2 ["},", "(j, path) -> {"] ++
    ind 3 dec ++ ind 2 ["});"]
  let doc := s!"{pad}/** JSON codec of `{tsName}` (Lean `{d.name}`, docs/design.md §3.5). */\n"
  if !ps.isEmpty then
    let args := ", ".intercalate (ps.map fun p => s!"{codecT}<{typeVar p}> c{typeVar p}")
    return doc ++ s!"{pad}public static {tp} {codecT}<{selfTy}> codec({args}) \{\n" ++
      s!"{pad}  return {build}{pad}}\n"
  let fields : List Field := match d with
    | .struct _ _ fs => fs
    | .union _ _ cs => cs.flatMap (·.fields)
    | .enum .. => []
  -- an accessor `toJson()` would clash with the method
  let toJson := if fields.any (member ·.name == "toJson") then "" else
    let mods := match d with | .union .. => "default" | _ => "public"
    s!"\n{pad}/** This value as JSON text (docs/design.md §3.5). */\n" ++
    s!"{pad}{mods} String toJson() \{\n{pad}  return CODEC.encode(this);\n{pad}}\n"
  return doc ++ s!"{pad}public static final {codecT}<{selfTy}> CODEC = {build}" ++ toJson ++
    s!"\n{pad}/** A value from JSON text; throws `DecodeError` naming the JSON path of the first malformed value. */\n" ++
    s!"{pad}public static {selfTy} fromJson(String text) \{\n{pad}  return CODEC.decode(text);\n{pad}}\n"

/-! ## Declarations -/

def typeParams (ps : List String) : String :=
  if ps.isEmpty then "" else s!"<{", ".intercalate (ps.map typeVar)}>"

def typeDecl (d : TypeDecl) (ind : Nat) : PM String := do
  let pad := padOf ind
  let name ← useSymbol d.name
  let comps (fs : List Field) : PM String := do
    return ", ".intercalate (← fs.mapM fun f => do pure s!"{← jty f.ty} {member f.name}")
  let doc := s!"{pad}/** Lean: `{d.name}` */\n"
  let codec ← if (← read).codable.contains d.name then codecMembers d (pad ++ "  ") else pure ""
  match d with
  | .struct _ ps fs =>
    let body := if codec.isEmpty then "{}" else s!"\{\n{codec}{pad}}"
    return s!"{doc}{pad}{access (← read).mod d.name}record {name}{typeParams ps}({← comps fs}) {body}\n"
  | .enum _ cs =>
    let consts := ", ".intercalate (cs.map (escape ∘ TS.sanitize))
    let consts := if codec.isEmpty then consts else consts ++ ";\n\n" ++ String.ofList (codec.toList.reverse.dropWhile (· == '\n')).reverse
    return s!"{doc}{pad}{access (← read).mod d.name}enum {name} \{\n{pad}  {consts}\n{pad}}\n"
  | .union n ps cs =>
    let tp := typeParams ps
    let lines ← cs.mapM fun c => do
      pure s!"{pad}  record {← ctorName n c.name}{tp}({← comps c.fields}) implements {name}{tp} \{}\n"
    let codec := if codec.isEmpty then "" else "\n" ++ codec
    return s!"{doc}{pad}{access (← read).mod d.name}sealed interface {name}{tp} \{\n{String.join lines}{codec}{pad}}\n"

def fnDecl (f : FnDecl) (ind : Nat) : PM String := do
  -- `double` (escaped to `double_`) and `double_` would be one Java local
  let f := f.uniqueLocals localId
  let names := (allNames f.body).insertMany (f.params.map (·.1))
  modify fun st => { st with locals := {}, taken := names }
  let pad := padOf ind
  let name ← useSymbol f.name
  let ps ← f.params.mapM fun (n, t) => do
    addLocal n t
    return s!"{← jty t} {localId n}"
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let tp := if f.typeParams.isEmpty then "" else typeParams f.typeParams ++ " "
  let body ← withReader ({ · with ret := f.ret, mutable := mutableVars f.body }) (block f.body (ind + 1))
  return s!"{pad}/** Lean: `{f.name}`{src} */\n{pad}{access (← read).mod f.name}static {tp}{← jty f.ret} {name}({", ".intercalate ps}) \{\n{body}{pad}}\n"

def printModule (m : Module) (ctx0 : Ctx) : String :=
  let cls := className m.name
  let nested := m.types.filterMap fun t => ctx0.symbols[t.name]?.map (·.ident)
  let shadowed : Std.HashSet String := (Std.HashSet.emptyWithCapacity.insertMany nested).insert cls
  let body : PM String := do
    let ts ← m.types.mapM (typeDecl · 1)
    let fs ← m.fns.mapM (fnDecl · 1)
    return "\n".intercalate ([s!"  private {cls}() \{}\n"] ++ ts ++ fs)
  let ctx := { ctx0 with module := m.name, shadowed, mod := m }
  -- first pass: which modules and JDK names are used
  let (_, st0) := (body.run ctx).run {}
  let refs := st0.requires.toList
  let clash (r : Name) : Bool :=
    let s := className r
    shadowed.contains s || st0.jdkUsed.contains s ||
      refs.any fun r' => r' != r && className r' == s
  let qualified : Std.HashSet Name := Std.HashSet.emptyWithCapacity.insertMany (refs.filter clash)
  let (body, st) := (body.run { ctx with qualified }).run {}
  let imports := st.imports.toArray.qsort (· < ·) |>.toList
  let header := s!"// @generated by leanto from `{m.name}`. Do not edit.\npackage {packageOf m.name};\n"
  let imps := if imports.isEmpty then "" else "\n" ++ String.join (imports.map (s!"import {·};\n"))
  s!"{header}{imps}\n/** Lean module `{m.name}`. */\npublic final class {cls} \{\n{body}}\n"

/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) (codecs : Bool := true) : Array (String × String) := Id.run do
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut types : Std.HashMap Name TypeDecl := {}
  let mut sigs : Std.HashMap Name (List Ty × Ty) := {}
  for m in mods do
    let cls := className m.name
    for t in m.types do
      let id := pascal (TS.declIdent m.name t.name)
      let id := if id == cls then id ++ "_" else id
      symbols := symbols.insert t.name { module := m.name, ident := id, isType := true }
      types := types.insert t.name t
    -- `foo?` and `foo_` are both `foo_`: number one of them, exported
    -- (`@[leanto]`) functions keeping their names first
    let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
    let ids := IR.declIdents (TS.declIdent m.name) escape (order.map (·.name))
    for f in m.fns do
      let id := ids.getD f.name (TS.declIdent m.name f.name)
      symbols := symbols.insert f.name { module := m.name, ident := escape id, isType := false }
      sigs := sigs.insert f.name (f.params.map (·.2), f.ret)
  -- JSON codecs for every type with no function inside (as in TypeScript)
  let all := mods.toList.flatMap (·.types)
  let mut codable : Std.HashSet Name := if codecs then Std.HashSet.ofList (IR.codecCandidates mods) else {}
  let mut changed := codecs
  while changed do
    changed := false
    for d in all do
      if codable.contains d.name && !(TSCodec.fieldTys d).all (TSCodec.codable codable.contains) then
        codable := codable.erase d.name
        changed := true
  let ctx0 : Ctx := { module := .anonymous, symbols, types, sigs, codable }
  let files := mods.map fun m => (modulePath m.name, printModule m ctx0)
  return files ++ runtimeFiles.toArray ++ (if codecs then codecRuntimeFiles.toArray else #[])

end Leanto.Backend.Java
