import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Backend.Common
import Leanto.Backend.Runtime
import Leanto.Backend.GoPaths

/-!
# Go backend

Prints Core IR as a Go module (docs/design.md §3.3): `go.mod` at the output root,
one package per Lean module (`examples/billing/billing.go`), and the runtime
package `rt` (`runtime/go/rt/rt.go`, and `rt/json.go` for the JSON codecs:
`cart.LineItemCodec()`, `spike.PairCodec(rt.NatCodec())`, docs/design.md §3.5).

- `Nat`/`Int` are `rt.Nat`/`rt.Int`, immutable values with methods for Lean's
  arithmetic (`a.Add(b)`, `a.Sub(b)` truncates); `UIntN` is `uintN`.
- Structures are structs (value semantics); enum-like inductives a struct
  with an unexported tag and one variable per constructor (so host code
  cannot convert a string or number to one; the zero value is the first
  constructor); other inductives a sealed interface (an unexported marker
  method) with one struct per constructor, matched with a type switch.
- An exported function checks its arguments (`enterE`: strings, runes,
  `nil` unions, nested too) without copying them: generated code never
  updates a slice it did not make, so the result may share the argument's
  slices (docs/go.md). A function in a cycle of the call graph counts its
  depth (`deep`).
- `Option`/`Except`/`Prod`/`Std.HashMap` are `rt.Option[T]`, `rt.Except[E, A]`,
  `rt.Pair[A, B]`, `rt.HashMap[K, V]`; `List`/`Array` are slices that are never
  modified.

Go is statically typed with little inference, so unlike the TS and Ruby
printers this one tracks types: `synth` infers the type of an IR expression,
and every expression is printed against an expected type, which decides how
`nil`, number literals and constructor values print. In an *exact* position
(the right of `:=`, an argument that a generic call infers from) an expression
must have exactly its Lean type: `[]T{}` rather than `nil`, `Shape(ShapeEmpty{})`
rather than `ShapeEmpty{}`, `uint8(3)` rather than `3`.

The output must be `gofmt`-clean, so expressions are built as a small Go AST
and spaced around binary operators with go/printer's own rules (`render`).
-/

namespace Leanto.Backend.Go

open Lean (Name)
open Leanto.IR

def runtimeSource : String := include_str "../../runtime/go/rt/rt.go"
def jsonSource : String := include_str "../../runtime/go/rt/json.go"

/-- The JSON runtime without its API JSON helpers (the text before the marker
`// @api-json:`, runtime/go/rt/json.go): what every tree gets, so the canonical
output is unchanged. `--json api` writes `jsonSource`. -/
def jsonCanonical : String := (jsonSource.splitOn "\n// @api-json:").headD jsonSource

/-! ## Names -/

def keywords : List String := [
  "break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough", "for",
  "func", "go", "goto", "if", "import", "interface", "map", "package", "range", "return", "select",
  "struct", "switch", "type", "var"]

def predeclared : List String := [
  "append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max",
  "min", "new", "panic", "print", "println", "real", "recover", "bool", "byte", "comparable",
  "complex64", "complex128", "error", "float32", "float64", "int", "int8", "int16", "int32",
  "int64", "rune", "string", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr", "any",
  "true", "false", "iota", "nil",
  -- packages generated code imports
  "rt", "slices"]

/-- Words that Go style writes in capitals (`ID`, `URL`). -/
def initialisms : List String := [
  "id", "url", "uri", "http", "json", "xml", "api", "uuid", "sql", "html", "ip", "rpc", "tls",
  "ttl", "uid", "ascii", "cpu", "eof", "dns"]

/-- Split camelCase into words: `nodeId` → `node`, `Id`. -/
def words (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut prev : Option Char := none
  for c in s.toList do
    if c.isUpper && (prev.map (fun p => p.isLower || p.isDigit)).getD false then
      out := out.push cur
      cur := ""
    cur := cur.push c
    prev := some c
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- An exported Go name in MixedCaps: `unitCents` → `UnitCents`,
`Cluster_init_forInLoop` → `ClusterInitForInLoop`, `id` → `ID`. -/
def exportName (s : String) : String :=
  let parts := ((Common.sanitize s).splitOn "_").filter (!·.isEmpty)
  let word (w : String) : String :=
    let l := w.toLower
    if initialisms.contains l && (w == l || w == l.capitalize) then w.toUpper else w.capitalize
  let r := String.join (parts.map fun p => String.join ((words p).map word))
  match r.toList with
  | c :: _ => if c.isUpper then r else "X" ++ r
  | [] => "X"

/-- An unexported Go name: `ListGetD` → `listGetD` (a keyword or predeclared
name gets `_`, and so do `init` and `main`, which Go reserves at package
level). For a declaration host code does not see that only its own
package uses. -/
def unexport (s : String) : String :=
  let r := match s.toList with
    | c :: cs => String.ofList (c.toLower :: cs)
    | [] => s
  if keywords.contains r || predeclared.contains r || ["init", "main"].contains r then r ++ "_" else r

/-- A local variable (before making it unique within its function). -/
def localBase (n : String) (avoid : List String) : String :=
  let s := Common.sanitize n
  let s := match s.toList with
    | c :: rest => if c.isUpper then String.ofList (c.toLower :: rest) else s
    | [] => "x"
  if keywords.contains s || predeclared.contains s || avoid.contains s then s ++ "_" else s

def typeVar (n : String) : String := exportName n

/-- A package's name: its directory's last component (`main` would be a
program, not a package). -/
def pkgName (m : Name) : String :=
  if m == leanFns then "leanfn" else
  let s := pathComp (m.components.getLast?.map (·.toString) |>.getD "x")
  if keywords.contains s || predeclared.contains s || s == "main" then s ++ "_" else s

/-- A Go string literal. -/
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
          "\\x" ++ (if h.length < 2 then "0" ++ h else h)
        else c.toString
  return out ++ "\""

/-- A rune literal: printable ASCII as itself, anything else escaped. -/
def runeLit (c : Char) : String :=
  let hex (w : Nat) : String :=
    let h := String.ofList (Nat.toDigits 16 c.toNat)
    String.ofList (List.replicate (w - h.length) '0') ++ h
  match c with
  | '\'' => "'\\''"
  | '\\' => "'\\\\'"
  | '\n' => "'\\n'"
  | '\t' => "'\\t'"
  | c =>
    if c.toNat ≥ 32 && c.toNat < 127 then s!"'{c}'"
    else if c.toNat < 0x10000 then "'\\u" ++ hex 4 ++ "'" else "'\\U" ++ hex 8 ++ "'"

/-! ## A small Go expression AST, printed as gofmt prints it -/

inductive GoE where
  /-- Identifiers, literals, function literals: printed as is. -/
  | atom (s : String)
  | call (f : GoE) (args : List GoE)
  | sel (x : GoE) (n : String)
  | index (x : GoE) (i : GoE)
  | sliceFrom (x : GoE) (lo : GoE)
  /-- Explicit instantiation `F[T, U]`. -/
  | inst (x : GoE) (tys : List String)
  | unary (op : String) (x : GoE)
  | binary (op : String) (l r : GoE)
  | paren (x : GoE)
  /-- A keyed composite literal `T{K: v, …}`. -/
  | composite (ty : String) (elems : List (String × GoE))
  /-- A slice literal `[]T{a, b}`. -/
  | sliceLit (ty : String) (elems : List GoE)
  deriving Inhabited

def precOf : String → Nat
  | "||" => 1 | "&&" => 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 3
  | "+" | "-" | "|" | "^" => 4
  | _ => 5

def isBitOp (op : String) : Bool := ["&", "|", "^", "<<", ">>", "&^"].contains op

/-- `l op r`, parenthesising operands that need it. Bitwise and shift operands
of a different operator are parenthesised too, for readers. -/
def bin (op : String) (l r : GoE) : GoE :=
  let p := precOf op
  let needs (x : GoE) (right : Bool) : Bool := match x with
    | .binary o .. => precOf o < p || (right && precOf o == p) || ((isBitOp o || isBitOp op) && o != op)
    | _ => false
  .binary op (if needs l false then .paren l else l) (if needs r true then .paren r else r)

/-- A primary expression (operand of a selector, call or index). -/
def primary (x : GoE) : GoE := match x with
  | .binary .. | .unary .. => .paren x
  | x => x

/- go/printer's spacing of binary expressions (src/go/printer/nodes.go:
`binaryExpr`, `cutoff`, `walkBinary`, `diffPrec`): an operator is surrounded
by blanks when its precedence is below a cutoff that depends on the mix of
precedences in the expression and on the nesting depth (call arguments of a
call with several arguments are one level deeper). -/

partial def walkBinary : GoE → Bool × Bool × Nat
  | .binary op l r => Id.run do
    let p := precOf op
    let mut h4 := p == 4
    let mut h5 := p == 5
    let mut mp := 0
    match l with
    | .binary lop .. =>
      if precOf lop >= p then
        let (a, b, c) := walkBinary l
        h4 := h4 || a; h5 := h5 || b; mp := max mp c
    | _ => pure ()
    match r with
    | .binary rop .. =>
      if precOf rop > p then
        let (a, b, c) := walkBinary r
        h4 := h4 || a; h5 := h5 || b; mp := max mp c
    | .unary uop _ =>
      match op ++ uop with
      | "/*" | "&&" | "&^" => mp := 5
      | "++" | "--" => mp := max mp 4
      | _ => pure ()
    | _ => pure ()
    return (h4, h5, mp)
  | _ => (false, false, 0)

def cutoff (e : GoE) (depth : Nat) : Nat :=
  let (h4, h5, mp) := walkBinary e
  if mp > 0 then mp + 1
  else if h4 && h5 then (if depth == 1 then 5 else 4)
  else if depth == 1 then 6 else 4

def diffPrec (x : GoE) (p : Nat) : Nat := match x with
  | .binary op .. => if precOf op == p then 0 else 1
  | _ => 1

def reduceDepth (d : Nat) : Nat := if d ≤ 1 then 1 else d - 1

/-- Does `b` assign `v` (at any depth)? -/
partial def assignsVar (v : String) (b : List Stmt) : Bool :=
  b.any fun
    | .assign ts => ts.any (·.1 == v)
    | .match_ _ _ arms d => arms.any (fun | .mk _ _ b => assignsVar v b) || (d.map (assignsVar v)).getD false
    | .if_ _ t e => assignsVar v t || assignsVar v e
    | .loop b => assignsVar v b
    | _ => false

mutual
partial def render1 (e : GoE) (prec1 depth : Nat) : String :=
  match e with
  | .atom s => s
  | .binary op l r =>
    let p := precOf op
    if p < prec1 then "(" ++ render1 e 0 (reduceDepth depth) ++ ")" else
    let blank := if p < cutoff e depth then " " else ""
    render1 l p (depth + diffPrec l p) ++ blank ++ op ++ blank ++ render1 r (p + 1) (depth + 1)
  | .paren x => match x with
    | .paren _ => render1 x 0 depth
    | _ => "(" ++ render1 x 0 (reduceDepth depth) ++ ")"
  | .unary op x => op ++ render1 x 6 depth
  | .call f as =>
    let d := if as.length > 1 then depth + 1 else depth
    render1 f 7 d ++ "(" ++ ", ".intercalate (as.map (render1 · 0 d)) ++ ")"
  | .sel x n => render1 x 7 depth ++ "." ++ n
  | .index x i => render1 x 7 1 ++ "[" ++ render1 i 0 (depth + 1) ++ "]"
  | .sliceFrom x lo => render1 x 7 1 ++ "[" ++ render1 lo 0 (depth + 1) ++ ":]"
  | .inst x tys => render1 x 7 1 ++ "[" ++ ", ".intercalate tys ++ "]"
  | .composite ty es => ty ++ "{" ++ ", ".intercalate (es.map fun (k, v) => k ++ ": " ++ render1 v 0 1) ++ "}"
  | .sliceLit ty es => ty ++ "{" ++ ", ".intercalate (es.map (render1 · 0 1)) ++ "}"
end

def render (e : GoE) (depth : Nat := 1) : String := render1 e 0 depth

/-! ## Printer state -/

structure Symbol where
  module : Name
  ident : String
  deriving Inhabited

/-- The package-level names of `mod` that are unexported (lowercase): locals
must not shadow them. -/
def unexportedNames (symbols : Std.HashMap Name Symbol) (ctors : Std.HashMap (Name × String) String)
    (mod : Name) : List String :=
  let lower (s : String) := s.toList.head?.any Char.isLower
  (symbols.toList.filterMap fun (_, sy) => if sy.module == mod && lower sy.ident then some sy.ident else none) ++
    (ctors.toList.filterMap fun (_, c) => if lower c then some c else none)

structure Ctx where
  module : Name
  /-- Go module path (`leanto.gen`). -/
  modPath : String
  /-- Where the runtime is: `<modPath>/rt` (written with the code), or the
  installed module's package (`--runtime package`, Leanto/Backend/Runtime.lean). -/
  runtime : Runtime.RuntimeMode := .file
  ind : Nat := 0
  symbols : Std.HashMap Name Symbol
  /-- (type, constructor) → Go identifier of its struct or constant. -/
  ctors : Std.HashMap (Name × String) String
  types : Std.HashMap Name TypeDecl
  fns : Std.HashMap Name FnDecl
  /-- Import alias of each module this file uses (second pass). -/
  aliases : Std.HashMap Name String := {}
  /-- The function being printed: types and Go names of its locals. -/
  locals : Std.HashMap String Ty := {}
  names : Std.HashMap String String := {}
  /-- Return type of the function or lambda being printed. -/
  ret : Ty := .unit
  /-- The codec function of each type that has a JSON codec (codecs on). -/
  codecNames : Std.HashMap Name String := {}
  /-- The API JSON codec function of each codable type (`--json api`). -/
  apiCodecNames : Std.HashMap Name String := {}
  /-- Whether the codecs printed now are the API JSON codecs
  (docs/proposals/api-json.md): the API leaves and containers, and the
  `<T>ApiCodec` names. -/
  api : Bool := false
  /-- The trace recorder function of each workflow (`Common.workflows`). -/
  recorders : Std.HashMap Name String := {}
  /-- The module: the invariants its decoders check. -/
  mod : Module := default
  /-- Exported functions printed as a wrapper that checks the arguments and
  calls an unexported implementation: the implementation's identifier,
  which calls from the same package use. -/
  impls : Std.HashMap Name String := {}
  /-- Functions that recurse on the goroutine's stack (in a cycle of the
  call graph): they take the recursion depth as a last parameter. -/
  deep : Std.HashSet Name := {}
  /-- The depth parameter of the (deep) function being printed. -/
  depthVar : Option String := none

structure St where
  imports : Std.HashSet Name := {}
  usesRt : Bool := false
  usesSlices : Bool := false
  freshUsed : List String := []
  /-- The argument-checking helpers of the package: key → identifier, and
  their code in order. -/
  enterNames : Std.HashMap String String := {}
  enterCode : Array String := #[]

abbrev PM := ReaderT Ctx (StateM St)

def rtE (f : String) : PM GoE := do
  modify fun st => { st with usesRt := true }
  return .sel (.atom "rt") f

def rtCall (f : String) (as : List GoE) : PM GoE := do return .call (← rtE f) as

def slicesCall (f : String) (as : List GoE) : PM GoE := do
  modify fun st => { st with usesSlices := true }
  return .call (.sel (.atom "slices") f) as

def method (recv : GoE) (m : String) (as : List GoE) : GoE := .call (.sel (primary recv) m) as

/-- Qualify a package-level identifier of module `m`. -/
def qualify (m : Name) (ident : String) : PM String := do
  let ctx ← read
  if m == ctx.module then return ident
  modify fun st => { st with imports := st.imports.insert m }
  return s!"{ctx.aliases.getD m (pkgName m)}.{ident}"

def symbolOf (n : Name) : PM String := do
  match (← read).symbols[n]? with
  | some s => qualify s.module s.ident
  | none => return exportName (Common.declIdent (← read).module n)

def ctorOf (t : Name) (c : String) : PM String := do
  let ctx ← read
  let m := (ctx.symbols[t]?.map (·.module)).getD ctx.module
  qualify m ((ctx.ctors[(t, c)]?).getD (exportName c))

/-- How to call function `f` from here: the Go function, and the depth
argument it takes (a deep function: one more than this function's depth,
or 0 from a function that does not count). Within its package an exported
function with a wrapper (`impls`) is called through its implementation,
which skips the argument checks. -/
def callTarget (f : Name) : PM (String × Option String) := do
  let ctx ← read
  let viaImpl := match ctx.impls[f]?, ctx.symbols[f]? with
    | some i, some s => if s.module == ctx.module then some i else none
    | _, _ => none
  let depthArg := if !ctx.deep.contains f then none else
    match ctx.impls[f]?, viaImpl with
    | some _, none => none  -- the exported wrapper, from another package
    | _, _ => some (match ctx.depthVar with | some d => s!"{d}+1" | none => "0")
  match viaImpl with
  | some i => return (i, depthArg)
  | none => return (← symbolOf f, depthArg)

def lname (n : String) : PM String := do
  return ((← read).names[n]?).getD (localBase n [])

def padOf (ind : Nat) : String := String.join (List.replicate ind "\t")

/-! ## Types -/

partial def subst (s : Std.HashMap String Ty) : Ty → Ty
  | .var n => s.getD n (.var n)
  | .list t => .list (subst s t)
  | .array t => .array (subst s t)
  | .option t => .option (subst s t)
  | .except e a => .except (subst s e) (subst s a)
  | .prod a b => .prod (subst s a) (subst s b)
  | .map k v => .map (subst s k) (subst s v)
  | .tmap k v => .tmap (subst s k) (subst s v)
  | .fn as r => .fn (as.map (subst s)) (subst s r)
  | .named n as => .named n (as.map (subst s))
  | t => t

/-- Bind the variables of `pat` (`vars`) by matching it against `t`. -/
partial def unify (vars : List String) (pat t : Ty) (s : Std.HashMap String Ty) : Std.HashMap String Ty :=
  match pat, t with
  | .var n, t => if vars.contains n && !s.contains n then s.insert n t else s
  | .list a, .list b | .array a, .array b | .option a, .option b | .list a, .array b
  | .array a, .list b => unify vars a b s
  | .except e a, .except e2 a2 | .prod e a, .prod e2 a2 | .map e a, .map e2 a2 | .tmap e a, .tmap e2 a2 =>
    unify vars a a2 (unify vars e e2 s)
  | .fn as r, .fn bs r2 => (as.zip bs).foldl (fun s (a, b) => unify vars a b s) (unify vars r r2 s)
  | .named n as, .named m bs => if n == m then (as.zip bs).foldl (fun s (a, b) => unify vars a b s) s else s
  | _, _ => s

partial def hasVar (vars : List String) : Ty → Bool
  | .var n => vars.contains n
  | .list t | .array t | .option t => hasVar vars t
  | .except a b | .prod a b | .map a b | .tmap a b => hasVar vars a || hasVar vars b
  | .fn as r => as.any (hasVar vars) || hasVar vars r
  | .named _ as => as.any (hasVar vars)
  | _ => false

/-- The IEEE-754 bits as `0x…` (16 hex digits). -/
def bitsHex (b : UInt64) : String := Leanto.IR.hex16 b.toNat

partial def ty : Ty → PM String
  | .nat => return s!"{render (← rtE "Nat")}"
  | .int => return s!"{render (← rtE "Int")}"
  | .float => return "float64"
  | .bool => return "bool"
  | .string => return "string"
  | .strBuf => return s!"{render (← rtE "StrBuf")}"
  | .char => return "rune"
  | .unit => return s!"{render (← rtE "Unit")}"
  | .uint b => return s!"uint{b}"
  | .sint b => return s!"int{b}"
  | .bounded false => return "uint64"
  | .bounded true => return "int64"
  | .index => return "int"
  | .list t | .array t => return s!"[]{← ty t}"
  | .option t => return s!"{render (← rtE "Option")}[{← ty t}]"
  | .except e a => return s!"{render (← rtE "Except")}[{← ty e}, {← ty a}]"
  | .prod a b => return s!"{render (← rtE "Pair")}[{← ty a}, {← ty b}]"
  | .map k v => return s!"{render (← rtE "HashMap")}[{← ty k}, {← ty v}]"
  | .tmap k v => return s!"{render (← rtE "TreeMap")}[{← ty k}, {← ty v}]"
  | .fn as r => do
    let r' ← ty r
    return s!"func({", ".intercalate (← as.mapM ty)}) {r'}"
  | .named n [] => symbolOf n
  | .named n as => return s!"{← symbolOf n}[{", ".intercalate (← as.mapM ty)}]"
  | .var n => return typeVar n

def typeParams (ps : List String) : String :=
  if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map typeVar)} any]"

/-- Type and parameters of struct `n` (or `none`). -/
def structInfo (types : Std.HashMap Name TypeDecl) (n : Name) : Option (List String × List Field) :=
  match types[n]? with
  | some (.struct _ ps fs) => some (ps, fs)
  | _ => none

/-- Type of field `f` of a value of type `t`. -/
def fieldTy (types : Std.HashMap Name TypeDecl) (t : Ty) (f : String) : Option Ty :=
  match t with
  | .named n args => do
    let (ps, fs) ← structInfo types n
    let fd ← fs.find? (·.name == f)
    return subst (Std.HashMap.ofList (ps.zip args)) fd.ty
  | .prod a b => if f == "fst" then some a else if f == "snd" then some b else none
  | _ => none

/-- Types of the fields an arm of a `match` on `t` binds. -/
def ctorFieldTy (types : Std.HashMap Name TypeDecl) (t : Ty) (c f : String) : Ty :=
  match t with
  | .list e => if f == "head" then e else .list e
  | .option e => e
  | .except e a => if c == "error" then e else a
  | .named n args => match types[n]? with
    | some (.union _ ps cs) =>
      match (cs.find? (·.name == c)).bind (·.fields.find? (·.name == f)) with
      | some fd => subst (Std.HashMap.ofList (ps.zip args)) fd.ty
      | none => .unit
    | _ => .unit
  | _ => .unit

/-! ## Type inference -/

def elemOf : Option Ty → Option Ty
  | some (.list t) | some (.array t) => some t
  | _ => none

def fnRet : Option Ty → Option Ty
  | some (.fn _ r) => some r
  | _ => none

def optInner : Option Ty → Option Ty
  | some (.option t) => some t
  | _ => none

mutual
/-- The Lean type of an IR expression, when it can be told without context. -/
partial def synth (ctx : Ctx) : IR.Expr → Option Ty
  | .var n => ctx.locals[n]?
  | .lit (.nat _) => none
  | .lit (.str _) => some .string
  | .lit (.char _) => some .char
  | .lit (.bool _) => some .bool
  | .lit .unit => some .unit
  | .lit (.float _) => some .float
  | .lit (.sint b _) => some (.sint b)
  | .call f as => do
    let d ← ctx.fns[f]?
    if d.typeParams.isEmpty then return d.ret
    let s := (d.params.zip as).foldl (init := {}) fun s ((_, pt), a) =>
      match synth ctx a with | some t => unify d.typeParams pt t s | none => s
    return subst s d.ret
  | .apply f _ => fnRet (synth ctx f)
  | .field e f => do fieldTy ctx.types (← synth ctx e) f
  | .construct t _ fs => do
    match ctx.types[t]? with
    | some (.struct _ ps fds) => some (.named t (ps.map fun p => (instOf ctx ps fds fs).getD p (.var p)))
    | some (.union _ ps cs) =>
      let fds := cs.foldl (fun acc c => acc ++ c.fields) []
      some (.named t (ps.map fun p => (instOf ctx ps fds fs).getD p (.var p)))
    | _ => some (.named t [])
  | .lambda ps r _ => some (.fn (ps.map (·.2)) r)
  | .prim op as => synthPrim ctx op as

/-- Type arguments of a constructor application, from its field values. -/
partial def instOf (ctx : Ctx) (ps : List String) (fds : List Field) (fs : List (String × IR.Expr)) :
    Std.HashMap String Ty :=
  fs.foldl (init := {}) fun s (n, e) =>
    match fds.find? (·.name == n), synth ctx e with
    | some fd, some t => unify ps fd.ty t s
    | _, _ => s

partial def synthPrim (ctx : Ctx) (op : IR.Prim) (as : List IR.Expr) : Option Ty :=
  match Common.constPrimTy op with
  | some t => some t
  | none =>
  -- argument-dependent primitives: where its result type comes from is the
  -- shared one-table classification `Common.primRule`, interpreted with this
  -- backend's argument typing by `Common.primRuleTy` (Go is pure `Option Ty`).
  let s := synth ctx
  let arg (i : Nat) : Option Ty := (as[i]?).bind s
  match Common.primRule op with
  | some rule => Common.primRuleTy arg rule
  | none => none
end

/-! ## Record updates

`{ n with promised := b }` arrives as a constructor call that copies most
fields of `n`. In Go it prints as a copy and assignments,
`node := n; node.Promised = b`, before the statement that uses it. -/

/-- A record update: the base variable and the fields that change. -/
def asUpdate (ctx : Ctx) (t : Name) (fs : List (String × IR.Expr)) :
    Option (String × List (String × IR.Expr)) := do
  let some (.struct ..) := ctx.types[t]? | none
  let isCopy (x : String) : String × IR.Expr → Bool := fun (n, e) => match e with
    | .field (.var y) f => y == x && f == n
    | _ => false
  let bases := (fs.filterMap fun (_, e) => match e with | .field (.var y) _ => some y | _ => none).eraseDups
  let bases := bases.filter fun x => match (ctx.locals[x]? : Option Ty) with
    | some (Ty.named n _) => n == t
    | _ => false
  let best := bases.foldl (init := none) fun best x =>
    let k := (fs.filter (isCopy x)).length
    match best with
    | some (_, kb) => if k > kb then some (x, k) else best
    | none => some (x, k)
  let (x, k) ← best
  if k ≥ 2 && 2 * k ≥ fs.length then some (x, fs.filter (!isCopy x ·)) else none

def exprKey (e : IR.Expr) : String := (Expr.toJson e).compress

/-- The first record update evaluated unconditionally by `e` (innermost
first; not inside lambdas or the right of `&&`/`||`). -/
partial def findUpdate (ctx : Ctx) (e : IR.Expr) : Option IR.Expr :=
  match e with
  | .construct t _ fs =>
    (fs.findSome? fun (_, v) => findUpdate ctx v).orElse fun _ =>
      match asUpdate ctx t fs with
      | some (_, _ :: _) => some e
      | _ => none
  | .call _ as => as.findSome? (findUpdate ctx)
  | .prim .bool_and (l :: _) | .prim .bool_or (l :: _) => findUpdate ctx l
  | .prim _ as => as.findSome? (findUpdate ctx)
  | .apply f as => (findUpdate ctx f).orElse fun _ => as.findSome? (findUpdate ctx)
  | .field x _ => findUpdate ctx x
  | _ => none

/-- Replace every occurrence of `target` (by value) with `v`, outside lambdas. -/
partial def replaceExpr (key : String) (v : IR.Expr) (e : IR.Expr) : IR.Expr :=
  if exprKey e == key then v else
  match e with
  | .construct t c fs => .construct t c (fs.map fun (n, x) => (n, replaceExpr key v x))
  | .call f as => .call f (as.map (replaceExpr key v))
  | .prim op as => .prim op (as.map (replaceExpr key v))
  | .apply f as => .apply (replaceExpr key v f) (as.map (replaceExpr key v))
  | .field x f => .field (replaceExpr key v x) f
  | e => e

/-! ## Expressions -/

/-- Does `fs` cover the whole of array `xs` (`0` to `xs.size`)? -/
def fullRange (xs a b : IR.Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim .array_size [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

def maxU64 : Nat := 2 ^ 64

/-- The elements of `a :: b :: []`. -/
partial def consList : IR.Expr → Option (List IR.Expr)
  | .prim .list_nil _ => some []
  | .prim .list_cons [h, t] => (consList t).map (h :: ·)
  | _ => none

def isNatLit : IR.Expr → Bool
  | .lit (.nat _) => true
  | _ => false

mutual
/-- Print `e` against expected type `exp`; `exact`: the result must have
exactly that type (see the module doc). -/
partial def gexpr (e : IR.Expr) (exp : Option Ty) (exact : Bool := false) : PM GoE := do
  let ctx ← read
  let exp := exp.orElse fun _ => synth ctx e
  match e with
  | .var n => return .atom (← lname n)
  | .lit (.nat k) => natLit k exp exact
  | .lit (.str s) => return .atom (strLit s)
  | .lit (.char c) => return .atom (runeLit c)
  | .lit (.bool b) => return .atom (toString b)
  | .lit .unit => return .composite (← ty .unit) []
  | .lit (.float b) => return .atom (s!"rt.Float64FromBits(0x{bitsHex b})")
  | .lit (.sint b n) => return .call (.atom s!"int{b}") [.atom (toString n)]
  | .call f as => callE f as exp
  | .apply f as => do
    let fe ← gexpr f none
    let pts := match synth ctx f with | some (.fn ps _) => ps.map some | _ => as.map fun _ => none
    let args ← (as.zip (pts ++ List.replicate as.length none)).mapM fun (a, t) => gexpr a t
    return .call (primary fe) args
  | .field x f => return .sel (primary (← gexpr x none)) (exportName f)
  | .construct t c fs => construct t c fs exp exact
  | .lambda ps r body => lambda ps r body
  | .prim op as => prim op as exp exact

partial def natLit (k : Nat) (exp : Option Ty) (exact : Bool) : PM GoE := do
  match exp with
  | some .int =>
    if k < 2 ^ 63 then rtCall "IntOf" [.atom (toString k)] else rtCall "IntFromString" [.atom (strLit (toString k))]
  | some (.uint b) =>
    let a := GoE.atom (toString (k % 2 ^ b))
    return if exact then .call (.atom s!"uint{b}") [a] else a
  | some .index => return .atom (toString k)
  | _ =>
    if k < maxU64 then rtCall "NatOf" [.atom (toString k)] else rtCall "NatFromString" [.atom (strLit (toString k))]

partial def callE (f : Name) (as : List IR.Expr) (exp : Option Ty) : PM GoE := do
  let ctx ← read
  let (fe, extra) ← callTarget f
  let fe := GoE.atom fe
  let callR (fe : GoE) (args : List GoE) : GoE := .call fe (args ++ extra.toList.map GoE.atom)
  match ctx.fns[f]? with
  | none => return callR fe (← as.mapM (gexpr · none))
  | some d =>
    if d.typeParams.isEmpty then
      return callR fe (← (d.params.zip as).mapM fun ((_, pt), a) => gexpr a pt)
    -- a generic function: find the instantiation from the arguments and the expected type
    let vars := d.typeParams
    let s := match exp with | some t => unify vars d.ret t {} | none => {}
    let s := (d.params.zip as).foldl (init := s) fun s ((_, pt), a) =>
      match synth ctx a with | some t => unify vars pt t s | none => s
    -- A variable seen only through empty values (`none`, `[]`, `{}`) has no
    -- type Go could infer, and none the function can observe (Go's generic
    -- code is parametric here): instantiate it at `rt.Unit`.
    let emptyArg : IR.Expr → Bool
      | .prim .option_none [] | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty [] | .prim (IR.Prim.tmap .empty) _ => true
      | _ => false
    let s := vars.foldl (init := s) fun s v =>
      let uses := (d.params.zip as).filter fun ((_, pt), _) => hasVar [v] pt
      if !s.contains v && !uses.isEmpty && uses.all (emptyArg ·.2) && !hasVar [v] d.ret then
        s.insert v .unit
      else s
    let resolved := vars.all s.contains
    let inferable := vars.all fun v => d.params.any fun (_, pt) => hasVar [v] pt
    if resolved && !inferable then
      let tys ← vars.mapM fun v => ty (s.getD v (.var v))
      return callR (.inst fe tys) (← (d.params.zip as).mapM fun ((_, pt), a) => gexpr a (subst s pt))
    -- (only the unresolved variables: a resolved one may stand for a type
    -- variable of the caller with the same name)
    let open_ := vars.filter (!s.contains ·)
    return callR fe (← (d.params.zip as).mapM fun ((_, pt), a) =>
      gexpr a (if hasVar open_ (subst s pt) then none else some (subst s pt)) true)

partial def construct (t : Name) (c : String) (fs : List (String × IR.Expr)) (exp : Option Ty)
    (exact : Bool) : PM GoE := do
  let ctx ← read
  let args (ps : List String) (fds : List Field) : Std.HashMap String Ty :=
    match exp with
    | some (.named n as) => if n == t then Std.HashMap.ofList (ps.zip as) else instOf ctx ps fds fs
    | _ => instOf ctx ps fds fs
  let tyArgs (ps : List String) (s : Std.HashMap String Ty) : PM String := do
    if ps.isEmpty then return ""
    return s!"[{", ".intercalate (← ps.mapM fun p => ty (s.getD p (.var p)))}]"
  let elems (fds : List Field) (s : Std.HashMap String Ty) : PM (List (String × GoE)) :=
    fs.mapM fun (n, e) => do
      let ft := (fds.find? (·.name == n)).map fun fd => subst s fd.ty
      return (exportName n, ← gexpr e ft)
  match ctx.types[t]? with
  | some (.enum ..) => return .atom (← ctorOf t c)
  | some (.union _ ps cs) =>
    let fds := ((cs.find? (·.name == c)).map (·.fields)).getD []
    let s := args ps fds
    let ta ← tyArgs ps s
    let v := GoE.composite ((← ctorOf t c) ++ ta) (← elems fds s)
    if exact then return .call (.atom ((← symbolOf t) ++ ta)) [v] else return v
  | some (.struct _ ps fds) =>
    -- `{ x with }` copying every field is `x`
    if let some (base, []) := asUpdate ctx t fs then return .atom (← lname base)
    let s := args ps fds
    return .composite ((← symbolOf t) ++ (← tyArgs ps s)) (← elems fds s)
  | none => return .composite (← symbolOf t) (← elems [] {})

/-- A function literal; its body is indented one level below the statement. -/
partial def lambda (ps : List (String × Ty)) (r : Ty) (body : List Stmt) : PM GoE := do
  let ind := (← read).ind
  let ps' ← ps.mapM fun (n, t) => return s!"{← lname n} {← ty t}"
  let body ← withReader ({ · with ret := r }) (block body (ind + 1))
  return .atom s!"func({", ".intercalate ps'}) {← ty r} \{\n{body}{padOf ind}}"

partial def bitArg (e : IR.Expr) (bits : Nat) : PM GoE := gexpr e (some (.uint bits))

/-- `uint<bits>_<op>`: Go's unsigned integers wrap like Lean's. -/
partial def uintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option GoE) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let m := 2 ^ bits
  -- all-literal operands: fold (Go rejects overflowing constant expressions)
  let lits := as.filterMap fun | .lit (.nat k) => some (k % m) | _ => none
  if lits.length == as.length && !as.isEmpty then
    let folded : Option Nat := match name, lits with
      | "add", [a, b] => some ((a + b) % m)
      | "sub", [a, b] => some ((a + m - b) % m)
      | "mul", [a, b] => some ((a * b) % m)
      | "div", [a, b] => some (if b == 0 then 0 else a / b)
      | "mod", [a, b] => some (if b == 0 then a else a % b)
      | "and", [a, b] => some (a &&& b)
      | "or", [a, b] => some (a ||| b)
      | "xor", [a, b] => some (a ^^^ b)
      | "shl", [a, b] => some ((a <<< (b % bits)) % m)
      | "shr", [a, b] => some (a >>> (b % bits))
      | "not", [a] => some (m - 1 - a)
      | "of_nat", [a] => some a
      | _, _ => none
    if let some k := folded then return some (.call (.atom s!"uint{bits}") [.atom (toString k)])
  let b2 (o : String) : PM (Option GoE) := match as with
    | [a, b] => do return some (bin o (← bitArg a bits) (← bitArg b bits))
    | _ => return none
  let shiftBy (b : IR.Expr) : PM GoE := match b with
    | .lit (.nat k) => return .atom (toString (k % bits))
    | _ => do return bin "%" (← bitArg b bits) (.atom (toString bits))
  match name, as with
  | "add", _ => b2 "+"
  | "sub", _ => b2 "-"
  | "mul", _ => b2 "*"
  | "div", [a, b] => return some (← rtCall "UDiv" [← gexpr a (some (.uint bits)) true, ← bitArg b bits])
  | "mod", [a, b] => return some (← rtCall "UMod" [← gexpr a (some (.uint bits)) true, ← bitArg b bits])
  | "and", _ => b2 "&"
  | "or", _ => b2 "|"
  | "xor", _ => b2 "^"
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (bin "<<" (← bitArg a bits) (← shiftBy b))
  | "shr", [a, b] => return some (bin ">>" (← bitArg a bits) (← shiftBy b))
  | "not", [a] => return some (.unary "^" (primary (← bitArg a bits)))
  | "eq", _ => b2 "=="
  | "lt", _ => b2 "<"
  | "le", _ => b2 "<="
  | "to_nat", [a] =>
    let x ← bitArg a bits
    return some (← rtCall "NatOf" [if bits == 64 then x else .call (.atom "uint64") [x]])
  | "of_nat", [a] =>
    let low := method (← gexpr a (some .nat)) "Low64" []
    return some (if bits == 64 then low else .call (.atom s!"uint{bits}") [low])
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `intN`
values. Wraparound is Go's native signed arithmetic; `/` `%` need the
`rt.SDiv`/`SMod` guards (by 0, and `min / -1` wraps to `min`); shifts move by
`(amount smod bits)` made non-negative; `to_nat` clamps negatives to 0;
`of_nat`/`of_int` take the value modulo the width (Go's `intN(u64)`
conversion reinterprets the low `N` bits two's-complement). -/
partial def sintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option GoE) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let t := .sint bits
  let g (e : IR.Expr) : PM GoE := gexpr e (some t) true
  let b2 (o : String) : PM (Option GoE) := match as with
    | [a, b] => return some (bin o (← g a) (← g b))
    | _ => return none
  let shiftBy (b : IR.Expr) : PM GoE := match b with
    | .lit (.sint _ k) => return .atom (toString (k % (bits : Int)))
    | _ => do
      let bE ← gexpr b (some t)
      rtCall "SShiftCount" [.call (.atom "int64") [bE], .atom (toString bits)]
  let iN (e : GoE) : GoE := if bits == 64 then e else .call (.atom s!"int{bits}") [e]
  match name, as with
  | "add", _ => b2 "+"
  | "sub", _ => b2 "-"
  | "mul", _ => b2 "*"
  | "div", [a, b] => do let x ← g a; let y ← g b; return some (← rtCall "SDiv" [x, y])
  | "mod", [a, b] => do let x ← g a; let y ← g b; return some (← rtCall "SMod" [x, y])
  | "and", _ => b2 "&"
  | "or", _ => b2 "|"
  | "xor", _ => b2 "^"
  | "not", [a] => do let x ← g a; return some (.unary "^" (primary x))
  | "neg", [a] => do let x ← g a; return some (.unary "-" (primary x))
  | "abs", [a] => do let x ← g a; return some (← rtCall "SIntAbs" [x])
  | "shl", [a, b] => do let x ← g a; let s ← shiftBy b; return some (bin "<<" x s)
  | "shr", [a, b] => do let x ← g a; let s ← shiftBy b; return some (bin ">>" x s)
  | "pow", [a, b] => do let x ← g a; let n ← gexpr b (some .nat); return some (← rtCall "SPow" [x, n])
  | "eq", _ => b2 "=="
  | "lt", _ => b2 "<"
  | "le", _ => b2 "<="
  | "to_nat", [a] => do let x ← g a; return some (← rtCall "SIntToNat" [x])
  | "to_int", [a] => do
    let x ← g a
    let x' := primary x
    return some (← rtCall "IntOf" [(if bits == 64 then x' else .call (.atom "int64") [x'])])
  | "to_uint", [a] => do let x ← g a; return some (.call (.atom s!"uint{bits}") [x])
  | "of_nat", [a] => do
    let x ← gexpr a (some .nat)
    let low := method x "Low64" []
    -- `int{bits}(u64)` reinterprets the low `bits` bits twos-complement
    return some (.call (.atom s!"int{bits}") [low])
  | "of_int", [a] => do
    let x ← gexpr a (some .int)
    return some (.call (.atom s!"rt.SintOfInt[int{bits}]") [x])
  | "of_bool", [a] => do
    let x ← gexpr a (some .bool)
    return some (.call (.atom s!"int{bits}") [.call (.atom "int64") [x]])
  | "of_uint", [a] => do
    let x ← gexpr a (some (.uint bits)) true
    return some (iN x)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint{s}_to_sint{t}`: `g` types the argument at the source width;
      -- Go's `int{t}(x)` conversion truncates to `t` bits (widening an
      -- in-range value is the identity)
      let toBits := (name'.drop 7).toNat!
      let x ← g a
      return some (.call (.atom s!"int{toBits}") [x])
    else return none
  | _, _ => return none


/-- A method call on a number: `a.Add(b)`. A literal left operand of a
comparison is moved to the right (`n.Gt(10)` for `10 < n`). -/
partial def numOp (t : Ty) (m : String) (a b : IR.Expr) : PM GoE := do
  let flip := match m with | "Lt" => some "Gt" | "Le" => some "Ge" | _ => none
  match flip, a with
  | some m', .lit (.nat _) =>
    if !isNatLit b then return method (← gexpr b (some t) true) m' [← gexpr a (some t)]
  | _, _ => pure ()
  return method (← gexpr a (some t) true) m [← gexpr b (some t)]

partial def eqOp (t : Ty) (a b : IR.Expr) (neg : Bool) : PM GoE := do
  let isZero : IR.Expr → Bool := fun | .lit (.nat 0) => true | _ => false
  if t == .nat && (isZero a || isZero b) then
    let x := if isZero b then a else b
    let z := method (← gexpr x (some .nat) true) "IsZero" []
    return if neg then .unary "!" z else z
  return bin (if neg then "!=" else "==") (← gexpr a (some t) true) (← gexpr b (some t) true)

partial def eqTy : IR.Prim → Option Ty
  | .nat_eq => some .nat | .int_eq => some .int | .string_eq => some .string
  | .bool_eq => some .bool | (IR.Prim.float .eq) => some .float
  | _ => none

/-- A `Float` binary operator: the native Go one, both operands typed`float64`. -/
partial def floatOp (m : String) (a b : IR.Expr) : PM GoE := do
  return bin m (← gexpr a (some .float) true) (← gexpr b (some .float))

partial def prim (op : IR.Prim) (as : List IR.Expr) (exp : Option Ty) (exact : Bool) : PM GoE := do
  let ctx ← read
  let s := synth ctx
  let x (e : IR.Expr) (t : Option Ty := none) : PM GoE := gexpr e (t.orElse fun _ => s e) true
  let a (e : IR.Expr) (t : Option Ty := none) : PM GoE := gexpr e t
  if op.name.startsWith "uint" then
    if let some r ← uintPrim op as then return r
  if let some r ← sintPrim op as then return r
  -- ordered maps (docs/design.md §3.3.1): the constructors are typed below, the rest methods
  if op.name.startsWith "tmap_" && ![(IR.Prim.tmap .empty), (IR.Prim.tmap .of_list), (IR.Prim.tmap .set_of_list)].contains op then
    return ← tmapPrim op as exp
  let natM : List (IR.Prim × String) := [(.nat_add, "Add"), (.nat_sub, "Sub"), (.nat_mul, "Mul"),
    (.nat_div, "Div"), (.nat_mod, "Mod"), (.nat_lt, "Lt"), (.nat_le, "Le"), (.nat_shr, "Shr"),
    (.nat_shl, "Shl"), (.nat_max, "Max"), (.nat_min, "Min"), (.nat_pow, "Pow"), (.nat_land, "And"),
    (.nat_lor, "Or"), (.nat_xor, "Xor")]
  let intM : List (IR.Prim × String) := [(.int_add, "Add"), (.int_sub, "Sub"), (.int_mul, "Mul"),
    (.int_div, "Div"), (.int_mod, "Mod"), (.int_lt, "Lt"), (.int_le, "Le")]
  let floatM : List (IR.Prim × String) := [((IR.Prim.float .lt), "<"), ((IR.Prim.float .le), "<=")]
  if let some (_, m) := natM.find? (·.1 == op) then
    if let [l, r] := as then return ← numOp .nat m l r
  if let some (_, m) := intM.find? (·.1 == op) then
    if let [l, r] := as then return ← numOp .int m l r
  if let some (_, m) := floatM.find? (·.1 == op) then
    if let [l, r] := as then return ← floatOp m l r
  -- `float_add`..`float_div` are `rt.FloatAdd`..: a NaN result must be
  -- Lean's one canonical NaN (`FloatDiv` of `a/±0` gives `±Inf`)
  if ([(IR.Prim.float .add), (IR.Prim.float .sub), (IR.Prim.float .mul), (IR.Prim.float .div)].contains op) && (as.length == 2) then
    return ← rtCall (String.join ((op.name.splitOn "_").map String.capitalize)) [← gexpr as[0]! (some .float), ← gexpr as[1]! (some .float)]
  if let some t := eqTy op then
    if let [l, r] := as then return ← eqOp t l r false
  let elemT (xs : IR.Expr) : Option Ty := (elemOf exp).orElse fun _ => elemOf (s xs)
  let listT : Option Ty := exp
  let fallback := fallbackPrim op as
  match op, as with
  | .bool_and, [l, r] => return bin "&&" (← a l (some .bool)) (← a r (some .bool))
  | .bool_or, [l, r] => return bin "||" (← a l (some .bool)) (← a r (some .bool))
  | .enum_eq, [l, r] => return bin "==" (← a l (s r)) (← a r (s l))
  | .bool_not, [.prim .enum_eq [l, r]] => return bin "!=" (← a l (s r)) (← a r (s l))
  | .bool_not, [.prim eq [l, r]] =>
    if let some t := eqTy eq then eqOp t l r true
    else if eq.name.startsWith "uint" && eq.name.endsWith "_eq" then do
      let bits := ((eq.name.drop 4).toString.splitOn "_").head!.toNat!
      return bin "!=" (← bitArg l bits) (← bitArg r bits)
    else return .unary "!" (primary (← a (.prim eq [l, r]) (some .bool)))
  | .bool_not, [v] => return .unary "!" (primary (← a v (some .bool)))
  | .int_neg, [.lit (.nat k)] =>
    if k ≤ 2 ^ 63 then rtCall "IntOf" [.atom s!"-{k}"] else return method (← natLit k (some .int) false) "Neg" []
  | .int_neg, [v] => return method (← x v (some .int)) "Neg" []
  | .int_of_nat, [.lit (.nat k)] => natLit k (some .int) false
  | .int_of_nat, [v] => return method (← x v (some .nat)) "ToInt" []
  | .int_to_nat, [v] => return method (← x v (some .int)) "ToNat" []
  | .int_nat_abs, [v] => return method (← x v (some .int)) "NatAbs" []
  | .string_append, [l, r] => return bin "+" (← x l (some .string)) (← x r (some .string))
  | .string_length, [v] => rtCall "StrLength" [← a v (some .string)]
  | .char_eq, [l, r] => return bin "==" (← a l (some .char)) (← a r (some .char))
  | .char_lt, [l, r] => return bin "<" (← a l (some .char)) (← a r (some .char))
  | .string_lt, [l, r] => return bin "<" (← a l (some .string)) (← a r (some .string))
  | .char_le, [l, r] => return bin "<=" (← a l (some .char)) (← a r (some .char))
  | .char_of_nat, [v] => rtCall "CharOfNat" [← x v (some .nat)]
  | .char_to_nat, [v] => rtCall "NatOf" [.call (.atom "uint64") [← a v (some .char)]]
  | .char_val, [v] => return .call (.atom "uint32") [← a v (some .char)]
  | .string_to_list, [v] => return .call (.atom "[]rune") [← a v (some .string)]
  | .string_to_utf8, [v] => return .call (.atom "[]uint8") [← a v (some .string)]
  | .string_of_list, [v] => return .call (.atom "string") [← a v (some (.list .char))]
  | .string_push, [l, r] => return bin "+" (← x l (some .string)) (.call (.atom "string") [← a r (some .char)])
  | .string_singleton, [v] => return .call (.atom "string") [← a v (some .char)]
  | .string_split_on, [l, r] => rtCall "SplitOn" [← a l (some .string), ← a r (some .string)]
  | .string_contains, [l, r] => rtCall "StrContains" [← a l (some .string), ← a r (some .string)]
  | .string_utf8_size, [s] => rtCall "StrUtf8Size" [← a s (some .string)]
  | .string_get, [s, p] => rtCall "StrGet" [← a s (some .string), ← a p (some .nat)]
  | .string_is_valid, [s, p] => rtCall "StrIsValid" [← a s (some .string), ← a p (some .nat)]
  | .string_prev, [s, p] => rtCall "StrPrev" [← a s (some .string), ← a p (some .nat)]
  | .string_extract, [s, b, e] =>
    rtCall "StrExtract" [← a s (some .string), ← a b (some .nat), ← a e (some .nat)]
  | .string_find, [s, p, q] =>
    rtCall "StrFind" [← a s (some .string), ← x p (some (.fn [.char] .bool)), ← a q (some .nat)]
  | .string_rev_find, [s, p, q] =>
    rtCall "StrRevFind" [← a s (some .string), ← x p (some (.fn [.char] .bool)), ← a q (some .nat)]
  | .string_find_str, [s, p, q] =>
    rtCall "StrFindStr" [← a s (some .string), ← a p (some .string), ← a q (some .nat)]
  | .string_replace, [s, p, r] =>
    rtCall "StrReplace" [← a s (some .string), ← a p (some .string), ← a r (some .string)]
  | .panic, [m, d] => rtCall "Panic" [← a m (some .string), ← x d (exp.orElse fun _ => s d)]
  -- a consuming entry point's arguments and result (Leanto/Own.lean,
  -- `hostConsume`): the values themselves (Go has no development checks)
  | .consume_arg, [v, _] | .consume_ret, v :: _ => x v (exp.orElse fun _ => s v)
  | .panic_unless, [c, m, v] =>
    rtCall "PanicUnless" [← a c (some .bool), ← a m (some .string), ← x v (exp.orElse fun _ => s v)]
  | .nat_repr, [v] => return method (← x v (some .nat)) "String" []
  | .int_repr, [v] => return method (← x v (some .int)) "String" []
  | .string_intercalate, [sep, xs] => rtCall "Intercalate" [← a sep (some .string), ← x xs (some (.list .string))]
  | .index_zero, [] => return .atom "0"
  | .index_add, [i, k] => return bin "+" (← a i (some .index)) (← a k (some .index))
  | .index_lt, [i, k] => return bin "<" (← a i (some .index)) (← a k (some .index))
  | .list_done, [xs, i] => return bin ">=" (← a i (some .index)) (.call (.atom "len") [← a xs])
  | .list_at, [xs, i] => return .index (primary (← a xs)) (← a i (some .index))
  | .list_drop, [xs, i] => return .sliceFrom (primary (← a xs)) (← a i (some .index))
  | .list_is_empty, [.prim .list_nil []] | .list_is_empty, [.prim .array_empty _] => return .atom "true"
  | .list_is_empty, [xs] => return bin "==" (.call (.atom "len") [← a xs]) (.atom "0")
  -- an empty literal has no element type to infer `Len`'s from
  | .list_length, [.prim .list_nil []] | .array_size, [.prim .array_empty _] => x (.lit (.nat 0)) (some .nat)
  | .list_length, [xs] | .array_size, [xs] => rtCall "Len" [← x xs]
  | .list_nil, _ | .array_empty, _ =>
    match exact, elemOf exp with
    | true, some t => return .composite s!"[]{← ty t}" []
    | _, _ => return .atom "nil"
  | .list_cons, [h, t] =>
    let et := (elemOf exp).orElse fun _ => (s h).orElse fun _ => elemOf (s t)
    -- `[a, b]` (conses ending in `[]`): a slice literal
    match consList (.prim op as), et with
    | some es, some et =>
      let ets ← ty et
      -- elements of the element type itself drop their type (as `gofmt -s` does)
      let es ← es.mapM fun e => do
        match ← a e (some et) with
        | .composite t fs => return if t == ets then GoE.composite "" fs else .composite t fs
        | g => return g
      return .sliceLit s!"[]{ets}" es
    | _, _ => rtCall "Cons" [← x h et, ← x t (et.map .list)]
  | .array_push, [xs, v] =>
    let et := (elemT xs).orElse fun _ => s v
    rtCall "Push" [← x xs (et.map .list), ← x v et]
  -- in-place updates of a slice nothing else holds (Leanto/InPlace.lean)
  | .array_own, [xs] =>
    -- a literal (`#[a, b]`, `[]`) is a fresh slice already (Leanto/Own.lean)
    let rec freshLit : IR.Expr → Bool
      | .prim .array_empty _ | .prim .list_nil [] => true
      | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => freshLit ys
      | _ => false
    if freshLit xs then x xs listT else rtCall "Own" [← x xs listT]
  | .array_push_owned, [xs, v] =>
    let et := (elemT xs).orElse fun _ => s v
    rtCall "PushOwned" [← x xs (et.map .list), ← x v et]
  | .list_append_owned, [l, r] =>
    let lt := listT.orElse fun _ => (s l).orElse fun _ => s r
    rtCall "AppendOwned" [← x l lt, ← x r lt]
  | .array_set_owned, [xs, i, v] =>
    let et := (elemT xs).orElse fun _ => s v
    rtCall "SetOwned" [← x xs (et.map .list), ← a i (some .nat), ← x v et]
  | .n53_add, [l, r] => rtCall "AddN53" [← a l (some (.bounded false)), ← a r (some (.bounded false))]
  | .n53_sub, [l, r] => rtCall "SubN53" [← a l (some (.bounded false)), ← a r (some (.bounded false))]
  | .n53_mul, [l, r] => rtCall "MulN53" [← a l (some (.bounded false)), ← a r (some (.bounded false))]
  | .n53_div, [l, r] => rtCall "DivN53" [← a l (some (.bounded false)), ← a r (some (.bounded false))]
  | .n53_mod, [l, r] => rtCall "ModN53" [← a l (some (.bounded false)), ← a r (some (.bounded false))]
  | .i53_add, [l, r] => rtCall "AddI53" [← a l (some (.bounded true)), ← a r (some (.bounded true))]
  | .i53_sub, [l, r] => rtCall "SubI53" [← a l (some (.bounded true)), ← a r (some (.bounded true))]
  | .i53_mul, [l, r] => rtCall "MulI53" [← a l (some (.bounded true)), ← a r (some (.bounded true))]
  | .i53_div, [l, r] => rtCall "DivI53" [← a l (some (.bounded true)), ← a r (some (.bounded true))]
  | .i53_mod, [l, r] => rtCall "ModI53" [← a l (some (.bounded true)), ← a r (some (.bounded true))]
  | .n53_lit, [.lit (.nat k)] => return .call (.atom "uint64") [.atom (toString k)]
  | .i53_lit, [.lit (.nat k)] => return .call (.atom "int64") [.atom (toString k)]
  | .n53_of_nat, [v] => rtCall "N53" [← x v (some .nat)]
  | .i53_of_int, [v] => rtCall "I53" [← x v (some .int)]
  | .i53_of_nat, [v] => rtCall "I53" [method (← x v (some .nat)) "ToInt" []]
  | .n53_to_nat, [v] => rtCall "NatOf" [← a v (some (.bounded false))]
  | .i53_to_int, [v] => rtCall "IntOf" [← a v (some (.bounded true))]
  | .n53_to_i53, [v] => return .call (.atom "int64") [← a v (some (.bounded false))]
  | .i53_to_n53, [v] => rtCall "I53ToN53" [← a v (some (.bounded true))]
  | .n53_min, [l, r] | .i53_min, [l, r] => return .call (.atom "min") [← a l (s r), ← a r (s l)]
  | .n53_max, [l, r] | .i53_max, [l, r] => return .call (.atom "max") [← a l (s r), ← a r (s l)]
  | .i53_neg, [v] => return .unary "-" (primary (← a v (some (.bounded true))))
  | .n53_eq, [l, r] | .i53_eq, [l, r] => return bin "==" (← a l (s r)) (← a r (s l))
  | .n53_lt, [l, r] | .i53_lt, [l, r] => return bin "<" (← a l (s r)) (← a r (s l))
  | .n53_le, [l, r] | .i53_le, [l, r] => return bin "<=" (← a l (s r)) (← a r (s l))
  | .stack_new, [] =>
    match elemOf exp with
    | some t => return .composite s!"[]{← ty t}" []
    | none => return .atom "nil"
  | .stack_push, [xs, v] =>
    let et := (elemT xs).orElse fun _ => s v
    rtCall "StackPush" [← x xs (et.map .list), ← x v et]
  | .stack_top, [xs] => rtCall "StackTop" [← x xs]
  | .stack_pop, [xs] => rtCall "StackPop" [← x xs]
  | .list_append, [l, r] =>
    let lt := listT.orElse fun _ => (s l).orElse fun _ => s r
    slicesCall "Concat" [← x l lt, ← x r lt]
  | .array_to_list_aux, [xs, acc] =>
    let lt := listT.orElse fun _ => (s acc).orElse fun _ => s xs
    slicesCall "Concat" [← x acc lt, ← x xs lt]
  | .array_to_list, [xs] => gexpr xs exp exact
  | .list_reverse, [xs] => rtCall "Reverse" [← x xs listT]
  -- a list built by `::` in reverse, a string built in place (Leanto/InPlace.lean)
  | .list_rev_own, [xs] => rtCall "RevOwn" [← x xs listT]
  | .list_unrev, [xs] => rtCall "Reverse" [← x xs listT]
  | .array_freeze, [xs] => gexpr xs exp exact
  | .strbuf_of, [v] => rtCall "StrBufOf" [← x v (some .string)]
  | .strbuf_push, [b, c] => rtCall "StrBufPush" [← x b (some .strBuf), ← a c (some .char)]
  | .strbuf_append, [b, t] => rtCall "StrBufAppend" [← x b (some .strBuf), ← x t (some .string)]
  | .strbuf_str, [b] => return method (← x b (some .strBuf)) "String" []
  | .list_foldl, [f, init, xs] =>
    rtCall "Foldl" [← x xs, ← x init ((exp.orElse fun _ => s init).orElse fun _ => fnRet (s f)), ← x f]
  | .array_foldl, [f, init, xs, i, j] =>
    let full := fullRange xs i j
    let acc ← x init ((exp.orElse fun _ => s init).orElse fun _ => fnRet (s f))
    if full then rtCall "Foldl" [← x xs, acc, ← x f]
    else rtCall "FoldlRange" [← x xs, acc, ← x f, ← a i (some .nat), ← a j (some .nat)]
  | .list_map, [f, xs] =>
    -- the list's elements are the function's parameter (`[1, 2].map (· + 1)`
    -- at `UInt8`: the literal alone would be a `Nat` list)
    let pt : Option Ty := match f with
      | .lambda ((_, t) :: _) _ _ => some t
      | _ => match s f with
        | some (.fn (t :: _) _) => some t
        | _ => none
    rtCall "Map" [← x xs (pt.map .list), ← x f]
  | .list_filter, [p, xs] => rtCall "Filter" [← x xs listT, ← x p]
  | .list_filter_map, [f, xs] => rtCall "FilterMap" [← x xs, ← x f]
  | .list_any, [xs, p] => rtCall "Any" [← x xs, ← x p]
  | .list_all, [xs, p] => rtCall "All" [← x xs, ← x p]
  | .list_find, [p, xs] => rtCall "Find" [← x xs, ← x p]
  | .list_head, [xs] => rtCall "Head" [← x xs]
  | .list_last, [xs] => rtCall "Last" [← x xs]
  | .list_head_d, [xs, d] =>
    let et := (elemOf (s xs)).orElse fun _ => exp
    rtCall "HeadD" [← x xs (et.map .list), ← x d et]
  | .list_zip_with, [f, l, r] => rtCall "ZipWith" [← x l, ← x r, ← x f]
  | .list_foldr, [f, init, l] => rtCall "Foldr" [← x l, ← x init exp, ← x f]
  | .list_map_idx, [f, l] => rtCall "MapIdx" [← x l, ← x f]
  | .list_zip_idx, [l, k] => rtCall "ZipIdx" [← x l, ← a k (some .nat)]
  | .list_zip, [l, r] => rtCall "Zip" [← x l, ← x r]
  | .list_partition, [p, xs] => rtCall "Partition" [← x xs, ← x p]
  | .list_take, [n, xs] => rtCall "Take" [← x xs listT, ← a n (some .nat)]
  | .list_dropn, [n, xs] => rtCall "Drop" [← x xs listT, ← a n (some .nat)]
  | .list_replicate, [n, v] => rtCall "Replicate" [← a n (some .nat), ← x v (elemOf exp)]
  | .list_range, [n] => rtCall "Range" [← a n (some .nat)]
  | .list_erase_idx, [xs, i] => rtCall "EraseIdx" [← x xs listT, ← a i (some .nat)]
  | .array_erase_idx_bang, [xs, i] => rtCall "EraseIdxBang" [← x xs listT, ← a i (some .nat)]
  | .list_get_bang, [inst, xs, i] =>
    let et := (elemOf (s xs)).orElse fun _ => exp
    rtCall "GetD" [← x xs (et.map .list), ← a i (some .nat), ← x (.field inst "default") et]
  | .array_get_d, [xs, i, d] =>
    let et := (elemOf (s xs)).orElse fun _ => exp
    rtCall "GetD" [← x xs (et.map .list), ← a i (some .nat), ← x d et]
  | .array_get, [xs, i] => return .index (primary (← a xs)) (method (← x i (some .nat)) "Int" [])
  | .array_set, [xs, i, v] =>
    let et := (elemT xs).orElse fun _ => s v
    rtCall "Set" [← x xs (et.map .list), ← a i (some .nat), ← x v et]
  | .array_modify, [xs, i, f] => rtCall "Modify" [← x xs listT, ← a i (some .nat), ← x f]
  | .array_extract, [xs, i, j] =>
    if fullRange xs i j then gexpr xs exp exact
    else rtCall "Extract" [← x xs listT, ← a i (some .nat), ← a j (some .nat)]
  | .array_all, [xs, f, i, j] | .array_any, [xs, f, i, j] =>
    let nm := if op == .array_all then "All" else "Any"
    if fullRange xs i j then rtCall nm [← x xs, ← x f]
    else rtCall (nm ++ "Range") [← x xs, ← x f, ← a i (some .nat), ← a j (some .nat)]
  | .array_filter, [f, xs, i, j] =>
    if fullRange xs i j then rtCall "Filter" [← x xs listT, ← x f]
    else rtCall "FilterRange" [← x xs listT, ← x f, ← a i (some .nat), ← a j (some .nat)]
  | .list_merge_sort, [xs, le] => rtCall "MergeSort" [← x xs listT, ← x le]
  | .list_sum, [xs] =>
    rtCall (if elemOf (s xs) == some .int then "SumInt" else "SumNat") [← a xs]
  | .list_contains, [xs, v] | .list_elem, [v, xs] =>
    slicesCall "Contains" [← x xs, ← x v (elemOf (s xs))]
  | .option_none, [] =>
    match optInner exp with
    | some t => return .call (.inst (← rtE "None") [← ty t]) []
    | none => return .call (← rtE "None") []
  | .option_some, [v] => rtCall "Some" [← x v (optInner exp)]
  | .option_map, [f, o] => rtCall "OptionMap" [← x o, ← x f]
  | .option_get_d, [o, d] =>
    let t := (optInner (s o)).orElse fun _ => exp
    return method (← x o (t.map .option)) "GetD" [← a d t]
  | .option_is_some, [o] => return method (← x o) "IsSome" []
  | .option_is_none, [o] => return method (← x o) "IsNone" []
  | .go_value, [o] => return method (← x o) "Value" []
  | .go_err, [o] => return method (← x o) "Err" []
  | .go_is_error, [o] => return method (← x o) "IsError" []
  | .prod_mk, [l, r] =>
    let (lt, rt') := match exp with | some (.prod p q) => (some p, some q) | _ => (s l, s r)
    rtCall "PairOf" [← x l lt, ← x r rt']
  | .prod_fst, [p] => return .sel (primary (← a p)) "Fst"
  | .prod_snd, [p] => return .sel (primary (← a p)) "Snd"
  | .except_ok, [v] =>
    match exp with
    | some (.except et aT) => return .call (.inst (← rtE "Ok") [← ty et]) [← x v (some aT)]
    | _ => rtCall "Ok" [← x v]
  | .except_error, [v] =>
    match exp with
    | some (.except et aT) => return .call (.inst (← rtE "Err") [← ty aT]) [← x v (some et)]
    | _ => rtCall "Err" [← x v]
  | (IR.Prim.tmap .empty), [_] =>
    match exp with
    | some (.tmap k v) => return .call (.inst (← rtE "TreeEmpty") [← ty k, ← ty v]) []
    | _ => return .call (← rtE "TreeEmpty") []
  | (IR.Prim.tmap .of_list), [_, xs] =>
    rtCall "TreeOfEntries" [← x xs (match exp with | some (.tmap k v) => some (.list (.prod k v)) | _ => s xs)]
  | (IR.Prim.tmap .set_of_list), [_, xs] =>
    rtCall "TreeSetOf" [← x xs (match exp with | some (.tmap k _) => some (.list k) | _ => s xs)]
  | .map_empty, [] =>
    match exp with
    | some (.map k v) => return .call (.inst (← rtE "EmptyMap") [← ty k, ← ty v]) []
    | _ => return .call (← rtE "EmptyMap") []
  | .map_filter, [f, m] | .set_filter, [f, m] =>
    let mt := exp.orElse fun _ => s m
    let ft : Option Ty := match mt with
      | some (.map k v) => some (if op == .map_filter then .fn [k, v] .bool else .fn [k] .bool)
      | _ => none
    if op == .map_filter then return method (← gexpr m mt true) "Filter" [← x f ft]
    else rtCall "SetFilter" [← x m mt, ← x f ft]
  | .set_all, [m, f] | .set_any, [m, f] =>
    let ft : Option Ty := match s m with | some (.map k _) => some (.fn [k] .bool) | _ => none
    rtCall (if op == .set_all then "SetAll" else "SetAny") [← x m (s m), ← x f ft]
  | .set_eq, [l, r] => rtCall "SetEq" [← x l ((s l).orElse fun _ => s r), ← x r ((s r).orElse fun _ => s l)]
  | .set_insert_many, [m, xs] =>
    let mt := exp.orElse fun _ => s m
    rtCall "SetInsertMany" [← x m mt, ← x xs (match mt with | some (.map k _) => some (.list k) | _ => s xs)]
  | .set_of_list, [xs] =>
    rtCall "SetOfList" [← x xs (match exp with | some (.map k _) => some (.list k) | _ => s xs)]
  | .map_of_list, [xs] =>
    rtCall "MapOfList" [← x xs (match exp with | some (.map k v) => some (.list (.prod k v)) | _ => s xs)]
  | _, m :: rest =>
    if op.name.startsWith "map_" then
      let mt := (s m).orElse fun _ => if op == .map_insert || op == .map_erase then exp else none
      let (kt, vt) := match mt with | some (.map k v) => (some k, some v) | _ => (none, none)
      let recv ← gexpr m mt true
      let meth (n : String) (ts : List (Option Ty)) : PM GoE := do
        return method recv n (← (rest.zip ts).mapM fun (e, t) => a e t)
      match op with
      | .map_insert => meth "Insert" [kt, vt]
      | .map_insert_if_new => meth "InsertIfNew" [kt, vt]
      | .map_get => meth "Get" [kt]
      | .map_get_present => meth "At" [kt]
      | .map_get_d => meth "GetD" [kt, vt]
      | .map_contains => meth "Contains" [kt]
      | .map_erase => meth "Erase" [kt]
      | .map_size => meth "Size" []
      | .map_is_empty => meth "IsEmpty" []
      | .map_alter => meth "Alter" [kt, (vt.map fun v => .fn [.option v] (.option v))]
      | .map_modify => meth "Modify" [kt, (vt.map fun v => .fn [v] v)]
      | .map_union => meth "Union" [mt]
      | .map_inter => meth "Inter" [mt]
      | .map_diff => meth "Diff" [mt]
      | .map_all | .map_any =>
        meth (if op == .map_all then "All" else "Any") [do return .fn [← kt, ← vt] .bool]
      | .map_insert_many => meth "InsertMany" [do return .list (.prod (← kt) (← vt))]
      | .map_keys => meth "Keys" []
      | .map_to_list => meth "ToList" []
      | .map_values => meth "Values" []
      | _ => fallback
    else fallback
  | _, _ => fallback

/-- Ordered map and set primitives (`tmap_*`, docs/design.md §3.3.1): methods of
`rt.TreeMap`, typed by the map's type (synthesised, else the expected type). -/
partial def tmapPrim (op : IR.Prim) (as : List IR.Expr) (exp : Option Ty) : PM GoE := do
  let ctx ← read
  let s := synth ctx
  -- the map argument: the first, except for the folds and filters (`f` first)
  let mapPos : Nat := match op with
    | (IR.Prim.tmap .foldl) | (IR.Prim.tmap .set_foldl) => 2
    | (IR.Prim.tmap .filter) | (IR.Prim.tmap .set_filter) => 1
    | _ => 0
  let some m := as[mapPos]? | fallbackPrim op as
  let mt : Option Ty := (s m).orElse fun _ => exp
  let (kt, vt) : Option Ty × Option Ty := match mt with
    | some (.tmap k v) => (some k, some v) | _ => (none, none)
  let recv ← gexpr m mt true
  let others := (as.eraseIdx mapPos).map fun e => e
  let meth (n : String) (ts : List (Option Ty)) : PM GoE := do
    return method recv n (← (others.zip ts).mapM fun (e, t) => gexpr e t)
  match op with
  | (IR.Prim.tmap .insert) => meth "Insert" [kt, vt]
  | (IR.Prim.tmap .erase) => meth "Erase" [kt]
  | (IR.Prim.tmap .get) => meth "Get" [kt]
  | (IR.Prim.tmap .get_d) => meth "GetD" [kt, vt]
  | (IR.Prim.tmap .contains) => meth "Contains" [kt]
  | (IR.Prim.tmap .size) => meth "Size" []
  | (IR.Prim.tmap .is_empty) => meth "IsEmpty" []
  | (IR.Prim.tmap .to_list) => meth "Entries" []
  | (IR.Prim.tmap .keys) => meth "Keys" []
  | (IR.Prim.tmap .values) => meth "Values" []
  | (IR.Prim.tmap .min_key) => meth "MinKey" []
  | (IR.Prim.tmap .max_key) => meth "MaxKey" []
  | (IR.Prim.tmap .all) => meth "All" [do return .fn [← kt, ← vt] .bool]
  | (IR.Prim.tmap .any) => meth "Any" [do return .fn [← kt, ← vt] .bool]
  | (IR.Prim.tmap .set_all) => meth "AllKeys" [do return .fn [← kt] .bool]
  | (IR.Prim.tmap .set_any) => meth "AnyKeys" [do return .fn [← kt] .bool]
  | (IR.Prim.tmap .filter) => meth "Filter" [do return .fn [← kt, ← vt] .bool]
  | (IR.Prim.tmap .set_filter) => meth "FilterKeys" [do return .fn [← kt] .bool]
  | (IR.Prim.tmap .foldl) =>
    let f := as[0]!
    rtCall "TreeFoldl" [← gexpr f none, ← gexpr as[1]! none, recv]
  | (IR.Prim.tmap .set_foldl) =>
    let f := as[0]!
    rtCall "TreeSetFoldl" [← gexpr f none, ← gexpr as[1]! none, recv]
  | _ => fallbackPrim op as

partial def fallbackPrim (op : IR.Prim) (as : List IR.Expr) : PM GoE := do
  let parts := op.name.splitOn "_"
  rtCall (String.join (parts.map String.capitalize)) (← as.mapM (gexpr · none))

-- Statements

partial def block (b : List Stmt) (ind : Nat) : PM String := do
  let mut out := ""
  for s in b do
    out := out ++ (← stmt s ind)
  return out

partial def localTy (n : String) : PM (Option Ty) := return (← read).locals[n]?

partial def stmt (s : Stmt) (ind : Nat) : PM String := withReader ({ · with ind }) do
  let pad := padOf ind
  match s with
  | .let_ n t e =>
    match e with
    | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty [] | .prim .option_none [] | .prim (IR.Prim.tmap .empty) _ =>
      return s!"{pad}var {← lname n} {← ty t}\n"
    | _ =>
      -- `let n2 := { n with f := v }`: copy into `n2` itself
      let ctx ← read
      if let .construct ct _ fs := e then
        if let some (base, changed@(_ :: _)) := asUpdate ctx ct fs then
          if fs.all fun (_, x) => (findUpdate ctx x).isNone then
            let v ← lname n
            let sets ← changed.mapM fun (f, x) => do
              return s!"{pad}{v}.{exportName f} = {render (← gexpr x (fieldTy (← read).types t f))}\n"
            return s!"{pad}{v} := {← lname base}\n" ++ String.join sets
      withUpdates [e] ind fun es => do
        return s!"{pad}{← lname n} := {render (← gexpr es[0]! (some t) true)}\n"
  | .declare n t => return s!"{pad}var {← lname n} {← ty t}\n"
  | .var_ n t e => return s!"{pad}{← lname n} := {render (← gexpr e (some t) true)}\n"
  | .assign [(n, e)] =>
    withUpdates [e] ind fun es => do
      return s!"{pad}{← lname n} = {render (← gexpr es[0]! (← localTy n))}\n"
  | .assign ts =>
    withUpdates (ts.map (·.2)) ind fun es => do
      let lhs ← ts.mapM fun (n, _) => lname n
      let rhs ← (ts.zip es).mapM fun ((n, _), e) => do return render (← gexpr e (← localTy n)) 2
      return s!"{pad}{", ".intercalate lhs} = {", ".intercalate rhs}\n"
  | .continue_ => return s!"{pad}continue\n"
  | .return_ e =>
    withUpdates [e] ind fun es => do
      return s!"{pad}return {render (← gexpr es[0]! (some (← read).ret))}\n"
  | .unreachable_ => return s!"{pad}panic({render (← rtE "ErrUnreachable")})\n"
  | .loop b =>
    -- a `continue` at the very end of the body is implied
    let b := dropTailContinue b
    return s!"{pad}for \{\n{← block b (ind + 1)}{pad}}\n"
  | .if_ c t e => ifStmt c t e ind
  | .match_ d t arms dflt => matchStmt d t arms dflt ind

/-- Print the record updates in `es` as a copy and assignments (see
`findUpdate`), then the statement `k` makes of what is left. -/
partial def withUpdates (es : List IR.Expr) (ind : Nat) (k : List IR.Expr → PM String) : PM String := do
  let ctx ← read
  match es.findSome? (findUpdate ctx) with
  | some u@(.construct t _ fs) =>
    let some (base, changed) := asUpdate ctx t fs | k es
    let some bt := ctx.locals[base]? | k es
    let tn := ((ctx.symbols[t]?).map (·.ident)).getD "x"
    let v ← freshName (localBase tn [])
    let pad := padOf ind
    let head := s!"{pad}{v} := {← lname base}\n"
    withLocal v bt do
      let sets ← changed.mapM fun (n, e) => do
        return s!"{pad}{v}.{exportName n} = {render (← gexpr e (fieldTy ctx.types bt n))}\n"
      let rest ← withUpdates (es.map (replaceExpr (exprKey u) (.var v))) ind k
      return head ++ String.join sets ++ rest
  | _ => k es

/-- `if`; when the `then` branch never falls through, the `else` branch
follows the `if` instead of nesting (Go's early-return style). -/
partial def ifStmt (c : IR.Expr) (t e : List Stmt) (ind : Nat) : PM String := do
  let pad := padOf ind
  if t.isEmpty && e.isEmpty then return ""
  if t.isEmpty then return ← ifStmt (negate c) e [] ind
  let head := s!"{pad}{← ifChain c t ind}"
  if e.isEmpty then return head ++ "\n"
  if terminates t then return head ++ "\n" ++ (← block e ind)
  return head ++ (← elseChain e ind) ++ "\n"

partial def ifChain (c : IR.Expr) (t : List Stmt) (ind : Nat) : PM String := do
  return s!"if {render (← gexpr c (some .bool))} \{\n{← block t (ind + 1)}{padOf ind}}"

partial def elseChain (e : List Stmt) (ind : Nat) : PM String := do
  match e with
  | [.if_ c2 t2 e2] =>
    if t2.isEmpty then return s!" else \{\n{← block e (ind + 1)}{padOf ind}}"
    let head := s!" else {← ifChain c2 t2 ind}"
    if e2.isEmpty then return head
    return head ++ (← elseChain e2 ind)
  | _ => return s!" else \{\n{← block e (ind + 1)}{padOf ind}}"

partial def negate : IR.Expr → IR.Expr
  | .prim .bool_not [c] => c
  | c => .prim .bool_not [c]

/-- Drop a `continue` that ends a loop body, also at the end of the `else`
of a final `if` whose `then` never falls through (that `else` is printed
after the `if`). -/
partial def dropTailContinue (b : List Stmt) : List Stmt :=
  match b.getLast? with
  | some .continue_ => b.dropLast
  | some (.if_ c t e) => if terminates t && !e.isEmpty then b.dropLast ++ [.if_ c t (dropTailContinue e)] else b
  | _ => b

/-- Does control never fall off the end of `b`? -/
partial def terminates (b : List Stmt) : Bool :=
  match b.getLast? with
  | some (.return_ _) | some .continue_ | some .unreachable_ | some (.loop _) => true
  | some (.if_ _ t e) => terminates t && terminates e
  | some (.match_ _ _ arms d) =>
    arms.all (fun | .mk _ _ b => terminates b) && (d.map terminates).getD true
  | _ => false

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

/-- The fields an arm binds that its body uses, as `let`s of `access f`. -/
partial def bindLets (t : Ty) (c : String) (bs : List (String × String)) (body : List Stmt)
    (access : String → IR.Expr) : PM (List Stmt) := do
  let types := (← read).types
  let used := countBlock none {} body
  return bs.filterMap fun (f, l) =>
    if used.contains l then some (.let_ l (ctorFieldTy types t c f) (access f)) else none

partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) (ind : Nat) :
    PM String := do
  let pad := padOf ind
  -- `match` on a builtin: an `if` whose branches bind the fields
  let twoWay (cond : IR.Expr) (a b : String) (access : String → String → IR.Expr) : PM String := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let thenB := (← bindLets t a bsA bodyA (access a)) ++ bodyA
    let elseB := (← bindLets t b bsB bodyB (access b)) ++ bodyB
    ifStmt cond thenB elseB ind
  match t with
  | .list _ =>
    twoWay (.prim .list_is_empty [d]) "nil" "cons" fun _ f =>
      if f == "head" then .prim .list_at [d, .lit (.nat 0)] else .prim .list_drop [d, .lit (.nat 1)]
  | .option _ => twoWay (.prim .option_is_none [d]) "none" "some" fun _ _ => .prim .go_value [d]
  | .except .. =>
    twoWay (.prim .go_is_error [d]) "error" "ok" fun c _ =>
      if c == "error" then .prim .go_err [d] else .prim .go_value [d]
  | .named n targs =>
    let decl := (← read).types[n]?
    if arms.isEmpty then return ← block (dflt.getD [.unreachable_]) ind
    let x ← gexpr d (some t)
    -- Lean's wildcard arm covers the constructors no arm names, listed in
    -- one `case`; Go's `default` is then only a value that is no Lean
    -- value (a nil union, an enum conversion such as Color("purple")),
    -- made by a host: an rt.InvalidValue panic naming the type and value
    let ctorNames : List String := match decl with
      | some (.enum _ cs _) => cs
      | some (.union _ _ cs) => cs.map (·.name)
      | _ => []
    let named := arms.map fun | .mk c _ _ => c
    let rest := ctorNames.filter (!named.contains ·)
    let invalid ← if ctorNames.isEmpty then
        pure s!"{pad}default:\n{← block (dflt.getD [.unreachable_]) (ind + 1)}"
      else pure s!"{pad}default:\n{pad}\tpanic({render (← rtE "InvalidValue")}({strLit n.toString}, {render x}))\n"
    let restArm (tyArgs : String) : PM String := do
      match dflt with
      | some b =>
        if rest.isEmpty then return ""
        let cs ← rest.mapM fun c => return (← ctorOf n c) ++ tyArgs
        return s!"{pad}case {", ".intercalate cs}:\n{← block b (ind + 1)}"
      | none => return ""
    match decl with
    | some (.enum ..) =>
      let mut out := s!"{pad}switch {render x} \{\n"
      for .mk c _ b in arms do
        out := out ++ s!"{pad}case {← ctorOf n c}:\n{← block b (ind + 1)}"
      out := out ++ (← restArm "") ++ invalid
      return out ++ s!"{pad}}\n"
    | _ =>
      -- a type switch; it binds the scrutinee at the constructor's type when
      -- an arm reads a field
      let usesField := arms.any fun arm => match arm with
        | .mk _ bs b => bs.any fun (_, l) => (countBlock none {} b).contains l
      -- an arm that reads or assigns the scrutinee (a tail call's loop
      -- assigns its parameter) needs the binder to be another name
      let refsScrut := match d with
        | .var v => arms.any (fun | .mk _ _ b => (countBlock none {} b).contains v || assignsVar v b) ||
            (dflt.map fun b => (countBlock none {} b).contains v || assignsVar v b).getD false
        | _ => true
      let binder ← if !usesField then pure none
        else match d with
          | .var v => if refsScrut then (some <$> freshName "v") else pure (some (← lname v))
          | _ => some <$> freshName "v"
      let tyArgs ← if targs.isEmpty then pure "" else do
        pure s!"[{", ".intercalate (← targs.mapM ty)}]"
      let head := match binder with
        | some b => s!"switch {b} := {render (primary x)}.(type) \{\n"
        | none => s!"switch {render (primary x)}.(type) \{\n"
      let mut out := pad ++ head
      for .mk c bs b in arms do
        let lets ← match binder with
          | some bn => withLocal bn t (bindLets t c bs b fun f => .field (.var bn) f)
          | none => pure []
        out := out ++ s!"{pad}case {← ctorOf n c}{tyArgs}:\n{← withLocal' binder t (block (lets ++ b) (ind + 1))}"
      out := out ++ (← restArm tyArgs) ++ invalid
      return out ++ s!"{pad}}\n"
  | _ => return s!"{pad}panic({render (← rtE "ErrUnreachable")}) // unsupported match\n"

partial def freshName (base : String) : PM String := do
  let names := (← read).names
  let st ← get
  let aliases := (← read).aliases
  let ctx ← read
  let pkg := unexportedNames ctx.symbols ctx.ctors ctx.module
  let taken (s : String) := names.toList.any (·.2 == s) || st.freshUsed.contains s ||
    aliases.toList.any (·.2 == s) || ["rt", "slices"].contains s || pkg.contains s
  let mut s := base
  let mut k := 2
  while taken s do
    s := s!"{base}{k}"
    k := k + 1
  modify fun st => { st with freshUsed := s :: st.freshUsed }
  return s

/-- Run `x` with Go local `n` (already a Go name) known to have type `t`. -/
partial def withLocal (n : String) (t : Ty) (x : PM α) : PM α :=
  withReader (fun c => { c with locals := c.locals.insert n t, names := c.names.insert n n }) x

partial def withLocal' (n : Option String) (t : Ty) (x : PM α) : PM α :=
  match n with
  | some n => withLocal n t x
  | none => x
end

/-! ## JSON codecs (docs/design.md §3.5)

Each codable type `T` gets a function `TCodec(cA, …) rt.Codec[T[A, …]]` (the
codecs of its parameters for a generic type, as in TypeScript) built from the
runtime's codecs (`rt.NatCodec()`, `rt.ListCodec(…)`, … in `rt/json.go`). The
text is the TypeScript codecs' and Lean's `Leanto.EncodeJson`'s. -/

def rtName (f : String) : PM String := do return render (← rtE f)

/-- The codec function of type `n`, as referred to from this module. -/
def codecRef (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]?, (if ctx.api then ctx.apiCodecNames else ctx.codecNames)[n]? with
  | some s, some c => qualify s.module c
  | _, _ => return exportName (Common.declIdent ctx.module n) ++ (if ctx.api then "ApiCodec" else "Codec")

mutual

/-- The codec of `t`; `vars` gives the codec parameter of each type variable.
In API mode (docs/proposals/api-json.md) the API leaves and the string-keyed
maps are their API codecs, and the containers over them are the canonical
ones. -/
partial def codecOf (vars : List (String × String)) (t : Ty) : PM String := do
  if (← read).api then
    match t with
    | .nat => return s!"{← rtName "ApiNatCodec"}()"
    | .int => return s!"{← rtName "ApiIntCodec"}()"
    | .uint b => if [8, 16, 32].contains b then return s!"{← rtName s!"ApiUint{b}Codec"}()" else return s!"{← rtName s!"ApiUint{b}Codec"}()"
    | .sint b => return s!"{← rtName s!"ApiSint{b}Codec"}()"
    | .bounded false => return s!"{← rtName "ApiN53Codec"}()"
    | .bounded true => return s!"{← rtName "ApiI53Codec"}()"
    | .bool => return s!"{← rtName "ApiBoolCodec"}()"
    | .float => return s!"{← rtName "ApiFloatCodec"}()"
    | .string => return s!"{← rtName "ApiStringCodec"}()"
    | .char => return s!"{← rtName "ApiCharCodec"}()"
    | .unit => return s!"{← rtName "ApiUnitCodec"}()"
    | .list t | .array t => return s!"{← rtName "ApiListCodec"}({← codecOf vars t})"
    | .option t => return s!"{← rtName "ApiOptionCodec"}({← codecOf vars t})"
    | .except e a => return s!"{← rtName "ApiExceptCodec"}({← codecOf vars e}, {← codecOf vars a})"
    | .prod a b => return s!"{← rtName "ApiProdCodec"}({← codecOf vars a}, {← codecOf vars b})"
    | .map .string .unit => return s!"{← rtName "ApiSetCodec"}({← codecOf vars .string})"
    | .map .string v => return s!"{← rtName "ApiObjectCodec"}({← codecOf vars v})"
    | .map k .unit => return s!"{← rtName "ApiSetCodec"}({← codecOf vars k})"
    | .map k v => return s!"{← rtName "ApiMapCodec"}({← codecOf vars k}, {← codecOf vars v})"
    | .tmap k .unit => return s!"{← rtName "ApiTreeSetCodec"}({← codecOf vars k})"
    | .tmap k v => return s!"{← rtName "ApiTreeMapCodec"}({← codecOf vars k}, {← codecOf vars v})"
    | _ => pure ()
  codecOfCanon vars t

/-- The canonical codec of `t` (`codecOf`'s other cases). -/
partial def codecOfCanon (vars : List (String × String)) : Ty → PM String
  | .nat => return s!"{← rtName "NatCodec"}()"
  | .int => return s!"{← rtName "IntCodec"}()"
  | .float => return s!"{← rtName "FloatCodec"}()"
  | .uint b => return s!"{← rtName s!"Uint{b}Codec"}()"
  | .sint b => return s!"{← rtName s!"Sint{b}Codec"}()"
  | .bounded false => return s!"{← rtName "N53Codec"}()"
  | .bounded true => return s!"{← rtName "I53Codec"}()"
  | .bool => return s!"{← rtName "BoolCodec"}()"
  | .string => return s!"{← rtName "StringCodec"}()"
  | .char => return s!"{← rtName "CharCodec"}()"
  | .unit | .fn .. | .index | .strBuf => return s!"{← rtName "UnitCodec"}()"
  | .list t | .array t => return s!"{← rtName "ListCodec"}({← codecOf vars t})"
  | .option t => return s!"{← rtName "OptionCodec"}({← codecOf vars t})"
  | .except e a => return s!"{← rtName "ExceptCodec"}({← codecOf vars e}, {← codecOf vars a})"
  | .prod a b => return s!"{← rtName "ProdCodec"}({← codecOf vars a}, {← codecOf vars b})"
  | .map k .unit => return s!"{← rtName "SetCodec"}({← codecOf vars k})"
  | .map k v => return s!"{← rtName "MapCodec"}({← codecOf vars k}, {← codecOf vars v})"
  | .tmap k .unit => return s!"{← rtName "TreeSetCodec"}({← codecOf vars k})"
  | .tmap k v => return s!"{← rtName "TreeMapCodec"}({← codecOf vars k}, {← codecOf vars v})"
  | .named n [] => return s!"{← codecRef n}()"
  | .named n as => return s!"{← codecRef n}({", ".intercalate (← as.mapM (codecOf vars))})"
  | .var v => match vars.lookup v with
    | some c => return c
    | none => return s!"{← rtName "UnitCodec"}()"

end

/-- The codec of `t`, checking what `r` refines (`Fin`'s bound, `Vector`'s
size) when it decodes. -/
partial def codecOfR (vars : List (String × String)) (r : Refine) (t : Ty) : PM String := do
  let api := (← read).api
  match r, t with
  | .plain, t => codecOf vars t
  | .fin n, _ => do
    let fn ← rtName (if api then "ApiFinCodec" else "FinCodec")
    return s!"{fn}({strLit (toString n)})"
  | .vector n e, .array t => do
    let inner ← codecOfR vars e t
    let fn ← rtName (if api then "ApiVectorCodec" else "VectorCodec")
    return s!"{fn}({inner}, {min n 9223372036854775807})"
  | r, t =>
    let rs := match r with | .args rs => rs | _ => []
    let sub (i : Nat) (t : Ty) : PM String := codecOfR vars (rs.getD i .plain) t
    -- a string-keyed map is an object in the API encoding (a set is not)
    if let .map .string v := t then
      if api && !(v matches .unit) then return s!"{← rtName "ApiObjectCodec"}({← sub 1 v})"
    match t with
    | .list t | .array t => do
      let inner ← sub 0 t
      let fn ← rtName (if api then "ApiListCodec" else "ListCodec")
      return s!"{fn}({inner})"
    | .option t => do
      let inner ← sub 0 t
      let fn ← rtName (if api then "ApiOptionCodec" else "OptionCodec")
      return s!"{fn}({inner})"
    | .except e a => do
      let ce ← sub 0 e
      let ca ← sub 1 a
      let fn ← rtName (if api then "ApiExceptCodec" else "ExceptCodec")
      return s!"{fn}({ce}, {ca})"
    | .prod a b => do
      let ca ← sub 0 a
      let cb ← sub 1 b
      let fn ← rtName (if api then "ApiProdCodec" else "ProdCodec")
      return s!"{fn}({ca}, {cb})"
    | .map k .unit => do
      let inner ← sub 0 k
      let fn ← rtName (if api then "ApiSetCodec" else "SetCodec")
      return s!"{fn}({inner})"
    | .map k v => do
      let ck ← sub 0 k
      let cv ← sub 1 v
      let fn ← rtName (if api then "ApiMapCodec" else "MapCodec")
      return s!"{fn}({ck}, {cv})"
    | .tmap k .unit => do
      let inner ← sub 0 k
      let fn ← rtName (if api then "ApiTreeSetCodec" else "TreeSetCodec")
      return s!"{fn}({inner})"
    | .tmap k v => do
      let ck ← sub 0 k
      let cv ← sub 1 v
      let fn ← rtName (if api then "ApiTreeMapCodec" else "TreeMapCodec")
      return s!"{fn}({ck}, {cv})"
    | .named n as@(_ :: _) =>
      return s!"{← codecRef n}({", ".intercalate (← as.zipIdx.mapM fun (a, i) => sub i a)})"
    | t => codecOf vars t

/-- The codec function of codable type `d`. -/
def codecDecl (d : TypeDecl) : PM String := do
  let ctx ← read
  let some sym := ctx.symbols[d.name]? | return ""
  let some fn := (if ctx.api then ctx.apiCodecNames else ctx.codecNames)[d.name]? | return ""
  let name := sym.ident
  -- errors name the type as the TypeScript codecs do
  let tsName := Common.declIdent sym.module d.name
  let ps := Common.params d
  let vars := ps.map fun p => (p, "c" ++ typeVar p)
  let tps := if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map typeVar)}]"
  let selfTy := name ++ tps
  let codecT ← rtName "Codec"
  let jsonT ← rtName "JSON"
  let pathT ← rtName "Path"
  let jsonKey ← rtName "JSONKey"
  let decodeObject ← rtName (if ctx.api then "ApiDecodeObject" else "DecodeObject")
  let decodeField ← rtName (if ctx.api then "ApiDecodeField" else "DecodeField")
  let comma := "*out = append(*out, ',')"
  let key (f : Field) : String := strLit f.jsonKey
  -- `"key":<value>` for each field, comma-separated (after the tag: `first` false)
  let encFields (recv : String) (fs : List Field) (first : Bool) : PM (List String) := do
    let parts ← fs.zipIdx.mapM fun (f, i) => do
      return (if i == 0 && first then [] else [comma]) ++
        [s!"{jsonKey}(out, {key f})", s!"{← codecOf vars f.ty}.Enc({recv}.{exportName f.name}, out)"]
    return parts.flatten
  let decFields (fs : List Field) : PM String := do
    let parts ← fs.mapM fun f => do
      return s!"{exportName f.name}: {decodeField}(o, path, {key f}, {← codecOfR vars f.refine f.ty})"
    return ", ".intercalate parts
  -- `v := <e>`, a check of each invariant of constructor `c` (`""`: the
  -- structure's) on `v` that panics with a `DecodeError`, and `return v`
  let checked (c : String) (e : String) : PM (List String) := do
    let chk ← (ctx.mod.checksOf d.name c).mapM fun (i, f, as) => do
      let args := ", ".intercalate (as.map fun a => s!"v.{exportName a}")
      let (fe, extra) ← callTarget f
      let args := ", ".intercalate ((if args.isEmpty then [] else [args]) ++ extra.toList)
      return [s!"if !{fe}({args}) \{",
        s!"\tpanic(&{← rtName "DecodeError"}\{Path: path.String(), Message: {strLit i.message}})", "}"]
    if chk.isEmpty then return [s!"return {e}"]
    return [s!"v := {e}"] ++ chk.flatten ++ ["return v"]
  let (enc, dec) ← match d with
    | .struct _ _ fs =>
      let what := strLit s!"{Leanto.withArticle tsName} (an object)"
      if fs.isEmpty then
        pure (["*out = append(*out, \"{}\"...)"], s!"{decodeObject}(j, path, {what})" :: (← checked "" s!"{selfTy}\{}"))
      else
        let enc := ["*out = append(*out, '{')"] ++ (← encFields "v" fs true) ++ ["*out = append(*out, '}')"]
        pure (enc, s!"o := {decodeObject}(j, path, {what})" :: (← checked "" s!"{selfTy}\{{← decFields fs}}"))
    | .enum n cs ts =>
      let consts ← cs.mapM (ctorOf n)
      let tags := ", ".intercalate (cs.map (strLit ∘ enumTag cs ts))
      pure ([s!"{← rtName "JSONEnum"}(out, v.String(), {strLit tsName}, {tags})"],
        [s!"return []{name}\{{", ".intercalate consts}}[{← rtName (if ctx.api then "ApiDecodeEnum" else "DecodeEnum")}(j, path, {strLit tsName}, {tags})]"])
    | .union n _ cs =>
      let tag ← rtName "JSONTag"
      let arms ← cs.mapM fun c => do
        let cn ← ctorOf n c.name
        let body := [s!"{tag}(out, {strLit c.jsonTag})"] ++ (← encFields "c" c.fields false) ++ ["*out = append(*out, '}')"]
        return s!"case {cn}{tps}:" :: body.map ("\t" ++ ·)
      let sw := if cs.any (!·.fields.isEmpty) then "switch c := v.(type) {" else "switch v.(type) {"
      let what := strLit s!"{Leanto.withArticle tsName} (an object with a \"tag\")"
      let tags := ", ".intercalate (cs.map (strLit ·.jsonTag))
      let build (c : Ctor) : PM String := do
        return s!"{← ctorOf n c.name}{tps}\{{← decFields c.fields}}"
      let call := s!"{← rtName (if ctx.api then "ApiDecodeTag" else "DecodeTag")}(o, path, {strLit tsName}, {tags})"
      let dec ← match cs with
        | [c] => pure (call :: (← checked c.name (← build c)))
        | _ => do
          let darms ← cs.zipIdx.mapM fun (c, i) => do
            return [if i + 1 == cs.length then "default:" else s!"case {i}:"] ++
              (← checked c.name (← build c)).map ("\t" ++ ·)
          pure ([s!"switch {call} \{"] ++ darms.flatten ++ ["}"])
      -- a nil union (a zero value) is no Lean value: no JSON for it
      let dflt := ["default:", s!"\tpanic({← rtName "InvalidValue"}({strLit tsName}, v))"]
      pure ([sw] ++ arms.flatten ++ dflt ++ ["}"], s!"o := {decodeObject}(j, path, {what})" :: dec)
  let lines (n : Nat) (ls : List String) : String := String.join (ls.map fun l => s!"{padOf n}{l}\n")
  let args := ", ".intercalate (ps.map fun p => s!"c{typeVar p} {codecT}[{typeVar p}]")
  let doc := if ctx.api then s!"// {fn} is the API JSON codec of {name} (Lean `{d.name}`, docs/proposals/api-json.md).\n"
    else s!"// {fn} is the JSON codec of {name} (Lean `{d.name}`, docs/design.md §3.5).\n"
  return doc ++
    s!"func {fn}{typeParams ps}({args}) {codecT}[{selfTy}] \{\n" ++
    s!"\treturn {codecT}[{selfTy}]\{\n" ++
    s!"\t\tEnc: func(v {selfTy}, out *[]byte) \{\n{lines 3 enc}\t\t},\n" ++
    s!"\t\tDec: func(j {jsonT}, path *{pathT}) {selfTy} \{\n{lines 3 dec}\t\t},\n" ++
    "\t}\n}\n"

/-! ## Workflow trace recorders (docs/workflows.md, proposals/recorders.md) -/

/-- The trace recorder of workflow `f` (its `Common.workflows` types `args`,
named in `recorders`): `WorkflowRecorder()`, a `rt.WorkflowRecorder` over the
workflow's `Start` and `Resume` (`Workflow()`'s), with the codecs of its input,
step and response. -/
def recorderDecl (f : FnDecl) (args : List Ty) : PM String := do
  let [i, s, r, p, a] := args | return ""
  let some name := (← read).recorders[f.name]? | return ""
  let recorderT := render (← rtE "WorkflowRecorder")
  let newRecorder ← rtName "NewWorkflowRecorder"
  let step : Ty := .named `Leanto.Step [s, r, a]
  let tys := ", ".intercalate [← ty i, ← ty s, ← ty p, ← ty step]
  let wf ← symbolOf f.name
  return s!"// {name} is a trace recorder of the workflow `{f.name}` (docs/workflows.md): its Start and\n" ++
    s!"// Resume, recording the trace `leanto replay` reads.\n" ++
    s!"func {name}() *{recorderT}[{tys}] \{\n" ++
    s!"\tw := {wf}()\n" ++
    s!"\treturn {newRecorder}({strLit f.name.toString}, w.Start, w.Resume, {← codecOf [] i}, {← codecOf [] step}, {← codecOf [] p})\n" ++
    "}\n"

/-! ## Arguments of exported functions

Go's types let a host pass values that are no Lean values: a string that is
not UTF-8, a rune that is no scalar value, a `nil` union, a `Nat53` above
its bound. An exported (`@[leanto]`) function checks its arguments, also
inside structures, lists, options, maps and the results of functions it is
passed, and panics with an `*rt.InvalidValueError` naming the argument.
It also copies the slices it is passed when its result may hold them (a
slice, a function or a type parameter in the result type), so a host that
later writes to its slice does not change the Lean value returned. Values
under a type parameter are not looked into. -/

/-- Does a value of type `t` hold something an exported function checks? -/
partial def needsCheck (types : Std.HashMap Name TypeDecl) (seen : List Name) : Ty → Bool
  | .string | .char | .bounded _ => true
  | .list t | .array t | .option t => needsCheck types seen t
  | .tmap _ _ => false
  | .except a b | .prod a b | .map a b => needsCheck types seen a || needsCheck types seen b
  | .fn _ r => needsCheck types seen r
  | .named n as => as.any (needsCheck types seen) || (!seen.contains n &&
      match types[n]? with
      | some (.union ..) => true
      | some (.struct _ _ fs) => fs.any fun f => needsCheck types (n :: seen) f.ty
      | _ => false)
  | _ => false

/-- Does a value of type `t` hold a function? -/
partial def hasFn (types : Std.HashMap Name TypeDecl) (seen : List Name) : Ty → Bool
  | .fn .. => true
  | .list t | .array t | .option t => hasFn types seen t
  | .except a b | .prod a b | .map a b | .tmap a b => hasFn types seen a || hasFn types seen b
  | .named n as => as.any (hasFn types seen) || (!seen.contains n &&
      match types[n]? with
      | some (.union _ _ cs) => cs.any fun c => c.fields.any fun f => hasFn types (n :: seen) f.ty
      | some (.struct _ _ fs) => fs.any fun f => hasFn types (n :: seen) f.ty
      | _ => false)
  | _ => false

/-- Does argument type `t` need code on entry (a check)? -/
def enterWork (types : Std.HashMap Name TypeDecl) (t : Ty) : Bool :=
  needsCheck types [] t

/-- The type variables in `t`, in order. -/
partial def tyVars : Ty → List String
  | .var n => [n]
  | .list t | .array t | .option t => tyVars t
  | .except a b | .prod a b | .map a b | .tmap a b => tyVars a ++ tyVars b
  | .fn as r => as.flatMap tyVars ++ tyVars r
  | .named _ as => as.flatMap tyVars
  | _ => []

mutual
/-- The checked value of `x : t` (evaluated once), or `none` when it needs
nothing; `arg` is the Go string literal naming the argument. -/
partial def enterE (t : Ty) (x : String) (arg : String) : PM (Option String) := do
  return (← checkFn t).map fun f => s!"{f}({x}, {arg})"

/-- The function (`func(T, string) T`, the string naming the argument)
checking a value of type `t`, or `none` when it needs nothing: the
runtime's for a scalar, else a helper of the package. -/
partial def checkFn (t : Ty) : PM (Option String) := do
  let types := (← read).types
  if !enterWork types t then return none
  match t with
  | .string => return some (← rtName "CheckString")
  | .char => return some (← rtName "CheckChar")
  | .bounded false => return some (← rtName "CheckN53")
  | .bounded true => return some (← rtName "CheckI53")
  | _ =>
    let h ← enterHelper t
    let vars := (tyVars t).eraseDups
    return some (if vars.isEmpty then h else s!"{h}[{", ".intercalate (vars.map typeVar)}]")

/-- The package's function checking a value of type `t` (made on first
use). -/
partial def enterHelper (t : Ty) : PM String := do
  let ctx ← read
  let tyS ← ty t
  let key := tyS
  if let some h := (← get).enterNames[key]? then return h
  let what := match t with
    | .named n _ => exportName ((ctx.symbols[n]?.map (·.ident)).getD "Value")
    | .list _ | .array _ => "Slice"
    | .option _ => "Option"
    | .except .. => "Except"
    | .prod .. => "Pair"
    | .map .. => "Map"
    | .tmap .. => "TreeMap"
    | .fn .. => "Fn"
    | _ => "Value"
  let base := "enter" ++ what
  let pkg := unexportedNames ctx.symbols ctx.ctors ctx.module ++ ctx.impls.toList.map (·.2)
  let used := (← get).enterNames.toList.map (·.2)
  let mut h := base
  let mut k := 2
  while pkg.contains h || used.contains h do
    h := s!"{base}{k}"
    k := k + 1
  modify fun st => { st with enterNames := st.enterNames.insert key h }
  -- the function checking a component, or nil when it needs nothing
  let fn (t : Ty) : PM String := do return (← checkFn t).getD "nil"
  let vars := (tyVars t).eraseDups
  let sig := s!"func {h}{typeParams vars}(x {tyS}, arg string) {tyS}"
  let body ← match t with
    | .list e | .array e =>
      let rebuild := hasFn ctx.types [] e
      pure s!"\treturn {← rtName "EnterSlice"}(x, {if rebuild then "true" else "false"}, arg, {← fn e})\n"
    | .option e => pure s!"\treturn {← rtName "EnterOption"}(x, arg, {← fn e})\n"
    | .except a b => pure s!"\treturn {← rtName "EnterExcept"}(x, arg, {← fn a}, {← fn b})\n"
    | .map kt vt =>
      let rebuild := hasFn ctx.types [] vt
      pure s!"\treturn {← rtName "EnterMap"}(x, {if rebuild then "true" else "false"}, arg, {← fn kt}, {← fn vt})\n"
    | .tmap _ _ => pure "\treturn x\n"
    | .prod a b => pure s!"\treturn {← rtName "EnterPair"}(x, arg, {← fn a}, {← fn b})\n"
    | .fn as r => do
      -- a host function: its results are checked where generated code
      -- calls it
      let ps := as.zipIdx.map fun (_, i) => s!"a{i}"
      let call := s!"x({", ".intercalate ps})"
      let body := (← enterE r call "arg").getD call
      let psT ← (as.zip ps).mapM fun (a, p) => return s!"{p} {← ty a}"
      pure s!"\treturn func({", ".intercalate psT}) {← ty r} \{\n\t\treturn {body}\n\t}\n"
    | .named n as => namedBody n as
    | _ => pure "\treturn x\n"
  let doc := s!"// {h} checks a {tyS} passed to an exported function.\n"
  modify fun st => { st with enterCode := st.enterCode.push (doc ++ sig ++ " {\n" ++ body ++ "}\n") }
  return h

/-- The body of `enterHelper` for a structure or union `n as`. -/
partial def namedBody (n : Name) (as : List Ty) : PM String := do
  let ctx ← read
  match ctx.types[n]? with
    | some (.struct _ ps fs) => do
      let sub := Std.HashMap.ofList (ps.zip as)
      let lines ← fs.filterMapM fun f => do
        let fx := s!"x.{exportName f.name}"
        return (← enterE (subst sub f.ty) fx "arg").map fun e => s!"\t{fx} = {e}\n"
      pure (String.join lines ++ "\treturn x\n")
    | some (.union _ ps cs) => do
      let sub := Std.HashMap.ofList (ps.zip as)
      let tyArgs ← if as.isEmpty then pure "" else do pure s!"[{", ".intercalate (← as.mapM ty)}]"
      let mut work : List String := []
      let mut plain : List String := []
      for c in cs do
        let cn := (← ctorOf n c.name) ++ tyArgs
        let lines ← c.fields.filterMapM fun f => do
          let fx := s!"v.{exportName f.name}"
          return (← enterE (subst sub f.ty) fx "arg").map fun e => s!"\t\t{fx} = {e}\n"
        -- the checked value is `x` itself unless a field changes (a wrapped
        -- function): returning `v` would box a new interface value
        let changes := c.fields.any fun f => hasFn ctx.types [] (subst sub f.ty)
        if lines.isEmpty then plain := plain ++ [cn]
        else if changes then work := work ++ [s!"\tcase {cn}:\n{String.join lines}\t\treturn v\n"]
        else
          let checks := lines.map fun l => (l.splitOn " = ").getLast!
          work := work ++ [s!"\tcase {cn}:\n{String.join (checks.map ("\t\t" ++ ·))}\t\treturn x\n"]
      let invalid := s!"panic({← rtName "InvalidArg"}({strLit n.toString}, x, arg))\n"
      if work.isEmpty then
        pure s!"\tif x == nil \{\n\t\t{invalid}\t}\n\treturn x\n"
      else
        let plainArm := if plain.isEmpty then "" else s!"\tcase {", ".intercalate plain}:\n\t\treturn x\n"
        pure (s!"\tswitch v := x.(type) \{\n{String.join work}{plainArm}\t}\n\t" ++ invalid)
    | _ => pure "\treturn x\n"
end

/-! ## Declarations -/

/-- Types and Go names of every local of a function (names are unique
within a function in the IR). -/
partial def collectLocals (types : Std.HashMap Name TypeDecl) (b : List Stmt)
    (acc : Std.HashMap String Ty) : Std.HashMap String Ty :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ n t e | .var_ n t e => collectExpr e (acc.insert n t)
    | .declare n t => acc.insert n t
    | .assign ts => ts.foldl (fun a (_, e) => collectExpr e a) acc
    | .return_ e => collectExpr e acc
    | .if_ c t e => collectLocals types e (collectLocals types t (collectExpr c acc))
    | .loop b => collectLocals types b acc
    | .match_ sc ty arms d =>
      let acc := arms.foldl (init := collectExpr sc acc) fun acc arm => match arm with
        | .mk c bs b => collectLocals types b (bs.foldl (fun a (f, l) => a.insert l (ctorFieldTy types ty c f)) acc)
      match d with | some b => collectLocals types b acc | none => acc
    | _ => acc
where
  collectExpr (e : IR.Expr) (acc : Std.HashMap String Ty) : Std.HashMap String Ty :=
    match e with
    | .lambda ps _ b => collectLocals types b (ps.foldl (fun a (n, t) => a.insert n t) acc)
    | .call _ as | .prim _ as => as.foldl (fun a e => collectExpr e a) acc
    | .apply f as => as.foldl (fun a e => collectExpr e a) (collectExpr f acc)
    | .field e _ => collectExpr e acc
    | .construct _ _ fs => fs.foldl (fun a (_, e) => collectExpr e a) acc
    | _ => acc

/-- Go names for the locals, unique within the function. -/
def localNames (params : List String) (locals : Std.HashMap String Ty) (avoid : List String) :
    Std.HashMap String String := Id.run do
  let order := params ++ (locals.toList.map (·.1) |>.toArray.qsort (· < ·) |>.toList)
  let mut out : Std.HashMap String String := {}
  let mut used : Std.HashSet String := {}
  for n in order do
    if out.contains n then continue
    let base := localBase n avoid
    let mut s := base
    let mut k := 2
    while used.contains s do
      s := s!"{base}{k}"
      k := k + 1
    used := used.insert s
    out := out.insert n s
  return out

def docLine (goName : String) (lean : Name) (src : Option SourceLoc) : String :=
  let loc := match src with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  s!"// {goName} is Lean's `{lean}`{loc}.\n"

/-- The doc comment of a function: for a consuming entry point
(Leanto/Own.lean, `consumeWrapper`: its body returns `consume_ret`), what
it consumes, from its doc (`Lean: `step`, consuming `s`: …`). -/
def fnDocLine0 (goName : String) (f : FnDecl) : String := Id.run do
  let some d := f.doc | return docLine goName f.name f.source
  let some (.return_ (.prim .consume_ret _)) := f.body.getLast? | return docLine goName f.name f.source
  let some rest := d.dropPrefix? "Lean: `" | return docLine goName f.name f.source
  let (lean, more) := match rest.toString.splitOn "`" with
    | l :: ms => (l, "`".intercalate ms)
    | [] => ("", "")
  let loc := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let more := ((more.replace "an array" "a slice").replace "arrays" "slices").replace "\n" " "
  -- `, consuming `s`: …` → `// StepConsume is Lean's `step` (…), consuming …`
  let text := s!"{goName} is Lean's `{lean}`{loc}{more}."
  -- wrapped like gofmt leaves a comment: at about 76 columns
  let mut lines : Array String := #[]
  let mut cur := ""
  for w in text.splitOn " " do
    if cur.isEmpty then cur := w
    else if cur.length + 1 + w.length > 76 then
      lines := lines.push cur
      cur := w
    else cur := cur ++ " " ++ w
  if !cur.isEmpty then lines := lines.push cur
  return String.join (lines.toList.map fun l => s!"// {l}\n")

/-- `fnDocLine0`, and the contract block (`gen --proofs`) in the form gofmt
leaves a doc comment: a paragraph, then an indented (tab) block after a
blank `//` line. -/
def fnDocLine (goName : String) (f : FnDecl) : String :=
  -- the translation label (`gen --validate`): a paragraph of its own
  let label := String.join ((Common.validationLines f).map fun l => s!"//\n// {l}\n")
  match Common.contractLines f with
  | [] => fnDocLine0 goName f ++ label
  | head :: rest =>
    fnDocLine0 goName f ++ label ++ s!"//\n// {head}\n//\n" ++ String.join (rest.map fun l => s!"//\t{l.trimAscii}\n")

/-- `name  type  tag` lines of a struct (the tag `""` for none), aligned
like gofmt does. -/
def structBody (fields : List (String × String × String)) : String :=
  if fields.isEmpty then "struct{}" else
  let pad (s : String) (w : Nat) := s ++ String.ofList (List.replicate (w - s.length + 1) ' ')
  let w := fields.foldl (fun m (n, _) => max m n.length) 0
  let tw := fields.foldl (fun m (_, t, _) => max m t.length) 0
  let lines := fields.map fun (n, t, tag) =>
    if tag.isEmpty then s!"\t{pad n w}{t}\n" else s!"\t{pad n w}{pad t tw}{tag}\n"
  s!"struct \{\n{String.join lines}}"

/-- The struct tag `json:"key"` of a field whose codec key is `key`, or `""`
when encoding/json could not spell it (a key it ignores, or a quote). -/
def jsonTag (key : String) : String :=
  let ok (c : Char) := c.isAlphanum || "!#$%&()*+-./:;<=>?@[]^_{|}~ ".contains c
  if key.isEmpty || !key.all ok then "" else s!"`json:\"{key}\"`"

/-- The Go names a type's methods for encoding/json would clash with. -/
def jsonMethodNames : List String := ["MarshalJSON", "UnmarshalJSON"]

/-- Does codable type `d` get `MarshalJSON`/`UnmarshalJSON` methods? Not when
a field's Go name is one of theirs (Go rejects a field and a method of the
same name; `assignAll` warns). -/
def jsonMethodClash (d : TypeDecl) : Option Field :=
  let fs : List Field := match d with
    | .struct _ _ fs => fs
    | .union _ _ cs => cs.flatMap (·.fields)
    | .enum .. => []
  fs.find? fun f => jsonMethodNames.contains (exportName f.name)

def hasJsonMethods (d : TypeDecl) : Bool := (jsonMethodClash d).isNone

/-- A type's declaration, without its codec. -/
def typeShape (d : TypeDecl) : PM String := do
  let ctx ← read
  let name := ((ctx.symbols[d.name]?).map (·.ident)).getD "X"
  -- codable types' fields carry their codec key as a json tag
  let tagged := ctx.codecNames.contains d.name
  let fields (fs : List Field) : PM (List (String × String × String)) :=
    fs.mapM fun f => return (exportName f.name, ← ty f.ty, if tagged then jsonTag f.jsonKey else "")
  match d with
  | .struct n ps fs =>
    return docLine name n none ++ s!"type {name}{typeParams ps} {structBody (← fields fs)}\n"
  | .enum n cs ts =>
    let consts ← cs.mapM fun c => ctorOf n c
    let w := consts.foldl (fun m c => max m c.length) 0
    -- a struct with an unexported tag: code outside the package cannot make
    -- a value that is no constructor (`Color("purple")` does not compile),
    -- and the zero value is the first constructor
    let lines := (consts.zipIdx).map fun (k, i) =>
      s!"\t{k}{String.ofList (List.replicate (w - k.length + 1) ' ')}= {name}\{{i}}\n"
    let tagTy := if cs.length ≤ 256 then "uint8" else if cs.length ≤ 65536 then "uint16" else "uint32"
    let doc := docLine name n none ++
      s!"// Its values are the variables below; the zero value is {consts.headD name}.\n"
    let vars := if cs.isEmpty then "" else s!"\nvar (\n{String.join lines})\n"
    let str := if cs.isEmpty then "" else
      s!"\n// String is the constructor's Lean name (its JSON string).\nfunc (v {name}) String() string \{\n" ++
      s!"\treturn [...]string\{{", ".intercalate (cs.map (strLit ∘ enumTag cs ts))}}[v.tag]\n}\n"
    return doc ++ s!"type {name} struct\{ tag {tagTy} }\n" ++ vars ++ str
  | .union n ps cs =>
    let marker := "is" ++ name
    let tps := if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map typeVar)}]"
    -- The marker takes the type parameters: Go infers a type argument
    -- through an interface only from its method set, so `f(t)` with
    -- `t : Tree[A]` would otherwise fail ("cannot infer A").
    let mps := ", ".intercalate (ps.map typeVar)
    let mut out := docLine name n none ++
      s!"// It is one of the structs below, which implement it.\ntype {name}{typeParams ps} interface \{\n\t{marker}({mps})\n}\n"
    for c in cs do
      let cn ← ctorOf n c.name
      out := out ++ s!"\n// {cn} is `{n}.{c.name}`.\ntype {cn}{typeParams ps} {structBody (← fields c.fields)}\n"
      out := out ++ s!"\nfunc ({cn}{tps}) {marker}({mps}) \{}\n"
    return out

/-- `MarshalJSON` and `UnmarshalJSON` of codable type `d`, so encoding/json
writes and reads exactly what its codec does. A union's are on its
constructor structs (Go puts no methods on an interface): they write the
whole union value, "tag" included, and read only that constructor. A generic
type's refuse with an error naming its codec: encoding/json cannot pass
them the codecs of the type arguments. -/
def jsonMethods (d : TypeDecl) : PM String := do
  let ctx ← read
  let some sym := ctx.symbols[d.name]? | return ""
  let some fn := ctx.codecNames[d.name]? | return ""
  if !hasJsonMethods d then return ""
  let name := sym.ident
  let ps := Common.params d
  let tps := if ps.isEmpty then "" else s!"[{", ".intercalate (ps.map typeVar)}]"
  let refuse ← rtName "NoEncodingJSON"
  let marshal ← rtName "MarshalJSON"
  let unmarshal ← rtName "UnmarshalJSON"
  -- gofmt keeps a one-line body only when short: always write it on its own line
  let fn1 (recv sig body : String) : String := s!"func ({recv}) {sig} \{\n\t{body}\n}\n"
  -- the methods of Go type `t`: receiver `r`, `*` receiver `p`
  let methods (r p marshalBody unmarshalBody : String) : String :=
    s!"\n// MarshalJSON is the JSON {fn} writes, for encoding/json.\n" ++
    fn1 r "MarshalJSON() ([]byte, error)" marshalBody ++
    s!"\n// UnmarshalJSON reads JSON as {fn} does, for encoding/json.\n" ++
    fn1 p "UnmarshalJSON(b []byte) error" unmarshalBody
  let generic (t : String) : String :=
    let err := s!"{refuse}({strLit name}, {strLit fn})"
    s!"\n// MarshalJSON refuses: encoding/json cannot pass {fn} the codecs of\n// the type arguments. Use {fn}(…).\n" ++
    fn1 s!"{t}{tps}" "MarshalJSON() ([]byte, error)" s!"return nil, {err}" ++
    s!"\n// UnmarshalJSON refuses: use {fn}(…).\n" ++
    fn1 s!"*{t}{tps}" "UnmarshalJSON([]byte) error" s!"return {err}"
  match d with
  | .union n _ cs =>
    let arms ← cs.mapM fun c => do
      let cn ← ctorOf n c.name
      if !ps.isEmpty then return generic cn
      return methods s!"c {cn}" s!"c *{cn}" s!"return {marshal}({fn}(), {name}(c))"
        s!"return {← rtName "UnmarshalCtorJSON"}({fn}(), b, c, {strLit (Common.declIdent sym.module d.name)}, {strLit c.jsonTag})"
    return String.join arms
  | _ =>
    if !ps.isEmpty then return generic name
    return methods s!"v {name}" s!"v *{name}" s!"return {marshal}({fn}(), v)"
      s!"return {unmarshal}({fn}(), b, v)"

def typeDecl (d : TypeDecl) : PM String := do
  if (← read).codecNames.contains d.name then
    -- the API JSON codec (`--json api`) after the canonical one and its methods
    let api ← if (← read).apiCodecNames.contains d.name then do
        let c ← withReader (fun c => { c with api := true }) (codecDecl d)
        pure ("\n" ++ c)
      else pure ""
    return (← typeShape d) ++ "\n" ++ (← codecDecl d) ++ (← jsonMethods d) ++ api
  typeShape d

def fnDecl (f : FnDecl) (aliasNames : List String) : PM String := do
  let ctx ← read
  let locals := collectLocals ctx.types f.body (Std.HashMap.ofList f.params)
  let names := localNames (f.params.map (·.1)) locals
    (aliasNames ++ unexportedNames ctx.symbols ctx.ctors ctx.module ++ ctx.impls.toList.map (·.2))
  modify fun st => { st with freshUsed := [] }
  let deep := ctx.deep.contains f.name
  -- the depth parameter of a deep function: a name no local has
  let depthVar := Id.run do
    let taken := names.toList.map (·.2) ++ aliasNames ++ unexportedNames ctx.symbols ctx.ctors ctx.module
    let mut d := "depth"
    let mut k := 2
    while taken.contains d do
      d := s!"depth{k}"
      k := k + 1
    return d
  withReader (fun c => { c with locals, names, ret := f.ret, depthVar := if deep then some depthVar else none }) do
    let name ← symbolOf f.name
    let impl := ctx.impls[f.name]?
    let ps ← f.params.mapM fun (n, t) => return s!"{← lname n} {← ty t}"
    let pnames ← f.params.mapM fun (n, _) => lname n
    let retTy ← ty f.ret
    let tps := typeParams f.typeParams
    let inst := if f.typeParams.isEmpty then "" else s!"[{", ".intercalate (f.typeParams.map typeVar)}]"
    let implName := impl.getD name
    -- a deep function continues on a new goroutine every rt.StackChunk
    -- calls, and panics with an *rt.DepthError past rt.MaxDepth
    let prologue ← if !deep then pure "" else do
      let chunk ← rtName "StackChunk"
      let args := ", ".intercalate (pnames ++ [s!"{depthVar}+1"])
      pure (s!"\tif {depthVar}%{chunk} == {chunk}-1 \{\n" ++
        s!"\t\treturn {← rtName "Deeper"}({depthVar}, func() {retTy} \{\n\t\t\treturn {implName}{inst}({args})\n\t\t})\n\t}\n")
    let body ← block f.body 1
    let ps' := ps ++ (if deep then [s!"{depthVar} int"] else [])
    let implDecl := s!"func {implName}{tps}({", ".intercalate ps'}) {retTy} \{\n{prologue}{body}}\n"
    match impl with
    | none => return fnDocLine name f ++ implDecl
    | some i =>
      -- the exported wrapper: check the arguments, then run the
      -- implementation
      let checks ← (f.params.zip pnames).filterMapM fun ((_, t), p) => do
        return (← enterE t p (strLit p)).map fun e => s!"\t{p} = {e}\n"
      let call := s!"{i}{inst}({", ".intercalate (pnames ++ (if deep then ["0"] else []))})"
      return fnDocLine name f ++
        s!"func {name}{tps}({", ".intercalate ps}) {retTy} \{\n{String.join checks}\treturn {call}\n}\n\n" ++
        s!"// {i} is {name} without the argument checks.\n" ++ implDecl

/-- Print one module (one Go file). -/
def printModule (m : Module) (ctx : Ctx) : String := Id.run do
  let body (aliasNames : List String) : PM String := do
    let ts ← m.types.mapM typeDecl
    let fs ← m.fns.mapM (fnDecl · aliasNames)
    let rs ← (Common.workflows m (ctx.codecNames.contains ·)).mapM fun (f, args) => recorderDecl f args
    return "\n".intercalate (ts ++ fs ++ rs)
  -- first pass: which packages the file imports, to choose their aliases
  let (_, st) := ((body []).run ctx).run {}
  let mods := st.imports.toArray.qsort (fun a b => a.lt b) |>.toList
  let mut aliases : Std.HashMap Name String := {}
  -- an alias is none of the file's own package-level names (a helper
  -- `util` next to an import of package `util`)
  let mut taken : List String := ["rt", "slices"] ++ unexportedNames ctx.symbols ctx.ctors m.name ++
    (ctx.impls.toList.filterMap fun (n, i) => if (ctx.symbols[n]?.map (·.module)) == some m.name then some i else none)
  -- nor the locals of the JSON codecs (`codecDecl`)
  let codecLocals := ["v", "out", "j", "path", "o", "c"]
  for mod in mods do
    let comps := mod.components.map (pathComp ·.toString)
    let mut k := 1
    let mut a := pkgName mod
    while (taken.contains a || codecLocals.contains a) && k < comps.length do
      k := k + 1
      a := String.join (comps.drop (comps.length - k))
    while taken.contains a || codecLocals.contains a do a := a ++ "_"
    taken := a :: taken
    aliases := aliases.insert mod a
  let (text, st) := ((body taken).run { ctx with aliases }).run {}
  let text := if st.enterCode.isEmpty then text else text ++ "\n" ++ "\n".intercalate st.enterCode.toList
  let std := if st.usesSlices then ["\t\"slices\"\n"] else []
  let pkgRt := ctx.runtime == .package
  let rtGroup := if st.usesRt && pkgRt then [s!"\t{strLit (Host.goRuntimeModule ++ "/rt")}\n"] else []
  let own := (if st.usesRt && !pkgRt then [("rt", s!"{ctx.modPath}/rt")] else []) ++
    mods.map fun mod => (aliases.getD mod (pkgName mod), s!"{ctx.modPath}/{pkgDir mod}")
  let own := own.toArray.qsort (fun a b => a.2 < b.2) |>.toList |>.map fun (a, path) =>
    let base := (path.splitOn "/").getLast!
    if a == base then s!"\t{strLit path}\n" else s!"\t{a} {strLit path}\n"
  let groups := [String.join std, String.join rtGroup, String.join own].filter (!·.isEmpty)
  let imports := if groups.isEmpty then "" else s!"import (\n{"\n".intercalate groups})\n\n"
  -- the installed runtime must be leanto's own version: only that version
  -- defines this constant
  let imports := if st.usesRt && pkgRt then
      imports ++ "// The leanto runtime this code was generated for: another version fails to compile here.\n" ++
        s!"var _ = rt.Version_{Runtime.versionIdent}\n\n"
    else imports
  let src := if m.name == leanFns then "the functions of Lean" else m.name.toString
  let header := s!"// Code generated by leanto from {src}. DO NOT EDIT.\n\n" ++
    s!"// Package {pkgName m.name} is generated from {if m.name == leanFns then "the functions of the Lean module Lean" else s!"the Lean module {m.name}"}.\npackage {pkgName m.name}\n\n"
  return header ++ imports ++ text

/-- The Go identifier of declaration `n` of module `m` (before
disambiguation): subscript digits are digits (`P₁` → `P1`), as elsewhere
they would all be `_` and collide. -/
def declGoIdent (m n : Name) : String :=
  let sub (c : Char) : Char :=
    if c.toNat ≥ 0x2080 && c.toNat ≤ 0x2089 then Char.ofNat (c.toNat - 0x2080 + '0'.toNat) else c
  let n' := n.components.foldl (init := Name.anonymous) fun acc c => match c with
    | .str _ s => .str acc (s.map sub)
    | .num _ k => .num acc k
    | .anonymous => acc
  exportName (Common.declIdent m n')

/-- Unique package-level names for one module's declarations, and a
warning for each name host code sees (types, constructors, `@[leanto]`
functions, codecs) that is not its plain Go name, naming the Lean
declarations. Every choice is deterministic (it does not depend on the
order of declarations): an exported function named like a type is
`<Name>Fn` (`audit` next to `Audit`: `AuditFn`), a constructor that
collides `<Type>_<Ctor>` (`Shape_Circle`, next to a type `ShapeCircle`);
two types or two exported functions that collide (`fooBar`, `foo_bar`)
are numbered in the order of their Lean names (`FooBar`, `FooBar2`).
A collision none of these resolve is an error. Declarations host code does
not call (unexported, or helpers only other generated packages use) are
numbered. -/
def assignNames (m : Module) (symbols : Std.HashMap Name Symbol) (ctors : Std.HashMap (Name × String) String) :
    Std.HashMap Name Symbol × Std.HashMap (Name × String) String × List String × List String := Id.run do
  -- Go name → the Lean declaration holding it (for messages)
  let mut used : Std.HashMap String String := {}
  let mut symbols := symbols
  let mut ctors := ctors
  let mut errs : List String := []
  let mut warns : List String := []
  let uniq (used : Std.HashMap String String) (s : String) : String := Id.run do
    let mut r := s
    let mut k := 2
    while used.contains r do
      r := s!"{s}{k}"
      k := k + 1
    return r
  let pkg := pkgDir m.name
  let clash (what : String) (s : String) (other : String) : String :=
    s!"error: Go: {what} and {other} would both be `{s}` in package {pkg}; rename one"
  -- a declaration host code does not see, used only in this package, is
  -- unexported
  let vis (n : Name) (s : String) : String := if m.isLocal n then unexport s else s
  let byName {α} (f : α → Name) (xs : List α) : List α :=
    (xs.toArray.qsort fun a b => (f a).toString < (f b).toString).toList
  let renamed (what s plain o : String) : String :=
    s!"warning: Go: {what} is `{s}` in package {pkg}: `{plain}` is {o}"
  for t in byName TypeDecl.name m.types do
    let plain := vis t.name (declGoIdent m.name t.name)
    let mut s := plain
    let what := s!"type `{t.name}`"
    if let some o := used[s]? then
      s := uniq used s
      if !m.isLocal t.name then warns := warns ++ [renamed what s plain o]
    used := used.insert s what
    symbols := symbols.insert t.name { module := m.name, ident := s }
  -- exported (`@[leanto]`) functions keep their names first, then the
  -- constructors, then everything else
  let fnName (f : FnDecl) := vis f.name (declGoIdent m.name f.name)
  for f in byName FnDecl.name (m.fns.filter (·.exported)) do
    let plain := fnName f
    let mut s := plain
    let what := s!"function `{f.name}`"
    if let some o := used[s]? then
      if o.startsWith "type" && !used.contains (plain ++ "Fn") then s := plain ++ "Fn"
      else s := uniq used s
      warns := warns ++ [renamed what s plain o]
    used := used.insert s what
    symbols := symbols.insert f.name { module := m.name, ident := s }
  for t in m.types do
    let tn := (symbols[t.name]?.map (·.ident)).getD ""
    let cs := match t with
      | .enum _ cs _ => cs
      | .union _ _ cs => cs.map (fun (c : Ctor) => c.name)
      | _ => []
    for c in cs do
      let what := s!"constructor `{t.name}.{c}`"
      let mut s := tn ++ exportName c
      if let some o := used[s]? then
        let alt := s!"{tn}_{exportName c}"
        if used.contains alt then
          errs := errs ++ [clash what s o]
          s := uniq used s
        else
          warns := warns ++ [renamed what alt s o]
          s := alt
      used := used.insert s what
      ctors := ctors.insert (t.name, c) s
  for f in m.fns.filter (!·.exported) do
    let s := uniq used (fnName f)
    used := used.insert s s!"function `{f.name}`"
    symbols := symbols.insert f.name { module := m.name, ident := s }
  return (symbols, ctors, errs, warns)

/-- Split Lean's library module: its functions go to their own internal
package (`leanFns`); its types, which those functions use, are then shared
with it. -/
def splitLean (mods : Array Module) : Array Module :=
  mods.flatMap fun m =>
    if m.name != `Lean || m.fns.isEmpty then #[m] else
    let tys := m.types.map (·.name)
    let shared := m.shared.map fun (n, us) => if tys.contains n then (n, us ++ [leanFns]) else (n, us)
    let shared := shared ++ (tys.filter fun n => !m.shared.any (·.1 == n)).map (·, [leanFns])
    let fnMod := { m with name := leanFns, types := [] }
    if m.types.isEmpty then #[fnMod] else #[{ m with fns := [], shared }, fnMod]

/-- The names of every declaration and codec: symbols, constructors,
codecs, and the errors and warnings of `assignNames` (and of codecs: a
codec whose name is taken is `<Type>_Codec`). -/
def assignAll (mods : Array Module) (codecs : Bool) (api : Bool := false) :
    Std.HashMap Name Symbol × Std.HashMap (Name × String) String × Std.HashMap Name String ×
      Std.HashMap Name String × List String × List String := Id.run do
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut ctors : Std.HashMap (Name × String) String := {}
  let mut errs : List String := []
  let mut warns : List String := []
  for m in mods do
    let (s, c, e, w) := assignNames m symbols ctors
    symbols := s
    ctors := c
    errs := errs ++ e
    warns := warns ++ w
  -- JSON codecs for every type with no function inside (as in TypeScript)
  let all := mods.toList.flatMap (·.types)
  let mut codable : Std.HashSet Name := if codecs then Std.HashSet.ofList (IR.codecCandidates mods) else {}
  let mut changed := codecs
  while changed do
    changed := false
    for d in all do
      if codable.contains d.name && !(Common.fieldTys d).all (Common.codable codable.contains) then
        codable := codable.erase d.name
        changed := true
  -- `<Type>Codec`, unless the package has that name already
  let mut codecNames : Std.HashMap Name String := {}
  let mut apiNames : Std.HashMap Name String := {}
  for m in mods do
    let mut used : Std.HashMap String String := {}
    for (n, s) in symbols.toList do
      if s.module == m.name then used := used.insert s.ident s!"`{n}`"
    for t in m.types do
      for (k, c) in ctors.toList do
        if k.1 == t.name then used := used.insert c s!"constructor `{t.name}.{k.2}`"
    for t in m.types do
      if codable.contains t.name then
        let tn := ((symbols[t.name]?).map (·.ident)).getD "X"
        let base := tn ++ "Codec"
        let mut c := base
        if let some o := used[base]? then
          c := tn ++ "_Codec"
          if used.contains c then
            errs := errs ++ [s!"error: Go: the JSON codec of `{t.name}` and {o} would both be `{base}` in package {pkgDir m.name}; rename one"]
            let mut k := 2
            while used.contains c do
              c := s!"{base}{k}"
              k := k + 1
          else
            warns := warns ++ [s!"warning: Go: the JSON codec of `{t.name}` is `{c}` in package {pkgDir m.name}: `{base}` is {o}"]
        used := used.insert c s!"the JSON codec of `{t.name}`"
        codecNames := codecNames.insert t.name c
        if let some f := jsonMethodClash t then
          let g := exportName f.name
          warns := warns ++ [s!"warning: Go: `{t.name}` has a field `{f.name}` (Go `{g}`), so its Go type has no MarshalJSON/UnmarshalJSON methods and encoding/json does not write its codec's JSON; use `{c}()` or rename the field"]
    -- the API JSON codecs (`--json api`): `<Type>ApiCodec`, a `_` added while taken
    if api then
      for t in m.types do
        if codable.contains t.name then
          let tn := ((symbols[t.name]?).map (·.ident)).getD "X"
          let base := tn ++ "ApiCodec"
          let mut c := base
          if let some o := used[base]? then
            c := tn ++ "_ApiCodec"
            if used.contains c then
              errs := errs ++ [s!"error: Go: the API JSON codec of `{t.name}` and {o} would both be `{base}` in package {pkgDir m.name}; rename one"]
            else
              warns := warns ++ [s!"warning: Go: the API JSON codec of `{t.name}` is `{c}` in package {pkgDir m.name}: `{base}` is {o}"]
          used := used.insert c s!"the API JSON codec of `{t.name}`"
          apiNames := apiNames.insert t.name c
  return (symbols, ctors, codecNames, apiNames, errs, warns)

/-- Errors and warnings about Go names (`assignNames`), for `leanto gen`
to print before generating; it stops on an error. -/
def nameDiagnostics (mods : Array Module) (codecs : Bool := true) (api : Bool := false) :
    List String × List String :=
  let (_, _, _, _, errs, warns) := assignAll (splitLean mods) codecs api
  (errs, warns)

mutual
/-- The functions `e` calls (lambdas included). -/
partial def callsOfExpr (acc : Array Name) : IR.Expr → Array Name
  | .call f as => as.foldl callsOfExpr (acc.push f)
  | .prim _ as => as.foldl callsOfExpr acc
  | .apply f as => as.foldl callsOfExpr (callsOfExpr acc f)
  | .field e _ => callsOfExpr acc e
  | .construct _ _ fs => fs.foldl (fun a (_, e) => callsOfExpr a e) acc
  | .lambda _ _ b => callsOfBlock acc b
  | _ => acc

partial def callsOfBlock (acc : Array Name) (b : List Stmt) : Array Name :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ e | .var_ _ _ e | .return_ e => callsOfExpr acc e
    | .assign ts => ts.foldl (fun a (_, e) => callsOfExpr a e) acc
    | .match_ sc _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => callsOfBlock a b) (callsOfExpr acc sc)
      match d with | some b => callsOfBlock acc b | none => acc
    | .if_ c t e => callsOfBlock (callsOfBlock (callsOfExpr acc c) t) e
    | .loop b => callsOfBlock acc b
    | _ => acc
end

/-- Is `target` reachable in `graph` from `work`? -/
partial def reachesFn (graph : Std.HashMap Name (List Name)) (seen : Std.HashSet Name) (work : List Name)
    (target : Name) : Bool :=
  match work with
  | [] => false
  | n :: rest =>
    if n == target then true
    else if seen.contains n then reachesFn graph seen rest target
    else reachesFn graph (seen.insert n) ((graph.getD n []) ++ rest) target

/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) (modPath : String := "leanto.gen") (codecs : Bool := true)
    (runtime : Runtime.RuntimeMode := .file) (api : Bool := false) : Array (String × String) := Id.run do
  let mods := splitLean mods
  let (symbols, ctors, codecNames, apiCodecNames, _, _) := assignAll mods codecs api
  let mut types : Std.HashMap Name TypeDecl := {}
  let mut fns : Std.HashMap Name FnDecl := {}
  for m in mods do
    for t in m.types do types := types.insert t.name t
    for f in m.fns do fns := fns.insert f.name f
  -- functions in a cycle of the call graph (lambdas included): what
  -- Unrecurse and Machine leave recursive runs on the goroutine's stack
  let callees (f : FnDecl) : List Name := (callsOfBlock #[] f.body).toList.eraseDups
  let graph : Std.HashMap Name (List Name) := fns.fold (fun g n f => g.insert n (callees f)) {}
  let mut deep : Std.HashSet Name := {}
  for (n, cs) in graph.toList do
    if reachesFn graph {} cs n then deep := deep.insert n
  -- exported functions that check their arguments or count the depth: a
  -- wrapper, and the implementation under an unexported name
  let mut impls : Std.HashMap Name String := {}
  let mut recorders : Std.HashMap Name String := {}
  for m in mods do
    let mut used : Std.HashSet String := {}
    for (_, sy) in symbols.toList do
      if sy.module == m.name then used := used.insert sy.ident
    for (k, c) in ctors.toList do
      if (symbols[k.1]?.map (·.module)) == some m.name then used := used.insert c
    for t in m.types do
      if let some c := codecNames[t.name]? then used := used.insert c
      if let some c := apiCodecNames[t.name]? then used := used.insert c
    for f in m.fns do
      if !f.exported then continue
      if !(deep.contains f.name || f.params.any fun (_, t) => enterWork types t) then continue
      let base := unexport ((symbols[f.name]?.map (·.ident)).getD "f")
      let mut i := base
      let mut k := 2
      while used.contains i || keywords.contains i || predeclared.contains i do
        i := s!"{base}{k}"
        k := k + 1
      used := used.insert i
      impls := impls.insert f.name i
    -- the trace recorder of each workflow (Common.workflows): `<Workflow>Recorder`, a `_` added while taken
    for (f, _) in Common.workflows m (codecNames.contains ·) do
      let mut i := ((symbols[f.name]?.map (·.ident)).getD "Workflow") ++ "Recorder"
      while used.contains i do i := i ++ "_"
      used := used.insert i
      recorders := recorders.insert f.name i
  let files := mods.map fun m =>
    let ctx : Ctx := { module := m.name, modPath, runtime, symbols, ctors, types, fns, codecNames, mod := m,
                       impls, deep, recorders, apiCodecNames }
    (s!"{pkgDir m.name}/{pkgName m.name}.go", printModule m ctx)
  if runtime == .package then
    -- the runtime module at leanto's version (its tag `runtime/go/v<version>`)
    return files ++ #[("go.mod", s!"module {modPath}\n\ngo {goVersion}\n\nrequire {Host.goRuntimeModule} {Runtime.tag}\n")]
  return files ++ #[("rt/rt.go", runtimeSource)] ++
    (if codecs then #[("rt/json.go", if api then jsonSource else jsonCanonical)] else #[]) ++
    #[("go.mod", s!"module {modPath}\n\ngo {goVersion}\n")]

end Leanto.Backend.Go
