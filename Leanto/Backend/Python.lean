import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Backend.Common

/-!
# Python backend

Prints Core IR as typed Python 3.12 over native values (docs/design.md §3.3),
mirroring the TypeScript and Ruby printers: structures are
`@dataclass(frozen=True, slots=True)` classes built with keywords, enum-like
inductives are `Literal["a", "b"]` aliases over strings, other inductives are
one dataclass per constructor plus a `type Shape = ShapeCircle | ShapeRect | ShapeEmpty`
alias, matched with `match`/`case ShapeCircle(r=r)` (every constructor class is `<Type><Ctor>`). `Option` is `T | None`,
`Except` is `rt.Ok`/`rt.Err`, `Prod` is a tuple, `List`/`Array` are
`tuple[T, ...]`, every integer type is `int`. Generics use PEP 695 syntax.
One package per output directory: a module per Lean module
(`examples/billing.py`, `init/data/list/basic.py`) with an `__init__.py` in
every directory, relative imports between them, and `leanto_rt.py` at the
root. Everything is annotated so that `pyright --strict` checks the output.

Python specifics the printer has to respect:
- A lambda is a single expression. A multi-statement lambda becomes a local
  `def` printed just before the statement that uses it (`let f := fun …`
  always does, PEP 8 E731); lambdas over one list element passed to
  `map`/`filter`/`any`/`all`/`find` become comprehensions.
- Closures capture variables, not values, and a `while` body is not a scope
  (as in Ruby). A function created in a loop that captures a local of the
  loop body is a `def` whose captured locals are bound as default arguments
  (`def _f(y: int, head: int = head) -> int`), fixed at creation.
- Assigning a name anywhere in a function makes it local everywhere in it,
  so a local must not reuse the name of anything the module defines or
  imports (`double` the function, `rt`, `replace`): such locals get a `_`.
  The same goes for builtins the generated code calls (`len`, `max`, `id`).
- Comparisons chain (`a < b == c`), `not` binds looser than `==`, bitwise
  operators bind tighter than comparisons: see `binOps`.
-/

namespace Leanto.Backend.Python

open Lean (Name)
open Leanto.IR

-- (compiled in here, which lake does not track: a change to the runtime file
-- needs a change to this file to rebuild the backend, as in Java.lean)
def runtimeSource : String := include_str "../../runtime/py/leanto_rt/__init__.py"

/-- The runtime without its API JSON helpers (the text before the marker
`# @api-json:`, runtime/py/leanto_rt/__init__.py): what every tree gets, so the
canonical output is unchanged. `--json api` writes `runtimeSource`. -/
def runtimeCanonical : String := (runtimeSource.splitOn "\n# @api-json:").headD runtimeSource

/-! ## Names -/

def keywords : List String := [
  "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
  "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in",
  "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with",
  "yield",
  -- soft keywords: legal names, but confusing ones
  "match", "case", "type", "_"]

/-- Builtins: generated code calls some of them, and a host reading the code
expects the rest to mean what they always mean. -/
def builtins : List String := [
  "abs", "all", "any", "ascii", "bin", "bool", "breakpoint", "bytearray", "bytes", "callable",
  "chr", "classmethod", "compile", "complex", "delattr", "dict", "dir", "divmod", "enumerate",
  "eval", "exec", "filter", "float", "format", "frozenset", "getattr", "globals", "hasattr", "hash",
  "help", "hex", "id", "input", "int", "isinstance", "issubclass", "iter", "len", "list", "locals",
  "map", "max", "memoryview", "min", "next", "object", "oct", "open", "ord", "pow", "print",
  "property", "range", "repr", "reversed", "round", "set", "setattr", "slice", "sorted",
  "staticmethod", "str", "sum", "super", "tuple", "vars", "zip", "Exception", "NotImplemented",
  "Ellipsis", "self", "cls"]

/-- Names every generated module may import at its top. -/
def moduleLevel : List String := [
  "rt", "functools", "dataclass", "replace", "Literal", "cast", "override", "Callable", "Mapping", "annotations"]

def escape (s : String) : String :=
  if keywords.contains s || builtins.contains s || moduleLevel.contains s then s ++ "_" else s

/-- A function or local: `unitCents` → `unit_cents` (as in Ruby). -/
def snakeId (n : String) : String :=
  let s := Common.snake (Common.sanitize n)
  escape (if s.isEmpty then "x" else if s.front.isDigit then "n" ++ s else s)

/-- Names a dataclass's annotations use: a field named
like one would shadow it in the class namespace, where
`typing.get_type_hints` (dataclass tools, pydantic) looks first, so
`str: str` would read as the field (audit/py F15). `unchecked` is the
generated constructor without checks. -/
def annotationNames : List String := ["int", "str", "bool", "tuple", "list", "object", "rt", "unchecked"]

/-- A dataclass field: keywords, and names its class's annotations use, get
a `_` (`str` → `str_`; its JSON key stays `str`). -/
def member (n : String) : String :=
  let s := Common.snake (Common.sanitize n)
  if keywords.contains s || annotationNames.contains s then s ++ "_" else s

def className (s : String) : String := escape (Common.constName s)

def typeVar (n : String) : String := escape n.capitalize

/-- A function's name before snake-casing: `Common.declIdent`'s, but readable
where that one spells out compiler internals (audit/py F15): a private
declaration is named by its user name (`_private.Init.Data.List.Impl.0.List.eraseTR.go`
→ `List_eraseTR_go`), a specialisation the compiler made inside Lean's own
library by the function alone (`List.toString._at_.Lean.Elab.Tactic.Omega.omegaImpl.spec_3`
→ `List_toString`, not `Elab_Tactic_Omega_omegaImpl_toString`), and
`spec_N` parts are dropped. Names that then collide are numbered
(`IR.declIdents`). -/
partial def fnIdent (mod n : Name) : String :=
  let noSpec (n : Name) : Name := n.components.foldl (init := .anonymous) fun acc c =>
    if c.toString.startsWith "spec_" && (c.toString.drop 5).all Char.isDigit then acc else acc ++ c
  let user (n : Name) : Name := (Lean.privateToUserName? n).getD n
  let cs := n.components
  match cs.findIdx? (· == `_at_) with
  | some i =>
    let site := user ((cs.drop (i + 1)).foldl (· ++ ·) .anonymous)
    let fn := user ((cs.take i).foldl (· ++ ·) .anonymous)
    if [`Lean, `Init, `Std, `Lake].contains site.getRoot then fnIdent mod fn
    else
      -- as `Common.declIdent`: after the site, then the function
      -- (`List.forIn'.loop._at_.M.Cluster.init.spec_1` → `Cluster_init_forInLoop`)
      let f := fn.components.drop 1 |>.map fun c => String.ofList (c.toString.toList.filter Char.isAlphanum)
      let f := match f with
        | [] => "spec"
        | c :: rest => c ++ String.join (rest.map String.capitalize)
      s!"{fnIdent mod (noSpec site)}_{f}"
  | none => Common.declIdent mod (noSpec (user n))

/-- The module path components of a Lean module (`Init.Data.List.Basic` →
`init`, `data`, `list`, `basic`). -/
def moduleParts (m : Name) : List String :=
  m.components.map fun c =>
    let s := Common.snake (Common.sanitize c.toString)
    if keywords.contains s || s == "leanto_rt" then s ++ "_" else s

/-! ## Printer state -/

inductive Kind where
  | type | ctor | fn
  deriving BEq

structure Symbol where
  module : Name
  ident : String
  kind : Kind

structure Ctx where
  module : Name
  ind : Nat := 0
  symbols : Std.HashMap Name Symbol
  types : Std.HashMap Name TypeDecl
  /-- How each symbol of another module is referenced here (second pass). -/
  refs : Std.HashMap Name String := {}
  /-- Names defined or imported at module level: locals must avoid them. -/
  globals : Std.HashSet String := {}
  /-- Locals bound inside the enclosing loops of the current function: a
  function value capturing one binds it as a default argument. -/
  loopBound : Std.HashSet String := {}
  /-- Codec expressions of the type parameters of the codec being printed. -/
  codecVars : List (String × String) := []
  /-- The module: the invariants its decoders check. -/
  mod : Module := default
  /-- Printing a function of a recursion cycle (`cyclic`): no calls back
  into Python from C (a generator in `tuple(...)`, `map`, `functools.reduce`),
  which C's own recursion limit stops near 1500 levels (audit/py F2). -/
  recursive : Bool := false
  /-- Functions in a cycle of the call graph (they recurse on the host stack). -/
  cyclic : Std.HashSet Name := {}
  /-- Functions whose calls may recurse (they reach a cycle): an exported one
  runs in `with rt.deep:`. -/
  deepFns : Std.HashSet Name := {}
  /-- Exported functions with a `<name>_unchecked` twin that generated code
  calls: the exported one checks its arguments first. -/
  split : Std.HashSet Name := {}
  /-- Checker expressions of the type parameters of the field checks being
  printed (`c_a`). -/
  checkVars : List (String × String) := []
  /-- The API JSON encoding (docs/proposals/api-json.md): the codecs written
  here are the `<t>_api_codec`s, with the API leaves and containers. -/
  api : Bool := false

structure St where
  /-- Symbols of other modules used. -/
  external : Std.HashSet Name := {}
  usesRt : Bool := false
  /-- Standard library names used (`functools`, `dataclass`, `Callable`, …). -/
  std : Std.HashSet String := {}
  /-- Types of the locals of the function being printed. -/
  locals : Std.HashMap String Ty := {}
  /-- Local `def`s waiting to be printed before the current statement. -/
  pending : Array String := #[]
  /-- Names taken in the function being printed (for fresh `def` names). -/
  taken : Std.HashSet String := {}
  /-- Module-level checkers of host values (`_ck1 = rt.ck_tuple(rt.ck_nat)`),
  printed after the types. -/
  checks : Array (String × String) := #[]
  /-- Module-level code printed with the checkers (generic types' field checks). -/
  checkDefs : Array String := #[]

abbrev PM := ReaderT Ctx (StateM St)

def useSymbol (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s =>
    if s.module != ctx.module then
      modify fun st => { st with external := st.external.insert n }
      return ctx.refs.getD n s.ident
    return s.ident
  | none => return snakeId (fnIdent ctx.module n)

/-- A function generated code calls: an exported function's
`<name>_unchecked` when it has one (`Ctx.split`). -/
def callee (n : Name) : PM String := do
  if (← read).split.contains n then useSymbol (.str n "«leanto unchecked»") else useSymbol n

def rt (f : String) : PM String := do
  modify fun st => { st with usesRt := true }
  return s!"rt.{f}"

def useStd (n : String) : PM String := do
  modify fun st => { st with std := st.std.insert n }
  return n

def localId (n : String) : PM String := do
  let s := snakeId n
  return if (← read).globals.contains s then s ++ "_" else s

/-- The IEEE-754 bits as `0x…` (16 hex digits). -/
def bitsHex (b : UInt64) : String := Leanto.IR.hex16 b.toNat

def addLocal (n : String) (t : Ty) : PM Unit :=
  modify fun st => { st with locals := st.locals.insert n t }

def freshFn : PM String := do
  let taken := (← get).taken
  let mut k := 1
  let mut n := "_f"
  while taken.contains n do
    k := k + 1
    n := s!"_f{k}"
  modify fun st => { st with taken := st.taken.insert n }
  return n

def padOf (ind : Nat) : String := String.join (List.replicate ind "    ")

/-! ## Types -/

/-- A type parameter: `α` → `A`, with `_` added while it names a class or
anything else at module level (`structure A` and `{α}`: audit/py F4). -/
def typeVarM (n : String) : PM String := do
  let globals := (← read).globals
  let mut v := typeVar n
  while globals.contains v do v := v ++ "_"
  return v

def typeParams (ps : List String) : PM String := do
  if ps.isEmpty then return "" else return s!"[{", ".intercalate (← ps.mapM typeVarM)}]"

partial def ty : Ty → PM String
  | .nat | .int | .uint _ | .sint _ | .index => return "int"
  | .bounded _ => return "int"
  | .float => return "float"
  | .bool => return "bool"
  | .string | .char => return "str"
  | .strBuf => return "list[str]"
  | .unit => return "None"
  | .list t | .array t => return s!"tuple[{← ty t}, ...]"
  | .option t => do
    -- an `Option` of a nullable type boxes its value (IR.lean, "Nested `Option`")
    if t.nullable then return s!"{← rt "Some"}[{← ty t}] | None"
    return s!"{← ty t} | None"
  | .except e a => return s!"{← rt "Except"}[{← ty e}, {← ty a}]"
  | .prod a b => return s!"tuple[{← ty a}, {← ty b}]"
  | .map k v => return s!"{← useStd "Mapping"}[{← ty k}, {← ty v}]"
  | .tmap k v => return s!"{← rt "TreeMap"}[{← ty k}, {← ty v}]"
  | .fn as r => return s!"{← useStd "Callable"}[[{", ".intercalate (← as.mapM ty)}], {← ty r}]"
  | .named n [] => useSymbol n
  | .named n as => return s!"{← useSymbol n}[{", ".intercalate (← as.mapM ty)}]"
  | .var n => typeVarM n

/-- Substitute type arguments for type parameters. -/
partial def substTy (s : List (String × Ty)) : Ty → Ty
  | .var n => (s.lookup n).getD (.var n)
  | .list t => .list (substTy s t)
  | .array t => .array (substTy s t)
  | .option t => .option (substTy s t)
  | .except e a => .except (substTy s e) (substTy s a)
  | .prod a b => .prod (substTy s a) (substTy s b)
  | .map k v => .map (substTy s k) (substTy s v)
  | .tmap k v => .tmap (substTy s k) (substTy s v)
  | .fn as r => .fn (as.map (substTy s)) (substTy s r)
  | .named n as => .named n (as.map (substTy s))
  | t => t

/-- Type variables occurring in a type. -/
partial def tyVars : Ty → List String
  | .var n => [n]
  | .list t | .array t | .option t => tyVars t
  | .except a b | .prod a b | .map a b | .tmap a b => tyVars a ++ tyVars b
  | .fn as r => as.flatMap tyVars ++ tyVars r
  | .named _ as => as.flatMap tyVars
  | _ => []

/-! ## Expressions -/

/-- A double-quoted literal. -/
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
          "\\x" ++ (if h.length < 2 then "0" ++ h else h) else c.toString
  return out ++ "\""

/- Python precedence, tightest first: atom 17, call/attribute/subscript 16,
`**` 14, unary `-`/`~` 13, `* // %` 12, `+ -` 11, `<< >>` 10, `&` 9, `^` 8,
`|` 7, comparisons (`==`, `<`, `in`, `is`; they chain) 6, `not` 5, `and` 4,
`or` 3, `x if c else y` 2, `lambda` 1. Bitwise and shift operands are always
parenthesised unless unary or tighter (min 13). -/

/-- (op, Python operator, precedence, comparison). -/
def binOps : List (IR.Prim × String × Nat × Bool) := [
  (.nat_add, "+", 11, false), (.nat_mul, "*", 12, false), (.string_append, "+", 11, false),
  (.list_append, "+", 11, false),
  (.nat_eq, "==", 6, true), (.string_eq, "==", 6, true), (.bool_eq, "==", 6, true),
  (.int_eq, "==", 6, true), (.enum_eq, "==", 6, true),
  (.n53_eq, "==", 6, true), (.n53_lt, "<", 6, true), (.n53_le, "<=", 6, true),
  (.i53_eq, "==", 6, true), (.i53_lt, "<", 6, true), (.i53_le, "<=", 6, true),
  (.nat_lt, "<", 6, true), (.nat_le, "<=", 6, true),
  -- a `Char` is a `str` of one code point; `str` compares by code points
  (.char_eq, "==", 6, true), (.char_lt, "<", 6, true), (.char_le, "<=", 6, true),
  (.string_lt, "<", 6, true),
  (.string_push, "+", 11, false),
  (.int_add, "+", 11, false), (.int_sub, "-", 11, false), (.int_mul, "*", 12, false),
  (.int_lt, "<", 6, true), (.int_le, "<=", 6, true),
  -- `float_add`..`float_div` are runtime calls (Python's `/` raises on a
  -- zero divisor, and a NaN result must be Lean's one canonical NaN)
  ((IR.Prim.float .eq), "==", 6, true), ((IR.Prim.float .lt), "<", 6, true), ((IR.Prim.float .le), "<=", 6, true),
  (.bool_and, "and", 4, false), (.bool_or, "or", 3, false),
  (.nat_shr, ">>", 10, false), (.nat_shl, "<<", 10, false)]

def paren (p : Nat) (min : Nat) (s : String) : String := if p < min then s!"({s})" else s

/-- Names bound or assigned in a loop body (its per-iteration state). -/
partial def loopState (b : List Stmt) : Std.HashSet String :=
  let assigned (b : List Stmt) : Std.HashSet String :=
    let rec go (acc : Std.HashSet String) : List Stmt → Std.HashSet String
      | [] => acc
      | st :: rest => go (match st with
        | .assign ts => acc.insertMany (ts.map (·.1))
        | .if_ _ t e => go (go acc t) e
        | .match_ _ _ arms d =>
          let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => go a b) acc
          match d with | some b => go acc b | none => acc
        | .loop b => go acc b
        | _ => acc) rest
    go {} b
  (boundIn b).union (assigned b)

/-- Primitives that apply their function arguments before they return (a
lambda passed to one is not kept: `capturesLate`). -/
def eagerOps : List IR.Prim :=
  [.list_map, .list_map_idx, .list_filter, .list_filter_map, .list_any, .list_all,
   .list_find, .list_foldl, .list_foldr, .list_partition, .list_zip_with, .list_sum,
   .list_merge_sort, .array_all, .array_any, .array_filter, .array_foldl, .array_modify,
   .option_map]

mutual
/-- Does a function value that outlives `e`'s evaluation (a lambda kept in
the result, or passed where it may be kept) refer to `x`? A lambda passed
to an `eagerOps` primitive is applied at once: only what is inside it
counts. -/
partial def capturesLate (x : String) : IR.Expr → Bool
  | .lambda _ _ b => (IR.lambdaRefsBlock true {} b).contains x
  | .prim op as =>
    if eagerOps.contains op then as.any fun
      | .lambda _ _ b => capturesLateB x b
      | a => capturesLate x a
    else as.any (capturesLate x)
  | .call _ as => as.any (capturesLate x)
  | .apply f as => capturesLate x f || as.any (capturesLate x)
  | .field e _ => capturesLate x e
  | .construct _ _ fs => fs.any (capturesLate x ·.2)
  | _ => false

partial def capturesLateB (x : String) (b : List IR.Stmt) : Bool :=
  b.any fun
    | .let_ _ _ e | .var_ _ _ e | .return_ e => capturesLate x e
    | .assign ts => ts.any (capturesLate x ·.2)
    | .match_ sc _ arms d =>
      capturesLate x sc || arms.any (fun | .mk _ _ ab => capturesLateB x ab) ||
        (match d with | some db => capturesLateB x db | none => false)
    | .if_ c t e => capturesLate x c || capturesLateB x t || capturesLateB x e
    | .loop lb => capturesLateB x lb
    | _ => false

end

mutual
partial def expr (e : IR.Expr) (prec : Nat := 0) : PM String := do
  let (s, p) ← exprP e
  return paren p prec s

/-- A fold's initial value. A fresh empty builder (Leanto/InPlace.lean) is
cast to the accumulator's type: pyright infers the step function's types
from it, and `()` says nothing about the elements. -/
partial def foldInit (f init : IR.Expr) : PM String := do
  match f, init with
  | .lambda ((_, t) :: _) _ _, .prim .array_own [.prim .list_nil []]
  | .lambda ((_, t) :: _) _ _, .prim .array_own [.prim .array_empty _] =>
    return s!"{← useStd "cast"}({← ty t}, {← rt "own"}(()))"
  | _, _ => do
    -- `()` (in the initial value) is `tuple[()]` to mypy, which then types
    -- the accumulator by it, not by the function (audit/py F5): cast it to
    -- the accumulator's type
    -- (likewise `None`, and a constructor of a union type, typed as its
    -- class: mypy would type the accumulator by them)
    let types := (← read).types
    let rec empty : IR.Expr → Bool
      | .prim .list_nil [] | .prim .array_empty _ | .prim .option_none [] => true
      -- (`rt.own(())` inside a pair: Own's in-place pair accumulators)
      | .prim .array_own [e] => empty e
      | .construct t _ _ => match types[t]? with | some (.union ..) => true | _ => false
      | .prim .prod_mk [a, b] => empty a || empty b
      | _ => false
    let acc : Option Ty ← match f with
      | .lambda ((_, t) :: _) _ _ => pure (some t)
      | .var n => do
        match (← get).locals[n]? with
        | some (.fn (t :: _) _) => pure (some t)
        | _ => pure none
      | _ => pure none
    match acc with
    | some t => if empty init then return s!"{← useStd "cast"}({← ty t}, {← expr init 1})" else expr init 1
    | none => expr init 1

partial def args (as : List IR.Expr) : PM String := do
  return ", ".intercalate (← as.mapM (expr · 1))

/-- A local `def` for a function value, printed at the current statement's
indentation. Locals of enclosing loops it captures become default arguments. -/
partial def defText (name : String) (ps : List (String × Ty)) (ret : Ty) (body : List Stmt) :
    PM String := do
  let ctx ← read
  let pad := padOf ctx.ind
  let free := (countBlock none {} body).toList.map (·.1) |>.filter fun n =>
    ctx.loopBound.contains n && !ps.any (·.1 == n)
  let free := free.toArray.qsort (· < ·) |>.toList
  let locals := (← get).locals
  let ps' ← ps.mapM fun (n, t) => do
    addLocal n t
    return s!"{← localId n}: {← ty t}"
  let caps ← free.mapM fun n => do
    let x ← localId n
    match locals[n]? with
    | some t => return s!"{x}: {← ty t} = {x}"
    | none => return s!"{x}={x}"
  let sig := s!"def {name}({", ".intercalate (ps' ++ caps)}) -> {← ty ret}:"
  let b ← withReader ({ · with loopBound := {} }) (block body (ctx.ind + 1))
  return s!"{pad}{sig}\n{b}"

/-- A function value: a `lambda` when its body is one expression and it
captures no loop state, else a local `def` printed before this statement. -/
partial def fnValue (ps : List (String × Ty)) (ret : Ty) (body : List Stmt) : PM (String × Nat) := do
  let ctx ← read
  let captures := (countBlock none {} body).toList.any fun (n, _) =>
    ctx.loopBound.contains n && !ps.any (·.1 == n)
  match body with
  -- `fun x y => f x y` is `f`
  | [.return_ (.call f as)] =>
    let isParam (p : String × Ty) (a : IR.Expr) : Bool := match a with | .var v => v == p.1 | _ => false
    if !ps.isEmpty && as.length == ps.length && (ps.zip as).all (fun (p, a) => isParam p a) then
      return (← callee f, 17)
  | _ => pure ()
  match body with
  | [.return_ e] =>
    if !captures then
      let r ← noHoist do
        let ps ← ps.mapM fun (n, t) => do addLocal n t; localId n
        let head := if ps.isEmpty then "lambda" else s!"lambda {", ".intercalate ps}"
        return s!"{head}: {← expr e 1}"
      if let some l := r then return (l, 1)
  | _ => pure ()
  let name ← freshFn
  let d ← defText name ps ret body
  modify fun st => { st with pending := st.pending.push d }
  return (name, 17)

/-- Run `act` unless it needs a local `def` (which could not see the names
bound inside the expression being printed, such as lambda parameters). -/
partial def noHoist (act : PM α) : PM (Option α) := do
  let s0 ← get
  let r ← act
  if (← get).pending.size > s0.pending.size then
    set s0
    return none
  return some r

/-- `f` as a one-element comprehension: `some (x, body)` when `f` is a
one-parameter lambda literal with a one-expression body in which no lambda
that outlives it captures the parameter (`capturesLate`). A comprehension
rebinds its variable: a lambda made in one iteration that refers to it
would see the last element, `[lambda b: a + b for a in xs]`. -/
partial def elemLambda (f : IR.Expr) (prec : Nat) : PM (Option (String × String)) := do
  match f with
  | .lambda [(p, t)] _ [.return_ e] =>
    -- not when a lambda inside captures the element: a comprehension's
    -- variable is one cell for all its iterations, so every closure would
    -- see the last element (`[Adder(add=lambda k: n + k) for n in xs]`);
    -- `map(lambda n: …, xs)` gives each call its own `n`
    if capturesLate p e then return none
    noHoist do
      addLocal p t
      let x ← if (countExpr none {} e).contains p then localId p else pure "_"
      return (x, ← expr e prec)
  | _ => return none

partial def exprP : IR.Expr → PM (String × Nat)
  | .var n => return (← localId n, 17)
  | .lit (.nat n) => return (toString n, 17)
  | .lit (.str s) => return (strLit s, 17)
  | .lit (.char c) => return (strLit (String.singleton c), 17)
  | .lit (.bool b) => return (if b then "True" else "False", 17)
  | .lit .unit => return ("None", 17)
  | .lit (.float b) => return (s!"{← rt "f64_from_bits"}(0x{bitsHex b})", 17)
  | .lit (.sint _ n) => return (toString n, 17)
  | .call f as => return (s!"{← callee f}({← args as})", 16)
  | .apply f as => return (s!"{← expr f 16}({← args as})", 16)
  | .field e f => return (s!"{← expr e 16}.{member f}", 16)
  | .construct t c fs => do
    let ctx ← read
    match ctx.types[t]? with
    -- an enum value is its JSON string, Lean's name
    | some (.enum _ cs ts) => return (strLit (enumTag cs ts c), 17)
    | some (.union ..) =>
      let cls ← useSymbol (t ++ Name.mkSimple c)
      return (← newOf cls fs, 16)
    | decl =>
      let generic := match decl with | some (.struct _ ps _) => !ps.isEmpty | _ => true
      -- `{ x with f := v }` copies most fields of `x`: `replace(x, f=v)`
      let locals : Std.HashMap String Ty := (← get).locals
      let copied (x : String) : Nat := (fs.filter fun (n, e) =>
        match e with | .field (.var y) f => y == x && f == n | _ => false).length
      let bases := (fs.filterMap fun (_, e) => match e with | .field (.var y) _ => some y | _ => none).eraseDups
      let bases := bases.filter fun x => match (locals.get? x : Option Ty) with
        | some (Ty.named n _) => n == t
        | _ => false
      let best := bases.foldl (init := none) fun best x =>
        let k := copied x
        match best with
        | some (_, kb) => if k > kb then some (x, k) else best
        | none => some (x, k)
      match best with
      | some (x, k) =>
        if !generic && k >= 2 && 2 * k >= fs.length then
          let rest := fs.filter fun (n, e) => !(match e with
            | .field (.var y) f => y == x && f == n | _ => false)
          if rest.isEmpty then return (← localId x, 17)
          return (s!"{← rt "update"}({← localId x}, {← kwargs rest})", 16)
        else
          let cls ← useSymbol t
          return (← newOf cls fs, 16)
      | none =>
        let cls ← useSymbol t
        return (← newOf cls fs, 16)
  | .lambda ps r body => fnValue ps r body
  | .prim op as => prim op as

/-- A value of dataclass `cls` that generated code makes: not checked
(`unchecked`, which a class without fields lacks). -/
partial def newOf (cls : String) (fs : List (String × IR.Expr)) : PM String := do
  if fs.isEmpty then return s!"{cls}()"
  return s!"{cls}.unchecked({← kwargs fs})"

partial def kwargs (fs : List (String × IR.Expr)) : PM String := do
  let fs ← fs.mapM fun (n, e) => return s!"{member n}={← expr e 1}"
  return ", ".intercalate fs

partial def bitOperand (e : IR.Expr) : PM String := expr e 13

/-- A shift amount modulo the width (folded for literals). -/
partial def shiftBy (b : IR.Expr) (bits : Nat) : PM String := do
  match b with
  | .lit (.nat k) => return toString (k % bits)
  | _ => return s!"({← expr b 13} % {bits})"

/-- `uint<bits>_<op>`: `int` arithmetic masked to the width. -/
partial def uintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let m := Common.mask bits
  let wrap (e : String) : String := s!"({e}) & {m}"
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p} {o} {← expr b (p + 1)}"
    | _ => return "?"
  let cmp (o : String) : PM String := match as with
    | [a, b] => return s!"{← expr a 7} {o} {← expr b 7}"
    | _ => return "?"
  let bit (o : String) : PM String := match as with
    | [a, b] => return s!"{← bitOperand a} {o} {← bitOperand b}"
    | _ => return "?"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 11), 9)
  | "sub", _ => return some (wrap (← bin "-" 11), 9)
  | "mul", _ => return some (wrap (← bin "*" 12), 9)
  | "div", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_div)}({← args [a, b]})", 16)
  | "mod", [a, b] => return some (s!"{← rt (IR.Prim.name .nat_mod)}({← args [a, b]})", 16)
  | "and", _ => return some (← bit "&", 9)
  | "or", _ => return some (← bit "|", 7)
  | "xor", _ => return some (← bit "^", 8)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (wrap s!"{← bitOperand a} << {← shiftBy b bits}", 9)
  | "shr", [a, b] => return some (s!"{← bitOperand a} >> {← shiftBy b bits}", 10)
  | "not", [a] => return some (s!"~{← expr a 13} & {m}", 9)
  | "eq", _ => return some (← cmp "==", 6)
  | "lt", _ => return some (← cmp "<", 6)
  | "le", _ => return some (← cmp "<=", 6)
  | "to_nat", [a] => return some (← exprP a)
  | "of_nat", [a] => return some (s!"{← bitOperand a} & {m}", 9)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `int`
arithmetic wrapped to the width (Python `int` is arbitrary precision, so
wraparound and the `min / -1` division overflow are explicit). Python `//`
floors, so `/` truncates toward zero through `rt.sint_div` (and `%` matches:
`rt.sint_mod` keeps the dividend's sign). Shifts move by the amount modulo
the width; `to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value
modulo the width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets. -/
partial def sintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let m := Common.mask bits
  let half := 2 ^ (bits - 1)
  let wrap (e : String) : String := s!"((({e}) + {half}) & {m}) - {half}"
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p} {o} {← expr b (p + 1)}"
    | _ => return "?"
  let cmp (o : String) : PM String := match as with
    | [a, b] => return s!"{← expr a 7} {o} {← expr b 7}"
    | _ => return "?"
  let shiftBy (b : IR.Expr) : PM String := match b with
    | .lit (.sint _ k) => return toString (k % (bits : Int))
    | _ => return s!"{← rt "sint_shift"}({← expr b 1}, {bits})"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 11), 9)
  | "sub", _ => return some (wrap (← bin "-" 11), 9)
  | "mul", _ => return some (wrap (← bin "*" 12), 9)
  | "div", [a, b] => return some (wrap s!"{← rt "sint_div"}({← args [a, b]})", 16)
  | "mod", [a, b] => return some (wrap s!"{← rt "sint_mod"}({← args [a, b]})", 16)
  | "and", _ => return some (wrap (← bin "&" 7), 9)
  | "or", _ => return some (wrap (← bin "|" 5), 9)
  | "xor", _ => return some (wrap (← bin "^" 6), 9)
  | "shl", [a, b] => return some (wrap s!"{← expr a 9} << {← shiftBy b}", 9)
  | "shr", [a, b] => return some (wrap s!"{← expr a 9} >> {← shiftBy b}", 9)
  | "not", [a] => return some (wrap s!"~{← expr a 13}", 9)
  | "neg", [a] => return some (wrap s!"-({← expr a 1})", 9)
  | "abs", [a] => return some (wrap s!"abs({← expr a 1})", 9)
  | "pow", [a, b] => return some (wrap s!"{← rt "sint_pow"}({bits}, {← args [a, b]})", 16)
  | "eq", _ => return some (← cmp "==", 6)
  | "lt", _ => return some (← cmp "<", 6)
  | "le", _ => return some (← cmp "<=", 6)
  | "to_nat", [a] => return some (s!"max({← expr a 1}, 0)", 16)
  | "to_int", [a] => return some (← exprP a)
  | "to_uint", [a] => return some (s!"({← expr a 1}) & {m}", 9)
  | "of_nat", [a] | "of_uint", [a] => return some (wrap (← expr a 1), 9)
  | "of_int", [a] => return some (wrap (← expr a 1), 9)
  | "of_bool", [a] => return some (s!"1 if {← expr a 1} else 0", 8)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let tm := Common.mask toBits
      let thalf := 2 ^ (toBits - 1)
      return some (s!"(({← expr a 1} + {thalf}) & {tm}) - {thalf}", 9)
    else return none
  | _, _ => return none

/-- `tuple(body for x in xs)`-style helpers over a one-parameter lambda
literal, else `whole (f, xs)` over the function value. -/
partial def overElems (f xs : IR.Expr) (bodyPrec : Nat)
    (lit : String → String → String → String) (whole : String → String → String)
    (range : Option (IR.Expr × IR.Expr) := none) (py : String := "") (pyLit := true) : PM String := do
  let xsS ← match range with
    | some (a, b) => rangeOf xs a b
    | none => expr xs 3
  -- in a recursive function: `lit` only when it is a list comprehension
  -- (inlined, no frame of its own), else `rt.<py>(f, xs)` (audit/py F2)
  let recursive := (← read).recursive && !py.isEmpty
  if !recursive || pyLit then
    if let some (x, b) ← elemLambda f bodyPrec then return lit x b xsS
  if recursive then return s!"{← rt py}({← expr f 1}, {xsS})"
  return whole (← expr f 1) xsS

/-- `start`/`stop` arguments that cover the whole array `xs`. -/
partial def fullRange (xs a b : IR.Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim .array_size [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

/-- `xs[start:stop]` (Python clamps `stop` to the size and an empty range is
empty, as Lean's `Array` functions do), or `xs` for the whole array. -/
partial def rangeOf (xs a b : IR.Expr) : PM String := do
  if fullRange xs a b then return ← expr xs 3
  let lo ← match a with | .lit (.nat 0) => pure "" | _ => expr a 1
  return s!"{← expr xs 16}[{lo}:{← expr b 1}]"

partial def prim (op : IR.Prim) (as : List IR.Expr) : PM (String × Nat) := do
  -- `a <= x and x <= b` is `a <= x <= b`, which evaluates `x` once and
  -- stops at the first false comparison, as `and` does (ruff PLR1716)
  if let (.bool_and, [.prim c1 [l, m], .prim c2 [m', r]]) := (op, as) then
    if let (some (_, o1, _, true), some (_, o2, _, true)) := (binOps.find? (·.1 == c1), binOps.find? (·.1 == c2)) then
      if (Expr.toJson m).compress == (Expr.toJson m').compress then
        return (s!"{← expr l 7} {o1} {← expr m 7} {o2} {← expr r 7}", 6)
  if let some (_, o, p, isCmp) := binOps.find? (·.1 == op) then
    if let [a, b] := as then
      if o == ">>" || o == "<<" then
        return (s!"{← bitOperand a} {o} {← bitOperand b}", p)
      if isCmp then return (s!"{← expr a (p + 1)} {o} {← expr b (p + 1)}", p)
      -- left-associative: the right operand needs strictly higher precedence
      return (s!"{← expr a p} {o} {← expr b (p + 1)}", p)
  if op.name.startsWith "uint" then
    if let some r ← uintPrim op as then return r
  if let some r ← sintPrim op as then return r
  match op, as with
  | .bool_not, [.prim eq [a, b]] =>
    if (binOps.find? (·.1 == eq)).any (·.2.1 == "==") then
      return (s!"{← expr a 7} != {← expr b 7}", 6)
    else return (s!"not {← expr (.prim eq [a, b]) 5}", 5)
  -- `len(xs) != 0`, not `not len(xs) == 0` (ruff SIM201)
  | .bool_not, [.prim .list_is_empty [xs]] | .bool_not, [.prim .map_is_empty [xs]] =>
    return (s!"len({← expr xs 1}) != 0", 6)
  | .bool_not, [a] => return (s!"not {← expr a 5}", 5)
  -- `-(-a)` is `a` (ruff B002 flags `-(-a)`, and `--a` means the same)
  | .int_neg, [.prim .int_neg [a]] | .i53_neg, [.prim .i53_neg [a]] => exprP a
  | .int_neg, [a] =>
    -- `-(-5)`, not `--5`
    let s ← expr a 13
    return (s!"-{if s.startsWith "-" then s!"({s})" else s}", 13)
  | .int_of_nat, [a] => exprP a
  | .int_to_nat, [a] => return (s!"max({← expr a 1}, 0)", 16)
  | .int_nat_abs, [a] => return (s!"abs({← expr a 1})", 16)
  -- Python strings are sequences of code points, like Lean's
  -- `**` binds tighter than unary minus on its left; bitwise operands are
  -- parenthesised unless unary or tighter
  -- only for a literal exponent: `int ** int` is `Any` to mypy otherwise, so
  -- other exponents are `rt.nat_pow` (audit/py F5)
  | .nat_pow, [a, b@(.lit (.nat _))] => return (s!"{← expr a 15} ** {← expr b 13}", 14)
  | .nat_land, [a, b] => return (s!"{← bitOperand a} & {← bitOperand b}", 9)
  | .nat_xor, [a, b] => return (s!"{← bitOperand a} ^ {← bitOperand b}", 8)
  | .nat_lor, [a, b] => return (s!"{← bitOperand a} | {← bitOperand b}", 7)
  | .string_length, [s] => return (s!"len({← expr s 1})", 16)
  | .char_to_nat, [c] | .char_val, [c] => return (s!"ord({← expr c 1})", 16)
  | .string_to_list, [s] => return (s!"tuple({← expr s 1})", 16)
  | .string_to_utf8, [s] => return (s!"tuple({← expr s 16}.encode())", 16)
  | .string_of_list, [cs] => return (s!"\"\".join({← expr cs 1})", 16)
  | .string_singleton, [c] => exprP c
  -- in a function that recurses (`Ctx.recursive`), a callback is called
  -- from Python (`rt.foldl`, a list comprehension), never from C
  -- (`functools.reduce`, `map`, a generator in `tuple(...)`), so that the
  -- recursion is not stopped by C's own limit (audit/py F2)
  | .list_foldl, [f, init, xs] =>
    let fS ← expr f 1
    if (← read).recursive then
      return (s!"{← rt "foldl"}({fS}, {← expr xs 1}, {← foldInit f init})", 16)
    return (s!"{← useStd "functools"}.reduce({fS}, {← expr xs 1}, {← foldInit f init})", 16)
  | .list_map, [f, xs] =>
    return (← overElems f xs 2 (fun x b xs => s!"tuple([{b} for {x} in {xs}])")
      (fun f xs => s!"tuple(map({f}, {xs}))") (py := IR.Prim.name .map_list), 16)
  | .list_filter, [p, xs] =>
    return (← overElems p xs 3 (fun x b xs => s!"tuple([{x} for {x} in {xs} if {b}])")
      (fun p xs => s!"tuple(filter({p}, {xs}))") (py := "filter_list"), 16)
  | .list_any, [xs, p] =>
    return (← overElems p xs 2 (fun x b xs => s!"any({b} for {x} in {xs})")
      (fun p xs => s!"any(map({p}, {xs}))") (py := "any_of") (pyLit := false), 16)
  | .list_all, [xs, p] =>
    return (← overElems p xs 2 (fun x b xs => s!"all({b} for {x} in {xs})")
      (fun p xs => s!"all(map({p}, {xs}))") (py := "all_of") (pyLit := false), 16)
  | .list_find, [p, xs] =>
    return (← overElems p xs 3 (fun x b xs => s!"next(({x} for {x} in {xs} if {b}), None)")
      (fun p xs => s!"next(filter({p}, {xs}), None)") (py := "find_of") (pyLit := false), 16)
  | .list_zip_with, [.lambda [(a, ta), (b, tb)] _ [.return_ e], xs, ys] =>
    -- (not when a lambda in it captures `a` or `b`: `elemLambda`)
    let r ← if capturesLate a e || capturesLate b e then pure none else noHoist do
      addLocal a ta; addLocal b tb
      return s!"tuple([{← expr e 2} for {← localId a}, {← localId b} in zip({← args [xs, ys]})])"
    match r with
    | some r => return (r, 16)
    | none =>
      if (← read).recursive then return (s!"{← rt "zip_with"}({← args [as[0]!, xs, ys]})", 16)
      return (s!"tuple(map({← args [as[0]!, xs, ys]}))", 16)
  | .list_zip_with, [f, xs, ys] =>
    if (← read).recursive then return (s!"{← rt "zip_with"}({← args [f, xs, ys]})", 16)
    return (s!"tuple(map({← args [f, xs, ys]}))", 16)
  | .list_length, [xs] | .array_size, [xs] => return (s!"len({← expr xs 1})", 16)
  | .list_reverse, [xs] => return (s!"{← expr xs 16}[::-1]", 16)
  | .list_nil, [] => return ("()", 17)
  -- typed functions, not `(h, *t)`: see `list_cons` in runtime/py
  | .list_cons, [h, t] => do
    -- a list literal (`[a, b, c]`): a tuple literal, which also keeps the
    -- elements' literal types (enum constants: audit/py F9, F15)
    let rec lit : IR.Expr → Option (List IR.Expr)
      | .prim .list_cons [x, rest] => (lit rest).map (x :: ·)
      | .prim .list_nil [] => some []
      | _ => none
    match lit (.prim .list_cons [h, t]) with
    | some [x] => return (s!"({← expr x 1},)", 17)
    | some xs => return (s!"({← args xs})", 17)
    | none => return (s!"{← rt (IR.Prim.name .list_cons)}({← args [h, t]})", 16)
  -- an array literal (`#[a, b]`, pushes onto `#[]`): a tuple literal too, so
  -- that the expected type reaches lambdas in it (`#[fun _ => 100]`: pyright
  -- strict cannot type `lambda x: 100` through `rt.array_push((), …)`)
  | .array_push, [a, x] => do
    let rec pushes : IR.Expr → Option (List IR.Expr)
      | .prim .array_empty _ => some []
      | .prim .array_push [ys, y] => (pushes ys).map (· ++ [y])
      | _ => none
    match pushes a with
    | some [] => return (s!"({← expr x 1},)", 17)
    | some xs => return (s!"({← args (xs ++ [x])})", 17)
    | none => return (s!"{← rt (IR.Prim.name .array_push)}({← args [a, x]})", 16)
  -- an array updated in place: a list typed as the tuple it stands for
  -- (Leanto/Own.lean, "Python"); a list built by `::` in reverse, a string
  -- built in place (Leanto/InPlace.lean)
  | .array_own, [xs] => return (s!"{← rt "own"}({← args [xs]})", 16)
  | .array_push_owned, [a, x] => return (s!"{← rt "push_owned"}({← args [a, x]})", 16)
  | .array_set_owned, [xs, i, v] => return (s!"{← rt (IR.Prim.name .set_owned)}({← args [xs, i, v]})", 16)
  | .list_append_owned, [a, b] => return (s!"{← rt "append_owned"}({← args [a, b]})", 16)
  | .freeze_fields, x :: ps =>
    let ps := ps.map fun
      | .lit (.str p) => "\"" ++ ".".intercalate ((p.splitOn ".").map member) ++ "\""
      | _ => "?"
    return (s!"{← rt (IR.Prim.name .freeze_fields)}({", ".intercalate ((← expr x 1) :: ps)})", 16)
  | .list_rev_own, [xs] => return (s!"{← rt "rev_own"}({← args [xs]})", 16)
  | .list_unrev, [xs] => return (s!"{← rt "unrev"}({← args [xs]})", 16)
  | .array_freeze, [xs] => return (s!"{← rt "freeze"}({← args [xs]})", 16)
  | .strbuf_of, [s] => return (s!"[{← expr s 1}]", 17)
  | .strbuf_push, [b, x] | .strbuf_append, [b, x] => return (s!"{← rt (IR.Prim.name .strbuf_add)}({← args [b, x]})", 16)
  | .strbuf_str, [b@(.var _)] => return (s!"\"\".join({← expr b 1})", 16)
  -- a call: `"".join` would type it as `Iterable[str]` to mypy (audit/py F5)
  | .strbuf_str, [b] => return (s!"{← rt (IR.Prim.name .strbuf_str)}({← expr b 1})", 16)
  | .n53_add, [x, y] => return (s!"{← rt "add_n53"}({← args [x, y]})", 16)
  | .n53_sub, [x, y] => return (s!"{← rt "sub_n53"}({← args [x, y]})", 16)
  | .n53_mul, [x, y] => return (s!"{← rt "mul_n53"}({← args [x, y]})", 16)
  | .n53_div, [x, y] => return (s!"{← rt "div_n53"}({← args [x, y]})", 16)
  | .n53_mod, [x, y] => return (s!"{← rt "mod_n53"}({← args [x, y]})", 16)
  | .i53_add, [x, y] => return (s!"{← rt "add_i53"}({← args [x, y]})", 16)
  | .i53_sub, [x, y] => return (s!"{← rt "sub_i53"}({← args [x, y]})", 16)
  | .i53_mul, [x, y] => return (s!"{← rt "mul_i53"}({← args [x, y]})", 16)
  | .i53_div, [x, y] => return (s!"{← rt "div_i53"}({← args [x, y]})", 16)
  | .i53_mod, [x, y] => return (s!"{← rt "mod_i53"}({← args [x, y]})", 16)
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => return (toString k, 16)
  | .n53_of_nat, [x] => return (s!"{← rt "n53"}({← args [x]})", 16)
  | .i53_of_int, [x] | .i53_of_nat, [x] => return (s!"{← rt "i53"}({← args [x]})", 16)
  | .n53_to_nat, [x] | .i53_to_int, [x] | .n53_to_i53, [x] => exprP x
  | .i53_to_n53, [x] => return (s!"max({← args [x]}, 0)", 16)
  | .n53_min, [x, y] | .i53_min, [x, y] => return (s!"min({← args [x, y]})", 16)
  | .n53_max, [x, y] | .i53_max, [x, y] => return (s!"max({← args [x, y]})", 16)
  | .i53_neg, [x] => return (s!"-{← expr x 13}", 13)
  | .stack_new, [] => return (s!"{← rt (IR.Prim.name .stack_new)}()", 16)
  | .index_zero, [] => return ("0", 17)
  | .index_add, [i, k] => return (s!"{← expr i 11} + {← expr k 12}", 11)
  | .index_lt, [i, k] => return (s!"{← expr i 7} < {← expr k 7}", 6)
  | .list_done, [xs, i] => return (s!"{← expr i 7} >= len({← expr xs 1})", 6)
  | .list_at, [xs, i] => return (s!"{← expr xs 16}[{← expr i 1}]", 16)
  | .list_drop, [xs, i] => return (s!"{← expr xs 16}[{← expr i 1}:]", 16)
  | .nat_max, [a, b] => return (s!"max({← args [a, b]})", 16)
  | .nat_min, [a, b] => return (s!"min({← args [a, b]})", 16)
  | .list_filter_map, [f, xs] => return (s!"{← rt "filter_map"}({← args [f, xs]})", 16)
  | .list_erase_idx, [xs, i] => return (s!"{← rt "erase_idx"}({← args [xs, i]})", 16)
  | .list_range, [n] => return (s!"tuple(range({← expr n 1}))", 16)
  | .list_head_d, [xs, d] => return (s!"{← rt "head_d"}({← args [xs, d]})", 16)
  | .list_get_bang, [inst, xs, i] => return (s!"{← rt "get_bang"}({← args [inst, xs, i]})", 16)
  -- `(xs.map f).sum`: `sum([f(x) for x in xs])`, no tuple in between
  | .list_sum, [.prim .list_map [f, xs]] =>
    match ← elemLambda f 2 with
    | some (x, b) => return (s!"sum([{b} for {x} in {← expr xs 3}])", 16)
    | none => return (s!"sum({← expr (.prim .list_map [f, xs]) 1})", 16)
  | .list_sum, [xs] => return (s!"sum({← expr xs 1})", 16)
  | .list_contains, [xs, x] | .list_elem, [x, xs] => return (s!"{← expr x 7} in {← expr xs 7}", 6)
  | .list_is_empty, [xs] => return (s!"len({← expr xs 1}) == 0", 6)
  | .list_head, [xs@(.var _)] => return (s!"{← expr xs 16}[0] if {← expr xs 3} else None", 2)
  | .list_head, [xs] => return (s!"{← rt "head"}({← expr xs 1})", 16)
  | .list_last, [xs@(.var _)] => return (s!"{← expr xs 16}[-1] if {← expr xs 3} else None", 2)
  | .list_last, [xs] => return (s!"{← rt "last"}({← expr xs 1})", 16)
  | .list_partition, [p, xs] => return (s!"{← rt "partition"}({← args [p, xs]})", 16)
  | .list_take, [n, xs] => return (s!"{← expr xs 16}[:{← expr n 1}]", 16)
  | .list_dropn, [n, xs] => return (s!"{← expr xs 16}[{← expr n 1}:]", 16)
  | .list_zip, [xs, ys] => return (s!"tuple(zip({← args [xs, ys]}))", 16)
  | .list_replicate, [n, a] => return (s!"({← expr a 1},) * {← expr n 13}", 12)
  | .option_map, [f, o] =>
    -- an `Option` of a union type: `rt.option_map_by_f` (audit/py F5)
    let types := (← read).types
    let union := match f with
      | .lambda [(_, .named n _)] _ _ => match types[n]? with | some (.union ..) => true | _ => false
      | _ => false
    return (s!"{← rt (IR.Prim.name (if union then .option_map_by_f else .option_map))}({← args [f, o]})", 16)
  | .option_get_d, [o@(.var _), d] => return (s!"{← expr d 3} if {← expr o 7} is None else {← expr o 2}", 2)
  | .option_get_d, [o, d] => return (s!"{← rt "get_d"}({← args [o, d]})", 16)
  | .option_is_some, [o] => return (s!"{← expr o 7} is not None", 6)
  | .option_is_none, [o] => return (s!"{← expr o 7} is None", 6)
  | .array_empty, _ => return ("()", 17)
  | .array_to_list, [xs] => exprP xs
  | .array_to_list_aux, [xs, acc] => return (s!"{← expr acc 11} + {← expr xs 12}", 11)
  | .array_get, [xs, i] => return (s!"{← expr xs 16}[{← expr i 1}]", 16)
  | .nat_repr, [n] | .int_repr, [n] => return (s!"{← rt (IR.Prim.name .nat_repr)}({← expr n 1})", 16)
  | .string_intercalate, [sep, xs] => return (s!"{← expr sep 16}.join({← expr xs 1})", 16)
  | .array_all, [xs, p, a, b] =>
    return (← overElems p xs 2 (fun x b xs => s!"all({b} for {x} in {xs})")
      (fun p xs => s!"all(map({p}, {xs}))") (some (a, b)) (py := "all_of") (pyLit := false), 16)
  | .array_any, [xs, p, a, b] =>
    return (← overElems p xs 2 (fun x b xs => s!"any({b} for {x} in {xs})")
      (fun p xs => s!"any(map({p}, {xs}))") (some (a, b)) (py := "any_of") (pyLit := false), 16)
  | .array_filter, [p, xs, a, b] =>
    return (← overElems p xs 3 (fun x b xs => s!"tuple([{x} for {x} in {xs} if {b}])")
      (fun p xs => s!"tuple(filter({p}, {xs}))") (some (a, b)) (py := "filter_list"), 16)
  | .array_foldl, [f, init, xs, a, b] =>
    let fS ← expr f 1
    if (← read).recursive then
      return (s!"{← rt "foldl"}({fS}, {← rangeOf xs a b}, {← foldInit f init})", 16)
    return (s!"{← useStd "functools"}.reduce({fS}, {← rangeOf xs a b}, {← foldInit f init})", 16)
  | .array_extract, [xs, a, b] =>
    if fullRange xs a b then exprP xs else return (← rangeOf xs a b, 16)
  | .list_merge_sort, [xs, le] => return (s!"{← rt "merge_sort"}({← args [xs, le]})", 16)
  | .map_empty, [] => return ("{}", 17)
  | .map_get, [m, k] => return (s!"{← expr m 16}.get({← expr k 1})", 16)
  | .map_get_present, [m, k] => return (s!"{← expr m 16}[{← expr k 1}]", 16)
  | .map_contains, [m, k] => return (s!"{← expr k 7} in {← expr m 7}", 6)
  | .map_size, [m] => return (s!"len({← expr m 1})", 16)
  | .map_is_empty, [m] => return (s!"len({← expr m 1}) == 0", 6)
  | .map_of_list, [xs] => return (s!"{← rt (IR.Prim.name .map_of_list)}({← expr xs 1})", 16)
  | .set_of_list, [xs] => return (s!"{← rt (IR.Prim.name .set_of_list)}({← expr xs 1})", 16)
  | .map_keys, [m] => return (s!"tuple({← expr m 1})", 16)
  | .map_to_list, [m] => return (s!"tuple({← expr m 16}.items())", 16)
  | .map_values, [m] => return (s!"tuple({← expr m 16}.values())", 16)
  | .set_eq, [a, b] => return (s!"{← expr a 16}.keys() == {← expr b 16}.keys()", 6)
  -- ordered maps (`Std.TreeMap`, `Std.TreeSet`): a persistent tree in key order
  | (IR.Prim.tmap .empty), [_] => return (s!"{← rt "tree_map_empty"}()", 16)
  | (IR.Prim.tmap .insert), [m, k, v] => return (s!"{← rt "tree_map_insert"}({← args [m, k, v]})", 16)
  | (IR.Prim.tmap .erase), [m, k] => return (s!"{← rt "tree_map_erase"}({← args [m, k]})", 16)
  | (IR.Prim.tmap .get), [m, k] => return (s!"{← rt "tree_map_get"}({← args [m, k]})", 16)
  | (IR.Prim.tmap .get_d), [m, k, d] => return (s!"{← rt "tree_map_get_d"}({← args [m, k, d]})", 16)
  | (IR.Prim.tmap .contains), [m, k] => return (s!"{← rt "tree_map_has"}({← args [m, k]})", 16)
  | (IR.Prim.tmap .size), [m] => return (s!"len({← expr m 1})", 16)
  | (IR.Prim.tmap .is_empty), [m] => return (s!"len({← expr m 1}) == 0", 6)
  | (IR.Prim.tmap .to_list), [m] => return (s!"{← rt "tree_map_entries"}({← expr m 1})", 16)
  | (IR.Prim.tmap .keys), [m] => return (s!"{← rt "tree_map_keys"}({← expr m 1})", 16)
  | (IR.Prim.tmap .values), [m] => return (s!"{← rt "tree_map_values"}({← expr m 1})", 16)
  | (IR.Prim.tmap .foldl), [f, init, m] => return (s!"{← rt "tree_map_foldl"}({← args [f, init, m]})", 16)
  | (IR.Prim.tmap .set_foldl), [f, init, m] => return (s!"{← rt "tree_set_foldl"}({← args [f, init, m]})", 16)
  | (IR.Prim.tmap .filter), [f, m] => return (s!"{← rt "tree_map_filter"}({← args [f, m]})", 16)
  | (IR.Prim.tmap .set_filter), [f, m] => return (s!"{← rt "tree_set_filter"}({← args [f, m]})", 16)
  | (IR.Prim.tmap .all), [m, f] => return (s!"{← rt "tree_map_all"}({← args [m, f]})", 16)
  | (IR.Prim.tmap .any), [m, f] => return (s!"{← rt "tree_map_any"}({← args [m, f]})", 16)
  | (IR.Prim.tmap .set_all), [m, f] => return (s!"{← rt "tree_set_all"}({← args [m, f]})", 16)
  | (IR.Prim.tmap .set_any), [m, f] => return (s!"{← rt "tree_set_any"}({← args [m, f]})", 16)
  | (IR.Prim.tmap .of_list), [_, xs] => return (s!"{← rt "tree_map_of"}({← expr xs 1})", 16)
  | (IR.Prim.tmap .set_of_list), [_, xs] => return (s!"{← rt "tree_set_of"}({← expr xs 1})", 16)
  | (IR.Prim.tmap .min_key), [m] => return (s!"{← rt "tree_map_min_key"}({← expr m 1})", 16)
  | (IR.Prim.tmap .max_key), [m] => return (s!"{← rt "tree_map_max_key"}({← expr m 1})", 16)
  | .option_none, [] => return ("None", 17)
  | .option_some, [x] => exprP x
  | .option_some_boxed, [x] => return (s!"{← rt "Some"}({← expr x 1})", 16)
  | .prod_mk, [a, b] => return (s!"({← args [a, b]})", 17)
  | .prod_fst, [p] => return (s!"{← expr p 16}[0]", 16)
  | .prod_snd, [p] => return (s!"{← expr p 16}[1]", 16)
  | .except_ok, [x] => return (s!"{← rt "Ok"}({← expr x 1})", 16)
  | .except_error, [x] => return (s!"{← rt "Err"}({← expr x 1})", 16)
  | op, as => return (s!"{← rt op.name}({← args as})", 16)

-- Statements

partial def block (b : List Stmt) (ind : Nat) : PM String := do
  if b.isEmpty then return s!"{padOf ind}pass\n"
  let mut out := ""
  for s in b do
    out := out ++ (← stmt s ind)
  return out

/-- A statement, preceded by the local `def`s its expressions need. -/
partial def stmt (s : Stmt) (ind : Nat) : PM String := withReader ({ · with ind }) do
  let saved := (← get).pending
  modify fun st => { st with pending := #[] }
  let out ← stmtCore s ind
  let defs := (← get).pending
  modify fun st => { st with pending := saved }
  return String.join defs.toList ++ out

/-- Does `e` need a type annotation where it is bound (its inferred type
would be too narrow)? -/
partial def needsAnnot : IR.Expr → Bool
  | .prim .array_own [e] => needsAnnot e
  | .prim .list_nil _ | .prim .array_empty _ | .prim .option_none _ | .prim .except_ok _
  | .prim .except_error _ | .prim .map_empty _ | .prim (IR.Prim.tmap .empty) _ | .lit .unit => true
  -- a generic function with no arguments (`Array.instInhabited`): only the
  -- annotation instantiates it
  | .call _ [] => true
  -- likewise one applied only to lambdas (`instBEqOfDecidableEq (fun a b =>
  -- a == b)`), or to such calls (`Array.instBEq (instBEqOfDecidableEq …)`):
  -- pyright cannot infer their parameters
  | .call _ as => as.all fun a => a matches .lambda .. || (a matches .call ..) && needsAnnot a
  -- a list or array literal with a lambda in it: only the annotation types
  -- the lambda's parameters
  | .prim .list_cons [h, t] => h matches .lambda .. || (t matches .prim .list_cons _) && needsAnnot t
  | .prim .array_push [a, x] => x matches .lambda .. || (a matches .prim .array_push _) && needsAnnot a
  | _ => false

partial def stmtCore (s : Stmt) (ind : Nat) : PM String := do
  let pad := padOf ind
  match s with
  | .let_ n t (.lambda ps r body) =>
    addLocal n t
    let name ← localId n
    defText name ps r body
  | .let_ n t e =>
    let v ← expr e 1
    addLocal n t
    -- an enum value would be inferred as `str`, a generic one with unknown arguments
    let types := (← read).types
    -- (and a collection of them, built by a comprehension: pyright widens
    -- the literals of an inferred element type)
    let rec hasEnum : Ty → Bool
      | .named c args => (match types[c]? with | some (.enum ..) => true | _ => false) || args.any hasEnum
      | .list a | .array a | .option a => hasEnum a
      | .prod a b | .map a b | .tmap a b | .except a b => hasEnum a || hasEnum b
      | _ => false
    let rec hasUnion : Ty → Bool
      | .named c args => (match types[c]? with | some (.union ..) => true | _ => false) || args.any hasUnion
      | .list a | .array a | .option a => hasUnion a
      | .prod a b | .map a b | .tmap a b | .except a b => hasUnion a || hasUnion b
      | _ => false
    let wide := match e with
      | .construct c _ _ => match types[c]? with
        | some (.enum ..) => true
        | some (.struct _ ps _) | some (.union _ ps _) => !ps.isEmpty
        | none => false
      | .prim _ _ => !(t matches .named ..) && hasEnum t
      | .call _ _ => !(t matches .named ..) && (hasEnum t || (t matches .option _ && hasUnion t))
      | _ => false
    let annot ← if needsAnnot e || wide then (do pure s!": {← ty t}") else pure ""
    return s!"{pad}{← localId n}{annot} = {v}\n"
  -- a join point parameter, assigned in each branch
  | .declare n t => do addLocal n t; return s!"{pad}{← localId n}: {← ty t}\n"
  | .var_ n t e =>
    addLocal n t
    return s!"{pad}{← localId n}: {← ty t} = {← expr e 1}\n"
  | .assign [(n, e)] => return s!"{pad}{← localId n} = {← expr e 1}\n"
  | .assign ts =>
    let ns ← ts.mapM (localId ·.1)
    return s!"{pad}{", ".intercalate ns} = {← args (ts.map (·.2))}\n"
  | .continue_ => return s!"{pad}continue\n"
  | .return_ e => return s!"{pad}return {← expr e 0}\n"
  | .unreachable_ => return s!"{pad}{← rt "unreachable"}()\n"
  | .loop b =>
    let body ← withReader (fun c => { c with loopBound := c.loopBound.union (loopState b) })
      (block b (ind + 1))
    return s!"{pad}while True:\n{body}"
  | .if_ c t e => ifStmt c t e ind
  | .match_ d t arms dflt => matchStmt d t arms dflt ind

partial def ifStmt (c : IR.Expr) (t e : List Stmt) (ind : Nat) : PM String := do
  let pad := padOf ind
  if t.isEmpty && e.isEmpty then return ""
  if t.isEmpty then
    return s!"{pad}if {← expr (.prim .bool_not [c]) 0}:\n{← block e (ind + 1)}"
  -- `return c`, not `if c: return True else: return False` (ruff SIM103)
  match t, e with
  | [.return_ (.lit (.bool true))], [.return_ (.lit (.bool false))] => return s!"{pad}return {← expr c 0}\n"
  | [.return_ (.lit (.bool false))], [.return_ (.lit (.bool true))] =>
    return s!"{pad}return {← expr (.prim .bool_not [c]) 0}\n"
  | _, _ => pure ()
  -- the branches `if`/`elif`, then `else`; consecutive ones with the same
  -- body are one, their conditions joined by `or` (ruff SIM114; the
  -- conditions are pure, so evaluating them in turn is the same)
  let mut branches : Array (IR.Expr × List Stmt) := #[(c, t)]
  let mut e := e
  repeat
    match e with
    | [.if_ c2 t2 e2] =>
      if t2.isEmpty then break
      branches := branches.push (c2, t2)
      e := e2
    | _ => break
  -- (each condition, then its body, printed once and in order, as before)
  let mut groups : Array (List (String × Nat) × String) := #[]
  for (c, b) in branches do
    let cond ← exprP c
    let body ← block b (ind + 1)
    match groups.back? with
    | some (cs, body') =>
      if body' == body then groups := groups.pop.push (cs ++ [cond], body) else groups := groups.push ([cond], body)
    | none => groups := groups.push ([cond], body)
  let mut out := ""
  for (cs, body) in groups do
    let kw := if out.isEmpty then "if" else "elif"
    let cond := match cs with
      | [(c, p)] => paren p 0 c
      | _ => " or ".intercalate (cs.map fun (c, p) => paren p 4 c)
    out := out ++ s!"{pad}{kw} {cond}:\n{body}"
  if !e.isEmpty then
    out := out ++ s!"{pad}else:\n{← block e (ind + 1)}"
  return out

/-- Assignments of an arm's fields that its body uses. -/
partial def binds (bs : List (String × String)) (body : List Stmt) (access : String → PM String)
    (fieldTy : String → Ty) (ind : Nat) : PM String := do
  let pad := padOf ind
  let counts := countBlock none {} body
  let mut out := ""
  for (f, l) in bs do
    if counts.contains l then
      addLocal l (fieldTy f)
      out := out ++ s!"{pad}{← localId l} = {← access f}\n"
  return out

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt))
    (ind : Nat) : PM String := do
  let pad := padOf ind
  let x ← expr d 16
  let twoWay (cond notCond : String) (a b : String) (accessA accessB : String → PM String)
      (tyA tyB : String → Ty) : PM String := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let partA ← if bodyA.isEmpty then pure "" else
      pure s!"{← binds bsA bodyA accessA tyA (ind + 1)}{← block bodyA (ind + 1)}"
    let partB ← if bodyB.isEmpty then pure "" else
      pure s!"{← binds bsB bodyB accessB tyB (ind + 1)}{← block bodyB (ind + 1)}"
    if partA.isEmpty && partB.isEmpty then return ""
    if partA.isEmpty then return s!"{pad}if {notCond}:\n{partB}"
    if partB.isEmpty then return s!"{pad}if {cond}:\n{partA}"
    -- `return cond`, not `if cond: return True else: return False` (ruff SIM103)
    let inner := padOf (ind + 1)
    if partA == s!"{inner}return True\n" && partB == s!"{inner}return False\n" then return s!"{pad}return {cond}\n"
    if partA == s!"{inner}return False\n" && partB == s!"{inner}return True\n" then return s!"{pad}return {notCond}\n"
    return s!"{pad}if {cond}:\n{partA}{pad}else:\n{partB}"
  let none' : String → Ty := fun _ => .unit
  match t with
  | .list et =>
    twoWay s!"len({x}) == 0" s!"len({x}) > 0" "nil" "cons" (fun _ => pure "")
      (fun f => pure (if f == "head" then s!"{x}[0]" else s!"{x}[1:]")) none'
      (fun f => if f == "head" then et else .list et)
  | .option et =>
    twoWay s!"{x} is None" s!"{x} is not None" "none" "some" (fun _ => pure "")
      (fun _ => pure (if et.nullable then s!"{x}.value" else x)) none' (fun _ => et)
  | .except e a =>
    let arm (c : String) (cls : String) (f : String) (fty : Ty) : PM String := do
      let (bs, body) := armOf arms dflt c
      let counts := countBlock none {} body
      let pat ← match bs.find? (counts.contains ·.2) with
        | some (_, l) => do addLocal l fty; pure s!"{cls}({f}={← localId l})"
        | none => pure s!"{cls}()"
      return s!"{pad}    case {pat}:\n{← block body (ind + 2)}"
    return s!"{pad}match {← expr d 0}:\n{← arm "ok" (← rt "Ok") "value" a}{← arm "error" (← rt "Err") "error" e}"
  | .named n targs =>
    let decl := (← read).types[n]?
    let isEnum := match decl with | some (.enum ..) => true | _ => false
    let (tparams, ctors) : List String × List String := match decl with
      | some (.union _ ps cs) => (ps, cs.map Ctor.name)
      | some (.enum _ cs _) => ([], cs)
      | _ => ([], [])
    let enumStr (c : String) : String := match decl with
      | some (.enum _ cs ts) => enumTag cs ts c
      | _ => c
    let ctorFields (c : String) : List Field := match decl with
      | some (.union _ _ cs) => (cs.find? (fun (k : Ctor) => k.name == c)).map (·.fields) |>.getD []
      | _ => []
    if arms.isEmpty then
      return ← block (dflt.getD [.unreachable_]) ind
    let sub := tparams.zip targs
    let mut out := s!"{pad}match {← expr d 0}:\n"
    for .mk c bs b in arms do
      let pat ← if isEnum then pure (strLit (enumStr c)) else do
        let cls ← useSymbol (n ++ Name.mkSimple c)
        let counts := countBlock none {} b
        let fty (f : String) : Ty := ((ctorFields c).find? (fun (x : Field) => x.name == f)).map (fun (x : Field) => substTy sub x.ty) |>.getD .unit
        let kws ← bs.filterMapM fun (f, l) => do
          if counts.contains l then
            addLocal l (fty f)
            return some s!"{member f}={← localId l}"
          else return none
        pure s!"{cls}({", ".intercalate kws})"
      out := out ++ s!"{pad}    case {pat}:\n{← block b (ind + 2)}"
    let covered := ctors.all fun c => arms.any fun | .mk n _ _ => n == c
    match dflt with
    | some b => out := out ++ s!"{pad}    case _:\n{← block b (ind + 2)}"
    | none =>
      if !covered then out := out ++ s!"{pad}    case _:\n{pad}        {← rt "unreachable"}()\n"
      -- every constructor has an arm: anything else is a value host code
      -- made outside the type (`"blue"`, another class), which would
      -- otherwise fall through and return `None` (audit/py F10)
      else out := out ++ s!"{pad}    case _:\n{pad}        {← rt "not_a_value"}({← expr d 1}, {strLit n.toString})\n"
    return out
  | _ => return s!"{pad}{← rt "unreachable"}()  # unsupported match\n"
end

/-! ## Declarations -/

/-- Whether type `n` can hold a value of itself (a tree, mutually recursive
expressions and statements). -/
def recursiveType (types : Std.HashMap Name TypeDecl) (n : Name) : Bool := Id.run do
  let fieldTys (d : TypeDecl) : List Ty := match d with
    | .struct _ _ fs => fs.map (·.ty)
    | .union _ _ cs => cs.flatMap fun c => c.fields.map (·.ty)
    | _ => []
  let rec named : Ty → List Name
    | .named m as => m :: as.flatMap named
    | .list t | .array t | .option t => named t
    | .except a b | .prod a b | .map a b | .tmap a b => named a ++ named b
    | .fn as r => as.flatMap named ++ named r
    | _ => []
  let start := (types[n]?.map fieldTys).getD [] |>.flatMap named
  let mut todo := start
  let mut seen : Std.HashSet Name := {}
  for _ in [0:types.size + 1] do
    match todo with
    | [] => return false
    | m :: rest =>
      todo := rest
      if m == n then return true
      if seen.contains m then continue
      seen := seen.insert m
      todo := todo ++ ((types[m]?.map fieldTys).getD [] |>.flatMap named)
  -- (the loop above visits each type once; more steps than types: give up)
  return todo.contains n

/-! ## Host values

What host code passes in is checked where it enters (runtime/py, "Host
values"): a dataclass it constructs checks its fields (`__post_init__`), an
exported function its arguments. Generated code constructs with
`Cls.unchecked(...)` and calls `f_unchecked`, which skip the checks. -/

/-- A Python tuple literal of strings. -/
def strTuple (xs : List String) : String :=
  s!"({", ".intercalate (xs.map strLit)}{if xs.length == 1 then "," else ""})"

/-- The checker of host values of type `t` (refined by `r`, as decoders
are): an expression of the runtime's `ck_*` combinators. -/
partial def checkOf (t : Ty) (r : Refine := .plain) : PM String := do
  if let .fin n := r then return s!"{← rt "ck_fin"}({n})"
  if let (.vector n e, .array a) := (r, t) then return s!"{← rt "ck_vector"}({← checkOf a e}, {n})"
  let rs := match r with | .args rs => rs | _ => []
  let sub (i : Nat) (t : Ty) : PM String := checkOf t (rs.getD i .plain)
  match t with
  | .nat | .index => rt "ck_nat"
  | .int => rt "ck_int"
  | .float => rt "ck_float"
  | .uint b => return s!"{← rt "ck_uint"}({b})"
  | .sint b => return s!"{← rt "ck_sint"}({b})"
  | .bounded signed => rt (if signed then "ck_i53" else "ck_n53")
  | .bool => rt "ck_bool"
  | .string => rt "ck_str"
  | .char => rt "ck_char"
  | .unit => rt "ck_unit"
  | .strBuf => rt "ck_any"
  | .list a | .array a => return s!"{← rt "ck_tuple"}({← sub 0 a})"
  | .option a => return s!"{← rt (if a.nullable then "ck_boxed_option" else "ck_option")}({← sub 0 a})"
  | .except e a => return s!"{← rt "ck_except"}({← sub 0 e}, {← sub 1 a})"
  | .prod a b => return s!"{← rt "ck_pair"}({← sub 0 a}, {← sub 1 b})"
  | .map k v => return s!"{← rt "ck_map"}({← sub 0 k}, {← sub 1 v})"
  | .tmap k v => return s!"{← rt "ck_tree_map"}({← sub 0 k}, {← sub 1 v})"
  | .fn _ ret => return s!"{← rt "ck_fn"}({← checkOf ret})"
  | .var v => match (← read).checkVars.lookup v with
    | some c => return c
    | none => rt "ck_any"
  | .named n as =>
    match (← read).types[n]? with
    | some (.enum _ cs ts) =>
      return s!"{← rt "ck_enum"}({strLit (← useSymbol n)}, {strTuple (cs.map (enumTag cs ts))})"
    | some d =>
      let classes ← match d with
        | .union _ _ cs => cs.mapM fun c => useSymbol (n ++ Name.mkSimple c.name)
        | _ => do pure [← useSymbol n]
      let cls := s!"({", ".intercalate classes}{if classes.length == 1 then "," else ""})"
      let name := strLit (← useSymbol n)
      if as.isEmpty then return s!"{← rt "ck_class"}({name}, {cls})"
      let args ← as.zipIdx.mapM fun (a, i) => sub i a
      return s!"{← rt "ck_generic"}({name}, {cls}, ({", ".intercalate args}{if args.length == 1 then "," else ""}))"
    | none => rt "ck_any"

/-- Does the checker of `t` always return its argument itself (no map, no
function, nothing of a type parameter)? Then a checked argument need not be
reassigned. -/
partial def checkKeeps : Ty → Bool
  | .map .. | .tmap .. | .fn .. | .var _ | .strBuf => false
  | .list a | .array a | .option a => checkKeeps a
  | .except a b | .prod a b => checkKeeps a && checkKeeps b
  | .named _ as => as.all checkKeeps
  | _ => true

/-- A module-level checker (`_ck3`) for expression `e`, shared by equal ones. -/
def checkConst (e : String) : PM String := do
  let st ← get
  if let some (n, _) := st.checks.find? (·.2 == e) then return n
  let globals := (← read).globals
  let mut n := s!"_ck{st.checks.size + 1}"
  while globals.contains n do n := n ++ "_"
  modify fun st => { st with checks := st.checks.push (n, e) }
  return n

/-- The field checks of a dataclass (`(("x", rt.ck_nat), …)`). -/
def fieldChecks (fs : List Field) : PM String := do
  let items ← fs.mapM fun f => return s!"({strLit (member f.name)}, {← checkOf f.ty f.refine})"
  return s!"({", ".intercalate items}{if items.length == 1 then "," else ""})"

def dataclass (name : String) (ps : List String) (fs : List Field) (deep : Bool := false)
    (invs : List (Invariant × Name × List String) := []) : PM String := do
  let dc ← useStd "dataclass"
  let lines ← fs.mapM fun f => return s!"    {member f.name}: {← ty f.ty}\n"
  let body := if lines.isEmpty then "    pass\n" else String.join lines
  -- host code constructing one: its fields are checked, a `dict` copied
  -- into a `PMap` (audit/py F8), its invariants checked as decoders do
  let post ← if fs.isEmpty then pure "" else do
    let spec ← checkConst (← fieldChecks fs)
    -- one checker call per field (in a `try`: free until it raises), the
    -- field named only on failure (`rt.in_field`)
    let calls ← fs.mapM fun f => do
      let c ← checkConst (← checkOf f.ty f.refine)
      let v := s!"self.{member f.name}"
      return if checkKeeps f.ty then s!"            {c}({v})\n"
        else s!"            object.__setattr__(self, {strLit (member f.name)}, {c}({v}))\n"
    let err ← rt "InvalidValueError"
    let checks := s!"        try:\n{String.join calls}        except {err} as e:\n" ++
      s!"            {← rt "in_field"}(e, self, {spec})\n            raise\n"
    let deepFns := (← read).deepFns
    let invLines ← invs.mapM fun (i, f, as) => do
      let args := ", ".intercalate (as.map fun a => s!"self.{member a}")
      let fail := s!"raise {← rt "InvalidValueError"}({strLit s!"a {name}: it {i.message}"}, self)"
      -- (a check that can recurse runs as an exported function would)
      if deepFns.contains f then
        return s!"        with {← rt "deep"}:\n            ok = {← callee f}({args})\n        if not ok:\n            {fail}\n"
      return s!"        if not {← callee f}({args}):\n            {fail}\n"
    pure (s!"\n    def __post_init__(self) -> None:\n{checks}" ++ String.join invLines)
  -- generated code constructing one: no checks (its values are Lean's)
  let mk ← if fs.isEmpty then pure "" else do
    let fnames := fs.map (member ·.name)
    let mut o := "o"
    while fnames.contains o do o := o ++ "_"
    -- (a static method of a generic class has type parameters of its own:
    -- the class's are unknown in `Box.unchecked(…)`)
    let sub := ps.map fun p => (p, Ty.var (p ++ "1"))
    let params ← fs.mapM fun f => return s!"{member f.name}: {← ty (substTy sub f.ty)}"
    let tvs ← ps.mapM fun p => typeVarM (p ++ "1")
    let selfTy := if ps.isEmpty then name else s!"{name}[{", ".intercalate tvs}]"
    let sets := fnames.map fun f => s!"        object.__setattr__({o}, {strLit f}, {f})\n"
    let tps := if ps.isEmpty then "" else s!"[{", ".intercalate tvs}]"
    let newO ← if ps.isEmpty then pure s!"        {o}: {selfTy} = object.__new__({name})\n"
      else do pure s!"        {o} = {← useStd "cast"}({selfTy}, object.__new__({name}))\n"
    pure (s!"\n    @staticmethod\n    def unchecked{tps}({", ".intercalate params}) -> {selfTy}:\n" ++
      s!"        \"\"\"Internal: a `{name}` of values generated code made, not checked.\"\"\"\n" ++
      newO ++ String.join sets ++ s!"        return {o}\n")
  -- a recursive type: `==`, `hash` and `repr` without recursion through C
  -- (the dataclass ones stop near 1000 levels: audit/py F2)
  let deepMethods ← if !deep then pure "" else do
    let ov ← useStd "override"
    pure (s!"\n    @{ov}\n    def __eq__(self, other: object) -> bool:\n        return {← rt "deep_eq"}(self, other)\n" ++
      s!"\n    @{ov}\n    def __hash__(self) -> int:\n        return {← rt "deep_hash"}(self)\n" ++
      s!"\n    @{ov}\n    def __repr__(self) -> str:\n        return {← rt "deep_repr"}(self)\n")
  let opts := if deep then "frozen=True, slots=True, eq=False" else "frozen=True, slots=True"
  -- (`pass` only when nothing follows: ruff PIE790)
  let body := if lines.isEmpty && !(post ++ mk ++ deepMethods).isEmpty then "" else body
  let rest := post ++ mk ++ deepMethods
  let rest := if lines.isEmpty && rest.startsWith "\n" then rest.drop 1 |>.toString else rest
  return s!"@{dc}({opts})\nclass {name}{← typeParams ps}:\n{body}{rest}"

/-- For a generic type, at module level: how to check the fields of each of
its classes given its type arguments' checkers (`rt.ck_generic`, used where
the arguments are known: an exported function's parameter `Box[int]`). -/
def genericFields (ps : List String) (classes : List (String × List Field)) : PM Unit := do
  if ps.isEmpty then return
  let vars := ps.map fun p => (p, "c_" ++ Common.snake (typeVar p))
  let check ← rt "Check"
  let fc ← rt "FieldChecks"
  let reg ← rt "generic_fields"
  let globals := (← read).globals
  for (cls, fs) in classes do
    let mut fn := s!"_{Common.snake (cls.dropWhile (· == '_')).toString}_fields"
    while globals.contains fn do fn := fn ++ "_"
    let spec ← withReader ({ · with checkVars := vars }) (fieldChecks fs)
    let params := ", ".intercalate (vars.map fun (_, c) => s!"{c}: {check}")
    let text := s!"def {fn}({params}) -> {fc}:\n    return {spec}\n\n\n{reg}({cls}, {fn})\n"
    modify fun st => { st with checkDefs := st.checkDefs.push text }

def typeDecl (d : TypeDecl) : PM (List String) := do
  let name ← useSymbol d.name
  let mod := (← read).mod
  match d with
  | .struct _ ps fs =>
    genericFields ps [(name, fs)]
    return [← dataclass name ps fs (recursiveType (← read).types d.name) (mod.checksOf d.name "")]
  | .enum _ cs ts =>
    return [s!"type {name} = {← useStd "Literal"}[{", ".intercalate (cs.map (strLit ∘ enumTag cs ts))}]
"]
  | .union n ps cs =>
    let classes ← cs.mapM fun c => do
      let used := c.fields.flatMap (tyVars ·.ty)
      let cps := ps.filter used.contains
      dataclass (← useSymbol (n ++ Name.mkSimple c.name)) cps c.fields (recursiveType (← read).types n)
        (mod.checksOf n c.name)
    genericFields ps (← cs.mapM fun c => do return (← useSymbol (n ++ Name.mkSimple c.name), c.fields))
    let alts ← cs.mapM fun c => do
      let used := c.fields.flatMap (tyVars ·.ty)
      let cps := ps.filter used.contains
      let cls ← useSymbol (n ++ Name.mkSimple c.name)
      let vs ← cps.mapM typeVarM
      return if cps.isEmpty then cls else s!"{cls}[{", ".intercalate vs}]"
    return classes ++ [s!"type {name}{← typeParams ps} = {" | ".intercalate alts}\n"]

/-- The symbol of `<f>_unchecked`, an exported function without its checks. -/
def uncheckedSym (n : Name) : Name := .str n "«leanto unchecked»"

/-- The symbol of the trace recorder of workflow `n` (`workflow_recorder`). -/
def recorderSym (n : Name) : Name := .str n "«leanto recorder»"

def fnDecl (f : FnDecl) : PM String := do
  -- `N` and `n` are both `n` in Python
  let ctx ← read
  let globals := ctx.globals
  let f := f.uniqueLocals fun n => let s := snakeId n; if globals.contains s then s ++ "_" else s
  let taken := (countBlock none {} f.body).fold (init := ({} : Std.HashSet String)) fun s n _ => s.insert (snakeId n)
  modify fun st => { st with locals := {}, taken }
  let name ← useSymbol f.name
  let ps ← f.params.mapM fun (n, t) => do
    addLocal n t
    return s!"{← localId n}: {← ty t}"
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let (lean, more) := (Common.consumeDoc? f).getD (f.name.toString, "")
  let esc (s : String) := s.replace "\\" "\\\\" |>.replace "\"" "\\\""
  let doc := esc s!"Lean: `{lean}`{src}{more}."
  -- the contract block (`gen --proofs`): after a blank line, the closing quotes on their own line
  let doc := match Common.contractLines f with
    | [] => doc
    | ls => doc ++ "\n\n" ++ "\n".intercalate (ls.map fun l => "    " ++ esc l) ++ "\n    "
  -- an exported function checks what host code passes (runtime/py, "Host
  -- values"), and one whose calls may recurse raises the recursion limit
  -- while it runs (`rt.deep`); generated code calling it calls
  -- `<name>_unchecked` when it has one (`split`), which skips both
  -- (a `@[leanto]` function host code does not see is not an entry point)
  let entry := f.exported && !ctx.mod.isHidden f.name
  let deep := entry && ctx.deepFns.contains f.name
  let split := entry && ctx.split.contains f.name
  let checked ← if !entry then pure [] else f.params.filterMapM fun (n, t) => do
    if t matches .unit then return none
    let copy ← if checkKeeps t then pure none else do pure (some (← ty t))
    return some (← localId n, ← checkConst (← checkOf t), copy)
  -- one checker call per argument (in a `try`: free until it raises), the
  -- argument named only on failure (`rt.in_argument`)
  let checks ← if checked.isEmpty then pure [] else do
    let cast ← if checked.any (·.2.2.isSome) then useStd "cast" else pure "cast"
    let calls := checked.map fun (x, c, copy) => match copy with
      | none => s!"        {c}({x})\n"
      -- (the type as a string: `Mapping[int, int]` would be built on every call)
      | some t => s!"        {x} = {cast}({strLit t}, {c}({x}))\n"
    let args := checked.map fun (x, c, _) => s!"({strLit x}, {c}, {x})"
    let args := s!"({", ".intercalate args}{if args.length == 1 then "," else ""})"
    -- (`except … as e` unbinds `e`: not a parameter's name)
    let names ← f.params.mapM (localId ·.1)
    let mut e := "e"
    while names.contains e do e := e ++ "_"
    pure [s!"    try:\n{String.join calls}    except {← rt "InvalidValueError"} as {e}:\n" ++
      s!"        {← rt "in_argument"}({e}, {strLit name}, {args})\n        raise\n"]
  let recursive := ctx.cyclic.contains f.name
  let inline := deep && !split
  let body ← withReader ({ · with recursive }) (block f.body (if inline then 2 else 1))
  -- a type parameter only in the result (`instInhabitedList : Inhabited (List α)`)
  -- is instantiated by the caller's annotation; pyright flags it as unsolvable,
  -- and one that occurs once in the signature, not as a type argument
  -- (`Option.decidableEqNone (o : Option α) : Bool`, `A | None`), as better
  -- written `object`
  let argVars := f.params.flatMap (tyVars ·.2)
  let sigVars := argVars ++ tyVars f.ret
  let bare (v : String) : Bool := (f.params.map (·.2) ++ [f.ret]).any fun
    | .var w | .option (.var w) => w == v
    | _ => false
  let once (v : String) : Bool := (sigVars.filter (· == v)).length == 1 && bare v
  let ignore := if f.typeParams.any (fun v => !argVars.contains v || once v) then "  # pyright: ignore[reportInvalidTypeVarUse]" else ""
  let sig (n : String) : PM String := do
    return s!"def {n}{← typeParams f.typeParams}({", ".intercalate ps}) -> {← ty f.ret}:{ignore}\n"
  let withDeep ← if deep then (do pure s!"    with {← rt "deep"}:\n") else pure ""
  if split then
    let impl ← useSymbol (uncheckedSym f.name)
    let args ← f.params.mapM (localId ·.1)
    let callI := s!"{impl}({", ".intercalate args})"
    let ret := if deep then s!"{withDeep}        return {callI}\n" else s!"    return {callI}\n"
    return s!"{← sig name}    \"\"\"{doc}\"\"\"\n{String.join checks}{ret}\n\n" ++
      s!"{← sig impl}    \"\"\"`{name}` without checking its arguments (generated code calls this).\"\"\"\n{body}"
  return s!"{← sig name}    \"\"\"{doc}\"\"\"\n{String.join checks}{withDeep}{body}"

/-! ## JSON codecs (docs/design.md §3.5)

For a codable type `T` without parameters, `t_codec: rt.Codec[T]` (built by
a private `_t_codec()`); for a generic one, a function
`t_codec(c_a: rt.Codec[A], …) -> rt.Codec[T[A, …]]`. They come after the
module's functions. Messages name a type by its TS name, so that errors are
the TypeScript decoders', word for word. -/

/-- The symbol of the codec of type `n`. -/
def codecSym (n : Name) : Name := .str n "«leanto codec»"

/-- The symbol of the API JSON codec of type `n` (`--json api`). -/
def apiCodecSym (n : Name) : Name := .str n "«leanto api codec»"

/-- The codec symbol of `n` in the current mode. -/
def codecSymOf (n : Name) : PM Name := return if (← read).api then apiCodecSym n else codecSym n

def codecVar (p : String) : String := "c_" ++ Common.snake (typeVar p)

mutual

/-- The codec expression of `t`: in API mode its API codec where the API
encoding differs (`apiCodecOf?`), else the canonical one. -/
partial def codecOf (t : Ty) : PM String := do
  if let some c ← apiCodecOf? t then return c
  codecOfCanon t

/-- The API encoding's codec of `t` (docs/proposals/api-json.md), where it
differs from the canonical one; `none` where the codec is the canonical one
(and in canonical mode). Containers are the canonical codecs over these. -/
partial def apiCodecOf? (t : Ty) : PM (Option String) := do
  unless (← read).api do return none
  match t with
  | .uint b => if [8, 16, 32].contains b then return some s!"{← rt "api_uint_codec"}({b})" else return none
  | .bounded false => return some (← rt "api_n53_codec")
  | .bounded true => return some (← rt "api_i53_codec")
  | .prod a b => return some s!"{← rt "api_prod_codec"}({← codecOf a}, {← codecOf b})"
  | .map .string v => if v matches .unit then return none else
      return some s!"{← rt "api_object_codec"}({← codecOf v})"
  | _ => return none

/-- The canonical codec expression of `t` (`codecOf` in canonical mode). -/
partial def codecOfCanon : Ty → PM String
  | .nat => rt "nat_codec"
  | .int => rt "int_codec"
  | .uint b => return s!"{← rt "uint_codec"}({b})"
  | .sint b => return s!"{← rt "sint_codec"}({b})"
  | .bounded false => rt "n53_codec"
  | .bounded true => rt "i53_codec"
  | .bool => rt "bool_codec"
  | .float => rt "float_codec"
  | .string => rt "string_codec"
  | .char => rt "char_codec"
  | .unit => rt "unit_codec"
  | .list t | .array t => return s!"{← rt "list_codec"}({← codecOf t})"
  | .option t => do
    let f := if t.nullable then "boxed_option_codec" else "option_codec"
    return s!"{← rt f}({← codecOf t})"
  | .except e a => return s!"{← rt "except_codec"}({← codecOf e}, {← codecOf a})"
  | .prod a b => return s!"{← rt "prod_codec"}({← codecOf a}, {← codecOf b})"
  | .map k .unit => return s!"{← rt "set_codec"}({← codecOf k})"
  | .map k v => return s!"{← rt "map_codec"}({← codecOf k}, {← codecOf v})"
  | .tmap k .unit => return s!"{← rt "tree_set_codec"}({← codecOf k})"
  | .tmap k v => return s!"{← rt "tree_map_codec"}({← codecOf k}, {← codecOf v})"
  | .named n [] => do useSymbol (← codecSymOf n)
  | .named n as => do return s!"{← useSymbol (← codecSymOf n)}({", ".intercalate (← as.mapM codecOf)})"
  | .var v => return ((← read).codecVars.lookup v).getD "None"
  | .fn .. | .index | .strBuf => return "None"

end

/-- The codec of `t`, checking what `r` refines (`Fin`'s bound, `Vector`'s
size) when it decodes. -/
partial def codecOfR (r : Refine) (t : Ty) : PM String := do
  match r, t with
  | .plain, t => codecOf t
  | .fin n, _ => return s!"{← rt "fin_codec"}({n})"
  | .vector n e, .array t => return s!"{← rt "vector_codec"}({← codecOfR e t}, {n})"
  | r, t =>
    let rs := match r with | .args rs => rs | _ => []
    let sub (i : Nat) (t : Ty) : PM String := codecOfR (rs.getD i .plain) t
    -- a string-keyed map is an object in the API encoding (a set is not)
    if let .map .string v := t then
      if (← read).api && !(v matches .unit) then return s!"{← rt "api_object_codec"}({← sub 1 v})"
    match t with
    | .list t | .array t => return s!"{← rt "list_codec"}({← sub 0 t})"
    | .option t =>
      let f := if t.nullable then "boxed_option_codec" else "option_codec"
      return s!"{← rt f}({← sub 0 t})"
    | .except e a => return s!"{← rt "except_codec"}({← sub 0 e}, {← sub 1 a})"
    | .prod a b => do
      let f := if (← read).api then "api_prod_codec" else "prod_codec"
      return s!"{← rt f}({← sub 0 a}, {← sub 1 b})"
    | .map k .unit => return s!"{← rt "set_codec"}({← sub 0 k})"
    | .map k v => return s!"{← rt "map_codec"}({← sub 0 k}, {← sub 1 v})"
    | .tmap k .unit => return s!"{← rt "tree_set_codec"}({← sub 0 k})"
    | .tmap k v => return s!"{← rt "tree_map_codec"}({← sub 0 k}, {← sub 1 v})"
    | .named n as@(_ :: _) =>
      return s!"{← useSymbol (← codecSymOf n)}({", ".intercalate (← as.zipIdx.mapM fun (a, i) => sub i a)})"
    | t => codecOf t

/-- `"key": <v.field, encoded>` -/
def encField (f : Field) : PM String := do
  let v := s!"v.{member f.name}"
  let e ← match f.ty with
    | .string | .bool | .char => pure v
    | t => pure s!"{← codecOf t}.encoder({v})"
  return s!"{strLit f.jsonKey}: {e}"

def decField (f : Field) : PM String := do
  -- a missing field of a nullable type is null in the API encoding (`api_decode_field`)
  let fn := if (← read).api then "api_decode_field" else "decode_field"
  return s!"{member f.name}={← rt fn}(o, path, {strLit f.jsonKey}, {← codecOfR f.refine f.ty})"

/-- `return <e>` at indentation `ind` (its first line unindented), or, when
constructor `ctor` of type `n` has invariants, `v = <e>`, a check of each
on `v` that raises, and `return v`. -/
def checkedReturn (n : Name) (ctor : String) (e : String) (ind : Nat) (v : String := "v") : PM String := do
  let chk ← ((← read).mod.checksOf n ctor).mapM fun (i, f, as) => do
    let args := ", ".intercalate (as.map fun a => s!"{v}.{member a}")
    return s!"{padOf ind}if not {← callee f}({args}):\n{padOf (ind + 1)}raise {← rt "DecodeError"}(path, {strLit i.message})\n"
  if chk.isEmpty then return s!"return {e}\n"
  return s!"{v} = {e}\n" ++ String.join chk ++ s!"{padOf ind}return {v}\n"

/-- `opn`, the items one per line at indentation `ind + 1`, `cls`. -/
def itemLines (opn cls : String) (items : List String) (ind : Nat) : String :=
  if items.isEmpty then opn ++ cls
  else opn ++ "\n" ++ String.join (items.map (padOf (ind + 1) ++ · ++ ",\n")) ++ padOf ind ++ cls

def tagTuple (tags : List String) : String :=
  s!"({", ".intercalate (tags.map strLit)}{if tags.length == 1 then "," else ""})"

/-- The local `encode` and `decode` of a codec of `d` (Python type `t`), and
`return rt.Codec(encode, decode)`. -/
def codecBody (d : TypeDecl) (tsName : String) (t : String) : PM String := do
  let codec ← rt (if (← read).api then "ApiCodec" else "Codec")
  let json ← rt "Json"
  let obj ← rt "decode_object"
  let (enc, dec) ← match d with
    | .struct _ _ fs =>
      let cls ← useSymbol d.name
      let what := strLit s!"{Leanto.withArticle tsName} (an object)"
      let decs ← fs.mapM decField
      let dec ← if fs.isEmpty then pure s!"        {obj}(j, path, {what})\n        {← checkedReturn d.name "" s!"{cls}()" 2}"
        else pure s!"        o = {obj}(j, path, {what})\n        {← checkedReturn d.name "" (itemLines s!"{cls}.unchecked(" ")" decs 2) 2}"
      pure (s!"        return {itemLines "{" "}" (← fs.mapM encField) 2}\n", dec)
    | .union n _ cs =>
      let arms ← cs.mapM fun c => do return (c, ← useSymbol (n ++ Name.mkSimple c.name))
      let encArm (c : Ctor) (ind : Nat) : PM String := do
        return s!"return {itemLines "{" "}" (s!"\"tag\": {strLit c.jsonTag}" :: (← c.fields.mapM encField)) ind}\n"
      let decArm (c : Ctor) (cls : String) (ind : Nat) : PM String := do
        -- (one name per constructor: mypy types a local by its first value)
        checkedReturn n c.name (itemLines (if c.fields.isEmpty then s!"{cls}(" else s!"{cls}.unchecked(") ")" (← c.fields.mapM decField) ind) ind
          s!"v_{Common.snake cls}"
      let what := strLit s!"{Leanto.withArticle tsName} (an object with a \"tag\")"
      let decTag := s!"{← rt "decode_tag"}(o, path, {strLit tsName}, {tagTuple (cs.map (·.jsonTag))})"
      let mut enc := ""
      let mut dec := s!"        o = {obj}(j, path, {what})\n"
      match arms.reverse with
      | [] => pure ()
      | (lc, lcls) :: rest =>
        dec := dec ++ (if rest.isEmpty then s!"        {decTag}\n" else s!"        tag = {decTag}\n")
        for (c, cls) in rest.reverse do
          enc := enc ++ s!"        if isinstance(v, {cls}):\n            {← encArm c 3}"
          dec := dec ++ s!"        if tag == {strLit c.jsonTag}:\n            {← decArm c cls 3}"
        enc := enc ++ s!"        {← encArm lc 2}"
        dec := dec ++ s!"        {← decArm lc lcls 2}"
      pure (enc, dec)
    | .enum .. => pure ("", "")
  return s!"    def encode(v: {t}) -> {json}:\n{enc}\n    def decode(j: object, path: str) -> {t}:\n{dec}\n" ++
    s!"    return {codec}(encode, decode)\n"

def codecDecl (d : TypeDecl) : PM String := do
  let tsName := Common.declIdent (← read).module d.name
  let name ← useSymbol (← codecSymOf d.name)
  let codec ← rt "Codec"
  let doc := if (← read).api then s!"API JSON codec of `{tsName}` (Lean `{d.name}`, docs/proposals/api-json.md)."
    else s!"JSON codec of `{tsName}` (Lean `{d.name}`, docs/design.md §3.5)."
  match d, Common.params d with
  | .enum _ cs ts, _ =>
    return s!"{name}: {codec}[{← useSymbol d.name}] = {← rt "enum_codec"}({strLit tsName}, {tagTuple (cs.map (enumTag cs ts))})\n\"\"\"{doc}\"\"\"\n"
  | _, [] =>
    let t ← useSymbol d.name
    let body ← codecBody d tsName t
    return s!"def _{name}() -> {codec}[{t}]:\n{body}\n\n{name}: {codec}[{t}] = _{name}()\n\"\"\"{doc}\"\"\"\n"
  | _, ps =>
    let t ← ty (.named d.name (ps.map .var))
    let body ← withReader ({ · with codecVars := ps.map fun p => (p, codecVar p) }) (codecBody d tsName t)
    let args ← ps.mapM fun p => return s!"{codecVar p}: {codec}[{← typeVarM p}]"
    return s!"def {name}{← typeParams ps}({", ".intercalate args}) -> {codec}[{t}]:\n    \"\"\"{doc}\"\"\"\n\n{body}"

/-! ## Workflow trace recorders (docs/workflows.md, proposals/recorders.md) -/

/-- The trace recorder of workflow `f` (its `Common.workflows` types `args`):
`workflow_recorder()`, a `rt.WorkflowRecorder` over the workflow's `start`
and `resume`, with the codecs of its input, step and response. -/
def recorderDecl (f : FnDecl) (args : List Ty) : PM String := do
  let [i, s, r, p, a] := args | return ""
  let step : Ty := .named `Leanto.Step [s, r, a]
  let name ← useSymbol (recorderSym f.name)
  let wf ← useSymbol f.name
  let recorder ← rt "WorkflowRecorder"
  let tys := s!"{← ty i}, {← ty s}, {← ty p}, {← ty step}"
  let codecs := s!"{← codecOf i}, {← codecOf step}, {← codecOf p}"
  return s!"def {name}() -> {recorder}[{tys}]:\n" ++
    s!"    \"\"\"A recorder of the workflow `{f.name}` (docs/workflows.md): its `start`\n" ++
    s!"    and `resume`, recording the trace `leanto replay` reads.\"\"\"\n" ++
    s!"    w = {wf}()\n" ++
    s!"    return {recorder}({strLit f.name.toString}, w.start, w.resume, {codecs})\n"

/-! ## Import and `__all__` order (ruff's I001 and RUF022) -/

/-- Natural order: runs of digits compare as numbers (`wrap8 < wrap64`). -/
partial def natCmp : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a@(x :: xs), b@(y :: ys) =>
    if x.isDigit && y.isDigit then
      let (da, ra) := a.span Char.isDigit
      let (db, rb) := b.span Char.isDigit
      match compare (String.ofList da).toNat! (String.ofList db).toNat! with
      | .eq => natCmp ra rb
      | o => o
    else if x == y then natCmp xs ys
    else compare x y

/-- isort's kinds of names: constants (`MAX`, `P_`), classes (`Box`), the rest. -/
def nameRank (s : String) : Nat :=
  if s.length > 1 && s.any Char.isUpper && !s.any Char.isLower then 0
  else if s.front.isUpper then 1 else 2

/-- The order of the names of one `from … import` (case-insensitive). -/
def importLt (a b : String) : Bool :=
  match compare (nameRank a) (nameRank b) with
  | .lt => true
  | .gt => false
  | .eq => match natCmp a.toLower.toList b.toLower.toList with
    | .eq => natCmp a.toList b.toList == .lt
    | o => o == .lt

/-- The order of `__all__` (RUF022: case-sensitive). -/
def allLt (a b : String) : Bool :=
  match compare (nameRank a) (nameRank b) with
  | .lt => true
  | .gt => false
  | .eq => natCmp a.toList b.toList == .lt

/-- `from <src> import …` lines, in isort's order: furthest package first
(`...` before `..` before `.`), then by module, then by first name; a long
one wrapped as ruff wraps it (88 columns). -/
def importLines (froms : Std.HashMap String (List String × List (String × String))) : List String := Id.run do
  let mut stmts : Array ((Nat × String × String) × String) := #[]
  for (src, (plain, as)) in froms.toList do
    let nDots := (src.toList.takeWhile (· == '.')).length
    let modName := (src.drop nDots).toString.toLower
    let plain := plain.eraseDups.toArray.qsort importLt |>.toList
    if let some first := plain.head? then
      let line := s!"from {src} import {", ".intercalate plain}"
      let line := if line.length <= 88 then line
        else s!"from {src} import (\n" ++ String.join (plain.map fun n => s!"    {n},\n") ++ ")"
      stmts := stmts.push ((nDots, modName, first), line)
    for (n, a) in as.eraseDups do
      stmts := stmts.push ((nDots, modName, n), s!"from {src} import {n} as {a}")
  let lt (x y : (Nat × String × String) × String) : Bool :=
    let ((d1, m1, f1), _) := x
    let ((d2, m2, f2), _) := y
    if d1 != d2 then d1 > d2
    else match natCmp m1.toList m2.toList with
      | .eq => importLt f1 f2
      | o => o == .lt
  return (stmts.qsort lt).toList.map (·.2)

/-- The file of a Lean module, relative to the output root. A module that
also has submodules is its package's `__init__.py`. -/
def modulePath (dirs : Std.HashSet String) (m : Name) : String :=
  let p := "/".intercalate (moduleParts m)
  if dirs.contains p then p ++ "/__init__.py" else p ++ ".py"

/-- `from <dots><pkg> import <name>` parts for importing module `toM` from
the file `fromPath`. -/
def relFrom (fromPath : String) (dirs : Std.HashSet String) (toM : Name) : String × String :=
  let dots := String.ofList (List.replicate ((fromPath.toList.filter (· == '/')).length + 1) '.')
  let parts := moduleParts toM
  let p := "/".intercalate parts
  if dirs.contains p then (dots ++ ".".intercalate parts, "") -- a package: import its names
  else match parts.reverse with
    | last :: rest => (dots ++ ".".intercalate rest.reverse, last)
    | [] => (dots, "")

/-- What the call graph says about each function (`Ctx.cyclic`, `deepFns`, `split`). -/
structure Calls where
  cyclic : Std.HashSet Name := {}
  deepFns : Std.HashSet Name := {}
  split : Std.HashSet Name := {}

def printModule (m : Module) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl)
    (dirs : Std.HashSet String) (codable : Std.HashSet Name := {}) (calls : Calls := {}) (api : Bool := false) :
    String := Id.run do
  let path := modulePath dirs m.name
  let body : PM String := do
    let ts ← m.types.mapM typeDecl
    let fs ← m.fns.mapM fnDecl
    let cs ← (m.types.filter (codable.contains ·.name)).mapM codecDecl
    -- the API JSON codecs (`--json api`), after the canonical ones
    let acs : List String ← if api then
        withReader (fun c => { c with api := true }) ((m.types.filter (codable.contains ·.name)).mapM codecDecl)
      else pure []
    let rs ← (Common.workflows m codable.contains).mapM fun (f, args) => recorderDecl f args
    -- the checkers of host values, after the classes they name
    let st ← get
    let consts := st.checks.toList.map fun (n, e) => s!"{n} = {e}\n"
    let checks := if consts.isEmpty && st.checkDefs.isEmpty then [] else
      st.checkDefs.toList ++ (if consts.isEmpty then [] else [String.join consts])
    return "\n\n".intercalate (ts.flatten ++ checks ++ fs ++ cs ++ acs ++ rs)
  -- pass 1: which symbols of other modules are used
  let own : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
    if sym.module == m.name then s.insert sym.ident else s
  let ctx0 : Ctx := { module := m.name, symbols, types, globals := own.insertMany moduleLevel, mod := m,
                      cyclic := calls.cyclic, deepFns := calls.deepFns, split := calls.split }
  let (_, st0) := (body.run ctx0).run {}
  let ext := st0.external.toArray.qsort (fun a b => a.lt b) |>.toList
  let extSyms := ext.filterMap fun n => symbols[n]?.map (n, ·)
  -- a name is imported directly unless it clashes, else through its module
  let alias (mod : Name) : String :=
    let a := "_".intercalate (moduleParts mod)
    if own.contains a then a ++ "_" else a
  let clashes (n : Name) (s : Symbol) : Bool :=
    own.contains s.ident || moduleLevel.contains s.ident ||
      extSyms.any fun (n', s') => n' != n && s'.ident == s.ident
  let refs : Std.HashMap Name String := extSyms.foldl (init := {}) fun r (n, s) =>
    r.insert n (if clashes n s then s!"{alias s.module}.{s.ident}" else s.ident)
  let direct := extSyms.filter fun (n, s) => !clashes n s
  let aliased := (extSyms.filter fun (n, s) => clashes n s).map (·.2.module) |>.eraseDups
  let globals := ((own.insertMany moduleLevel).insertMany (direct.map (·.2.ident))).insertMany
    (aliased.map alias)
  -- pass 2
  let ctx : Ctx := { module := m.name, symbols, types, refs, globals, mod := m,
                     cyclic := calls.cyclic, deepFns := calls.deepFns, split := calls.split }
  let (body, st) := (body.run ctx).run {}
  -- imports
  let mut stdLines : Array String := #[]
  if st.std.contains "functools" then stdLines := stdLines.push "import functools"
  let abcs := ["Callable", "Mapping"].filter st.std.contains
  if !abcs.isEmpty then stdLines := stdLines.push s!"from collections.abc import {", ".intercalate abcs}"
  let dcs := ["dataclass", "replace"].filter st.std.contains
  if !dcs.isEmpty then stdLines := stdLines.push s!"from dataclasses import {", ".intercalate dcs}"
  let typing := ["Literal", "cast", "override"].filter st.std.contains
  if !typing.isEmpty then stdLines := stdLines.push s!"from typing import {", ".intercalate typing}"
  let dots := String.ofList (List.replicate ((path.toList.filter (· == '/')).length + 1) '.')
  -- per module imported from: plain names and `name as alias` pairs,
  -- printed the way ruff's isort rules (I001) order them
  let mut froms : Std.HashMap String (List String × List (String × String)) := {}
  let addPlain (m : Std.HashMap String (List String × List (String × String))) (src n : String) :=
    let (ps, as) := m.getD src ([], [])
    m.insert src (ps ++ [n], as)
  let addAs (m : Std.HashMap String (List String × List (String × String))) (src n a : String) :=
    if n == a then addPlain m src n
    else
      let (ps, as) := m.getD src ([], [])
      m.insert src (ps, as ++ [(n, a)])
  if st.usesRt then froms := addAs froms dots "leanto_rt" "rt"
  let usedMods := (st.external.toArray.filterMap (symbols[·]?.map (·.module))).toList.eraseDups
  let usedMods := usedMods.toArray.qsort (fun a b => moduleParts a < moduleParts b) |>.toList
  for mod in usedMods do
    let (pkg, last) := relFrom path dirs mod
    let names := direct.filter (fun (n, s) => s.module == mod && st.external.contains n) |>.map (·.2.ident)
    if !names.isEmpty then
      let src := if last.isEmpty then pkg else (if pkg.endsWith "." then pkg ++ last else pkg ++ "." ++ last)
      for n in names do froms := addPlain froms src n
    if aliased.contains mod && (st.external.toList.any fun n => (symbols[n]?.map (·.module == mod)).getD false) then
      if last.isEmpty then
        -- a package (`a/b/__init__.py`): import the package itself from its
        -- parent (`from ..a import b as a_b`), never its `__init__`
        let parts := moduleParts mod
        let parent := ".".intercalate parts.dropLast
        froms := addAs froms s!"{dots}{parent}" (parts.getLastD "") (alias mod)
      else
        froms := addAs froms pkg last (alias mod)
  let localLines := importLines froms
  let header := s!"# @generated by leanto from `{m.name}`. Do not edit.\nfrom __future__ import annotations\n"
  let groups := [stdLines.toList, localLines].filter (!·.isEmpty)
  let imports := String.join (groups.map fun g => "\n" ++ String.join (g.map (· ++ "\n")))
  -- `__all__`: what host code sees (`@[leanto]` declarations, the types
  -- their signatures use, and the codecs)
  let isPublic (n : Name) (sym : Symbol) : Bool :=
    match sym.kind with
    | .ctor => !m.isHidden n.getPrefix
    | _ =>
      if n.isStr && (n.getString! == "«leanto codec»" || n.getString! == "«leanto api codec»") then
        !m.isHidden n.getPrefix
      else if n.isStr && n.getString! == "«leanto recorder»" then !m.isHidden n.getPrefix
      else if n.isStr && n.getString! == "«leanto unchecked»" then false
      else !m.isHidden n
  let pub := symbols.toList.filterMap fun (n, sym) =>
    if sym.module == m.name && isPublic n sym then some sym.ident else none
  let pub := pub.eraseDups.toArray.qsort allLt |>.toList
  let all := s!"__all__: list[str] = [{", ".intercalate (pub.map fun i => s!"\"{i}\"")}]\n"
  header ++ imports ++ "\n" ++ all ++ "\n\n" ++ body

mutual
/-- The functions an expression calls, lambdas included. -/
partial def callsE (acc : Std.HashSet Name) : IR.Expr → Std.HashSet Name
  | .call f as => as.foldl callsE (acc.insert f)
  | .prim _ as => as.foldl callsE acc
  | .apply f as => as.foldl callsE (callsE acc f)
  | .field x _ => callsE acc x
  | .construct _ _ as => as.foldl (fun a (_, x) => callsE a x) acc
  | .lambda _ _ b => callsB acc b
  | .var _ | .lit _ => acc

partial def callsB (acc : Std.HashSet Name) (b : List Stmt) : Std.HashSet Name :=
  b.foldl (init := acc) fun acc st => match st with
    | .let_ _ _ x | .var_ _ _ x | .return_ x => callsE acc x
    | .assign ts => ts.foldl (fun a (_, x) => callsE a x) acc
    | .match_ x _ arms d =>
      let acc := arms.foldl (fun a (.mk _ _ b) => callsB a b) (callsE acc x)
      match d with | some b => callsB acc b | none => acc
    | .if_ c t e => callsB (callsB (callsE acc c) t) e
    | .loop b => callsB acc b
    | _ => acc
end

/-- Tarjan's strongly connected components: the functions on a cycle. -/
partial def cyclicFns (graph : Std.HashMap Name (Array Name)) : Std.HashSet Name := Id.run do
  let nodes := graph.toArray.map (·.1)
  let rec visit (v : Name) : StateM (Std.HashMap Name Nat × Std.HashMap Name Nat × Array Name ×
      Std.HashSet Name × Nat × Std.HashSet Name) Unit := do
    let (idx, low, stack, onStack, next, out) ← get
    set (idx.insert v next, low.insert v next, stack.push v, onStack.insert v, next + 1, out)
    for w in graph.getD v #[] do
      if !graph.contains w then continue
      let (idx, _, _, onStack, _, _) ← get
      if !idx.contains w then
        visit w
        let (idx, low, stack, onStack, next, out) ← get
        set (idx, low.insert v (min (low.getD v 0) (low.getD w 0)), stack, onStack, next, out)
      else if onStack.contains w then
        let (_, low, stack, onStack', next, out) ← get
        set (idx, low.insert v (min (low.getD v 0) (idx.getD w 0)), stack, onStack', next, out)
    let (idx, low, stack, onStack, next, out) ← get
    if low.getD v 0 == idx.getD v 0 then
      let mut stack := stack
      let mut onStack := onStack
      let mut comp : Array Name := #[]
      repeat
        match stack.back? with
        | none => break
        | some w =>
          stack := stack.pop
          onStack := onStack.erase w
          comp := comp.push w
          if w == v then break
      let selfLoop := (graph.getD v #[]).contains v
      let out := if comp.size > 1 || selfLoop then comp.foldl (·.insert ·) out else out
      set (idx, low, stack, onStack, next, out)
  let mut st : Std.HashMap Name Nat × Std.HashMap Name Nat × Array Name × Std.HashSet Name × Nat ×
    Std.HashSet Name := ({}, {}, #[], {}, 0, {})
  for v in nodes do
    if !st.1.contains v then
      st := ((visit v).run st).2
  return st.2.2.2.2.2

/-- The call graph's facts the printer needs (`Calls`). -/
def callFacts (mods : Array Module) : Calls := Id.run do
  let fns := mods.flatMap (·.fns.toArray)
  let entries : Std.HashSet Name := mods.foldl (init := {}) fun s m =>
    m.fns.foldl (init := s) fun s f => if f.exported && !m.isHidden f.name then s.insert f.name else s
  let graph : Std.HashMap Name (Array Name) := fns.foldl (init := {}) fun g f =>
    g.insert f.name (callsB {} f.body).toArray
  let cyclic := cyclicFns graph
  -- the functions that reach a cycle: backwards from it
  let mut callers : Std.HashMap Name (Array Name) := {}
  for (f, gs) in graph do
    for g in gs do
      callers := callers.insert g ((callers.getD g #[]).push f)
  let mut deep := cyclic
  let mut todo := cyclic.toList
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      for f in callers.getD g #[] do
        if !deep.contains f then
          deep := deep.insert f
          todo := f :: todo
  -- exported functions that generated code calls and that check something
  let split := fns.foldl (init := {}) fun s f =>
    if entries.contains f.name && callers.contains f.name && (deep.contains f.name || f.params.any (!·.2 matches .unit))
    then s.insert f.name else s
  return { cyclic, deepFns := deep, split }

/-- `ruff.toml` at the root of the generated package. Ruff takes the
nearest configuration file for each file it checks, so this one, not the
project's, applies to the generated code: ruff's default rules (which
the code and the runtime pass; bin/test's py lane checks), whatever rule
set or line length the project chose, and no `ruff format`, whose layout
the printer does not reproduce (samples/Python F8). -/
def ruffConfig : String :=
  "# @generated by leanto. Do not edit.\n" ++
  "# The code generated here passes ruff's default rules. This file keeps a\n" ++
  "# project's own rule set and line length from applying to it, and\n" ++
  "# `ruff format` from rewriting it (docs/python.md, \"Linters\").\n" ++
  "target-version = \"py312\"\n\n" ++
  "[format]\n" ++
  "exclude = [\"*\"]\n"

/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) (codecs := true) (api := false) : Array (String × String) := Id.run do
  -- types numbered where their identifiers collide (`P₁`, `P₂`: `P_`, `P_2`)
  let tids := Common.typeIdents mods
  let codable := if codecs then IR.codableTypes mods else {}
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut types : Std.HashMap Name TypeDecl := {}
  for m in mods do
    -- a declaration host code does not see, used only in its own module,
    -- is `_`-prefixed (Python's convention for private names)
    let priv (n : Name) : String := if m.isLocal n then "_" else ""
    let typeIds : Std.HashSet String := m.types.foldl (init := {}) fun s t =>
      s.insert (priv t.name ++ className (tids.getD t.name (Common.declIdent m.name t.name)))
    let mut ctorIds : Std.HashSet String := {}
    for t in m.types do
      let base := tids.getD t.name (Common.declIdent m.name t.name)
      let tid := priv t.name ++ className base
      symbols := symbols.insert t.name { module := m.name, ident := tid, kind := .type }
      types := types.insert t.name t
      if let .union n _ cs := t then
        for c in cs do
          -- a constructor class is always its type's name and its own
          -- (`Shape.circle` → `ShapeCircle`), so that it depends on nothing
          -- else in the module: adding a constructor to another type never
          -- renames it (samples/Python F6). Only a name that is really
          -- taken, by a type (`structure ShapeCircle`) or another type's
          -- constructor (`A.bC`, `AB.c`), gets a `_`.
          let mut cid := priv n ++ className (base ++ Common.constName c.name)
          while typeIds.contains cid || ctorIds.contains cid do cid := cid ++ "_"
          ctorIds := ctorIds.insert cid
          symbols := symbols.insert (n ++ Name.mkSimple c.name) { module := m.name, ident := cid, kind := .ctor }
    -- `CountBelow` and `countBelow` are both `count_below`: number one of
    -- them, exported (`@[leanto]`) functions keeping their names first
    let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
    let ids := IR.declIdents (fnIdent m.name) snakeId (order.map (·.name))
    for f in m.fns do
      let id := ids.getD f.name (fnIdent m.name f.name)
      let sid := snakeId id
      let sid := if sid.startsWith "_" then sid else priv f.name ++ sid
      symbols := symbols.insert f.name { module := m.name, ident := sid, kind := .fn }
    -- codecs: `line_item_codec`, a `_` added while it names something else
    let mut taken : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
      if sym.module == m.name then s.insert sym.ident else s
    for t in m.types do
      if codable.contains t.name then
        let base := Common.snake (Common.sanitize (tids.getD t.name (Common.declIdent m.name t.name)))
        let mut id := base ++ "_codec"
        while taken.contains id || taken.contains ("_" ++ id) do id := id ++ "_"
        taken := taken.insert id
        symbols := symbols.insert (codecSym t.name) { module := m.name, ident := id, kind := .fn }
        -- the API JSON codec: `line_item_api_codec` (docs/proposals/api-json.md)
        if api then
          let mut aid := base ++ "_api_codec"
          while taken.contains aid || taken.contains ("_" ++ aid) do aid := aid ++ "_"
          taken := taken.insert aid
          symbols := symbols.insert (apiCodecSym t.name) { module := m.name, ident := aid, kind := .fn }
  -- `<name>_unchecked`: an exported function without its checks
  let calls := callFacts mods
  for m in mods do
    let mut taken : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
      if sym.module == m.name then s.insert sym.ident else s
    for f in m.fns do
      if calls.split.contains f.name then
        let base := (symbols[f.name]?.map (·.ident)).getD (snakeId f.name.toString)
        let mut id := base ++ "_unchecked"
        while taken.contains id do id := id ++ "_"
        taken := taken.insert id
        symbols := symbols.insert (uncheckedSym f.name) { module := m.name, ident := id, kind := .fn }
  -- a trace recorder per workflow (Common.workflows): `workflow_recorder`
  for m in mods do
    let mut taken : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
      if sym.module == m.name then s.insert sym.ident else s
    for (f, _) in Common.workflows m codable.contains do
      let base := (symbols[f.name]?.map (·.ident)).getD (snakeId f.name.toString)
      let mut id := base ++ "_recorder"
      while taken.contains id do id := id ++ "_"
      taken := taken.insert id
      symbols := symbols.insert (recorderSym f.name) { module := m.name, ident := id, kind := .fn }
  -- every proper prefix of a module path is a package directory
  let mut dirs : Std.HashSet String := {}
  for m in mods do
    let parts := moduleParts m.name
    for k in [1:parts.length] do
      dirs := dirs.insert ("/".intercalate (parts.take k))
  let mut files := mods.map fun m => (modulePath dirs m.name, printModule m symbols types dirs codable calls api)
  let initHeader := "# @generated by leanto. Do not edit.\n"
  let hasInit := files.map (·.1)
  for d in dirs.toArray.qsort (· < ·) do
    if !hasInit.contains (d ++ "/__init__.py") then
      files := files.push (d ++ "/__init__.py", initHeader)
  -- the generated code needs 3.12 (`type X = …`, `class C[T]`): say so
  -- rather than fail with a SyntaxError in some module (audit/py F14)
  files := files.push ("__init__.py", initHeader ++ "import sys\n\n" ++
    "if sys.version_info < (3, 12):  # noqa: UP036 (ruff.toml's target is 3.12)\n" ++
    "    raise ImportError(\"code generated by leanto needs Python 3.12 or later\")\n")
  files := files.push ("py.typed", "")
  files := files.push ("ruff.toml", ruffConfig)
  return files.push ("leanto_rt.py", if api then runtimeSource else runtimeCanonical)

end Leanto.Backend.Python
