import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Backend.Common
import Leanto.Backend.PyAst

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

Every function body is built as a syntax tree (`Ast.PStmt`,
Leanto/Backend/PyAst.lean: one node per IR construct, spelled by a template
over its children) and printed from it; a form the tree cannot express is
refused with a location and a reason (`refuse`), never printed another way.

Python specifics the printer has to respect:
- A lambda is a single expression. A multi-statement lambda becomes a local
  `def` printed just before the statement that uses it (`let f := fun …`
  always does, PEP 8 E731), and so does a function value passed to a runtime
  function (`rt.map_list`, `rt.foldl`: typed parameters, which pyright would
  otherwise infer from the generic signature, losing literal types).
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
  /-- Functions whose calls may recurse (they reach a cycle). -/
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
  /-- Printing a type as host code sees it (`tyH`): a `List` as a tuple, an `Option` as
  `T | None` (boxed in `rt.Some` where `T` can be `None`), a user type as its host
  class. Inside generated code (`false`) they are the Core IR's values (`rt.List`,
  `rt.Some[T] | None`, the internal twin of a user type: runtime/py, "Lists and
  options"). -/
  host : Bool := false
  /-- The user types whose values differ inside generated code from host code (a field
  holds a list or an option): each has an internal twin class (`convTypes`). -/
  conv : Std.HashSet Name := {}
  /-- The exported functions whose signature differs inside generated code: each has
  an internal twin, which generated code calls. -/
  twins : Std.HashSet Name := {}
  /-- Every function's type parameters, parameter types and result type. -/
  sigs : Std.HashMap Name (List String × List Ty × Ty) := {}
  /-- The second pass: the internal twins the first named (a union's alias is written
  only if something names it: ruff PYI047). -/
  twinsUsed : Option (Std.HashSet Name) := none
  /-- The result type of the function (or function value) whose body is being built:
  a `return` binds its value at it (`Eval.coerce`). -/
  ret : Ty := .unit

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
  /-- Why the function being printed cannot be (a form the tree has no node or
  spelling for): `gen` refuses it with its location. -/
  errors : Array String := #[]
  /-- The function being printed: its locals' Python names (`FnDecl.uniqueLocals`'s
  renaming, applied when printing: the tree keeps the IR's names). -/
  rename : Std.HashMap String String := {}
  /-- Each function's tree, its Python name and its body's canonical form
  (tests/py-ast), and the refusals, `<function>\t<why>`. -/
  trees : Array (Ast.PFn × String × String) := #[]
  refusals : Array String := #[]
  /-- The module-level functions converting values between host code's forms and
  generated code's (`convFn`): by key, their names, and their text. -/
  convNames : Std.HashMap String String := {}
  convDefs : Array String := #[]
  /-- The user types whose internal twin a type names (`ty`). -/
  usedTwins : Std.HashSet Name := {}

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

/-- A function generated code calls: an exported function's internal twin when it has
one (`Ctx.twins`), else its `<name>_unchecked` when it has one (`Ctx.split`). -/
def callee (n : Name) : PM String := do
  let ctx ← read
  if ctx.twins.contains n then useSymbol (.str n "«leanto internal»")
  else if ctx.split.contains n then useSymbol (.str n "«leanto unchecked»") else useSymbol n

def rt (f : String) : PM String := do
  modify fun st => { st with usesRt := true }
  return s!"rt.{f}"

def useStd (n : String) : PM String := do
  modify fun st => { st with std := st.std.insert n }
  return n

def localId (n : String) : PM String := do
  if let some r := (← get).rename[n]? then return r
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

/-- A local name not taken in the function being printed: `base`, `base2`, … -/
def freshName (base : String) : PM String := do
  let taken := (← get).taken
  let mut k := 1
  let mut n := base
  while taken.contains n do
    k := k + 1
    n := s!"{base}{k}"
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

/-- The symbol of the internal twin of a user type, or of an exported function, whose
values or signature differ inside generated code (`Ctx.conv`, `Ctx.twins`). -/
def twinName (n : Name) : Name := .str n "«leanto internal»"

partial def ty : Ty → PM String
  | .nat | .int | .uint _ | .sint _ | .index => return "int"
  | .bounded _ => return "int"
  | .float => return "float"
  | .bool => return "bool"
  | .string | .char => return "str"
  | .strBuf => return "list[str]"
  | .unit => return "None"
  | .array t => return s!"tuple[{← ty t}, ...]"
  | .list t => do
    if (← read).host then return s!"tuple[{← ty t}, ...]"
    return s!"{← rt "List"}[{← ty t}]"
  | .option t => do
    -- host code: an `Option` of a nullable type boxes its value (IR.lean, "Nested
    -- `Option`"); generated code: every `Option` is `rt.Some(v)` or `None`
    if t.nullable || !(← read).host then return s!"{← rt "Some"}[{← ty t}] | None"
    return s!"{← ty t} | None"
  | .except e a => return s!"{← rt "Except"}[{← ty e}, {← ty a}]"
  | .prod a b => return s!"tuple[{← ty a}, {← ty b}]"
  | .map k v => return s!"{← useStd "Mapping"}[{← ty k}, {← ty v}]"
  | .tmap k v => return s!"{← rt "TreeMap"}[{← ty k}, {← ty v}]"
  | .fn as r => return s!"{← useStd "Callable"}[[{", ".intercalate (← as.mapM ty)}], {← ty r}]"
  | .named n as => do
    let ctx ← read
    let twin := !ctx.host && ctx.conv.contains n
    if twin then modify fun st => { st with usedTwins := st.usedTwins.insert n }
    let id ← useSymbol (if twin then twinName n else n)
    if as.isEmpty then return id
    return s!"{id}[{", ".intercalate (← as.mapM ty)}]"
  | .var n => typeVarM n

/-- `t` as host code sees it (`Ctx.host`). -/
def tyH (t : Ty) : PM String := withReader ({ · with host := true }) (ty t)

/-- The class of constructor `c` of union `n` (structure: `c = ""`) inside generated code
(`host = false`: its twin when the type has one) or in host code. -/
def classOf (n : Name) (c : String) (host : Bool) : PM String := do
  let base := if c.isEmpty then n else n ++ Name.mkSimple c
  if !host && (← read).conv.contains n then useSymbol (twinName base) else useSymbol base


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

/-! ## Kinds: which sequences are lists, which arrays

Inside generated code a `List` is a chain of cons cells and an `Array` a tuple
(runtime/py, "Lists and options"). The IR's list primitives apply to both and keep
the kind of their sequence (`EvalPrim`, `seqOf`); a binding converts its value to
the kind its type says (`Eval.coerce`, at a `let`, a `var`, a parameter and a
`return`). The printer follows the types: a primitive on a sequence it knows is an
array keeps the tuple spellings, one on a list or a sequence of unknown kind calls
the runtime's function of the primitive's own name, which dispatches as `seqOf`
does. -/

partial def unifyTy (s : List (String × Ty)) : Ty → Ty → List (String × Ty)
  | .var n, t => if (s.lookup n).isSome then s else (n, t) :: s
  | .list a, .list b | .array a, .array b | .option a, .option b => unifyTy s a b
  | .except a b, .except c d | .prod a b, .prod c d | .map a b, .map c d | .tmap a b, .tmap c d =>
    unifyTy (unifyTy s a c) b d
  | .fn as r, .fn bs r2 => (as.zip bs).foldl (fun s (a, b) => unifyTy s a b) (unifyTy s r r2)
  | .named n as, .named m bs => if n == m then (as.zip bs).foldl (fun s (a, b) => unifyTy s a b) s else s
  | _, _ => s

partial def hasTyVar : Ty → Bool
  | .var _ => true
  | .list t | .array t | .option t => hasTyVar t
  | .except a b | .prod a b | .map a b | .tmap a b => hasTyVar a || hasTyVar b
  | .fn as r => as.any hasTyVar || hasTyVar r
  | .named _ as => as.any hasTyVar
  | _ => false

/-- The fields of a structure, or of each constructor of a union, at type
arguments `args`. -/
def declFields (d : TypeDecl) (args : List Ty) : List (String × List Field) :=
  let inst (ps : List String) (fs : List Field) := fs.map fun f => { f with ty := substTy (ps.zip args) f.ty }
  match d with
  | .struct _ ps fs => [("", inst ps fs)]
  | .union _ ps cs => cs.map fun c => (c.name, inst ps c.fields)
  | .enum .. => []

/-- The type parameters of a declaration. -/
def declParams : TypeDecl → List String
  | .struct _ ps _ | .union _ ps _ => ps
  | .enum .. => []

/-- The type of `e`, as far as the printer sees (locals, fields, calls, the
primitives whose result type follows from their arguments'). -/
partial def typeOf (e : IR.Expr) : PM (Option Ty) := do
  match e with
  | .var n => return (← get).locals[n]?
  | .lit (.nat _) => return some .nat
  | .lit (.str _) => return some .string
  | .lit (.char _) => return some .char
  | .lit (.bool _) => return some .bool
  | .lit .unit => return some .unit
  | .lit (.float _) => return some .float
  | .lit (.sint b _) => return some (.sint b)
  | .field b f =>
    match ← typeOf b with
    | some (.named n args) =>
      match (← read).types[n]? with
      | some d@(.struct ..) =>
        return (((declFields d args).head?.map (·.2)).getD [] |>.find? (·.name == f)).map (·.ty)
      | _ => return none
    | _ => return none
  | .call f as =>
    let some (_, ps, r) := (← read).sigs[f]? | return none
    if !hasTyVar r then return some r
    let ats ← as.mapM typeOf
    let s := (ps.zip ats).foldl (fun s (p, a) => match a with
      | some a => unifyTy s p a
      | none => s) []
    let r := substTy s r
    return if hasTyVar r then none else some r
  | .construct t _ _ => return some (.named t [])
  | .apply f _ => match ← typeOf f with
    | some (.fn _ r) => return some r
    | _ => return none
  | .lambda ps r _ => return some (.fn (ps.map (·.2)) r)
  | .prim op as =>
    match op, as with
    | .prod_fst, [p] => return match ← typeOf p with | some (.prod a _) => some a | _ => none
    | .prod_snd, [p] => return match ← typeOf p with | some (.prod _ b) => some b | _ => none
    | .option_some, [x] => return (← typeOf x).map .option
    | .option_get_d, [o, _] => return match ← typeOf o with | some (.option t) => some t | _ => none
    | .list_head_d, [xs, _] | .array_get_d, [xs, _, _] | .array_get, [xs, _] | .list_get_bang, [_, xs, _]
    | .list_at, [xs, _] =>
      return match ← typeOf xs with | some (.list t) | some (.array t) => some t | _ => none
    | .list_head, [xs] | .list_last, [xs] =>
      return match ← typeOf xs with | some (.list t) | some (.array t) => some (.option t) | _ => none
    | .map_get, [m, _] => return match ← typeOf m with | some (.map _ v) => some (.option v) | _ => none
    | .map_get_d, [m, _, _] | .map_get_present, [m, _] =>
      return match ← typeOf m with | some (.map _ v) => some v | _ => none
    | .list_map, [.lambda _ r _, xs] | .list_filter_map, [.lambda _ (.option r) _, xs] =>
      return match ← typeOf xs with
        | some (.array _) => some (.array r)
        | some (.list _) => some (.list r)
        | _ => none
    | .list_filter, [_, xs] | .list_reverse, [xs] | .list_take, [_, xs] | .list_dropn, [_, xs]
    | .list_cons, [_, xs] | .list_erase_idx, [xs, _] | .list_drop, [xs, _] | .list_merge_sort, [xs, _]
    | .array_push, [xs, _] | .array_set, [xs, _, _] | .array_own, [xs] | .array_freeze, [xs] =>
      typeOf xs
    | .list_append, [a, b] => do
      match ← typeOf a with
      | some t => return some t
      | none => typeOf b
    | .panic_unless, [_, _, v] => typeOf v
    | .array_to_list, [xs] => return match ← typeOf xs with
      | some (.array t) => some (.list t)
      | some (.list t) => some (.array t)
      | _ => none
    | _, _ => return none

/-- The elements of a list literal (`a :: b :: []`), if `e` is one. -/
partial def listLit : IR.Expr → Option (List IR.Expr)
  | .prim .list_nil [] => some []
  | .prim .list_cons [h, t] => (listLit t).map (h :: ·)
  | _ => none

/-- Is `e` an array (`some true`) or a list (`some false`), as far as the printer sees
(the IR's list primitives keep the kind of their sequence, `seqOf`)? -/
partial def kindOf (e : IR.Expr) : PM (Option Bool) := do
  let ofTy : Option Ty → Option Bool
    | some (.array _) => some true
    | some (.list _) => some false
    | _ => none
  match e with
  | .prim op as =>
    match op, as with
    | .list_nil, [] | .list_range, _ | .list_replicate, _ | .list_zip, _ | .string_to_list, _
    | .string_split_on, _ | .map_keys, _ | .map_values, _ | .map_to_list, _ | (IR.Prim.tmap .to_list), _
    | (IR.Prim.tmap .keys), _ | (IR.Prim.tmap .values), _
    | .list_drop, _ | .stack_new, _ | .stack_push, _ | .stack_pop, _ => return some false
    | .array_to_list_aux, _
    | .array_empty, _ | .array_push, _ | .array_set, _ | .array_extract, _ | .array_filter, _
    | .array_modify, _ | .array_erase_idx_bang, _ | .array_set_owned, _ | .array_push_owned, _
    | .string_to_utf8, _ => return some true
    | .list_cons, [_, t] | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t]
    | .list_map, [_, t] | .list_map_idx, [_, t] | .list_filter, [_, t] | .list_filter_map, [_, t]
    | .list_erase_idx, [t, _] | .list_zip_idx, [t, _] | .list_merge_sort, [t, _]
    | .list_zip_with, [_, t, _] | .array_own, [t] | .array_freeze, [t] => kindOf t
    | .list_append, [a, b] =>
      match ← kindOf a, ← kindOf b with
      | some true, some true => return some true
      | some false, _ | _, some false => return some false
      | _, _ => return none
    | .array_to_list, [t] => return (← kindOf t).map (!·)
    | .panic_unless, [_, _, v] => kindOf v
    | _, _ => return ofTy (← typeOf e)
  -- a call: its signature's result, whatever its type variables are
  | .call f _ => match (← read).sigs[f]? with
    | some (_, _, r) => return ofTy (some r)
    | none => return none
  | _ => return ofTy (← typeOf e)


/-! ## Function bodies: the tree (Leanto/Backend/PyAst.lean)

Every body is built as a tree, then printed from it (`Ast.bodyText`). A node
is the IR construct it stands for; its spelling is a template over its
children (`PyE`). A form the tree has no node or spelling for is refused
(`refuse`): the function is not written, and `gen` names it with a reason. -/

/-- Refuse the function being printed: `gen` reports `why` at its location. -/
def refuse (why : String) : PM Unit :=
  modify fun st => { st with errors := st.errors.push why }

def H (i : Nat) (p : Nat) : PyE := .hole [i] p
def A (s : String) : PyE := .atom s

/-- `rt.<f>(a, b, …)` over the node's `n` children. -/
def rtCall (f : String) (n : Nat) : PM PyE := do return PyE.callN (← rt f) n

/-- `<f>(a, b, …)` over the node's `n` children. -/
def plainCall (f : String) (n : Nat) : PyE := PyE.callN f n

/-- Does an expression make a function value printed as a local `def`
(which an inline `lambda` cannot hold: the `def` could not see the lambda's
parameters)? -/
partial def needsHoist : Ast.PExpr → Bool
  | .lam _ _ _ (.def_ ..) => true
  | .lam _ _ [.ret b] (.inline _) => needsHoist b
  | .lam .. => false
  | e => (Ast.kidsOf e).any needsHoist

mutual
partial def ex (e : IR.Expr) : PM Ast.PExpr := exprP e

partial def exs (as : List IR.Expr) : PM (List Ast.PExpr) := as.mapM exprP

/-- A fold's initial value. A fresh empty builder (Leanto/InPlace.lean) is
cast to the accumulator's type: pyright infers the step function's types
from it, and `()` says nothing about the elements. The cast is spelling
(`typing.cast` returns its argument). -/
partial def foldInitSp (f init : IR.Expr) (i : Nat) : PM PyE := do
  let types := (← read).types
  let rec empty : IR.Expr → Bool
    | .prim .list_nil [] | .prim .array_empty _ | .prim .option_none [] => true
    | .prim .array_own [e] | .prim .array_to_list [e] => empty e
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
  | some t =>
    if empty init then return .cat [A s!"{← useStd "cast"}({strLit (← ty t)}, ", H i 1, A ")"] 16
    else return H i 1
  | none => return H i 1

/-- The `def` line of a local function: its parameters, the locals of
enclosing loops it captures as default arguments (fixed when it is made: a
`while` body is no scope), its result. -/
partial def defSig (name : String) (ps : List (String × Ty)) (ret : Ty) (body : List Stmt) : PM String := do
  let ctx ← read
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
  return s!"def {name}({", ".intercalate (ps' ++ caps)}) -> {← ty ret}:"

/-- A function value as a local `def` named `name`. -/
partial def defLam (name : String) (ps : List (String × Ty)) (ret : Ty) (body : List Stmt) : PM Ast.PExpr := do
  let sig ← defSig name ps ret body
  let b ← withReader ({ · with loopBound := {}, ret }) (blockT body)
  return .lam ps ret b (.def_ name sig)

/-- A function value: `f` for `fun x y => f x y`, a `lambda` when its body is
one expression and it captures no loop state, else a local `def` printed
before the statement. -/
partial def fnValue (ps : List (String × Ty)) (ret : Ty) (body : List Stmt) (inline : Bool := true) :
    PM Ast.PExpr := do
  let ctx ← read
  let captures := (countBlock none {} body).toList.any fun (n, _) =>
    ctx.loopBound.contains n && !ps.any (·.1 == n)
  match body with
  | [.return_ (.call f as)] =>
    let isParam (p : String × Ty) (a : IR.Expr) : Bool := match a with | .var v => v == p.1 | _ => false
    if !ps.isEmpty && as.length == ps.length && (ps.zip as).all (fun (p, a) => isParam p a) then
      let b ← withReader ({ · with ret }) (blockT body)
      return .lam ps ret b (.ref (← callee f))
  | _ => pure ()
  match body with
  | [.return_ e] =>
    if inline && !captures then
      let s0 ← get
      let names ← ps.mapM fun (n, t) => do addLocal n t; localId n
      let b ← bindE ret e
      if !needsHoist b then
        let head := if names.isEmpty then "lambda" else s!"lambda {", ".intercalate names}"
        return .lam ps ret [.ret b] (.inline head)
      set s0
  | _ => pure ()
  defLam (← freshFn) ps ret body

/-- `e` where a value of type `want` is bound (a `let`, a `var`, an argument, a
`return`): the IR's evaluator turns a list into an array there and back
(`Eval.coerce`), and so does the spelling, unless the printer knows the kinds agree. -/
partial def bindE (want : Ty) (e : IR.Expr) : PM Ast.PExpr := do
  let v ← ex e
  match want with
  | .list _ =>
    match ← kindOf e with
    | some false => return v
    | some true => return .coerce want (← rtCall "list_of" 1) v
    | none => return .coerce want (← rtCall "as_list" 1) v
  | .array _ =>
    match ← kindOf e with
    | some true => return v
    | some false => return .coerce want (plainCall "tuple" 1) v
    | none => return .coerce want (← rtCall "as_array" 1) v
  | _ => return v

partial def exprP : IR.Expr → PM Ast.PExpr
  | .var n => return .var n (← localId n)
  | .lit l => match l with
    | .float b => return .lit l (.cat [A s!"{← rt "f64_from_bits"}(0x{bitsHex b})"] 16)
    | .nat n => return .lit l (A (toString n))
    | .str s => return .lit l (A (strLit s))
    | .char c => return .lit l (A (strLit (String.singleton c)))
    | .bool b => return .lit l (A (if b then "True" else "False"))
    | .unit => return .lit l (A "None")
    -- a negative literal binds as a unary minus (`(-5) ** 2`)
    | .sint _ n => return .lit l (if n < 0 then .cat [A (toString n)] 13 else A (toString n))
  | .call f as => do
    -- each argument is bound at its parameter's type (`Eval.coerce`)
    let args ← match (← read).sigs[f]? with
      | some (_, ps, _) => if ps.length == as.length then (ps.zip as).mapM fun (t, a) => bindE t a else exs as
      | none => exs as
    return .call f (PyE.callN (← callee f) as.length) args
  | .apply f as => do
    let args := (List.range as.length).map fun i => H (i + 1) 1
    let kids ← match ← typeOf f with
      | some (.fn ps _) => if ps.length == as.length then (ps.zip as).mapM fun (t, a) => bindE t a else exs as
      | _ => exs as
    return .apply (← ex f) (.cat ([H 0 16, A "("] ++ args.intersperse (A ", ") ++ [A ")"]) 16) kids
  | .field e f => return .field (← ex e) f (.cat [H 0 16, A s!".{member f}"] 16)
  | .construct t c fs => do
    let ctx ← read
    -- a field holds the kind its declared type says (`Array.replicate` is
    -- `list_replicate`, whose value is a list): converted as at a binding
    let ftys : List Field := match ctx.types[t]? with
      | some (.struct _ _ fs) => fs
      | some (.union _ _ cs) => ((cs.find? (·.name == c)).map (·.fields)).getD []
      | _ => []
    let kids ← fs.mapM fun (n, e) => do
      match ftys.find? (·.name == n) with
      | some f => return Ast.PField.mk n (← bindE f.ty e)
      | none => return Ast.PField.mk n (← ex e)
    let kw : List PyE := ((fs.mapIdx fun i p => [A s!"{member p.1}=", H i 1]).intersperse [A ", "]).flatten
    -- (an internal twin has no checks to skip)
    let twin := ctx.conv.contains t
    let newOf (cls : String) : PyE :=
      if fs.isEmpty then A s!"{cls}()"
      else if twin then .cat ([A s!"{cls}("] ++ kw ++ [A ")"]) 16
      else .cat ([A s!"{cls}.unchecked("] ++ kw ++ [A ")"]) 16
    match ctx.types[t]? with
    -- an enum value is its JSON string, Lean's name
    | some (.enum _ cs ts) => return .construct t c (A (strLit (enumTag cs ts c))) kids
    | some (.union ..) => return .construct t c (newOf (← classOf t c false)) kids
    | _ => return .construct t c (newOf (← classOf t "" false)) kids
  | .lambda ps r body => fnValue ps r body
  | .prim op as => do
    let sp ← prim op as
    -- a function value a runtime function takes is a typed `def`: pyright
    -- types a `lambda` there from the generic signature, losing literal types
    let kids ← as.mapM fun
      | .lambda ps r b => fnValue ps r b (inline := false)
      | a => ex a
    return .prim op sp (← assumedKinds op as) kids

/-- The arguments whose kind of sequence decides `op`'s spelling (`seqSp`, `prim`: a
tuple spelling for an array, `rt.cons_…` for a list, the dispatching function when the
kind is not known; `arrayArg`: `rt.as_array` when it is not known to be an array). -/
partial def kindPos (op : IR.Prim) : List Nat :=
  match op with
  | .list_cons | .list_take | .list_dropn | .list_map | .list_map_idx | .list_filter
  | .list_filter_map | .list_partition | .list_zip_with | .list_get_bang => [1]
  | .list_reverse | .list_erase_idx | .list_zip_idx | .list_merge_sort | .list_length
  | .list_is_empty | .list_head_d | .list_done | .list_at | .list_drop | .array_to_list => [0]
  | .list_append => [0, 1]
  | op => (arrayArg op).toList

/-- For each argument of `op`, the kind its spelling was chosen for (`PExpr.prim`'s `ak`,
which the checker requires of it): `kindOf` at the positions `kindPos` gives. -/
partial def assumedKinds (op : IR.Prim) (as : List IR.Expr) : PM (List (Option Bool)) := do
  let pos := kindPos op
  (as.zip (List.range as.length)).mapM fun (a, i) => do
    if pos.contains i then kindOf a else pure none

/-- `uint<bits>_<op>`: `int` arithmetic masked to the width. -/
partial def uintSp (op : IR.Prim) (as : List IR.Expr) : PM (Option PyE) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let m := Common.mask bits
  let wrap (inner : List PyE) : PyE := .cat ([A "("] ++ inner ++ [A s!") & {m}"]) 9
  let bin (o : String) (p : Nat) : List PyE := [H 0 p, A s!" {o} ", H 1 (p + 1)]
  let bit (o : String) (p : Nat) : PyE := .cat [H 0 13, A s!" {o} ", H 1 13] p
  let shiftBy : List PyE := match as with
    | [_, .lit (.nat k)] => [A (toString (k % bits))]
    | _ => [A "(", H 1 13, A s!" % {bits})"]
  match name, as with
  | "add", _ => return some (wrap (bin "+" 11))
  | "sub", _ => return some (wrap (bin "-" 11))
  | "mul", _ => return some (wrap (bin "*" 12))
  | "div", [_, _] => return some (← rtCall (IR.Prim.name .nat_div) 2)
  | "mod", [_, _] => return some (← rtCall (IR.Prim.name .nat_mod) 2)
  | "and", _ => return some (bit "&" 9)
  | "or", _ => return some (bit "|" 7)
  | "xor", _ => return some (bit "^" 8)
  -- Lean shifts by the amount modulo the width
  | "shl", [_, _] => return some (wrap ([H 0 13, A " << "] ++ shiftBy))
  | "shr", [_, _] => return some (.cat ([H 0 13, A " >> "] ++ shiftBy) 10)
  | "not", [_] => return some (.cat [A "~", H 0 13, A s!" & {m}"] 9)
  | "eq", _ => return some (PyE.cmp "==")
  | "lt", _ => return some (PyE.cmp "<")
  | "le", _ => return some (PyE.cmp "<=")
  | "to_nat", [_] => return some (.same [0])
  | "of_nat", [_] => return some (.cat [H 0 13, A s!" & {m}"] 9)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `int`
arithmetic wrapped to the width (Python `int` is arbitrary precision, so
wraparound and the `min / -1` division overflow are explicit). Python `//`
floors, so `/` truncates toward zero through `rt.sint_div` (and `%` matches:
`rt.sint_mod` keeps the dividend's sign). Shifts move by the amount modulo
the width; `to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value
modulo the width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets. -/
partial def sintSp (op : IR.Prim) (as : List IR.Expr) : PM (Option PyE) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let m := Common.mask bits
  let half := 2 ^ (bits - 1)
  let wrap (inner : List PyE) : PyE := .cat ([A "((("] ++ inner ++ [A s!") + {half}) & {m}) - {half}"]) 9
  let bin (o : String) (p : Nat) : List PyE := [H 0 p, A s!" {o} ", H 1 (p + 1)]
  let shiftBy : PM (List PyE) := match as with
    | [_, .lit (.sint _ k)] => return [A (toString (k % (bits : Int)))]
    | _ => return [A s!"{← rt "sint_shift"}(", H 1 1, A s!", {bits})"]
  let call2 (f : String) : PM (List PyE) := do return [A s!"{← rt f}(", H 0 1, A ", ", H 1 1, A ")"]
  match name, as with
  | "add", _ => return some (wrap (bin "+" 11))
  | "sub", _ => return some (wrap (bin "-" 11))
  | "mul", _ => return some (wrap (bin "*" 12))
  | "div", [_, _] => return some (wrap (← call2 "sint_div"))
  | "mod", [_, _] => return some (wrap (← call2 "sint_mod"))
  | "and", _ => return some (wrap (bin "&" 7))
  | "or", _ => return some (wrap (bin "|" 5))
  | "xor", _ => return some (wrap (bin "^" 6))
  | "shl", [_, _] => return some (wrap ([H 0 9, A " << "] ++ (← shiftBy)))
  | "shr", [_, _] => return some (wrap ([H 0 9, A " >> "] ++ (← shiftBy)))
  | "not", [_] => return some (wrap [A "~", H 0 13])
  | "neg", [_] => return some (wrap [A "-(", H 0 1, A ")"])
  | "abs", [_] => return some (wrap [A "abs(", H 0 1, A ")"])
  | "pow", [_, _] => return some (wrap [A s!"{← rt "sint_pow"}({bits}, ", H 0 1, A ", ", H 1 1, A ")"])
  | "eq", _ => return some (PyE.cmp "==")
  | "lt", _ => return some (PyE.cmp "<")
  | "le", _ => return some (PyE.cmp "<=")
  | "to_nat", [_] => return some (.cat [A "max(", H 0 1, A ", 0)"] 16)
  | "to_int", [_] => return some (.same [0])
  | "to_uint", [_] => return some (.cat [A "(", H 0 1, A s!") & {m}"] 9)
  | "of_nat", [_] | "of_uint", [_] | "of_int", [_] => return some (wrap [H 0 1])
  | "of_bool", [_] => return some (.cat [A "1 if ", H 0 1, A " else 0"] 8)
  | name', [_] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      let toBits := (name'.drop 7).toNat!
      let tm := Common.mask toBits
      let thalf := 2 ^ (toBits - 1)
      return some (.cat [A "((", H 0 1, A s!" + {thalf}) & {tm}) - {thalf}"] 9)
    else return none
  | _, _ => return none

/-- A tuple literal whose element `x` is an enum constant, cast to a tuple of
the enum (mypy widens the literals to `str` when it solves a generic
function's type parameters from it). The cast is spelling: `typing.cast`
returns its argument. -/
partial def enumCast (x : IR.Expr) (tup : PyE) : PM PyE := do
  match x with
  | .construct t _ _ =>
    if let some (.enum ..) := (← read).types[t]? then
      return .cat [A s!"{← useStd "cast"}({strLit s!"tuple[{← useSymbol t}, ...]"}, ", tup, A ")"] 16
    return tup
  | _ => return tup

/-- The position of the array an array primitive reads (`arrayOf`, which takes a list
too), for the ones written with tuple operations. -/
partial def arrayArg : IR.Prim → Option Nat
  | .array_get | .array_get_d | .array_size | .array_set | .array_push | .array_extract
  | .array_all | .array_any | .array_modify | .array_erase_idx_bang => some 0
  | .array_filter => some 1
  | .array_foldl => some 2
  | _ => none

/-- `sp` with the top-level hole `i` (an array primitive's array, not known to be
one) read as an array: `rt.as_array(…)`. -/
partial def asArrayAt (i : Nat) (asArr : String) : PyE → PyE
  | .hole [j] p => if j == i then .cat [A s!"{asArr}(", .hole [j] 1, A ")"] 16 else .hole [j] p
  | .same [j] => if j == i then .cat [A s!"{asArr}(", .hole [j] 1, A ")"] 16 else .same [j]
  | .cat parts p => .cat (parts.map (asArrayAt i asArr)) p
  | e => e

/-- A list literal of `k` elements (`rt.list_of((a, b))`, one `rt.Cons` for one
element), its elements at the paths `base ++ [1, …, 1, 0]`. -/
partial def listLitSp (base : List Nat) (k : Nat) (h : IR.Expr) : PM PyE := do
  if k == 0 then return A (← rt "NIL")
  if k == 1 then return .cat [A s!"{← rt "Cons"}(", .hole (base ++ [0]) 1, A s!", {← rt "NIL"})"] 16
  let elems := (List.range k).map fun i => PyE.hole (base ++ List.replicate i 1 ++ [0]) 1
  let tup ← enumCast h (.cat ([A "("] ++ elems.intersperse (A ", ") ++ [A ")"]) 17)
  return .cat [A s!"{← rt "list_of"}(", tup, A ")"] 16

/-- The spellings of the primitives over lists and options, which are the Core IR's
values inside generated code (runtime/py, "Lists and options"); `none` for the others
and for a list primitive on a sequence known to be an array (the tuple spellings,
`prim`). A list primitive on a list, or on a sequence of unknown kind, calls the
runtime's function of the primitive's name, which dispatches on the kind as `seqOf`
does. -/
partial def seqSp (op : IR.Prim) (as : List IR.Expr) : PM (Option PyE) := do
  let n := as.length
  let r (f : String) : PM (Option PyE) := do return some (← rtCall f n)
  let seqArg : Option IR.Expr := match op, as with
    | .list_cons, [_, t] | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t]
    | .list_map, [_, t] | .list_map_idx, [_, t] | .list_filter, [_, t] | .list_filter_map, [_, t]
    | .list_erase_idx, [t, _] | .list_zip_idx, [t, _] | .list_merge_sort, [t, _] | .list_partition, [_, t]
    | .list_length, [t] | .list_is_empty, [t] | .list_head_d, [t, _] | .list_get_bang, [_, t, _]
    | .list_done, [t, _] | .list_at, [t, _] => some t
    | _, _ => none
  if let some t := seqArg then
    if (← kindOf t) == some true then return none
  let known (t : IR.Expr) : PM Bool := do return (← kindOf t) == some false
  match op, as with
  | .list_nil, [] => return some (A (← rt "NIL"))
  | .list_cons, [h, t] =>
    match listLit (.prim .list_cons [h, t]) with
    | some xs => return some (← listLitSp [] xs.length h)
    | none => if ← known t then return some (← rtCall "Cons" 2) else r "list_cons"
  | .list_length, [t] => if ← known t then r "cons_length" else r "list_length"
  | .list_is_empty, [t] =>
    if ← known t then return some (.cat [A "isinstance(", H 0 1, A s!", {← rt "Nil"})"] 16)
    else r "list_is_empty"
  | .bool_not, [.prim .list_is_empty [t]] =>
    if (← kindOf t) == some true then return none
    if ← known t then return some (.cat [A "isinstance(", .hole [0, 0] 1, A s!", {← rt "Cons"})"] 16)
    return some (.cat [A "not ", .cat [A s!"{← rt "list_is_empty"}(", .hole [0, 0] 1, A ")"] 16] 5)
  -- a list cursor's step on a list known to be one (Leanto/IR/ListCursors.lean): the
  -- cell itself, no call (`Nil.tail` is `NIL`, as `cons_drop` of it)
  | .list_done, [t, .lit (.nat 0)] =>
    if ← known t then return some (.cat [A "isinstance(", H 0 1, A s!", {← rt "Nil"})"] 16)
    else r op.name
  | .list_at, [t, .lit (.nat 0)] =>
    if ← known t then return some (.cat [H 0 16, A ".head"] 16) else r op.name
  | .list_drop, [t, .lit (.nat 1)] =>
    if ← known t then return some (.cat [H 0 16, A ".tail"] 16) else r op.name
  -- a list known to be one: the runtime's functions on cons cells (`rt.cons_…`, not
  -- overloaded: mypy solves an overload's type variables member by member of
  -- `rt.Cons[A] | rt.Nil`); a sequence of unknown kind: the dispatching ones
  | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t] | .list_map, [_, t]
  | .list_map_idx, [_, t] | .list_filter, [_, t] | .list_filter_map, [_, t] | .list_erase_idx, [t, _]
  | .list_zip_idx, [t, _] | .list_merge_sort, [t, _]
  | .list_partition, [_, t] | .list_head_d, [t, _] | .list_get_bang, [_, t, _]
  | .list_done, [t, _] | .list_at, [t, _] | .list_drop, [t, _] | .list_zip_with, [_, t, _] =>
    if ← known t then r ("cons_" ++ (op.name.drop 5).toString) else r op.name
  | .list_append, [a, b] =>
    if (← known a) && (← known b) then r "cons_append" else r op.name
  -- whatever the kind
  | .list_head, [_] | .list_last, [_] | .list_find, [_, _] | .list_foldr, [_, _, _]
  | .list_range, [_] | .list_replicate, [_, _] | .list_zip, [_, _] => r op.name
  | .array_to_list, [.prim .list_nil []] => return some (A "()")
  | .array_to_list, [l] =>
    -- `#[a, b]` (`array_to_list` of the list literal, `seqKinds`): a tuple literal
    if let some xs@(h :: _) := listLit l then
      let k := xs.length
      let elems := (List.range k).map fun i => PyE.hole ([0] ++ List.replicate i 1 ++ [0]) 1
      let tup : PyE := if k == 1 then .cat [A "(", .hole [0, 0] 1, A ",)"] 17
        else .cat ([A "("] ++ elems.intersperse (A ", ") ++ [A ")"]) 17
      return some (← enumCast h tup)
    match ← kindOf l with
    | some true => r "list_of"
    | some false => return some (plainCall "tuple" 1)
    | none => r "array_to_list"
  | .array_to_list_aux, [_, _] =>
    return some (.cat [H 1 11, A s!" + {← rt "as_array"}(", H 0 1, A ")"] 11)
  | .string_to_list, [_] => r "list_of"
  | .string_split_on, [_, _] =>
    return some (.cat [A s!"{← rt "list_of"}({← rt "string_split_on"}(", H 0 1, A ", ", H 1 1, A "))"] 16)
  | .string_find, [_, _, _] | .string_rev_find, [_, _, _] | .string_find_str, [_, _, _] =>
    return some (.cat [A s!"{← rt "opt"}({← rt op.name}(", H 0 1, A ", ", H 1 1, A ", ", H 2 1, A "))"] 16)
  | .map_keys, [_] => r "list_of"
  | .map_to_list, [_] => return some (.cat [A s!"{← rt "list_of"}(", H 0 16, A ".items())"] 16)
  | .map_values, [_] => return some (.cat [A s!"{← rt "list_of"}(", H 0 16, A ".values())"] 16)
  | (IR.Prim.tmap .to_list), [_] =>
    return some (.cat [A s!"{← rt "list_of"}({← rt "tree_map_entries"}(", H 0 1, A "))"] 16)
  | (IR.Prim.tmap .keys), [_] =>
    return some (.cat [A s!"{← rt "list_of"}({← rt "tree_map_keys"}(", H 0 1, A "))"] 16)
  | (IR.Prim.tmap .values), [_] =>
    return some (.cat [A s!"{← rt "list_of"}({← rt "tree_map_values"}(", H 0 1, A "))"] 16)
  | (IR.Prim.tmap .get), [_, _] => r "tree_map_get_opt"
  | (IR.Prim.tmap .min_key), [_] | (IR.Prim.tmap .max_key), [_] =>
    return some (.cat [A s!"{← rt "opt"}({← rt (if op == IR.Prim.tmap .min_key then "tree_map_min_key" else "tree_map_max_key")}(", H 0 1, A "))"] 16)
  | .map_get, [_, _] => r "map_get"
  | .stack_new, [] => return some (A (← rt "NIL"))
  -- options: `rt.Some(v)` or `None`, at every type
  | .option_none, [] => return some (A "None")
  | .option_some, [_] => r "Some"
  | .option_is_some, [_] => return some (.cat [H 0 7, A " is not None"] 6)
  | .option_is_none, [_] => return some (.cat [H 0 7, A " is None"] 6)
  -- inline only when the default is a variable or a literal: the conditional
  -- evaluates it only when `o` is `None`, the IR always (`evalPrim` takes values)
  | .option_get_d, [.var _, .var _] | .option_get_d, [.var _, .lit _] =>
    return some (.cat [H 1 3, A " if ", H 0 7, A " is None else ", H 0 16, A ".value"] 2)
  | .option_get_d, [_, _] => r "option_get_d"
  | .option_map, [_, _] => r "option_map"
  -- the ownership pass's updates (Leanto/Own.lean), which it makes of lists too: a list
  -- is never updated in place
  | .array_own, [e] | .array_freeze, [e] =>
    if ← known e then return some (.same [0]) else return none
  | _, _ => return none

/-- The spelling of primitive `op` applied to `as` (its holes are `as`, in order). -/
partial def prim (op : IR.Prim) (as : List IR.Expr) : PM PyE := do
  -- `a <= x and x <= b` is `a <= x <= b`, which evaluates `x` once and stops
  -- at the first false comparison, as `and` does (ruff PLR1716; `x` has no
  -- effects: the two are the same expression)
  if let (.bool_and, [.prim c1 [_, m], .prim c2 [m', _]]) := (op, as) then
    match binOps.find? (·.1 == c1), binOps.find? (·.1 == c2) with
    | some (_, o1, _, true), some (_, o2, _, true) =>
      if (Expr.toJson m).compress == (Expr.toJson m').compress then
        return .cat [.hole [0, 0] 7, A s!" {o1} ", .hole [0, 1] 7, A s!" {o2} ", .hole [1, 1] 7] 6
      else pure ()
    | _, _ => pure ()
  if let some sp ← seqSp op as then return sp
  -- an array primitive reads a list as an array (`arrayOf`)
  let wrapArr ← match arrayArg op with
    | some i => match as[i]? with
      | some a => do pure (if (← kindOf a) == some true then none else some i)
      | none => pure none
    | none => pure none
  let sp ← primSp op as
  match wrapArr with
  | some i => return asArrayAt i (← rt "as_array") sp
  | none => return sp

/-- `prim`, before an array primitive's list argument is read as an array. -/
partial def primSp (op : IR.Prim) (as : List IR.Expr) : PM PyE := do
  if let some (_, o, p, isCmp) := binOps.find? (·.1 == op) then
    if let [_, _] := as then
      if o == ">>" || o == "<<" then return .cat [H 0 13, A s!" {o} ", H 1 13] p
      if isCmp then return PyE.cmp o
      return PyE.bin o p
  if op.name.startsWith "uint" then
    if let some r ← uintSp op as then return r
  if let some r ← sintSp op as then return r
  let n := as.length
  let r (f : String) : PM PyE := rtCall f n
  match op, as with
  -- `len(xs) != 0`, not `not len(xs) == 0` (ruff SIM201)
  | .bool_not, [.prim .list_is_empty [_]] | .bool_not, [.prim .map_is_empty [_]] =>
    return .cat [A "len(", .hole [0, 0] 1, A ") != 0"] 6
  | .bool_not, [.prim eq [_, _]] =>
    if (binOps.find? (·.1 == eq)).any (·.2.1 == "==") then
      return .cat [.hole [0, 0] 7, A " != ", .hole [0, 1] 7] 6
    else return .cat [A "not ", H 0 5] 5
  | .bool_not, [_] => return .cat [A "not ", H 0 5] 5
  -- `-(-a)` is `a` (ruff B002 flags `-(-a)`, and `--a` means the same)
  | .int_neg, [.prim .int_neg _] | .i53_neg, [.prim .i53_neg _] => return .same [0, 0]
  | .int_neg, [_] => return .cat [A "-", H 0 13] 13
  | .int_of_nat, [_] => return .same [0]
  | .int_to_nat, [_] => return .cat [A "max(", H 0 1, A ", 0)"] 16
  | .int_nat_abs, [_] => return plainCall "abs" 1
  -- only for a literal exponent: `int ** int` is `Any` to mypy otherwise, so
  -- other exponents are `rt.nat_pow` (audit/py F5)
  | .nat_pow, [_, .lit (.nat _)] => return .cat [H 0 15, A " ** ", H 1 13] 14
  | .nat_land, [_, _] => return .cat [H 0 13, A " & ", H 1 13] 9
  | .nat_xor, [_, _] => return .cat [H 0 13, A " ^ ", H 1 13] 8
  | .nat_lor, [_, _] => return .cat [H 0 13, A " | ", H 1 13] 7
  -- Python strings are sequences of code points, like Lean's
  | .string_length, [_] => return plainCall "len" 1
  | .char_to_nat, [_] | .char_val, [_] => return plainCall "ord" 1
  | .string_to_utf8, [_] => return .cat [A "tuple(", H 0 16, A ".encode())"] 16
  | .string_of_list, [_] => return .cat [A "\"\".join(", H 0 1, A ")"] 16
  | .string_singleton, [_] => return .same [0]
  -- a callback is called from Python (`rt.foldl`, `rt.map_list`), never from C
  -- (`functools.reduce`, `map`), so that the recursion it may do is not
  -- stopped by C's own limit (audit/py F2)
  | .list_foldl, [f, init, _] =>
    return .cat [A s!"{← rt "foldl"}(", H 0 1, A ", ", H 2 1, A ", ", ← foldInitSp f init 1, A ")"] 16
  | .list_map, [_, _] => r (IR.Prim.name .map_list)
  | .list_filter, [_, _] => r "filter_list"
  | .list_any, [_, _] => return .cat [A s!"{← rt "any_of"}(", H 1 1, A ", ", H 0 1, A ")"] 16
  | .list_all, [_, _] => return .cat [A s!"{← rt "all_of"}(", H 1 1, A ", ", H 0 1, A ")"] 16
  | .list_length, [_] | .array_size, [_] => return plainCall "len" 1
  | .list_reverse, [_] => return .cat [H 0 16, A "[::-1]"] 16
  -- a list literal (`[a, b, c]`): a tuple literal, which also keeps the
  -- elements' literal types (enum constants: audit/py F9, F15)
  | .list_cons, [h, t] => do
    let rec lit : IR.Expr → Option Nat
      | .prim .list_cons [_, rest] => (lit rest).map (· + 1)
      | .prim .list_nil [] => some 0
      | _ => none
    match lit (.prim .list_cons [h, t]) with
    | some k =>
      -- element `i` is the head of the `i`-th tail: path `[1, 1, …, 0]`
      let elems := (List.range k).map fun i => PyE.hole (List.replicate i 1 ++ [0]) 1
      let tup : PyE := if k == 1 then .cat [A "(", .hole [0] 1, A ",)"] 17
        else .cat ([A "("] ++ elems.intersperse (A ", ") ++ [A ")"]) 17
      enumCast h tup
    | none => r (IR.Prim.name .list_cons)
  -- an array literal (`#[a, b]`, pushes onto `#[]`): a tuple literal too, so
  -- that the expected type reaches lambdas in it (`#[fun _ => 100]`: pyright
  -- strict cannot type `lambda x: 100` through `rt.array_push((), …)`)
  | .array_push, [a, _] => do
    let rec pushes : IR.Expr → Option Nat
      | .prim .array_empty _ => some 0
      | .prim .array_push [ys, _] => (pushes ys).map (· + 1)
      | _ => none
    match pushes a with
    | some k =>
      -- element `i` of `k + 1`: the pushed value of the push `k - i` levels down
      let elems := (List.range (k + 1)).map fun i => PyE.hole (List.replicate (k - i) 0 ++ [1]) 1
      let tup : PyE := if k == 0 then .cat [A "(", .hole [1] 1, A ",)"] 17
        else .cat ([A "("] ++ elems.intersperse (A ", ") ++ [A ")"]) 17
      enumCast (match as with | [_, x] => x | _ => .lit .unit) tup
    | none => r (IR.Prim.name .array_push)
  -- an array updated in place: a list typed as the tuple it stands for
  -- (Leanto/Own.lean, "Python"); a list built by `::` in reverse, a string
  -- built in place (Leanto/InPlace.lean)
  | .array_own, [_] => r "own"
  | .array_push_owned, [_, _] => r "push_owned"
  | .array_set_owned, [_, _, _] => r (IR.Prim.name .set_owned)
  | .list_append_owned, [_, _] => r "append_owned"
  | .freeze_fields, _ :: ps =>
    let ps := ps.map fun
      | .lit (.str p) => "\"" ++ ".".intercalate ((p.splitOn ".").map member) ++ "\""
      | _ => "?"
    return .cat [A s!"{← rt (IR.Prim.name .freeze_fields)}(", H 0 1, A (String.join (ps.map (", " ++ ·))), A ")"] 16
  | .list_rev_own, [_] => r "rev_own"
  | .list_unrev, [_] => r "unrev"
  | .array_freeze, [_] => r "freeze"
  | .strbuf_of, [_] => return .cat [A "[", H 0 1, A "]"] 17
  | .strbuf_push, [_, _] | .strbuf_append, [_, _] => r (IR.Prim.name .strbuf_add)
  | .strbuf_str, [.var _] => return .cat [A "\"\".join(", H 0 1, A ")"] 16
  -- a call: `"".join` would type it as `Iterable[str]` to mypy (audit/py F5)
  | .strbuf_str, [_] => r (IR.Prim.name .strbuf_str)
  | .n53_add, [_, _] => r "add_n53"
  | .n53_sub, [_, _] => r "sub_n53"
  | .n53_mul, [_, _] => r "mul_n53"
  | .n53_div, [_, _] => r "div_n53"
  | .n53_mod, [_, _] => r "mod_n53"
  | .i53_add, [_, _] => r "add_i53"
  | .i53_sub, [_, _] => r "sub_i53"
  | .i53_mul, [_, _] => r "mul_i53"
  | .i53_div, [_, _] => r "div_i53"
  | .i53_mod, [_, _] => r "mod_i53"
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => return A (toString k)
  | .n53_of_nat, [_] => r "n53"
  | .i53_of_int, [_] | .i53_of_nat, [_] => r "i53"
  | .n53_to_nat, [_] | .i53_to_int, [_] | .n53_to_i53, [_] => return .same [0]
  | .i53_to_n53, [_] => return .cat [A "max(", H 0 1, A ", 0)"] 16
  | .n53_min, [_, _] | .i53_min, [_, _] | .nat_min, [_, _] => return plainCall "min" 2
  | .n53_max, [_, _] | .i53_max, [_, _] | .nat_max, [_, _] => return plainCall "max" 2
  | .i53_neg, [_] => return .cat [A "-", H 0 13] 13
  | .index_zero, [] => return A "0"
  | .index_add, [_, _] => return PyE.bin "+" 11
  | .index_lt, [_, _] => return PyE.cmp "<"
  | .list_done, [_, _] => return .cat [H 1 7, A " >= len(", H 0 1, A ")"] 6
  | .list_at, [_, _] => return .cat [H 0 16, A "[", H 1 1, A "]"] 16
  | .list_filter_map, [_, _] => r "filter_map"
  | .list_erase_idx, [_, _] => r "erase_idx"
  | .list_head_d, [_, _] => r "head_d"
  | .list_get_bang, [_, _, _] => r "get_bang"
  | .list_sum, [_] => return plainCall "sum" 1
  | .list_contains, [_, _] => return .cat [H 1 7, A " in ", H 0 7] 6
  | .list_elem, [_, _] => return PyE.cmp "in"
  | .list_is_empty, [_] => return .cat [A "len(", H 0 1, A ") == 0"] 6
  | .list_partition, [_, _] => r "partition"
  | .list_take, [_, _] => return .cat [H 1 16, A "[:", H 0 1, A "]"] 16
  | .list_dropn, [_, _] => return .cat [H 1 16, A "[", H 0 1, A ":]"] 16
  | .array_empty, _ => return A "()"
  | .array_get, [_, _] => return .cat [H 0 16, A "[", H 1 1, A "]"] 16
  | .nat_repr, [_] | .int_repr, [_] => r (IR.Prim.name .nat_repr)
  | .string_intercalate, [_, _] => return .cat [H 0 16, A ".join(", H 1 1, A ")"] 16
  | .array_all, [_, _, _, _] => return .cat [A s!"{← rt "all_of"}(", H 1 1, A ", ", H 0 16, A "[", H 2 1, A ":", H 3 1, A "])"] 16
  | .array_any, [_, _, _, _] => return .cat [A s!"{← rt "any_of"}(", H 1 1, A ", ", H 0 16, A "[", H 2 1, A ":", H 3 1, A "])"] 16
  | .array_filter, [_, _, _, _] => return .cat [A s!"{← rt "filter_list"}(", H 0 1, A ", ", H 1 16, A "[", H 2 1, A ":", H 3 1, A "])"] 16
  | .array_foldl, [f, init, _, _, _] =>
    return .cat [A s!"{← rt "foldl"}(", H 0 1, A ", ", H 2 16, A "[", H 3 1, A ":", H 4 1, A "], ", ← foldInitSp f init 1, A ")"] 16
  | .array_extract, [_, _, _] => return .cat [H 0 16, A "[", H 1 1, A ":", H 2 1, A "]"] 16
  | .list_merge_sort, [_, _] => r "merge_sort"
  | .map_empty, [] => return A "{}"
  | .map_get_present, [_, _] => return .cat [H 0 16, A "[", H 1 1, A "]"] 16
  | .map_contains, [_, _] => return .cat [H 1 7, A " in ", H 0 7] 6
  | .map_size, [_] => return plainCall "len" 1
  | .map_is_empty, [_] => return .cat [A "len(", H 0 1, A ") == 0"] 6
  | .map_of_list, [_] => r (IR.Prim.name .map_of_list)
  | .set_of_list, [_] => r (IR.Prim.name .set_of_list)
  | .set_eq, [_, _] => return .cat [H 0 16, A ".keys() == ", H 1 16, A ".keys()"] 6
  -- ordered maps (`Std.TreeMap`, `Std.TreeSet`): a persistent tree in key order
  | (IR.Prim.tmap .empty), [_] => return A s!"{← rt "tree_map_empty"}()"
  | (IR.Prim.tmap .insert), [_, _, _] => r "tree_map_insert"
  | (IR.Prim.tmap .erase), [_, _] => r "tree_map_erase"
  | (IR.Prim.tmap .get_d), [_, _, _] => r "tree_map_get_d"
  | (IR.Prim.tmap .contains), [_, _] => r "tree_map_has"
  | (IR.Prim.tmap .size), [_] => return plainCall "len" 1
  | (IR.Prim.tmap .is_empty), [_] => return .cat [A "len(", H 0 1, A ") == 0"] 6
  | (IR.Prim.tmap .foldl), [_, _, _] => r "tree_map_foldl"
  | (IR.Prim.tmap .set_foldl), [_, _, _] => r "tree_set_foldl"
  | (IR.Prim.tmap .filter), [_, _] => r "tree_map_filter"
  | (IR.Prim.tmap .set_filter), [_, _] => r "tree_set_filter"
  | (IR.Prim.tmap .all), [_, _] => r "tree_map_all"
  | (IR.Prim.tmap .any), [_, _] => r "tree_map_any"
  | (IR.Prim.tmap .set_all), [_, _] => r "tree_set_all"
  | (IR.Prim.tmap .set_any), [_, _] => r "tree_set_any"
  | (IR.Prim.tmap .of_list), [_, _] => return .cat [A s!"{← rt "tree_map_of"}(", H 1 1, A ")"] 16
  | (IR.Prim.tmap .set_of_list), [_, _] => return .cat [A s!"{← rt "tree_set_of"}(", H 1 1, A ")"] 16
  | .prod_mk, [_, _] => return .cat [A "(", H 0 1, A ", ", H 1 1, A ")"] 17
  | .prod_fst, [_] => return .cat [H 0 16, A "[0]"] 16
  | .prod_snd, [_] => return .cat [H 0 16, A "[1]"] 16
  | .except_ok, [_] => r "Ok"
  | .except_error, [_] => r "Err"
  | op, _ => r op.name

-- Statements

partial def blockT (b : List Stmt) : PM (List Ast.PStmt) := b.mapM stmtT

/-- Does `e` need a type annotation where it is bound (its inferred type
would be too narrow)? -/
partial def needsAnnot : IR.Expr → Bool
  | .prim .array_own [e] | .prim .array_to_list [e] => needsAnnot e
  -- a list literal: its elements' types are joined (`rt.NIL` and `rt.Cons[int]`)
  | e@(.prim .list_cons _) => (listLit e).isSome || needsAnnotCons e
  | e@(.prim .array_push _) => needsAnnotCons e
  | .prim .list_nil _ | .prim .array_empty _ | .prim .option_none _ | .prim .except_ok _
  | .prim .except_error _ | .prim .map_empty _ | .prim (IR.Prim.tmap .empty) _ | .lit .unit => true
  -- a generic function with no arguments (`Array.instInhabited`): only the
  -- annotation instantiates it
  | .call _ [] => true
  -- likewise one applied only to lambdas (`instBEqOfDecidableEq (fun a b =>
  -- a == b)`), or to such calls (`Array.instBEq (instBEqOfDecidableEq …)`):
  -- pyright cannot infer their parameters
  | .call _ as => as.all fun a => a matches .lambda .. || (a matches .call ..) && needsAnnot a
  | _ => false

/-- A list built by `::` with a lambda in it: only the annotation types the lambda's
parameters. -/
partial def needsAnnotCons : IR.Expr → Bool
  | .prim .list_cons [h, t] => h matches .lambda .. || (t matches .prim .list_cons _) && needsAnnotCons t
  | .prim .array_push [a, x] => x matches .lambda .. || (a matches .prim .array_push _) && needsAnnot a
  | _ => false

/-- The negation of the condition `c` of an `if` (its hole `[0]`): `a != b`
for an equality, else `not c`. -/
partial def negOf (c : IR.Expr) : PyE :=
  match c with
  | .prim eq [_, _] =>
    if (binOps.find? (·.1 == eq)).any (·.2.1 == "==") then .cat [.hole [0, 0] 7, A " != ", .hole [0, 1] 7] 6
    else .cat [A "not ", H 0 5] 5
  | _ => .cat [A "not ", H 0 5] 5

partial def stmtT (s : Stmt) : PM Ast.PStmt := do
  match s with
  | .let_ n t (.lambda ps r body) =>
    addLocal n t
    let name ← localId n
    return .let_ n name t false none (← defLam name ps r body)
  | .let_ n t e =>
    let v ← bindE t e
    addLocal n t
    -- an enum value would be inferred as `str`, a generic one with unknown arguments
    let types := (← read).types
    -- (and a collection of them: pyright widens the literals of an inferred element type)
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
    -- (a list: mypy joins the element types of `rt.Cons[A] | rt.Nil` loosely)
    let annot ← if needsAnnot e || wide || t matches .list _ then (do pure (some (← ty t))) else pure none
    return .let_ n (← localId n) t false annot v
  -- a join point parameter, assigned in each branch
  | .declare n t => do addLocal n t; return .declare n (← localId n) t (← ty t)
  | .var_ n t e =>
    let v ← bindE t e
    addLocal n t
    return .let_ n (← localId n) t true (some (← ty t)) v
  | .assign ts =>
    let ts ← ts.mapM fun (n, e) => do return Ast.PAssign.mk n (← localId n) (← ex e)
    return .assign ts
  | .continue_ => return .continue_
  | .return_ e => return .ret (← bindE (← read).ret e)
  | .unreachable_ => return .unreachable (A s!"{← rt "unreachable"}()")
  | .loop b =>
    let body ← withReader (fun c => { c with loopBound := c.loopBound.union (loopState b) }) (blockT b)
    return .loop body
  | .if_ c t e => return .if_ (← ex c) (← blockT t) (← blockT e) (negOf c)
  | .match_ d t arms dflt => matchT d t arms dflt

/-- The fields an arm binds that its body reads, as `pre` lines. -/
partial def preOf (bs : List (String × String)) (body : List Stmt) (access : String → PyE)
    (fieldTy : String → Ty) : PM (List (String × PyE)) := do
  let counts := countBlock none {} body
  bs.filterMapM fun (f, l) => do
    if counts.contains l then
      addLocal l (fieldTy f)
      return some (← localId l, access f)
    else return none

partial def matchT (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) : PM Ast.PStmt := do
  let sc ← ex d
  let unreach := A s!"{← rt "unreachable"}()"
  let dfltT ← dflt.mapM blockT
  -- an `if` on the scrutinee, which its arms read again: a variable, or a
  -- fresh name bound where the condition evaluates it (`(_m := e) is None`)
  let tmp ← if d matches .var _ then pure none else do
    let t ← freshName "_m"
    pure (some t)
  -- the scrutinee where the condition reads it, and where an arm reads it
  let inCond : PyE := match tmp with
    | some t => .cat [A s!"({t} := ", H 0 1, A ")"] 17
    | none => H 0 16
  -- (a call's argument needs no parentheses around `:=`: ruff UP034)
  let inCall : PyE := match tmp with
    | some t => .cat [A s!"{t} := ", H 0 1] 0
    | none => H 0 1
  let inArm : PyE := match tmp with
    | some t => A t
    | none => H 0 16
  let twoWay (cond negCond : PyE → PyE) (a b : String) (access : String → String → PyE)
      (fieldTy : String → String → Ty) : PM Ast.PStmt := do
    let arms' ← arms.mapM fun (.mk c bs body) => do
      let pre ← preOf bs body (access c) (fieldTy c)
      return Ast.PArm.mk c bs pre "" (← blockT body)
    return .match_ sc t arms' dfltT (.twoWay (cond inCond) (negCond inCond) a b) unreach
  match t with
  | .list et =>
    -- a chain of cons cells (`rt.Nil` or `rt.Cons`, which pyright narrows by)
    let nil ← rt "Nil"
    let cons ← rt "Cons"
    twoWay (fun _ => .cat [A "isinstance(", inCall, A s!", {nil})"] 16)
      (fun _ => .cat [A "isinstance(", inCall, A s!", {cons})"] 16) "nil" "cons"
      (fun _ f => .cat [inArm, A s!".{f}"] 16)
      (fun _ f => if f == "head" then et else .list et)
  | .option et =>
    twoWay (fun x => .cat [x, A " is None"] 6) (fun x => .cat [x, A " is not None"] 6) "none" "some"
      (fun _ _ => .cat [inArm, A ".value"] 16)
      (fun _ _ => et)
  | .except e a =>
    let arms' ← arms.mapM fun (.mk c bs body) => do
      let counts := countBlock none {} body
      let (cls, f, fty) ← if c == "ok" then do pure (← rt "Ok", "value", a) else do pure (← rt "Err", "error", e)
      let pat ← match bs.find? (counts.contains ·.2) with
        | some (_, l) => do addLocal l fty; pure s!"{cls}({f}={← localId l})"
        | none => pure s!"{cls}()"
      return Ast.PArm.mk c bs [] pat (← blockT body)
    let covered := ["ok", "error"].all fun c => arms.any fun | .mk n _ _ => n == c
    let invalid := if dflt.isNone && !covered then some unreach else none
    return .match_ sc t arms' dfltT (.stmt invalid) unreach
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
      return .match_ sc t [] dfltT .block unreach
    let sub := tparams.zip targs
    let arms' ← arms.mapM fun (.mk c bs b) => do
      let pat ← if isEnum then pure (strLit (enumStr c)) else do
        let cls ← classOf n c false
        let counts := countBlock none {} b
        let fty (f : String) : Ty := ((ctorFields c).find? (fun (x : Field) => x.name == f)).map (fun (x : Field) => substTy sub x.ty) |>.getD .unit
        let kws ← bs.filterMapM fun (f, l) => do
          if counts.contains l then
            addLocal l (fty f)
            return some s!"{member f}={← localId l}"
          else return none
        pure s!"{cls}({", ".intercalate kws})"
      return Ast.PArm.mk c bs [] pat (← blockT b)
    let covered := ctors.all fun c => arms.any fun | .mk n _ _ => n == c
    -- every constructor has an arm: anything else is a value host code
    -- made outside the type (`"blue"`, another class), which would
    -- otherwise fall through and return `None` (audit/py F10)
    let invalid : Option PyE ← if dflt.isSome then pure none
      else if !covered then pure (some unreach)
      else pure (some (.cat [A s!"{← rt "not_a_value"}(", H 0 1, A s!", {strLit n.toString})"] 16))
    return .match_ sc t arms' dfltT (.stmt invalid) unreach
  | _ =>
    refuse s!"a match on a value of type {repr t} (no Python form)"
    return .match_ sc t [] dfltT .block unreach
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

/-! ## Host code's values and generated code's

A `List` is a tuple to host code and a chain of cons cells inside generated code, an
`Option` is `T | None` (boxed where `T` can be `None`) to host code and `rt.Some(v)` or
`None` inside. A user type one of whose fields holds either has an internal twin class
(`_<Name>Internal`, the same fields at their internal types); an exported function
whose signature mentions any of them has an internal twin (`_<name>_internal`) that
generated code calls, and the exported function converts its arguments and result
(`convE`, the runtime's `list_of`, `tuple_of`, `opt`, `nullable`). -/

/-- Values of `t` have another form inside generated code than in host code. -/
partial def needsConvIn (conv : Std.HashSet Name) : Ty → Bool
  | .list _ | .option _ => true
  | .array t => needsConvIn conv t
  | .except a b | .prod a b | .map a b | .tmap a b => needsConvIn conv a || needsConvIn conv b
  | .fn as r => as.any (needsConvIn conv) || needsConvIn conv r
  | .named n as => conv.contains n || as.any (needsConvIn conv)
  | _ => false

def needsConv (t : Ty) : PM Bool := do return needsConvIn (← read).conv t

/-- The user types whose values have another form inside generated code (a field holds
a list or an option, directly or through another such type): the least fixed point. -/
def convTypes (types : Std.HashMap Name TypeDecl) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for _ in [0:types.size + 1] do
    let s' := types.fold (init := s) fun acc n d =>
      if acc.contains n then acc else
      let fs := (declFields d ((declParams d).map Ty.var)).flatMap (·.2)
      if fs.any (needsConvIn acc ·.ty) then acc.insert n else acc
    if s'.size == s.size then break
    s := s'
  return s

/-- Does `t` mention a recursive user type (whose values can be as deep as a loop makes
them)? -/
partial def mentionsRecursive (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n as => recursiveType types n || as.any (mentionsRecursive types)
  | .list a | .array a | .option a => mentionsRecursive types a
  | .except a b | .prod a b | .map a b | .tmap a b => mentionsRecursive types a || mentionsRecursive types b
  | .fn as r => as.any (mentionsRecursive types) || mentionsRecursive types r
  | _ => false

mutual
/-- `v : t` converted to generated code's form (`toI`) or to host code's: an expression. -/
partial def convE (toI : Bool) (t : Ty) (v : String) : PM String := do
  if !(← needsConv t) then return v
  return s!"{← convFn toI t}({v})"

/-- A module-level function converting a value of `t` (`_to_i3`, `_to_h3`): its name. -/
partial def convFn (toI : Bool) (t : Ty) : PM String := do
  let key := s!"{toI} {repr t}"
  if let some n := (← get).convNames[key]? then return n
  let globals := (← read).globals
  let mut name := s!"_to_{if toI then "i" else "h"}{(← get).convDefs.size + 1}"
  while globals.contains name do name := name ++ "_"
  -- (named before its body is built: a recursive type's converts itself)
  modify fun st => { st with convNames := st.convNames.insert key name, convDefs := st.convDefs.push "" }
  let slot := (← get).convDefs.size - 1
  let src ← if toI then tyH t else ty t
  let dst ← if toI then ty t else tyH t
  let tps ← typeParams (tyVars t).eraseDups
  let elem (a : Ty) : PM (Option String) := do
    if !(← needsConv a) then return none
    return some (← convFn toI a)
  let body : String ← match t with
    | .list a =>
      match ← elem a, toI with
      | none, true => pure s!"return {← rt "list_of"}(v)"
      | none, false => pure s!"return {← rt "tuple_of"}(v)"
      | some f, true => pure s!"return {← rt "list_of_map"}(v, {f})"
      | some f, false => pure s!"return {← rt "tuple_of_map"}(v, {f})"
    | .array a =>
      match ← elem a with
      | some f => pure s!"return {← rt "tuple_of_map"}(v, {f})"
      | none => pure "return v"
    | .option a =>
      match ← elem a, a.nullable, toI with
      | none, true, _ => pure "return v"
      | some f, true, _ => pure s!"return None if v is None else {← rt "Some"}({f}(v.value))"
      -- (written out: mypy solves `A | None` against a union `B | C | None` as `object`)
      | none, false, true => pure s!"return None if v is None else {← rt "Some"}(v)"
      | none, false, false => pure "return None if v is None else v.value"
      | some f, false, true => pure s!"return None if v is None else {← rt "Some"}({f}(v))"
      | some f, false, false => pure s!"return None if v is None else {f}(v.value)"
    | .prod a b => pure s!"return ({← convE toI a "v[0]"}, {← convE toI b "v[1]"})"
    | .except e a =>
      pure s!"if isinstance(v, {← rt "Ok"}):\n        return {← rt "Ok"}({← convE toI a "v.value"})\n    return {← rt "Err"}({← convE toI e "v.error"})"
    | .map k x =>
      pure s!"return {← rt "map_of_list"}([({← convE toI k "k"}, {← convE toI x "x"}) for k, x in v.items()])"
    | .tmap k x =>
      pure s!"return {← rt "tree_map_of"}([({← convE toI k "k"}, {← convE toI x "x"}) for k, x in {← rt "tree_map_entries"}(v)])"
    | .fn as r =>
      let ps := as.mapIdx fun i _ => s!"a{i}"
      let cargs ← (as.zip ps).mapM fun (a, p) => convE (!toI) a p
      pure s!"return lambda {", ".intercalate ps}: {← convE toI r s!"v({", ".intercalate cargs})"}"
    | .named n args =>
      let types := (← read).types
      let build (c : String) (fs : List Field) : PM String := do
        let cls ← classOf n c (!toI)
        let kws ← fs.mapM fun f => do return s!"{member f.name}={← convE toI f.ty s!"v.{member f.name}"}"
        -- a host class is made without its checks (the values are a Lean value's)
        let twin := toI && (← read).conv.contains n
        if fs.isEmpty then return s!"{cls}()"
        if twin then return s!"{cls}({", ".intercalate kws})"
        return s!"{cls}.unchecked({", ".intercalate kws})"
      match types[n]? with
      | some d@(.struct ..) =>
        pure s!"return {← build "" (((declFields d args).head?.map (·.2)).getD [])}"
      | some d@(.union ..) =>
        -- (the last constructor is what remains: the value is one of the type's, host
        -- code's checked before)
        let ctors := declFields d args
        let mut cases := ""
        for (c, fs) in ctors.dropLast do
          cases := cases ++ s!"if isinstance(v, {← classOf n c toI}):\n        return {← build c fs}\n    "
        match ctors.getLast? with
        | some (c, fs) => pure s!"{cases}return {← build c fs}"
        | none => pure s!"{cases}return v"
      | _ => pure "return v"
    | _ => pure "return v"
  let text := s!"def {name}{tps}(v: {src}) -> {dst}:\n    {body}\n"
  modify fun st => { st with convDefs := st.convDefs.set! slot text }
  return name
end

/-- The field checks of a dataclass (`(("x", rt.ck_nat), …)`). -/
def fieldChecks (fs : List Field) : PM String := do
  let items ← fs.mapM fun f => return s!"({strLit (member f.name)}, {← checkOf f.ty f.refine})"
  return s!"({", ".intercalate items}{if items.length == 1 then "," else ""})"

def dataclass (name : String) (ps : List String) (fs : List Field) (deep : Bool := false)
    (invs : List (Invariant × Name × List String) := []) (twin : Bool := false) : PM String := do
  let dc ← useStd "dataclass"
  let lines ← fs.mapM fun f => return s!"    {member f.name}: {← ty f.ty}\n"
  let body := if lines.isEmpty then "    pass\n" else String.join lines
  -- host code constructing one: its fields are checked, a `dict` copied
  -- into a `PMap` (audit/py F8), its invariants checked as decoders do
  -- (an internal twin: only generated code makes one)
  let post ← if fs.isEmpty || twin then pure "" else do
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
    let invLines ← invs.mapM fun (i, f, as) => do
      let args := ", ".intercalate (as.map fun a => s!"self.{member a}")
      let fail := s!"raise {← rt "InvalidValueError"}({strLit s!"a {name}: it {i.message}"}, self)"
      return s!"        if not {← callee f}({args}):\n            {fail}\n"
    pure (s!"\n    def __post_init__(self) -> None:\n{checks}" ++ String.join invLines)
  -- generated code constructing one: no checks (its values are Lean's)
  let mk ← if fs.isEmpty || twin then pure "" else do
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

/-- The internal twin classes of type `d`: no checks, the fields at the types generated
code gives them. -/
def twinDecl (d : TypeDecl) : PM (List String) := do
  let types := (← read).types
  let name ← useSymbol (twinName d.name)
  match d with
  | .struct _ ps fs => return [← dataclass name ps fs (recursiveType types d.name) (twin := true)]
  | .enum .. => return []
  | .union n ps cs =>
    let classes ← cs.mapM fun c => do
      let used := c.fields.flatMap (tyVars ·.ty)
      let cps := ps.filter used.contains
      dataclass (← useSymbol (twinName (n ++ Name.mkSimple c.name))) cps c.fields (recursiveType types n)
        (twin := true)
    let alts ← cs.mapM fun c => do
      let used := c.fields.flatMap (tyVars ·.ty)
      let cps := ps.filter used.contains
      let cls ← useSymbol (twinName (n ++ Name.mkSimple c.name))
      let vs ← cps.mapM typeVarM
      return if cps.isEmpty then cls else s!"{cls}[{", ".intercalate vs}]"
    let used := ((← read).twinsUsed.map (·.contains n)).getD true
    let tps ← typeParams ps
    return classes ++ (if used then [s!"type {name}{tps} = {" | ".intercalate alts}\n"] else [])

def typeDeclHost (d : TypeDecl) : PM (List String) := do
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

/-- The declarations of type `d`: its host classes, then (a type whose values differ
inside generated code, `Ctx.conv`) its internal twins. -/
def typeDecl (d : TypeDecl) : PM (List String) := do
  let host ← withReader ({ · with host := true }) (typeDeclHost d)
  if !(← read).conv.contains d.name then return host
  return host ++ (← twinDecl d)

/-- The symbol of `<f>_unchecked`, an exported function without its checks. -/
def uncheckedSym (n : Name) : Name := .str n "«leanto unchecked»"

/-- The symbol of the trace recorder of workflow `n` (`workflow_recorder`). -/
def recorderSym (n : Name) : Name := .str n "«leanto recorder»"

def fnDecl (f : FnDecl) : PM String := do
  -- `N` and `n` are both `n` in Python
  let ctx ← read
  let globals := ctx.globals
  let conv (n : String) : String := let s := snakeId n; if globals.contains s then s ++ "_" else s
  -- the tree keeps the IR's names; `rename` is how each is printed
  -- (`FnDecl.uniqueLocals`'s renaming, as a map)
  let names := (IR.localsOfBlock (f.params.map (·.1)).toArray f.body).toList
  let m := IR.disambiguate conv names
  let rename : Std.HashMap String String := names.foldl (init := {}) fun r n =>
    r.insert n (conv (m.getD n n))
  let taken := rename.fold (init := ({} : Std.HashSet String)) fun s _ v => s.insert v
  modify fun st => { st with locals := {}, taken, rename, errors := #[] }
  let name ← useSymbol f.name
  let ps ← f.params.mapM fun (n, t) => do
    addLocal n t
    return s!"{← localId n}: {← ty t}"
  -- the parameters as host code passes them
  let psH ← f.params.mapM fun (n, t) => do return s!"{← localId n}: {← tyH t}"
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let (lean, more) := (Common.consumeDoc? f).getD (f.name.toString, "")
  let esc (s : String) := s.replace "\\" "\\\\" |>.replace "\"" "\\\""
  let doc := esc s!"Lean: `{lean}`{src}{more}."
  -- the contract block (`gen --proofs`): after a blank line, the closing quotes on their own line
  let doc := match Common.docLines f with
    | [] => doc
    | ls => doc ++ "\n\n" ++ "\n".intercalate (ls.map fun l => "    " ++ esc l) ++ "\n    "
  -- an exported function checks what host code passes (runtime/py, "Host
  -- values"); generated code calling it calls `<name>_unchecked` when it
  -- has one (`split`), which skips the checks (a `@[leanto]` function host
  -- code does not see is not an entry point)
  let entry := f.exported && !ctx.mod.isHidden f.name
  let split := entry && ctx.split.contains f.name
  -- an entry point whose signature differs inside generated code: its body is its
  -- internal twin's, which generated code calls (`Ctx.twins`)
  let twin := entry && ctx.twins.contains f.name
  let checked ← if !entry then pure [] else f.params.filterMapM fun (n, t) => do
    if t matches .unit then return none
    let copy ← if checkKeeps t then pure none else do pure (some (← tyH t))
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
  -- an entry point turns the host's `RecursionError` into a leanto error
  -- that names it (`rt.too_deep`; docs/limitations.md, "Recursion depth")
  let wrapped := entry && !split
  let tbody ← withReader ({ · with recursive, ret := f.ret }) (blockT f.body)
  -- a form the tree cannot express refuses the function, with the reason
  for e in (← get).errors do
    modify fun st => { st with refusals := st.refusals.push s!"{f.name}\t{e}" }
  let guard (inner : String) : PM String := do
    let names ← f.params.mapM (localId ·.1)
    let mut e := "e"
    while names.contains e do e := e ++ "_"
    return s!"    try:\n{inner}    except RecursionError as {e}:\n        raise {← rt "too_deep"}({e}, {strLit name})\n"
  -- a type parameter only in the result (`instInhabitedList : Inhabited (List α)`)
  -- is instantiated by the caller's annotation; pyright flags it as unsolvable,
  -- and one that occurs once in the signature, not as a type argument
  -- (`Option.decidableEqNone (o : Option α) : Bool`, `A | None`), as better
  -- written `object`
  let argVars := f.params.flatMap (tyVars ·.2)
  let sigVars := argVars ++ tyVars f.ret
  -- (inside generated code an `Option α` is `rt.Some[A] | None`: `A` is no bare variable)
  let bare (host : Bool) (v : String) : Bool := (f.params.map (·.2) ++ [f.ret]).any fun
    | .var w => w == v
    | .option (.var w) => host && w == v
    | _ => false
  let once (host : Bool) (v : String) : Bool := (sigVars.filter (· == v)).length == 1 && bare host v
  -- the type variables of the result outside a `List` or an `Option`, which inside
  -- generated code are unions (`rt.Cons[A] | rt.Nil`), where pyright accepts a
  -- variable that only the result has
  let rec outsideUnions : Ty → List String
    | .var n => [n]
    | .list _ | .option _ => []
    | .array t => outsideUnions t
    | .except a b | .prod a b | .map a b | .tmap a b => outsideUnions a ++ outsideUnions b
    | .fn as r => as.flatMap outsideUnions ++ outsideUnions r
    | .named _ as => as.flatMap outsideUnions
    | _ => []
  let resultOnly (host : Bool) (v : String) : Bool :=
    !argVars.contains v && (host || (outsideUnions f.ret).contains v)
  let ignoreOf (host : Bool) : String :=
    if f.typeParams.any (fun v => resultOnly host v || once host v) then "  # pyright: ignore[reportInvalidTypeVarUse]" else ""
  -- (`sig` prints generated code's types; an entry point without a twin has no `Option`)
  let ignore := ignoreOf false
  let sig (n : String) : PM String := do
    return s!"def {n}{← typeParams f.typeParams}({", ".intercalate ps}) -> {← ty f.ret}:{ignore}\n"
  let sigH (n : String) : PM String := do
    return s!"def {n}{← typeParams f.typeParams}({", ".intercalate psH}) -> {← tyH f.ret}:{ignoreOf true}\n"
  -- the function holding the tree, printed (`canon = false`) or in its
  -- canonical form (tests/py-ast)
  let pfn : Ast.PFn := { name := f.name, params := f.params, ret := f.ret, body := tbody }
  if twin then
    let tname ← useSymbol (twinName f.name)
    let twinText (canon : Bool) : PM String := do
      return s!"{← sig tname}    \"\"\"`{name}` inside generated code (its lists are cons cells, its options tagged).\"\"\"\n{Ast.pBlock canon tbody 1}"
    let canonText ← twinText true
    modify fun st => { st with trees := st.trees.push (pfn, tname, canonText) }
    -- host code's arguments converted, the twin called, its result converted back; a
    -- value of a recursive type converted under `rt.deep` (`rt.in_deep`: the twin
    -- itself runs at the default recursion limit)
    let top (toI : Bool) (t : Ty) (v : String) : PM String := do
      if !(← needsConv t) then return v
      if mentionsRecursive ctx.types t then return s!"{← rt "in_deep"}({← convFn toI t}, {v})"
      convE toI t v
    let args ← f.params.mapM fun (n, t) => do top true t (← localId n)
    let res ← top false f.ret s!"{tname}({", ".intercalate args})"
    let host ← if split then do
        let impl ← useSymbol (uncheckedSym f.name)
        let names ← f.params.mapM (localId ·.1)
        let ret ← guard s!"        return {impl}({", ".intercalate names})\n"
        pure (s!"{← sigH name}    \"\"\"{doc}\"\"\"\n{String.join checks}{ret}\n\n" ++
          s!"{← sigH impl}    \"\"\"`{name}` without checking its arguments.\"\"\"\n    return {res}\n")
      else do
        let ret ← guard s!"        return {res}\n"
        pure s!"{← sigH name}    \"\"\"{doc}\"\"\"\n{String.join checks}{ret}"
    return host ++ "\n\n" ++ (← twinText false)
  if split then
    let impl ← useSymbol (uncheckedSym f.name)
    let args ← f.params.mapM (localId ·.1)
    let callI := s!"{impl}({", ".intercalate args})"
    let ret ← guard s!"        return {callI}\n"
    let implText (canon : Bool) : PM String := do
      return s!"{← sig impl}    \"\"\"`{name}` without checking its arguments (generated code calls this).\"\"\"\n{Ast.pBlock canon tbody 1}"
    let canonText ← implText true
    modify fun st => { st with trees := st.trees.push (pfn, impl, canonText) }
    return s!"{← sig name}    \"\"\"{doc}\"\"\"\n{String.join checks}{ret}\n\n" ++ (← implText false)
  let text (canon : Bool) : PM String := do
    let body := Ast.pBlock canon tbody (if wrapped then 2 else 1)
    let body ← if wrapped then guard body else pure body
    return s!"{← sig name}    \"\"\"{doc}\"\"\"\n{String.join checks}{body}"
  let canonText ← text true
  modify fun st => { st with trees := st.trees.push (pfn, name, canonText) }
  text false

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
    (dirs : Std.HashSet String) (codable : Std.HashSet Name := {}) (calls : Calls := {}) (api : Bool := false)
    (conv : Std.HashSet Name := {}) (twins : Std.HashSet Name := {})
    (sigs : Std.HashMap Name (List String × List Ty × Ty) := {}) :
    String × Array (Ast.PFn × String × String) × Array String := Id.run do
  let path := modulePath dirs m.name
  let body : PM String := do
    let ts ← m.types.mapM typeDecl
    let fs ← m.fns.mapM fnDecl
    -- codecs and recorders read and give host code's values
    let hostM {α} (x : PM α) : PM α := withReader ({ · with host := true }) x
    let cs ← hostM <| (m.types.filter (codable.contains ·.name)).mapM codecDecl
    -- the API JSON codecs (`--json api`), after the canonical ones
    let acs : List String ← if api then
        withReader (fun c => { c with api := true, host := true }) ((m.types.filter (codable.contains ·.name)).mapM codecDecl)
      else pure []
    let rs ← hostM <| (Common.workflows m codable.contains).mapM fun (f, args) => recorderDecl f args
    -- the checkers of host values, after the classes they name
    let st ← get
    let consts := st.checks.toList.map fun (n, e) => s!"{n} = {e}\n"
    let checks := if consts.isEmpty && st.checkDefs.isEmpty then [] else
      st.checkDefs.toList ++ (if consts.isEmpty then [] else [String.join consts])
    -- the conversions between host code's values and generated code's
    let convs := st.convDefs.toList
    return "\n\n".intercalate (ts.flatten ++ checks ++ convs ++ fs ++ cs ++ acs ++ rs)
  -- pass 1: which symbols of other modules are used
  let own : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
    if sym.module == m.name then s.insert sym.ident else s
  let ctx0 : Ctx := { module := m.name, symbols, types, globals := own.insertMany moduleLevel, mod := m,
                      cyclic := calls.cyclic, deepFns := calls.deepFns, split := calls.split,
                      conv, twins, sigs }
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
                     cyclic := calls.cyclic, deepFns := calls.deepFns, split := calls.split,
                     conv, twins, sigs, twinsUsed := some st0.usedTwins }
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
  -- the internal twins of another module's declarations (`_<name>_internal`) are
  -- private to the generated package, not to their module
  let twinImports := st.external.toList.any fun n => n.isStr && n.getString! == "«leanto internal»"
  let pragma := if twinImports then "# pyright: reportPrivateUsage=false\n" else ""
  let header := s!"# @generated by leanto from `{m.name}`. Do not edit.\n{pragma}from __future__ import annotations\n"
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
      else if n.isStr && n.getString! == "«leanto internal»" then false
      else !m.isHidden n
  let pub := symbols.toList.filterMap fun (n, sym) =>
    if sym.module == m.name && isPublic n sym then some sym.ident else none
  let pub := pub.eraseDups.toArray.qsort allLt |>.toList
  let all := s!"__all__: list[str] = [{", ".intercalate (pub.map fun i => s!"\"{i}\"")}]\n"
  (header ++ imports ++ "\n" ++ all ++ "\n\n" ++ body, st.trees, st.refusals)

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

/-- All generated files: (root-relative path, contents); every function's tree
with the file and the Python function holding it and its canonical form
(tests/py-ast); and the refusals (`<function>\t<why>`: a body the tree cannot
express, which `gen` reports instead of writing anything). -/
def generateAll (mods : Array Module) (codecs := true) (api := false) :
    Array (String × String) × Array (Ast.PFn × String × String × String) × Array String := Id.run do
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
  -- internal twins (`Ctx.conv`, `Ctx.twins`): `_<Type>Internal`, `_<name>_internal`
  let conv := convTypes types
  let mut twins : Std.HashSet Name := {}
  let mut sigs : Std.HashMap Name (List String × List Ty × Ty) := {}
  for m in mods do
    let mut taken : Std.HashSet String := symbols.fold (init := {}) fun s _ sym =>
      if sym.module == m.name then s.insert sym.ident else s
    let fresh (taken : Std.HashSet String) (base : String) : String := Id.run do
      let mut id := base
      while taken.contains id do id := id ++ "_"
      return id
    for t in m.types do
      if conv.contains t.name then
        let mut names := [t.name]
        if let .union n _ cs := t then names := names ++ cs.map fun c => n ++ Name.mkSimple c.name
        for n in names do
          let base := (symbols[n]?.map (·.ident)).getD (className n.toString)
          let id := fresh taken ("_" ++ (base.dropWhile (· == '_')).toString ++ "Internal")
          taken := taken.insert id
          symbols := symbols.insert (twinName n) { module := m.name, ident := id, kind := .type }
    for f in m.fns do
      sigs := sigs.insert f.name (f.typeParams, f.params.map (·.2), f.ret)
      let entry := f.exported && !m.isHidden f.name
      if entry && (f.params.any (needsConvIn conv ·.2) || needsConvIn conv f.ret) then
        twins := twins.insert f.name
        let base := (symbols[f.name]?.map (·.ident)).getD (snakeId f.name.toString)
        let id := fresh taken ("_" ++ (base.dropWhile (· == '_')).toString ++ "_internal")
        taken := taken.insert id
        symbols := symbols.insert (twinName f.name) { module := m.name, ident := id, kind := .fn }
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
  let printed := mods.map fun m =>
    let path := modulePath dirs m.name
    let (text, trees, refusals) := printModule m symbols types dirs codable calls api conv twins sigs
    ((path, text), trees.map (fun (x : Ast.PFn × String × String) => (x.1, path, x.2.1, x.2.2)), refusals)
  let mut files := printed.map (·.1)
  let trees := printed.flatMap (·.2.1)
  let refusals := printed.flatMap (·.2.2)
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
  (files.push ("leanto_rt.py", if api then runtimeSource else runtimeCanonical), trees, refusals)

/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) (codecs := true) (api := false) : Array (String × String) :=
  (generateAll mods codecs api).1

end Leanto.Backend.Python
