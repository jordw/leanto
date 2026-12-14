import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import Leanto.IR.Prim
import Leanto.ContractData

/-!
# Core IR

leanto's language-neutral intermediate form (docs/design.md §3.2). Typed and
statement-oriented, so every backend (TypeScript first, then Ruby and Python,
which has statement-only `match` and single-expression lambdas) can print it
directly. Every operation on builtin types is a `prim` with a stable name; each
backend decides how a primitive prints.

All values are immutable. `assign` exists only to rebind loop variables
(self tail calls) and the parameters of join points.
-/

namespace Leanto.IR

open Lean (Json ToJson toJson Name)

inductive Ty where
  | nat | int | bool | string | unit
  /-- IEEE-754 binary64 (`Float`); `docs/design.md §3.3` -/
  | float
  /-- A Unicode scalar value (code point), Lean's `Char`. -/
  | char
  | uint (bits : Nat)
  /-- A signed fixed-width integer (`Int8`..`Int64`, `ISize`), twos-complement
  wraparound semantics (`docs/design.md §3.3`). -/
  | sint (bits : Nat)
  | list (t : Ty) | array (t : Ty) | option (t : Ty)
  | except (e a : Ty)
  | prod (a b : Ty)
  /-- A finite map with keys of a builtin type (`Std.HashMap`). -/
  | map (k v : Ty)
  /-- A finite map in key order: `Std.TreeMap`, whose keys are scalars
  compared by the builtin `compare` (docs/design.md §3.3.1). A `Std.TreeSet`
  is `tmap k .unit`. -/
  | tmap (k v : Ty)
  | fn (args : List Ty) (ret : Ty)
  /-- A user structure or inductive, applied to type arguments. -/
  | named (n : Name) (args : List Ty)
  /-- A type parameter. -/
  | var (n : String)
  /-- A position in a list (a machine integer; introduced by `cursorize`). -/
  | index
  /-- `Leanto.Nat53` (`signed = false`) or `Leanto.Int53`: an integer of
  magnitude below `2^53`, the host's plain number type. -/
  | bounded (signed : Bool)
  /-- A string being built in place: a local of one function that never
  escapes it (Leanto/InPlace.lean; Java, Go, Ruby and Python only). -/
  | strBuf
  deriving Inhabited, BEq, Repr

inductive Lit where
  | nat (n : Nat)
  | str (s : String)
  /-- A valid `Char` (a Unicode scalar value). -/
  | char (c : Char)
  | bool (b : Bool)
  | unit
  /-- A signed fixed-width literal: the signed value `n`, in
  `[-2^(bits-1), 2^(bits-1)-1]` (`Int8.ofInt`/`ofNat` fold to). -/
  | sint (bits : Nat) (n : Int)
  /-- A `Float` by its IEEE-754 bits: the exact value literals and
  `Float.ofBits` fold to (`float_of_bits`, `float_of_scientific`). -/
  | float (bits : UInt64)
  deriving Inhabited, BEq, Repr

/-- What a decoder checks of a value beyond its `Ty`: Lean's refinements
that `Ty` erases (`Fin n` is `.nat`, `Vector α n` is `.array α`). The JSON
shape is the `Ty`'s; a decoder rejects what no Lean value encodes to. -/
inductive Refine where
  | plain
  /-- `Fin n`: a `Nat` below `n`. -/
  | fin (n : Nat)
  /-- `Vector α n`: an array of `n` elements, each checked by `elem`. -/
  | vector (n : Nat) (elem : Refine)
  /-- The type arguments of a `.list`/`.array`/`.option` (one), `.prod`,
  `.except`, `.map` (two) or `.named` (one per argument), each checked by
  its own refinement. -/
  | args (rs : List Refine)
  deriving Inhabited, BEq, Repr

def Refine.isPlain : Refine → Bool
  | .plain => true
  | _ => false

structure Field where
  name : String
  ty : Ty
  /-- What a decoder checks beyond `ty` (`Fin`'s bound, `Vector`'s size). -/
  refine : Refine := .plain
  /-- Its JSON key (docs/design.md §3.5): Lean's field name as written
  (`get?`), which `name`, an identifier, may not be (`get_`); empty: `name`,
  with `tag` written `tag_`. -/
  key : String := ""
  deriving Inhabited, BEq, Repr

/-- The JSON key of a field: Lean's name (`Leanto.EncodeJson`). -/
def Field.jsonKey (f : Field) : String :=
  if !f.key.isEmpty then f.key else if f.name == "tag" then "tag_" else f.name

structure Ctor where
  name : String
  fields : List Field
  /-- Its JSON tag: Lean's constructor name (`mk'`); empty: `name`. -/
  tag : String := ""
  deriving Inhabited, BEq, Repr

def Ctor.jsonTag (c : Ctor) : String := if c.tag.isEmpty then c.name else c.tag

/-- The digit character for a value below 16 (`'0'`…`'9'`, `'a'`…`'f'`);
`Nat.toDigits` stops at base 10 (`'*'` beyond), so the backends' hex
literals and the codecs use this. -/
def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- `n` as 16 lowercase hex digits, zero-padded. -/
def hex16 (n : Nat) : String :=
  let rec digits (n : Nat) (acc : List Char) : List Char :=
    if h : n = 0 then (if acc.isEmpty then ['0'] else acc)
    else
      have : n / 16 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      digits (n / 16) (hexDigitChar (n % 16) :: acc)
  let h := digits n []
  String.ofList (List.replicate (16 - h.length) '0' ++ h)

/-- `1 <<< bits`, the modulus a `sint bits` wraps by. -/
def sintMod (bits : Nat) : Int := 1 <<< bits

/-- `n` mod `2^bits`, made non-negative (`Int.%`, Lean's `emod`, is
Euclidean): the twos-complement bit pattern of the wrapped value. -/
def sintBits (n : Int) (bits : Nat) : Int := n % (1 <<< bits)

/-- The signed value whose twos-complement bit pattern is `n mod 2^bits`: in
`[-2^(bits-1), 2^(bits-1)-1]` (`Int8.ofInt`/`ofNat`). -/
def sintSigned (n : Int) (bits : Nat) : Int :=
  let k : Int := n % (1 <<< bits)
  if k >= (1 <<< (bits - 1)) then k - (1 <<< bits) else k

/-- The IEEE-754 bit pattern of `+NaN`: the quiet NaN `Float.nan` folds to. -/
def nanBits : UInt64 := 0x7FF0000000000000 + 0x8000000000000

/-- Whether a `Float` bit pattern is a NaN (exponent all ones, mantissa nonzero). -/
def isNaNBits (b : UInt64) : Bool :=
  (b &&& 0x7FF0000000000000) == 0x7FF0000000000000 && (b &&& 0xFFFFFFFFFFFFF) != 0

inductive TypeDecl where
  | struct (n : Name) (params : List String) (fields : List Field)
  /-- An inductive whose constructors carry no fields; `tags`: their JSON
  strings, Lean's names (empty: the same as `ctors`). -/
  | enum (n : Name) (ctors : List String) (tags : List String)
  | union (n : Name) (params : List String) (ctors : List Ctor)
  deriving Inhabited, BEq, Repr

/-- The JSON string of enum constructor `c` (Lean's name). -/
def enumTag (cs tags : List String) (c : String) : String :=
  ((cs.zip tags).lookup c).getD c

def TypeDecl.name : TypeDecl → Name
  | .struct n .. | .enum n .. | .union n .. => n

mutual
inductive Expr where
  | var (n : String)
  | lit (l : Lit)
  /-- Call of a user function. -/
  | call (f : Name) (args : List Expr)
  /-- Call of a runtime primitive (`nat_add`, `list_foldl`, …). -/
  | prim (op : IR.Prim) (args : List Expr)
  /-- Call of a local function value. -/
  | apply (f : Expr) (args : List Expr)
  | field (e : Expr) (f : String)
  /-- A structure value or a constructor of a user inductive. Fields by name. -/
  | construct (ty : Name) (ctor : String) (args : List (String × Expr))
  | lambda (params : List (String × Ty)) (ret : Ty) (body : List Stmt)

/-- One `match_` arm: constructor name and the fields it binds (field, local). -/
inductive Arm where
  | mk (ctor : String) (binds : List (String × String)) (body : List Stmt)

inductive Stmt where
  | let_ (n : String) (ty : Ty) (e : Expr)
  /-- A variable assigned later (join point parameters). -/
  | declare (n : String) (ty : Ty)
  /-- A mutable variable with an initial value (list cursors). -/
  | var_ (n : String) (ty : Ty) (e : Expr)
  /-- Simultaneous assignment. -/
  | assign (targets : List (String × Expr))
  /-- `match` on a value of type `ty` (a user inductive or a builtin such as
  `List`/`Option`). Arms are named by constructor. -/
  | match_ (scrut : Expr) (ty : Ty) (arms : List Arm) (default : Option (List Stmt))
  | if_ (c : Expr) (t e : List Stmt)
  /-- `while (true)`; leave with `return_`, repeat with `continue_`. -/
  | loop (body : List Stmt)
  | continue_
  | return_ (e : Expr)
  | unreachable_
end

instance : Inhabited Expr := ⟨.lit .unit⟩
instance : Inhabited Stmt := ⟨.unreachable_⟩

structure SourceLoc where
  file : String
  line : Nat
  col : Nat
  deriving Inhabited, BEq, Repr

structure FnDecl where
  name : Name
  typeParams : List String
  params : List (String × Ty)
  ret : Ty
  body : List Stmt
  source : Option SourceLoc := none
  /-- Tagged `@[leanto]` (public API) rather than pulled in as a dependency. -/
  exported : Bool := false
  /-- The Lean docstring, if any (Rust prints it: audit/rs R15). -/
  doc : Option String := none
  /-- Hypotheses and refined parameter types the signature loses (proofs are
  erased, `Fin n` and `{x // p x}` become their carrier): `h : i < xs.size`
  (Rust prints them in the docs: audit/rs R13). -/
  requires : List String := []
  /-- How many of the last `params` Lean's signature puts in the result type
  (`def adder (k : Nat) : Nat → Nat := fun x => …` has one: `adder k` is a
  function); a backend may export the function as returning a function of
  them. Set for exported functions only. -/
  curried : Nat := 0
  /-- The contract (specs, checks at the call), set by `gen --proofs`
  (Leanto/Contract.lean) and printed in the doc comment by every backend
  through `Leanto.Backend.Common.contractLines`. `none` otherwise: output
  without `--proofs` is unchanged. -/
  contract : Option Leanto.Contract.FnContract := none
  /-- The translation label, set by `gen --validate` (Leanto/Validate.lean):
  `leanto: translation proved (…)` or `leanto: translation tested only (…)`,
  printed as a line of the doc comment by every backend through
  `Leanto.Backend.Common.validationLines`. `none` otherwise: output without
  `--validate` is unchanged. -/
  validated : Option String := none
  deriving Inhabited

/-- A proposition a decoder checks on the decoded fields of a constructor:
a proof field (`pos : n > 0`), or a bound that depends on another field
(`i : Fin n`, `v : Vector α n`, `{x // p x}`). Lean has no value that breaks
it, so neither may a decoder produce one. -/
structure Invariant where
  /-- The type and its constructor (IR name; a structure's is `""`). -/
  type : Name
  ctor : String
  /-- The Lean field it comes from, and the proposition as Lean prints it. -/
  field : String
  prop : String
  /-- The function deciding it (`Bool`, a hidden function of the type's
  module) and the fields it takes (IR names), or why no decoder can check
  it: then the type has no codec (`leanto gen` reports it, unless
  `--no-codecs`). -/
  check : Except String (Name × List String)
  loc : Option SourceLoc := none
  deriving Inhabited

/-- The message a decoder gives for a broken invariant (after the path). -/
def Invariant.message (i : Invariant) : String := s!"violates {i.field} ({i.prop})"

/-- Everything generated from one Lean module. -/
structure Module where
  name : Name
  types : List TypeDecl
  fns : List FnDecl
  /-- Declarations (types and functions) host code does not see: everything
  that is not `@[leanto]`, not in the signature of something that is, and
  not a library type such a signature uses (docs/guide.md, "What to tag").
  Each backend prints them as private as its language allows. -/
  hidden : List Name := []
  /-- The hidden declarations another generated module uses, with those
  modules: they cannot be private to their own file. -/
  shared : List (Name × List Name) := []
  /-- Type-class dictionaries (`Inhabited`, `BEq`, …): no JSON codec. -/
  classes : List Name := []
  /-- What decoders of this module's types check beyond the fields' types. -/
  invariants : List Invariant := []
  /-- Rust only (`Lower.lowerAll (traits := true)`, audit/rs R8): types of
  this module whose host traits follow a hand-written Lean instance rather
  than the derived, structural ones. `(type, class, inst)` with `class` one
  of `BEq`, `Ord`, `Hashable`, `Inhabited`, `Compare`: `some f` implements the
  matching trait (`PartialEq`/`Eq`, `PartialOrd`/`Ord`, `Hash`, `Default`)
  by calling the lowered instance `f`; `none` leaves it unimplemented
  (deriving it would contradict the Lean instance). A type with no entry
  for a class derives the trait (no `Default`). -/
  traitImpls : List (Name × String × Option Name) := []
  /-- The Lean docstrings of this module's types (by type name), their
  constructors (`T.<ctor>`, Lean's constructor name) and structure fields
  (`T.<field>`, Lean's field name); Rust prints them (audit/rs R15). -/
  docs : List (Name × String) := []
  deriving Inhabited

/-- The decidable invariants a decoder checks on constructor `ctor` of
type `n` (`""` for a structure), with their functions and arguments. -/
def Module.checksOf (m : Module) (n : Name) (ctor : String) : List (Invariant × Name × List String) :=
  m.invariants.filterMap fun i =>
    if i.type == n && i.ctor == ctor then
      match i.check with
      | .ok (f, as) => some (i, f, as)
      | .error _ => none
    else none

/-- The check functions of `m`'s invariants. -/
def Module.checkFns (m : Module) : List Name :=
  m.invariants.filterMap fun i => match i.check with
    | .ok (f, _) => some f
    | .error _ => none
def Module.isHidden (m : Module) (n : Name) : Bool := m.hidden.contains n

/-- The other modules that use `n`, a hidden declaration of `m`. -/
def Module.usersOf (m : Module) (n : Name) : List Name :=
  (m.shared.find? (·.1 == n)).map (·.2) |>.getD []

/-- The types that may get a JSON codec: the ones host code sees, except
type-class dictionaries. (A codec is dropped later if a field has no
encoding, e.g. a function.) -/
def codecCandidates (mods : Array Module) : List Name :=
  mods.toList.flatMap fun m =>
    (m.types.filter fun d => !m.isHidden d.name && !m.classes.contains d.name).map (·.name)

/-- The key kind of an ordered map (`tmap`) whose keys are of type `t`: the
literal the `tmap_empty`/`tmap_of_list` primitives carry, which names the
comparison the backend implements (docs/design.md §3.3.1). `none` for any
other key type. -/
def Ty.orderedKind? : Ty → Option String
  | .nat => some "nat" | .int => some "int" | .string => some "string"
  | .char => some "char" | .bool => some "bool"
  | .uint 8 => some "uint8" | .uint 16 => some "uint16"
  | .uint 32 => some "uint32" | .uint 64 => some "uint64"
  | _ => none

/-- Whether values of `t` have a JSON encoding (given the codable types). -/
partial def Ty.codable (ok : Name → Bool) : Ty → Bool
  | .fn .. | .index => false
  | .list t | .array t | .option t => t.codable ok
  | .except a b | .prod a b | .map a b | .tmap a b => a.codable ok && b.codable ok
  | .named n as => ok n && as.all (Ty.codable ok)
  | _ => true

/-- The types that get a JSON codec: `codecCandidates`, minus those with a
field that has no encoding (a function), then whatever contains one of those. -/
def codableTypes (mods : Array Module) : Std.HashSet Name := Id.run do
  let all := mods.toList.flatMap (·.types)
  let tys : TypeDecl → List Ty
    | .struct _ _ fs => fs.map (·.ty)
    | .union _ _ cs => cs.flatMap (·.fields.map (·.ty))
    | .enum .. => []
  let mut ok : Std.HashSet Name := Std.HashSet.ofList (codecCandidates mods)
  let mut changed := true
  while changed do
    changed := false
    for d in all do
      if ok.contains d.name && !(tys d).all (Ty.codable ok.contains) then
        ok := ok.erase d.name
        changed := true
  return ok

/-- The invariants no decoder can check, of types that would get a codec:
`leanto gen` refuses to write codecs for them (`--no-codecs` leaves codecs out). -/
def codecErrors (mods : Array Module) : List Invariant :=
  let ok := codableTypes mods
  mods.toList.flatMap fun m => m.invariants.filter fun i => ok.contains i.type && i.check matches .error _

/-- The located error `leanto gen` reports for `i` (`codecErrors`). -/
def Invariant.render (i : Invariant) : String :=
  let where_ := match i.loc with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  let why := match i.check with | .error w => w | .ok _ => ""
  s!"{where_}error: no JSON codec for `{i.type}`: a decoder cannot check its field `{i.field}` ({i.prop}): {why}. " ++
    "A decoder that skipped the check would build values Lean cannot have, where code proved safe can crash or give wrong results. " ++
    "Generate without codecs (`--no-codecs`), decode into a type without the refinement, and build this one with a function that checks it"

/-- The refinement of each type argument of `t` (`.list`/`.array`/`.option`:
one; `.prod`/`.except`/`.map`: two; `.named`: one per argument) under `r`. -/
def Refine.argsOf (r : Refine) (n : Nat) : List Refine :=
  match r with
  | .args rs => rs ++ List.replicate (n - rs.length) .plain
  | .vector _ r => if n == 1 then [r] else List.replicate n .plain
  | _ => List.replicate n .plain

/-- Hidden and used only in its own module: private to the file. -/
def Module.isLocal (m : Module) (n : Name) : Bool :=
  m.isHidden n && (m.usersOf n).isEmpty

/-- Identifiers no local may use in any backend (TS, Python, Ruby keywords and
builtins the generated code relies on). -/
def reserved : List String := [
  -- TypeScript / JavaScript
  "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
  "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import", "in",
  "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try",
  "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface",
  "package", "private", "protected", "public", "await", "async", "undefined", "arguments", "eval",
  "of", "type", "as", "any", "never", "unknown", "number", "bigint", "string", "boolean", "object",
  -- Python
  "and", "assert", "def", "del", "elif", "except", "from", "global", "is", "lambda", "nonlocal",
  "not", "or", "pass", "raise", "with", "None", "True", "False", "match", "self",
  -- Ruby
  "begin", "end", "ensure", "module", "next", "nil", "redo", "rescue", "retry", "then", "unless",
  "until", "when", "alias", "defined", "elsif", "undef",
  -- the runtime import
  "rt"]

/-! ## Use counts and substitution

What the simplifier (Leanto/IR/Simplify.lean) and the backends build on: the
names a block binds, how often each variable is used, and substitution (which
rebuilds primitives through `peephole`). -/

/-! Structural (total) versions: the simplifier is proved about these
(Correctness/Passes/Simplify.lean), so none of them may be `partial`. -/

mutual
/-- Names bound in a block, not looking into nested lambdas. -/
def boundInB (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest => boundInB (boundInS acc st) rest

def boundInS (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ n .. | .declare n _ | .var_ n .. => acc.insert n
  | .match_ _ _ arms d =>
    let acc := boundInArms acc arms
    match d with | some b => boundInB acc b | none => acc
  | .if_ _ t e => boundInB (boundInB acc t) e
  | .loop b => boundInB acc b
  | _ => acc

def boundInArms (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ bs b :: arms => boundInArms (boundInB (bs.foldl (fun a (_, l) => a.insert l) acc) b) arms
end

/-- Names bound in `b`, not looking into nested lambdas. -/
def boundIn (b : List Stmt) : Std.HashSet String := boundInB {} b

/- Use counts. `scope` holds the names bound inside the innermost enclosing
lambda or loop (`none` at top level); a use of a name bound outside it counts 2. -/
mutual
def countExpr (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    Expr → Std.HashMap String Nat
  | .var n =>
    let w := match scope with | some sc => if sc.contains n then 1 else 2 | none => 1
    m.insert n (m.getD n 0 + w)
  | .lit _ => m
  | .call _ as | .prim _ as => countExprs scope m as
  | .apply f as => countExprs scope (countExpr scope m f) as
  | .field e _ => countExpr scope m e
  | .construct _ _ as => countFields scope m as
  | .lambda ps _ b => countBlock (some ((boundIn b).insertMany (ps.map (·.1)))) m b

def countExprs (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    List Expr → Std.HashMap String Nat
  | [] => m
  | e :: es => countExprs scope (countExpr scope m e) es

def countFields (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    List (String × Expr) → Std.HashMap String Nat
  | [] => m
  | (_, e) :: es => countFields scope (countExpr scope m e) es

def countStmt (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    Stmt → Std.HashMap String Nat
  | .let_ _ _ e | .var_ _ _ e => countExpr scope m e
  | .declare .. | .continue_ | .unreachable_ => m
  | .assign ts => countFields scope m ts
  | .match_ s _ arms d =>
    -- a scrutinee is read again by each arm's bindings: never inline into it
    let m := countExpr scope (countExpr scope m s) s
    let m := countArms scope m arms
    match d with | some b => countBlock scope m b | none => m
  | .if_ c t e => countBlock scope (countBlock scope (countExpr scope m c) t) e
  | .loop b => countBlock (some (boundIn b)) m b
  | .return_ e => countExpr scope m e

def countArms (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat) :
    List Arm → Std.HashMap String Nat
  | [] => m
  | .mk _ _ b :: arms => countArms scope (countBlock scope m b) arms

def countBlock (scope : Option (Std.HashSet String)) (m : Std.HashMap String Nat)
    (b : List Stmt) : Std.HashMap String Nat :=
  match b with
  | [] => m
  | st :: rest => countBlock scope (countStmt scope m st) rest
end

/-- Local simplifications of primitive calls. -/
def peephole : IR.Prim → List Expr → Expr
  -- `if b` reaches LCNF as `Bool.decEq b true`
  | .bool_eq, [x, .lit (.bool true)] | .bool_eq, [.lit (.bool true), x] => x
  | .bool_eq, [x, .lit (.bool false)] | .bool_eq, [.lit (.bool false), x] => .prim .bool_not [x]
  -- `Char` literals reach LCNF as `Char.ofNat n`
  | .char_of_nat, [.lit (.nat n)] =>
    .lit (.char (Char.ofNat n))  -- `'\0'` when `n` is not a scalar value, as in Lean
  | .char_val, [.lit (.char c)] => .lit (.nat c.toNat)
  -- comparisons of `Char`s through their `UInt32` values (`==` on `Char`)
  | (.uint 32 "eq"), [.prim .char_val [a], .prim .char_val [b]] => .prim .char_eq [a, b]
  | (.uint 32 "lt"), [.prim .char_val [a], .prim .char_val [b]] => .prim .char_lt [a, b]
  | (.uint 32 "le"), [.prim .char_val [a], .prim .char_val [b]] => .prim .char_le [a, b]
  -- `c.val ≤ 122` (`Char.isLower`) as `c ≤ 'z'`
  | (.uint 32 "eq"), [.prim .char_val [a], .lit (.nat n)] =>
    if n.isValidChar then .prim .char_eq [a, .lit (.char (Char.ofNat n))] else .prim (.uint 32 "eq") [.prim .char_val [a], .lit (.nat n)]
  | (.uint 32 "lt"), [.prim .char_val [a], .lit (.nat n)] =>
    if n.isValidChar then .prim .char_lt [a, .lit (.char (Char.ofNat n))] else .prim (.uint 32 "lt") [.prim .char_val [a], .lit (.nat n)]
  | (.uint 32 "le"), [.prim .char_val [a], .lit (.nat n)] =>
    if n.isValidChar then .prim .char_le [a, .lit (.char (Char.ofNat n))] else .prim (.uint 32 "le") [.prim .char_val [a], .lit (.nat n)]
  | (.uint 32 "lt"), [.lit (.nat n), .prim .char_val [b]] =>
    if n.isValidChar then .prim .char_lt [.lit (.char (Char.ofNat n)), b] else .prim (.uint 32 "lt") [.lit (.nat n), .prim .char_val [b]]
  | (.uint 32 "le"), [.lit (.nat n), .prim .char_val [b]] =>
    if n.isValidChar then .prim .char_le [.lit (.char (Char.ofNat n)), b] else .prim (.uint 32 "le") [.lit (.nat n), .prim .char_val [b]]
  -- `a = b`, `a == b` on `Nat53`/`Int53` reach LCNF as `a.val = b.val`
  | .nat_eq, [.prim .n53_to_nat [a], .prim .n53_to_nat [b]] => .prim .n53_eq [a, b]
  | .nat_lt, [.prim .n53_to_nat [a], .prim .n53_to_nat [b]] => .prim .n53_lt [a, b]
  | .nat_le, [.prim .n53_to_nat [a], .prim .n53_to_nat [b]] => .prim .n53_le [a, b]
  | .int_eq, [.prim .i53_to_int [a], .prim .i53_to_int [b]] => .prim .i53_eq [a, b]
  | .int_lt, [.prim .i53_to_int [a], .prim .i53_to_int [b]] => .prim .i53_lt [a, b]
  | .int_le, [.prim .i53_to_int [a], .prim .i53_to_int [b]] => .prim .i53_le [a, b]
  -- a literal of a bounded type: the (clamped) number itself
  | .n53_of_nat, [.lit (.nat n)] => .prim .n53_lit [.lit (.nat (min n 9007199254740991))]
  | .i53_of_nat, [.lit (.nat n)] => .prim .i53_lit [.lit (.nat (min n 9007199254740991))]
  -- `a < b` on `Nat` (and on string positions) reaches LCNF as `a.succ ≤ b`
  | .nat_le, [.prim .nat_add [a, .lit (.nat 1)], b] => .prim .nat_lt [a, b]
  -- the `sep == ""` guard of an inlined `String.splitOn "…"`
  | .string_eq, [.lit (.str a), .lit (.str b)] => .lit (.bool (a == b))
  | .bool_not, [.lit (.bool b)] => .lit (.bool !b)
  -- `Float.ofBits` of a literal is the literal itself
  | (IR.Prim.float .of_bits), [.lit (.nat b)] => .lit (.float b.toUInt64)
  | (IR.Prim.float .to_bits), [.lit (.float b)] => .lit (.nat b.toNat)
  -- IEEE-754 equality of two literals: `NaN` equals nothing (not even
  -- itself), `+0` equals `-0`
  | (IR.Prim.float .eq), [.lit (.float a), .lit (.float b)] =>
    if isNaNBits a || isNaNBits b then .lit (.bool false)
    else .lit (.bool (a == b || (a == 0 && b == 0)))
  -- `sint<bits>_<op>` of literal operands fold to the wrapped signed value
  | op, as =>
    match op, as with
    | .sint bits "of_nat", [.lit (.nat n)] => .lit (.sint bits (sintSigned (Int.ofNat n) bits))
    | .sint bits "of_int", [.prim .int_of_nat [.lit (.nat n)]] => .lit (.sint bits (sintSigned (Int.ofNat n) bits))
    | .sint bits "of_int", [.prim .int_neg [.prim .int_of_nat [.lit (.nat n)]]] =>
      .lit (.sint bits (sintSigned (-(Int.ofNat n)) bits))
    | .sint bits "neg", [.lit (.sint _ k)] => .lit (.sint bits (sintSigned (-k) bits))
    | .sint bits "add", [.lit (.sint b x), .lit (.sint c y)] =>
      if b == c then .lit (.sint bits (sintSigned (x + y) bits)) else .prim op as
    | .sint bits "sub", [.lit (.sint b x), .lit (.sint c y)] =>
      if b == c then .lit (.sint bits (sintSigned (x - y) bits)) else .prim op as
    | .sint bits "mul", [.lit (.sint b x), .lit (.sint c y)] =>
      if b == c then .lit (.sint bits (sintSigned (x * y) bits)) else .prim op as
    | _, _ => .prim op as

mutual
def substExpr (inl : Std.HashSet String) (s : Std.HashMap String Expr) : Expr → Expr
  | .var n => s.getD n (.var n)
  | .lit l => .lit l
  | .call f as => .call f (substExprs inl s as)
  | .prim op as => peephole op (substExprs inl s as)
  | .apply f as => .apply (substExpr inl s f) (substExprs inl s as)
  | .field e f => .field (substExpr inl s e) f
  | .construct t c as => .construct t c (substFields inl s as)
  | .lambda ps r b => .lambda ps r (substBlockM inl s b).1

def substExprs (inl : Std.HashSet String) (s : Std.HashMap String Expr) : List Expr → List Expr
  | [] => []
  | e :: es => substExpr inl s e :: substExprs inl s es

def substFields (inl : Std.HashSet String) (s : Std.HashMap String Expr) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, substExpr inl s e) :: substFields inl s es

/-- `substBlockM`: the statements of a block, and the map of inlined
temporaries at its end. A flattened `if` (a literal condition) hands its
branch's map on to the statements after it, as the flat list would. -/
def substBlockM (inl : Std.HashSet String) (s : Std.HashMap String Expr) :
    List Stmt → List Stmt × Std.HashMap String Expr
  | [] => ([], s)
  | .let_ n t e :: rest =>
    let e := substExpr inl s e
    if inl.contains n then substBlockM inl (s.insert n e) rest
    else
      let (r, s') := substBlockM inl s rest
      (.let_ n t e :: r, s')
  | .if_ c t e :: rest =>
    -- a condition that folded to a literal (`if "+" == ""`) keeps one branch
    match substExpr inl s c with
    | .lit (.bool true) =>
      let (r1, s1) := substBlockM inl s t
      let (r2, s2) := substBlockM inl s1 rest
      (r1 ++ r2, s2)
    | .lit (.bool false) =>
      let (r1, s1) := substBlockM inl s e
      let (r2, s2) := substBlockM inl s1 rest
      (r1 ++ r2, s2)
    | c =>
      let (r, s') := substBlockM inl s rest
      (.if_ c (substBlockM inl s t).1 (substBlockM inl s e).1 :: r, s')
  | st :: rest =>
    let st := match st with
      | .assign ts => .assign (substFields inl s ts)
      | .var_ n t e => .var_ n t (substExpr inl s e)
      | .match_ sc t arms d => .match_ (substExpr inl s sc) t
          (substArms inl s arms) (match d with | some b => some (substBlockM inl s b).1 | none => none)
      | .if_ c t e => .if_ (substExpr inl s c) (substBlockM inl s t).1 (substBlockM inl s e).1
      | .loop b => .loop (substBlockM inl s b).1
      | .return_ e => .return_ (substExpr inl s e)
      | st => st
    let (r, s') := substBlockM inl s rest
    (st :: r, s')

def substArms (inl : Std.HashSet String) (s : Std.HashMap String Expr) : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c bs (substBlockM inl s b).1 :: substArms inl s arms
end

/-- `inl`: the temporaries to inline. -/
def substBlock (inl : Std.HashSet String) (s : Std.HashMap String Expr) (b : List Stmt) :
    List Stmt :=
  (substBlockM inl s b).1

/-! ## Generic traversals -/

mutual
/-- Rewrite every expression in a block, bottom-up. Does not enter lambdas
unless `f` does. (Structural, so that proofs can unfold it.) -/
def mapExprs (f : Expr → Expr) : List Stmt → List Stmt
  | [] => []
  | st :: rest => mapStmt f st :: mapExprs f rest

def mapStmt (f : Expr → Expr) : Stmt → Stmt
  | .let_ n t e => .let_ n t (f e)
  | .var_ n t e => .var_ n t (f e)
  | .assign ts => .assign (mapAssigns f ts)
  | .match_ sc t arms d => .match_ (f sc) t (mapArms f arms)
      (match d with | some b => some (mapExprs f b) | none => none)
  | .if_ c t e => .if_ (f c) (mapExprs f t) (mapExprs f e)
  | .loop b => .loop (mapExprs f b)
  | .return_ e => .return_ (f e)
  | st => st

def mapArms (f : Expr → Expr) : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c bs (mapExprs f b) :: mapArms f arms

def mapAssigns (f : Expr → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: ts => (n, f e) :: mapAssigns f ts
end

/-- Lean's own `Array.modify` (`modifyMUnsafe`, inlined into a loop's
specialisation) first stores `unsafeCast ()` in the slot, to keep the array
unique while the function runs, then the result. Storing `()` changes
nothing anyone reads (an `Array Unit` holds only `()`), and in a typed
language it does not compile (`b.set(&i, ())`, audit/rs R7): drop it. -/
partial def dropUnitStoresE : Expr → Expr
  | .prim .array_set [xs, _, .lit .unit] => dropUnitStoresE xs
  | .lambda ps r b => .lambda ps r (mapExprs dropUnitStoresE b)
  | .call f as => .call f (as.map dropUnitStoresE)
  | .prim op as => .prim op (as.map dropUnitStoresE)
  | .apply f as => .apply (dropUnitStoresE f) (as.map dropUnitStoresE)
  | .field e f => .field (dropUnitStoresE e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, dropUnitStoresE e))
  | e => e

mutual
/-- Variables referenced from inside lambda bodies. (Structural, as `mapExprs`.) -/
def lambdaRefsExpr (inLam : Bool) (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .var n => if inLam then acc.insert n else acc
  | .lit _ => acc
  | .call _ as | .prim _ as => lambdaRefsExprs inLam acc as
  | .apply f as => lambdaRefsExprs inLam (lambdaRefsExpr inLam acc f) as
  | .field e _ => lambdaRefsExpr inLam acc e
  | .construct _ _ as => lambdaRefsFields inLam acc as
  | .lambda _ _ b => lambdaRefsBlock true acc b

def lambdaRefsExprs (inLam : Bool) (acc : Std.HashSet String) : List Expr → Std.HashSet String
  | [] => acc
  | e :: es => lambdaRefsExprs inLam (lambdaRefsExpr inLam acc e) es

def lambdaRefsFields (inLam : Bool) (acc : Std.HashSet String) : List (String × Expr) → Std.HashSet String
  | [] => acc
  | (_, e) :: es => lambdaRefsFields inLam (lambdaRefsExpr inLam acc e) es

def lambdaRefsBlock (inLam : Bool) (acc : Std.HashSet String) : List Stmt → Std.HashSet String
  | [] => acc
  | st :: rest => lambdaRefsBlock inLam (lambdaRefsStmt inLam acc st) rest

def lambdaRefsStmt (inLam : Bool) (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => lambdaRefsExpr inLam acc e
  | .assign ts => lambdaRefsFields inLam acc ts
  | .match_ sc _ arms d =>
    let acc := lambdaRefsArms inLam (lambdaRefsExpr inLam acc sc) arms
    match d with | some b => lambdaRefsBlock inLam acc b | none => acc
  | .if_ c t e => lambdaRefsBlock inLam (lambdaRefsBlock inLam (lambdaRefsExpr inLam acc c) t) e
  | .loop b => lambdaRefsBlock inLam acc b
  | _ => acc

def lambdaRefsArms (inLam : Bool) (acc : Std.HashSet String) : List Arm → Std.HashSet String
  | [] => acc
  | .mk _ _ b :: arms => lambdaRefsArms inLam (lambdaRefsBlock inLam acc b) arms
end

/-! ## List cursors

A self-recursive function over a list (`| x :: xs, acc => go xs (acc + x)`)
becomes a loop that matches its list parameter and rebinds it to the tail.
With arrays, binding the tail copies it, so the loop would be O(n²). For
each such parameter `p`, `cursorize` keeps the array and adds an index `i`.
The parameter is the list from `i`; a tail bound by matching it is the list
from `i + 1`, the tail of that from `i + 2`, and so on. A match on any of them
tests the length and reads the element at its offset; passing one back as `p`
advances `i`. A list used any other way is materialised (`list_drop`).

Primitives introduced: `index_zero`, `index_add i k`, `list_done xs i`,
`list_at xs i`, `list_drop xs i`. -/

mutual
/-- Lists derived from `p` by matching, with their offsets from `p`'s cursor
(`p` itself is 0). Names are unique within a function, so one pass suffices
when matches are visited outside-in. -/
def offsetsOf (p : String) (b : List Stmt) (acc : Std.HashMap String Nat) : Std.HashMap String Nat :=
  match b with
  | [] => acc
  | st :: rest => offsetsOf p rest (offsetsStmt p acc st)

def offsetsStmt (p : String) (acc : Std.HashMap String Nat) : Stmt → Std.HashMap String Nat
  | .match_ (.var x) (.list _) arms d =>
    let acc := match acc[x]? with
      | some k => arms.foldl (init := acc) fun acc arm => match arm with
        | .mk "cons" bs _ => match bs.lookup "tail" with
          | some t => acc.insert t (k + 1)
          | none => acc
        | _ => acc
      | none => acc
    let acc := offsetsArms p acc arms
    match d with | some b => offsetsOf p b acc | none => acc
  | .match_ _ _ arms d =>
    let acc := offsetsArms p acc arms
    match d with | some b => offsetsOf p b acc | none => acc
  | .if_ _ t e => offsetsOf p e (offsetsOf p t acc)
  | .loop b => offsetsOf p b acc
  | _ => acc

def offsetsArms (p : String) (acc : Std.HashMap String Nat) : List Arm → Std.HashMap String Nat
  | [] => acc
  | .mk _ _ b :: arms => offsetsArms p (offsetsOf p b acc) arms
end

mutual
/-- Does some `assign` pass a derived list (offset > 0) back as `p`? -/
def advances (p : String) (offs : Std.HashMap String Nat) : List Stmt → Bool
  | [] => false
  | st :: rest => advancesStmt p offs st || advances p offs rest

def advancesStmt (p : String) (offs : Std.HashMap String Nat) : Stmt → Bool
  | .assign ts => ts.any fun (n, e) => n == p && match e with
    | .var v => (offs[v]?.getD 0) > 0
    | _ => false
  | .match_ _ _ arms d =>
    advancesArms p offs arms || (match d with | some b => advances p offs b | none => false)
  | .if_ _ t e => advances p offs t || advances p offs e
  | .loop b => advances p offs b
  | _ => false

def advancesArms (p : String) (offs : Std.HashMap String Nat) : List Arm → Bool
  | [] => false
  | .mk _ _ b :: arms => advances p offs b || advancesArms p offs arms
end

/-- The index expression of cursor `i` at offset `k`. -/
def cursorIdx (i : String) (k : Nat) : Expr :=
  if k == 0 then .var i else .prim .index_add [.var i, .lit (.nat k)]

/-- Any other use of a derived list, in `e`, materialises it (`list_drop`). -/
def cursorFix (p i : String) (offs : Std.HashMap String Nat) (e : Expr) : Expr :=
  substExpr {} (offs.fold (init := {}) fun m v k => m.insert v (.prim .list_drop [.var p, cursorIdx i k])) e

mutual
/-- Rewrite list parameter `p` (element type `t`) with cursor `i`. The arms of a
match are rewritten first, and the nil and cons arms are then picked from them:
the same bodies `cursorBlock` would give the picked arms, so the result is the
same, and the recursion stays structural. -/
def cursorBlock (p i : String) (t : Ty) (offs : Std.HashMap String Nat) : List Stmt → List Stmt
  | [] => []
  | st :: rest => cursorStmt p i t offs st :: cursorBlock p i t offs rest

def cursorStmt (p i : String) (t : Ty) (offs : Std.HashMap String Nat) : Stmt → Stmt
  | .match_ (.var x) (.list et) arms d =>
    let arms' := cursorArms p i t offs arms
    let d' := cursorOpt p i t offs d
    match offs[x]? with
    | none => .match_ (.var x) (.list et) arms' d'
    | some k =>
      let arm (c : String) : List (String × String) × List Stmt :=
        match arms'.find? (fun | .mk n _ _ => n == c) with
        | some (.mk _ bs b) => (bs, b)
        | none => ([], d'.getD [.unreachable_])
      let (_, nilB) := arm "nil"
      let (bs, consB) := arm "cons"
      let used := countBlock none {} consB
      let head := match bs.lookup "head" with
        | some h => if used.contains h then [Stmt.let_ h t (.prim .list_at [.var p, cursorIdx i k])] else []
        | none => []
      .if_ (.prim .list_done [.var p, cursorIdx i k]) nilB (head ++ consB)
  | .assign ts =>
    .assign (ts.foldr (init := []) fun (n, e) acc =>
      if n == p then
        match e with
        | .var v => match offs[v]? with
          | some 0 => acc
          | some k => (i, cursorIdx i k) :: acc
          | none => (p, cursorFix p i offs e) :: (i, .prim .index_zero []) :: acc
        | _ => (p, cursorFix p i offs e) :: (i, .prim .index_zero []) :: acc
      else (n, cursorFix p i offs e) :: acc)
  | .match_ sc ty arms d =>
    .match_ (cursorFix p i offs sc) ty (cursorArms p i t offs arms) (cursorOpt p i t offs d)
  | .if_ c th el => .if_ (cursorFix p i offs c) (cursorBlock p i t offs th) (cursorBlock p i t offs el)
  | .loop b => .loop (cursorBlock p i t offs b)
  | st => mapStmt (cursorFix p i offs) st

def cursorArms (p i : String) (t : Ty) (offs : Std.HashMap String Nat) : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c bs (cursorBlock p i t offs b) :: cursorArms p i t offs arms

def cursorOpt (p i : String) (t : Ty) (offs : Std.HashMap String Nat) : Option (List Stmt) → Option (List Stmt)
  | some b => some (cursorBlock p i t offs b)
  | none => none
end

/-- The first of `base`, `base2`, `base3`, … that `taken` does not hold: the
search of a `while` loop over such names, as a bounded recursion. It tries
`fuel` candidates from index `k`. With `fuel` above the number of names taken,
the first free one is found within the bound, so the bound changes nothing. -/
def firstFree (taken : String → Bool) (base : String) : Nat → Nat → String
  | 0, _ => base
  | fuel + 1, k =>
    let n := if k == 0 then base else s!"{base}{k + 1}"
    if taken n then firstFree taken base fuel (k + 1) else n

/-- Add list cursors to a loop function (see above). `used` are names already
taken in the function. -/
def cursorize (params : List (String × Ty)) (used : Std.HashSet String) (body : List Stmt) : List Stmt := Id.run do
  let [.loop b] := body | return body
  let captured := lambdaRefsBlock false {} b
  let mut b := b
  let mut used := used
  let mut inits := #[]
  for (p, ty) in params do
    let .list t := ty | continue
    let offs := offsetsOf p b (({} : Std.HashMap String Nat).insert p 0)
    if !advances p offs b then continue
    if offs.toList.any (captured.contains ·.1) then continue
    -- the names taken are in `used` or `reserved`: enough candidates to find a free one
    let i := firstFree (fun n => used.contains n || reserved.contains n) "i"
      (used.size + reserved.length + 1) 0
    used := used.insert i
    b := cursorBlock p i t offs b
    inits := inits.push (Stmt.var_ i .index (.prim .index_zero []))
  return inits.toList ++ [.loop b]



/-! ## Nested `Option`

TypeScript, Ruby and Python represent `none` as `null`/`nil`/`None` and
`some v` as `v` itself, so an `Option` whose argument can itself be `null`
(an `Option`, or `Unit`) would collapse `some none` into `none`. Such an
`Option` boxes its value: `some v` is `{ some: v }` in TypeScript,
`Leanto::Rt::Some.new(v)` in Ruby and `rt.Some(v)` in Python, and `none`
stays `null`/`nil`/`None`. Every other `Option` is unchanged.

`Lower` marks the primitives that build or take apart a boxed `Option` with
a `_boxed` suffix (`option_some_boxed`, `list_find_boxed`, …; `Option.map`
has `option_map_boxed_in`, `_out` and `_both`, after which side boxes). A
`match` on one is recognised by its type (`.option t` with `t.nullable`). Java, Go and
Rust have real option types, so `eraseOptionBoxes` drops the suffixes for
them.

Generic code cannot box by its type argument (`some x` with `x : α` is `x`),
so `Lower` lowers a generic function called, or a type used, at a nullable
type argument as a copy at that argument's shape, its non-nullable part a
type parameter (`f._boxed.OptionT` for `Option Nat` and `Option β` alike,
printed `f_at_OptionT`; `Lower.instCall?`, `lowerTy.namedTy`). -/

/-- Values that can be `null`/`nil`/`None` in TypeScript, Ruby and Python. -/
def Ty.nullable : Ty → Bool
  | .option _ | .unit => true
  | _ => false

/-- `op` without its `_boxed…` suffix. -/
def unboxedOp (op : IR.Prim) : IR.Prim :=
  match op.name.splitOn "_boxed" with
  | [base, _] => (Prim.ofString? base).getD op
  | _ => op

mutual
partial def eraseBoxExpr : Expr → Expr
  | .prim op as => .prim (unboxedOp op) (as.map eraseBoxExpr)
  | .call g as => .call g (as.map eraseBoxExpr)
  | .apply f as => .apply (eraseBoxExpr f) (as.map eraseBoxExpr)
  | .field e x => .field (eraseBoxExpr e) x
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, eraseBoxExpr e))
  | .lambda ps r b => .lambda ps r (eraseBoxBlock b)
  | e => e

partial def eraseBoxBlock (b : List Stmt) : List Stmt := mapExprs eraseBoxExpr b
end

/-- Drop the `_boxed` marks (Java, Go, Rust: their options nest). -/
def eraseOptionBoxes (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => { f with body := eraseBoxBlock f.body } }

/-! ## Empty matches

Lowering `o.getD ()` and the like can leave a `match` on a variable whose
arms all do nothing. Rust's clippy rejects the `if o.is_none() {}` that it
prints as (`needless_ifs`), so `dropEmptyMatches` removes such matches for
Rust. -/

partial def dropEmptyMatchesBlock (b : List Stmt) : List Stmt :=
  b.filterMap fun st => match st with
    | .match_ sc t arms d =>
      let arms := arms.map fun | .mk c bs body => Arm.mk c bs (dropEmptyMatchesBlock body)
      let d := d.map dropEmptyMatchesBlock
      let empty := arms.all (fun | .mk _ _ body => body.isEmpty) && d.all (·.isEmpty)
      if empty && sc matches .var _ then none else some (.match_ sc t arms d)
    | .if_ c t e => some (.if_ c (dropEmptyMatchesBlock t) (dropEmptyMatchesBlock e))
    | .loop body => some (.loop (dropEmptyMatchesBlock body))
    | st => some st

/-- A value of type `Unit` that only reads (an element of a `List Unit`):
nothing to bind. -/
def isUnitRead : Expr → Bool
  | .var _ | .lit _ | .field .. => true
  | .prim op _ => [.array_get, .list_at, .list_get_bang, .prod_fst, .prod_snd].contains op
  | _ => false

/-- `let x : Unit := read` becomes `()` where `x` is used: clippy rejects
binding a unit value (`let_unit_value`), which an instance at `Unit` of
generic code over a list (`lastOf._boxed.PUnit`) does. -/
partial def dropUnitLetsBlock (b : List Stmt) : List Stmt :=
  let names : Std.HashSet String := unitLets b {}
  if names.isEmpty then b else
  substBlock names {} (mark names b)
where
  unitLets (b : List Stmt) (acc : Std.HashSet String) : Std.HashSet String :=
    b.foldl (init := acc) fun acc st => match st with
      | .let_ n .unit e => if isUnitRead e then acc.insert n else acc
      | .match_ _ _ arms d =>
        let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => unitLets b a) acc
        match d with | some b => unitLets b acc | none => acc
      | .if_ _ t e => unitLets e (unitLets t acc)
      | .loop b => unitLets b acc
      | _ => acc
  mark (names : Std.HashSet String) (b : List Stmt) : List Stmt := b.map fun
    | .let_ n .unit e => if names.contains n then .let_ n .unit (.lit .unit) else .let_ n .unit e
    | .match_ sc t arms d => .match_ sc t (arms.map fun | .mk c bs b => .mk c bs (mark names b)) (d.map (mark names))
    | .if_ c t e => .if_ c (mark names t) (mark names e)
    | .loop b => .loop (mark names b)
    | st => st

def dropUnitLets (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => { f with body := dropUnitLetsBlock f.body } }

def dropEmptyMatches (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => { f with body := dropEmptyMatchesBlock f.body } }

/-! ## Unused type parameters

Lean lets a type have a parameter no field uses (`structure Tagged (α) where
n : Nat`, a phantom tag); Rust rejects it (E0392), and strict TypeScript
(`noUnusedParameters`). `leanto gen` runs `dropUnusedTypeParams`, which removes those parameters from the declarations and the
matching arguments from every type that names them, then the type parameters
of functions that no longer appear anywhere. A value of such a type carries
nothing of the parameter, so nothing is lost. -/

partial def Ty.mapNamed (f : Name → List Ty → List Ty) : Ty → Ty
  | .named n as => .named n (f n (as.map (Ty.mapNamed f)))
  | .list t => .list (t.mapNamed f)
  | .array t => .array (t.mapNamed f)
  | .option t => .option (t.mapNamed f)
  | .except e a => .except (e.mapNamed f) (a.mapNamed f)
  | .prod a b => .prod (a.mapNamed f) (b.mapNamed f)
  | .map k v => .map (k.mapNamed f) (v.mapNamed f)
  | .tmap k v => .tmap (k.mapNamed f) (v.mapNamed f)
  | .fn as r => .fn (as.map (Ty.mapNamed f)) (r.mapNamed f)
  | t => t

partial def Ty.mentions (v : String) : Ty → Bool
  | .var w => v == w
  | .named _ as => as.any (Ty.mentions v)
  | .fn as r => as.any (Ty.mentions v) || r.mentions v
  | .list t | .array t | .option t => t.mentions v
  | .except a b | .prod a b | .map a b | .tmap a b => a.mentions v || b.mentions v
  | _ => false

mutual
partial def mapTysExpr (f : Ty → Ty) : Expr → Expr
  | .lambda ps r b => .lambda (ps.map fun (n, t) => (n, f t)) (f r) (mapTysBlock f b)
  | .call g as => .call g (as.map (mapTysExpr f))
  | .prim op as => .prim op (as.map (mapTysExpr f))
  | .apply g as => .apply (mapTysExpr f g) (as.map (mapTysExpr f))
  | .field e x => .field (mapTysExpr f e) x
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, mapTysExpr f e))
  | e => e

partial def mapTysBlock (f : Ty → Ty) (b : List Stmt) : List Stmt := b.map fun
  | .let_ n t e => .let_ n (f t) (mapTysExpr f e)
  | .var_ n t e => .var_ n (f t) (mapTysExpr f e)
  | .declare n t => .declare n (f t)
  | .assign ts => .assign (ts.map fun (n, e) => (n, mapTysExpr f e))
  | .match_ sc t arms d =>
    .match_ (mapTysExpr f sc) (f t) (arms.map fun (.mk c bs b) => .mk c bs (mapTysBlock f b)) (d.map (mapTysBlock f))
  | .if_ c t e => .if_ (mapTysExpr f c) (mapTysBlock f t) (mapTysBlock f e)
  | .loop b => .loop (mapTysBlock f b)
  | .return_ e => .return_ (mapTysExpr f e)
  | st => st
end

mutual
/-- Whether a type in an expression (a lambda's) mentions `v`. -/
partial def exprMentions (v : String) : Expr → Bool
  | .lambda ps r b => ps.any (·.2.mentions v) || r.mentions v || blockMentions v b
  | .call _ as | .prim _ as => as.any (exprMentions v)
  | .apply g as => exprMentions v g || as.any (exprMentions v)
  | .field e _ => exprMentions v e
  | .construct _ _ as => as.any fun (_, e) => exprMentions v e
  | _ => false

/-- Whether a type anywhere in a block (annotations, lambdas, matches)
mentions `v`. -/
partial def blockMentions (v : String) (b : List Stmt) : Bool := b.any fun
  | .let_ _ t e | .var_ _ t e => t.mentions v || exprMentions v e
  | .declare _ t => t.mentions v
  | .assign ts => ts.any fun (_, e) => exprMentions v e
  | .match_ sc t arms d =>
    exprMentions v sc || t.mentions v || arms.any (fun (.mk _ _ b) => blockMentions v b) ||
      (d.map (blockMentions v)).getD false
  | .if_ c t e => exprMentions v c || blockMentions v t || blockMentions v e
  | .loop b => blockMentions v b
  | .return_ e => exprMentions v e
  | _ => false
end

/-! ## References between declarations (visibility) -/

partial def Ty.names : Ty → List Name
  | .named n as => n :: as.flatMap Ty.names
  | .list t | .array t | .option t => t.names
  | .except a b | .prod a b | .map a b | .tmap a b => a.names ++ b.names
  | .fn as r => as.flatMap Ty.names ++ r.names
  | _ => []

mutual
/-- The user types and functions an expression names. -/
partial def Expr.names : Expr → List Name
  | .lambda ps r b => ps.flatMap (·.2.names) ++ r.names ++ blockNames b
  | .call g as => g :: as.flatMap Expr.names
  | .prim _ as => as.flatMap Expr.names
  | .apply g as => g.names ++ as.flatMap Expr.names
  | .field e _ => e.names
  | .construct t _ as => t :: as.flatMap (·.2.names)
  | _ => []

partial def blockNames (b : List Stmt) : List Name := b.flatMap fun
  | .let_ _ t e | .var_ _ t e => t.names ++ e.names
  | .declare _ t => t.names
  | .assign ts => ts.flatMap (·.2.names)
  | .match_ sc t arms d =>
    sc.names ++ t.names ++ arms.flatMap (fun (.mk _ _ b) => blockNames b) ++ (d.map blockNames).getD []
  | .if_ c t e => c.names ++ blockNames t ++ blockNames e
  | .loop b => blockNames b
  | .return_ e => e.names
  | _ => []
end

def TypeDecl.fieldTys : TypeDecl → List Ty
  | .struct _ _ fs => fs.map (·.ty)
  | .union _ _ cs => cs.flatMap fun c => c.fields.map (·.ty)
  | .enum .. => []

/-- What a declaration's signature names (a type's fields; a function's
parameters and result): what host code must see to use it. -/
def FnDecl.sigNames (f : FnDecl) : List Name := f.params.flatMap (·.2.names) ++ f.ret.names

/-- Everything a function names, signature and body. -/
def FnDecl.names (f : FnDecl) : List Name := f.sigNames ++ blockNames f.body

/-- `r`, the refinement of a value of type `t`, once the type arguments
`keep` says are unused are dropped from `t`'s user types (`dropUnusedTypeParams`). -/
partial def Refine.dropArgs (keep : Std.HashMap Name (List Nat)) : Ty → Refine → Refine
  | .named n as, .args rs =>
    let rs := (as.zip rs).map fun (a, r) => Refine.dropArgs keep a r
    match keep[n]? with
    | some is => .args (rs.zipIdx.filterMap fun (r, i) => if is.contains i then some r else none)
    | none => .args rs
  | .list t, .args [r] => .args [Refine.dropArgs keep t r]
  | .array t, .args [r] => .args [Refine.dropArgs keep t r]
  | .option t, .args [r] => .args [Refine.dropArgs keep t r]
  | .array t, .vector n r => .vector n (Refine.dropArgs keep t r)
  | .prod a b, .args [ra, rb] => .args [Refine.dropArgs keep a ra, Refine.dropArgs keep b rb]
  | .except a b, .args [ra, rb] => .args [Refine.dropArgs keep a ra, Refine.dropArgs keep b rb]
  | .map a b, .args [ra, rb] | .tmap a b, .args [ra, rb] =>
    .args [Refine.dropArgs keep a ra, Refine.dropArgs keep b rb]
  | _, r => r

def dropUnusedTypeParams (mods : Array Module) : Array Module := Id.run do
  -- per type, the indices of the parameters its fields use
  let mut keep : Std.HashMap Name (List Nat) := {}
  for m in mods do
    for d in m.types do
      let (n, ps, fields) : Name × List String × List Ty := match d with
        | .struct n ps fs => (n, ps, fs.map Field.ty)
        | .union n ps cs => (n, ps, cs.flatMap fun (c : Ctor) => c.fields.map Field.ty)
        | .enum n _ _ => (n, [], [])
      let used := ps.zipIdx.filterMap fun (p, i) => if fields.any (Ty.mentions p) then some i else none
      if used.length != ps.length then keep := keep.insert n used
  if keep.isEmpty then return mods
  let dropArgs (n : Name) (as : List Ty) : List Ty := match keep[n]? with
    | some is => as.zipIdx.filterMap fun (a, i) => if is.contains i then some a else none
    | none => as
  let f (t : Ty) : Ty := t.mapNamed dropArgs
  return mods.map fun m => { m with
    types := m.types.map fun
      | .struct n ps fs =>
        let ps := match keep[n]? with | some is => ps.zipIdx.filterMap (fun (p, i) => if is.contains i then some p else none) | none => ps
        .struct n ps (fs.map fun (fd : Field) => { fd with ty := f fd.ty, refine := fd.refine.dropArgs keep fd.ty })
      | .union n ps cs =>
        let ps := match keep[n]? with | some is => ps.zipIdx.filterMap (fun (p, i) => if is.contains i then some p else none) | none => ps
        .union n ps (cs.map fun (c : Ctor) => { c with fields := c.fields.map fun (fd : Field) =>
          { fd with ty := f fd.ty, refine := fd.refine.dropArgs keep fd.ty } })
      | d => d
    fns := m.fns.map fun fn =>
      let params := fn.params.map fun (n, t) => (n, f t)
      let ret := f fn.ret
      let body := mapTysBlock f fn.body
      let typeParams := fn.typeParams.filter fun v =>
        params.any (fun (_, t) => t.mentions v) || ret.mentions v || blockMentions v body
      { fn with params, ret, body, typeParams } }

/-! ## JSON (`leanto dump-ir`) -/

private def obj (tag : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("k", Json.str tag) :: fields)

partial def Ty.toJson : Ty → Json
  | .nat => "nat" | .int => "int" | .bool => "bool" | .string => "string" | .unit => "unit"
  | .char => "char"
  | .uint b => obj "uint" [("bits", b)]
  | .sint b => obj "sint" [("bits", b)]
  | .list t => obj "list" [("of", t.toJson)]
  | .array t => obj "array" [("of", t.toJson)]
  | .option t => obj "option" [("of", t.toJson)]
  | .except e a => obj "except" [("error", e.toJson), ("ok", a.toJson)]
  | .prod a b => obj "prod" [("fst", a.toJson), ("snd", b.toJson)]
  | .map k v => obj "map" [("key", k.toJson), ("value", v.toJson)]
  | .tmap k v => obj "tmap" [("key", k.toJson), ("value", v.toJson)]
  | .fn as r => obj "fn" [("args", .arr (as.map Ty.toJson).toArray), ("ret", r.toJson)]
  | .named n as => obj "named" [("name", n.toString), ("args", .arr (as.map Ty.toJson).toArray)]
  | .var n => obj "var" [("name", n)]
  | .index => "index"
  | .bounded s => obj "bounded" [("signed", s)]
  | .float => "float"
  | .strBuf => "strBuf"

instance : ToJson Ty := ⟨Ty.toJson⟩

instance : ToJson Lit where
  toJson
    | .nat n => obj "nat" [("value", toString n)]
    | .str s => obj "str" [("value", s)]
    | .char c => obj "char" [("value", c.toNat)]
    | .bool b => obj "bool" [("value", b)]
    | .unit => obj "unit" []
    | .sint bits n => obj "sint" [("bits", bits), ("value", toString n)]
    | .float bits => obj "float" [("bits", s!"0x{hex16 bits.toNat}")]

partial def Refine.toJson : Refine → Json
  | .plain => .null
  | .fin n => obj "fin" [("n", toString n)]
  | .vector n r => obj "vector" [("n", toString n), ("elem", r.toJson)]
  | .args rs => obj "args" [("args", .arr (rs.map Refine.toJson).toArray)]

instance : ToJson Field := ⟨fun f => Json.mkObj <|
  [("name", Json.str f.name), ("ty", toJson f.ty)] ++
  (if f.jsonKey == (if f.name == "tag" then "tag_" else f.name) then [] else [("key", toJson f.key)]) ++
  (if f.refine.isPlain then [] else [("refine", f.refine.toJson)])⟩

instance : ToJson TypeDecl where
  toJson
    | .struct n ps fs => obj "struct" [("name", n.toString), ("params", toJson ps), ("fields", toJson fs)]
    | .enum n cs tags => obj "enum" ([("name", toJson n.toString), ("ctors", toJson cs)] ++
        (if tags.isEmpty || tags == cs then [] else [("tags", toJson tags)]))
    | .union n ps cs => obj "union" [("name", n.toString), ("params", toJson ps),
        ("ctors", .arr (cs.map fun c => Json.mkObj ([("name", toJson c.name), ("fields", toJson c.fields)] ++
          (if c.tag.isEmpty || c.tag == c.name then [] else [("tag", toJson c.tag)]))).toArray)]

private def params (ps : List (String × Ty)) : Json :=
  .arr (ps.map fun (n, t) => Json.mkObj [("name", n), ("ty", toJson t)]).toArray

mutual
partial def Expr.toJson : Expr → Json
  | .var n => obj "var" [("name", n)]
  | .lit l => obj "lit" [("lit", toJson l)]
  | .call f as => obj "call" [("fn", f.toString), ("args", .arr (as.map Expr.toJson).toArray)]
  | .prim op as => obj "prim" [("op", op.name), ("args", .arr (as.map Expr.toJson).toArray)]
  | .apply f as => obj "apply" [("fn", f.toJson), ("args", .arr (as.map Expr.toJson).toArray)]
  | .field e f => obj "field" [("of", e.toJson), ("field", f)]
  | .construct t c as => obj "construct" [("ty", t.toString), ("ctor", c),
      ("args", Json.mkObj (as.map fun (n, e) => (n, e.toJson)))]
  | .lambda ps r b => obj "lambda" [("params", params ps), ("ret", toJson r), ("body", blockToJson b)]

partial def Stmt.toJson : Stmt → Json
  | .let_ n t e => obj "let" [("name", n), ("ty", toJson t), ("value", e.toJson)]
  | .declare n t => obj "declare" [("name", n), ("ty", toJson t)]
  | .var_ n t e => obj "var" [("name", n), ("ty", toJson t), ("value", e.toJson)]
  | .assign ts => obj "assign" [("targets", Json.mkObj (ts.map fun (n, e) => (n, e.toJson)))]
  | .match_ s t arms d => obj "match" [("scrut", s.toJson), ("ty", toJson t),
      ("arms", .arr (arms.map fun
        | .mk c bs b => Json.mkObj [("ctor", c),
            ("binds", Json.mkObj (bs.map fun (f, l) => (f, Json.str l))), ("body", blockToJson b)]).toArray),
      ("default", match d with | some b => blockToJson b | none => .null)]
  | .if_ c t e => obj "if" [("cond", c.toJson), ("then", blockToJson t), ("else", blockToJson e)]
  | .loop b => obj "loop" [("body", blockToJson b)]
  | .continue_ => obj "continue" []
  | .return_ e => obj "return" [("value", e.toJson)]
  | .unreachable_ => obj "unreachable" []

partial def blockToJson (b : List Stmt) : Json := .arr (b.map Stmt.toJson).toArray
end

instance : ToJson FnDecl where
  toJson f := Json.mkObj [("name", f.name.toString), ("typeParams", toJson f.typeParams),
    ("params", params f.params), ("ret", toJson f.ret), ("body", blockToJson f.body),
    ("source", match f.source with
      | some l => Json.mkObj [("file", l.file), ("line", l.line), ("col", l.col)]
      | none => .null), ("exported", f.exported)]

instance : ToJson Module where
  toJson m := Json.mkObj <| [("module", Json.str m.name.toString), ("types", toJson m.types), ("fns", toJson m.fns),
    ("hidden", toJson (m.hidden.map (·.toString))),
    ("shared", Json.mkObj (m.shared.map fun (n, us) => (n.toString, toJson (us.map (·.toString))))),
    ("classes", toJson (m.classes.map (·.toString)))] ++
    (if m.invariants.isEmpty then [] else [("invariants", .arr (m.invariants.map fun i =>
      Json.mkObj [("type", i.type.toString), ("ctor", i.ctor), ("field", i.field), ("prop", i.prop),
        ("check", match i.check with
          | .ok (f, as) => Json.mkObj [("fn", f.toString), ("args", toJson as)]
          | .error m => Json.mkObj [("error", m)])]).toArray)])

/-! ## Names that collide after a backend's renaming

A backend that renames identifiers (Ruby and Python snake_case them) can map
two distinct IR names to one (`N` and `n`, `aB` and `a_b`). These helpers
rename so that the backend's mapping stays injective. -/

/-- Pick, for each name in order, itself if `conv` of it is still free, or
else `name2`, `name3`, … (the first whose `conv` is free and which is not
itself one of `names`). Earlier names keep theirs. -/
def disambiguate (conv : String → String) (names : List String) (taken : Std.HashSet String := {}) :
    Std.HashMap String String := Id.run do
  let all : Std.HashSet String := names.foldl (·.insert ·) {}
  let mut out : Std.HashMap String String := {}
  let mut used := taken
  for n in names do
    if out.contains n then continue
    let mut r := n
    let mut k := 2
    while used.contains (conv r) || (r != n && all.contains r) do
      r := s!"{n}{k}"
      k := k + 1
    used := used.insert (conv r)
    out := out.insert n r
  return out

/-- Identifiers for the declarations `names`, in order: `ident n` unless
`conv` of it is taken (by an earlier one, or by another's own identifier),
else numbered. Keyed by Lean name, so two names that `ident` maps to the same
string (`foo?` and `foo_` are both `foo_`) still get distinct identifiers. -/
def declIdents (ident : Name → String) (conv : String → String) (names : List Name)
    (taken : Std.HashSet String := {}) : Std.HashMap Name String := Id.run do
  let all : Std.HashSet String := names.foldl (fun s n => s.insert (conv (ident n))) {}
  let mut out : Std.HashMap Name String := {}
  let mut used := taken
  for n in names do
    if out.contains n then continue
    let base := ident n
    let mut r := base
    let mut k := 2
    while used.contains (conv r) || (r != base && all.contains (conv r)) do
      r := s!"{base}{k}"
      k := k + 1
    used := used.insert (conv r)
    out := out.insert n r
  return out

mutual
/-- Local names bound in a block (lambdas included), in order of binding.
(Structural, so that proofs can unfold it.) -/
def localsOfBlock (acc : Array String) : List Stmt → Array String
  | [] => acc
  | st :: rest => localsOfBlock (localsOfStmt acc st) rest

def localsOfStmt (acc : Array String) : Stmt → Array String
  | .let_ n _ e | .var_ n _ e => localsOfExpr (acc.push n) e
  | .declare n _ => acc.push n
  | .assign ts => localsOfFields acc ts
  | .match_ s _ arms d =>
    let acc := localsOfArms (localsOfExpr acc s) arms
    match d with | some b => localsOfBlock acc b | none => acc
  | .if_ c t e => localsOfBlock (localsOfBlock (localsOfExpr acc c) t) e
  | .loop b => localsOfBlock acc b
  | .return_ e => localsOfExpr acc e
  | _ => acc

def localsOfArms (acc : Array String) : List Arm → Array String
  | [] => acc
  | .mk _ bs b :: arms => localsOfArms (localsOfBlock (bs.foldl (fun a (_, l) => a.push l) acc) b) arms

def localsOfExpr (acc : Array String) : Expr → Array String
  | .lambda ps _ b => localsOfBlock (ps.foldl (fun a (n, _) => a.push n) acc) b
  | .call _ as | .prim _ as => localsOfExprs acc as
  | .apply f as => localsOfExprs (localsOfExpr acc f) as
  | .field e _ => localsOfExpr acc e
  | .construct _ _ as => localsOfFields acc as
  | _ => acc

def localsOfExprs (acc : Array String) : List Expr → Array String
  | [] => acc
  | e :: es => localsOfExprs (localsOfExpr acc e) es

def localsOfFields (acc : Array String) : List (String × Expr) → Array String
  | [] => acc
  | (_, e) :: es => localsOfFields (localsOfExpr acc e) es
end

mutual
/-- Rename every local (binding and use) by `r`. Lowering makes the locals of a
function unique, so a uniform renaming needs no scoping. -/
def renameBlock (r : String → String) : List Stmt → List Stmt
  | [] => []
  | st :: rest => renameStmt r st :: renameBlock r rest

def renameStmt (r : String → String) : Stmt → Stmt
  | .let_ n t e => .let_ (r n) t (renameExpr r e)
  | .var_ n t e => .var_ (r n) t (renameExpr r e)
  | .declare n t => .declare (r n) t
  | .assign ts => .assign (renameTargets r ts)
  | .match_ s t arms d => .match_ (renameExpr r s) t (renameArms r arms)
      (match d with | some b => some (renameBlock r b) | none => none)
  | .if_ c t e => .if_ (renameExpr r c) (renameBlock r t) (renameBlock r e)
  | .loop b => .loop (renameBlock r b)
  | .return_ e => .return_ (renameExpr r e)
  | st => st

def renameArms (r : String → String) : List Arm → List Arm
  | [] => []
  | .mk c bs b :: arms => .mk c (bs.map fun (f, l) => (f, r l)) (renameBlock r b) :: renameArms r arms

/-- Assignment targets are locals, so they are renamed too. -/
def renameTargets (r : String → String) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: ts => (r n, renameExpr r e) :: renameTargets r ts

def renameExpr (r : String → String) : Expr → Expr
  | .var n => .var (r n)
  | .lambda ps t b => .lambda (ps.map fun (n, ty) => (r n, ty)) t (renameBlock r b)
  | .call f as => .call f (renameExprs r as)
  | .prim op as => .prim op (renameExprs r as)
  | .apply f as => .apply (renameExpr r f) (renameExprs r as)
  | .field e f => .field (renameExpr r e) f
  | .construct t c as => .construct t c (renameFields r as)
  | e => e

def renameExprs (r : String → String) : List Expr → List Expr
  | [] => []
  | e :: es => renameExpr r e :: renameExprs r es

/-- Field values are not locals: only their expressions are renamed. -/
def renameFields (r : String → String) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: es => (n, renameExpr r e) :: renameFields r es
end

/-- Rename the parameters and locals of `f` so that `conv` (a backend's
renaming of locals) maps no two of them to one name. Parameters come first,
so they keep their names. -/
def FnDecl.uniqueLocals (conv : String → String) (f : FnDecl) : FnDecl :=
  let names := localsOfBlock (f.params.map (·.1)).toArray f.body
  let m := disambiguate conv names.toList
  if names.all (fun n => m[n]? == some n) then f else
  let r (n : String) : String := m.getD n n
  { f with params := f.params.map fun (n, t) => (r n, t), body := renameBlock r f.body }


end Leanto.IR
